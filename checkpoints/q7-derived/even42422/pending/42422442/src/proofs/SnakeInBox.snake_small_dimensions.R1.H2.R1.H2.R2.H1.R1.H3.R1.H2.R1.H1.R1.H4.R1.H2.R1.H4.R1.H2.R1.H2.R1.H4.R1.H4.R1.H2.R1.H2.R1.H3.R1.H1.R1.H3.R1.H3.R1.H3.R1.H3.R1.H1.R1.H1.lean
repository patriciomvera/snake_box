import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s38405 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9335178535360133824700) (lf 129755526299716) (lf 90119)) (node (lf 88858040197222780681601030) (lf 13690830883) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 864796144030826654) (lf 9298167914032467279916) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16980386013) (lf 81372987424776) (lf 16980386013) (lf 16980386013))) (node (node (lf 598025) (lf 3178801) (lf 598025) (lf 598025)) (node (lf 8707709976289488437388) (lf 100066027552796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 109963377180726) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 972878683977744396) (lf 15638241445) (lf 15638241445))) (node (node (lf 149536802717704) (lf 3342691) (lf 149536802717704) (lf 149536802717704)) (node (lf 92487031301390908245950482) (lf 8264961087021922041886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 123159530176596) (lf 1728595) (lf 1728595)) (node (lf 110016824868412175078228012) (lf 1098979474081218580) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 253979) (lf 112163272884264) (lf 253979) (lf 253979)) (node (lf 105565532897460) (lf 1135012667535654952) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 16845684774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 9002803832771928522790) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 135254426697816) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 1135023667417153620) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953526449) (lf 9298023799943902789678) (lf 12953526449) (lf 12953526449)) (node (lf 15101321431) (lf 8560036922513145774088) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624270987) (lf 3440961) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 1080949679992717340) (lf 105015240155303) (lf 105015240155303)) (node (lf 110514274869385) (lf 9298077853035035983936) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 828744804337893390) (lf 7986798663) (lf 7986798663))) (node (node (lf 3557007381) (lf 3482023) (lf 3557007381) (lf 3557007381)) (node (lf 134702591025331) (lf 1134993975838097438) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 747682759421771784) (lf 64327135043605) (lf 64327135043605)) (node (lf 130307497500845) (lf 972878684648833046) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14832345229) (lf 1080971124496269356) (lf 14832345229) (lf 14832345229)) (node (lf 1564861) (lf 1080980466318344232) (lf 1564861) (lf 1564861)) (node (lf 729173) (lf 1130538758212337712) (lf 729173) (lf 729173)) (node (lf 139104664576181) (lf 972878686393663536) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 711654505716105244) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 9298122879135705120814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877))) (node (node (lf 95118293049477) (lf 3457353) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 783713199668396062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7181279307) (lf 9298077857433082495048) (lf 7181279307) (lf 7181279307)) (node (lf 7584161893) (lf 7969786151448175050766) (lf 7584161893) (lf 7584161893))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 900814488306286632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 972862741059141644) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192090799) (lf 9076843001849941131286) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15101075613) (lf 1008913530995081268) (lf 15101075613) (lf 15101075613)) (node (lf 4362575901) (lf 8264925065921484406828) (lf 4362575901) (lf 4362575901)) (node (lf 778323) (lf 1130533261996294212) (lf 778323) (lf 778323)) (node (lf 7986667575) (lf 8781623053369664536624) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292621) (lf 10469310492) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834058006599) (lf 7822338320538517733428) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 7969660049559096819724) (lf 1925283) (lf 1925283))) (node (node (lf 5301985295) (lf 3539287) (lf 5301985295) (lf 5301985295)) (node (lf 7583703081) (lf 7084333437505344225310) (lf 7583703081) (lf 7583703081)) (node (lf 130305886871693) (lf 9298113888429124780108) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 8781623034677966864398) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782210711) (lf 10940022812) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 1135002771930857512) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 138001058660388) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107241) (lf 1062950678135930916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88253503491431971867082756) (lf 954873085252239432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091053) (lf 7822320301741961707564) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 1130531064315183192) (lf 2056395) (lf 2056395)) (node (lf 206716105719896) (lf 15973417070) (lf 206716105719896) (lf 206716105719896))))) (node (node (node (node (lf 1204357) (lf 16175079617) (lf 9076770969544670511172) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 116553870327875) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223028284) (lf 7822230230848925761582) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832803997) (lf 7969669054559328321544) (lf 14832803997) (lf 14832803997))) (node (node (lf 109960357789828) (lf 3424565) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941189316623) (lf 8855301932278463594524) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745223) (lf 12214452278) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 108861046964236) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3342697) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 864777995108745246) (lf 12282388627) (lf 12282388627)) (node (lf 102158438002440724053245970) (lf 9298167937122211463254) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057873069) (lf 118757188632596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1302683) (lf 138549404860456) (lf 1302683) (lf 1302683)) (node (lf 516157) (lf 1008916274136809512) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 1130537658029604902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 972878685722574886) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 130857722298476) (lf 2483101701)) (node (lf 26940786647049) (lf 14362632278) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 112161863598126) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 7969786148149640167432) (lf 1843297) (lf 1843297))) (node (node (lf 1946263563) (lf 3547567) (lf 1946263563) (lf 1946263563)) (node (lf 131404458762415) (lf 9298113862040845713436) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668906181) (lf 1135012667535769664) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 9076473702282449567758) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626131) (lf 3309943) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 116558836432926) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974708232082422267924) (lf 138001058430984) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8855504637150434525356) (lf 7305793441184017317910) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10551960965571011592206) (lf 11544059948) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564851) (lf 1080981565829988392) (lf 1564851) (lf 1564851)) (node (lf 729161) (lf 138001998348358) (lf 729161) (lf 729161)) (node (lf 139104664330421) (lf 1098979475960266800) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 7895918118056491204636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907840344261) (lf 131953073193006) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 118756383326216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 774704907278172292) (lf 3490125) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622121) (lf 918821190502776862) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758980235) (lf 8265096218100487585864) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 12349194254) (lf 7047028777) (lf 7047028777))) (node (node (lf 3691241495) (lf 89620666974236) (lf 3691241495) (lf 3691241495)) (node (lf 65424633159703) (lf 963864884028997672) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 101164599435278) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1080995317913796782) (lf 7969741127546529169444) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15033958558) (lf 12215148598) (lf 15033958558) (lf 15033958558)) (node (lf 8389107765) (lf 810742496161595436) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 16845946950) (lf 1827037) (lf 1827037)) (node (lf 135805928259798) (lf 9003074054247129382960) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511141) (lf 8264916049926136627228) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217785703672605851654) (lf 12080234548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 7969669056758351577100) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 3539291) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132503030849709) (lf 8855220868584682405918) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306960629901) (lf 123158993305676) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 82473304375316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963870386419851410) (lf 918823944785068062) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135801968418967) (lf 1008905279020367912) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881991) (lf 16845668388) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192074417) (lf 118758262374436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99517413499013) (lf 1135017065582231619) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 9298077842039919706156) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 6493884492663606050824) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 1071975470918910040) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204359) (lf 16107962560) (lf 135253218738246) (lf 1204359)) (node (lf 127005875298439) (lf 131954482479182) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575609) (lf 7822239238048180518958) (lf 12953575609) (lf 12953575609)) (node (lf 9298167940976408625308) (lf 90169080578056) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 13422895236) (lf 3424567) (lf 13422895236) (lf 13422895236)) (node (lf 61026049777679) (lf 109961632350236) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 117659958689846) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 135249326424076) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3309933) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 7896107270340352737310) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 131956428636256) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091621) (lf 828753600967917590) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10478020865789331144716) (lf 1597480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007677) (lf 1008918473160097832) (lf 1007677) (lf 1007677)) (node (lf 5973401685) (lf 138001058758704) (lf 5973401685) (lf 5973401685)) (node (lf 64329148440629) (lf 108862791794726) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4630618117) (lf 3391755) (lf 8781713147352444665944) (lf 4630618117)) (node (lf 10920688686960707141640) (lf 15033983072) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1614019) (lf 1080959575597367342) (lf 1614019) (lf 1614019)) (node (lf 193520556818524) (lf 891813890416492552) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 3020136461) (lf 3260741) (lf 3020136461) (lf 3020136461)) (node (lf 105015105872015) (lf 117658213859356) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044953874296258756) (lf 9298113881832055013440) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911047) (lf 90169483231246) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 117658348077086) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 1130531058946473992) (lf 119311307530389) (lf 119311307530389)) (node (lf 1957999) (lf 108861718052886) (lf 1957999) (lf 1957999))) (node (node (lf 12819095703) (lf 1008913530592428078) (lf 12819095703) (lf 12819095703)) (node (lf 2056371) (lf 15033172008) (lf 2056371) (lf 2056371)) (node (lf 123709622493385) (lf 138003206307928) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041812513849524) (lf 7969885249331675054128) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1543577607) (lf 3473693) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 774704900767809564) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 864790089736650804) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 135249057988616) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980775231620) (lf 3539279) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583703087) (lf 1080950779504033822) (lf 7583703087) (lf 7583703087)) (node (lf 59928551661581) (lf 117661166649416) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 108861181181966) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 47832446984211) (lf 864780749122306076) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512784544503480342) (lf 11543085096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834291348) (lf 138001058529300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1974385) (lf 7969786163542802956324) (lf 1974385) (lf 1974385))) (node (node (lf 352291) (lf 963875879145463872) (lf 352291) (lf 352291)) (node (lf 12953559221) (lf 100067101294636) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 14496784472) (lf 1810587) (lf 1810587)) (node (lf 135805122822326) (lf 1044942878038360132) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577741) (lf 8264925057125391384604) (lf 130304007577741) (lf 130304007577741)) (node (lf 118210990497927) (lf 117659824472116) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 7969732107153134878732) (lf 7852630117) (lf 7852630117))) (node (node (lf 95668115988614) (lf 3440993) (lf 95668115988614) (lf 95668115988614)) (node (lf 1080969475564880044) (lf 7527082316872943042590) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1062970472097464460) (lf 1135024762163740750) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792478765) (lf 828759098391920660) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5972877333) (lf 10940039198) (lf 5972877333) (lf 5972877333)) (node (lf 7010591510958326464662) (lf 100060793061416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 1130533259848810532) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177905) (lf 134151425392676) (lf 16175177905) (lf 16175177905))) (node (node (lf 1026919682631049378) (lf 13422362691) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309023) (lf 1135001672419491884) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 6051171642093026263048) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347516) (lf 1108013064030961768) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1335435) (lf 3195139) (lf 127557845188696) (lf 1335435)) (node (lf 1035927981061849222) (lf 639043) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953559225) (lf 864786791201767470) (lf 12953559225) (lf 12953559225)) (node (lf 6510338079) (lf 6494001586253917896712) (lf 6510338079) (lf 6510338079))) (node (node (lf 9597722763) (lf 3440955) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 9298077833243826683932) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12101532535098123534344) (lf 138550679928886) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7047274535) (lf 828743704826249230) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946329107) (lf 3309935) (lf 1946329107) (lf 1946329107)) (node (lf 11363716799950764785684) (lf 954849988058923038) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1744981) (lf 1130480481410842632) (lf 1744981) (lf 1744981)) (node (lf 139104396091565) (lf 7969786155846221561878) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537312397) (lf 900827139401121836) (lf 10537312397) (lf 10537312397)) (node (lf 1007679) (lf 123151745400872) (lf 1007679) (lf 1007679)) (node (lf 729175) (lf 1130522265537675312) (lf 729175) (lf 729175)) (node (lf 7852564533) (lf 130853024677926) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 16107724912) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 9298113871936450363438) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 1098979473275912200) (lf 1843423) (lf 1843423))) (node (node (lf 81000834017453136196747268) (lf 3211591) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781505959783715651750) (lf 9298239962830412316700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044953874296258696) (lf 123158187999296) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15503777959) (lf 91268994875406) (lf 15503777959) (lf 15503777959))) (node (node (lf 954848892909928580) (lf 3416479) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6936804533563976614036) (lf 131951999451166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 1130493675819008012) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856897071) (lf 129752439291926) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8191210140077751713934) (lf 13087653934) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 7084333445201925619756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778333) (lf 13154607172) (lf 778333) (lf 778333)) (node (lf 7986896983) (lf 130853695766576) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 2617368583) (lf 2617368583)) (node (lf 90673421184014633310388236) (lf 954848888546983964) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412634141899923931268) (lf 105565196386356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 7969633027961332547596) (lf 1892547) (lf 1892547))) (node (node (lf 2080497671) (lf 3424597) (lf 2080497671) (lf 2080497671)) (node (lf 62126769446957) (lf 7084324430306089467934) (lf 62126769446957) (lf 62126769446957)) (node (lf 12249124504285601153036) (lf 138551887888456) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131957033566408) (lf 127552879132686) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 118208171532435) (lf 954870333855924252) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 954858784151683112) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 1130531059885998102) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695729) (lf 891813892295540772) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1400995) (lf 12885450816) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 8265006130714777223212) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 16846258284) (lf 1826971) (lf 1826971)) (node (lf 7986815065) (lf 1107994372333289542) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1122313) (lf 3391789) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 7379508363183486566428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 963880284776317062) (lf 138550545711156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 828759097855049740) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288440841) (lf 3539297) (lf 3288440841) (lf 3288440841)) (node (lf 1466419) (lf 9297969747952281223198) (lf 1466419) (lf 1466419)) (node (lf 12322848423038629232654) (lf 16912449614) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129722466349) (lf 12349243412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 153937533648916) (lf 98966985670696) (lf 153937533648916) (lf 153937533648916)) (node (lf 9076653869361651826838) (lf 105558351282216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 1130500274633703462) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 828759099599880230) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368103) (lf 954875284275494988) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 8265105209906579554348) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 78074452492296) (lf 6241755165) (lf 6241755165)) (node (lf 16980549853) (lf 8560181070686570725444) (lf 16980549853) (lf 16980549853)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16980517089) (lf 134153572876356) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 13691543628) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 123156845821996) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 6493929528659879837704) (lf 15101304989) (lf 15101304989))) (node (node (lf 4899282953) (lf 3244337) (lf 4899282953) (lf 4899282953)) (node (lf 1433647) (lf 7527136358968959959068) (lf 1433647) (lf 1433647)) (node (lf 48933166964805) (lf 7896125297933001785398) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 1044936278015803404) (lf 16443613413) (lf 16443613413))) (node (node (lf 149536802701320) (lf 3178857) (lf 149536802701320) (lf 149536802701320)) (node (lf 12282405043) (lf 8855256897381701435422) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 131955623329876) (lf 5839167571) (lf 5839167571)) (node (lf 110016824881924623227781164) (lf 1107986673335975956) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 221203) (lf 10939383848) (lf 221203) (lf 221203)) (node (lf 12416630964) (lf 12885426216) (lf 12416630964) (lf 12416630964)) (node (lf 8191327264458147414166) (lf 1044926383417786406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 9076590809066900946982) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1089541) (lf 3350935) (lf 129757942218856) (lf 1089541)) (node (lf 26940786663433) (lf 14228414548) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581241) (lf 105564793733166) (lf 1581241) (lf 1581241)) (node (lf 15101321375) (lf 9002758780282980319240) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624500363) (lf 3473729) (lf 13624500363) (lf 13624500363)) (node (lf 97318524477583) (lf 1134992876326469660) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906183) (lf 112163071557696) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798631) (lf 7305586271203111387150) (lf 7986798631) (lf 7986798631))) (node (node (lf 5704491029) (lf 3539313) (lf 5704491029) (lf 5704491029)) (node (lf 99517816152213) (lf 10603839518) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 1130494775062216712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127393965) (lf 1044936278686892054) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 8117414155484147122316) (lf 1135001675037114412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 1135023662652096552) (lf 1548467) (lf 1548467)) (node (lf 6510288969) (lf 107764488560708) (lf 6510288969) (lf 6510288969)) (node (lf 134706483601589) (lf 1044936280431722544) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 6641539521041959993372) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 117659421818926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 108860778528776) (lf 876645) (lf 876645))) (node (node (lf 112710479093893) (lf 3375437) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 819741997224230942) (lf 1450033) (lf 1450033)) (node (lf 5167996939) (lf 112163608428616) (lf 5167996939) (lf 5167996939)) (node (lf 7584161865) (lf 8560081961807954444302) (lf 7584161865) (lf 7584161865))) (node (node (lf 2080563219) (lf 3383707) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424645268) (lf 918828887084204072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 1130522263121756172) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192058031) (lf 6494001601647080685604) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12886196380) (lf 12080930868) (lf 12886196380) (lf 12886196380)) (node (lf 8389140541) (lf 9297942734051098345516) (lf 8389140541) (lf 8389140541)) (node (lf 778315) (lf 1130537660042870852) (lf 778315) (lf 778315)) (node (lf 13798700558169410289718) (lf 9002983982254581809200) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 7084324429206577840156) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435608825863) (lf 112162266251316) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990851) (lf 6493929530858903093260) (lf 1990851) (lf 1990851))) (node (node (lf 43433863667727) (lf 3359067) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583834161) (lf 7822203200455068467230) (lf 7583834161) (lf 7583834161)) (node (lf 130306960629957) (lf 116561923440716) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 9076770939857856561166) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782145159) (lf 10469531676) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 11677319208) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1130511269615927332) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194349) (lf 1098979475154960420) (lf 16175194349) (lf 16175194349))) (node (node (lf 88255274378863047984037892) (lf 963880284506996808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091037) (lf 109962706092076) (lf 16980091037) (lf 16980091037)) (node (lf 1663131) (lf 1130534364192292972) (lf 1663131) (lf 1663131)) (node (lf 206715971502168) (lf 16376070260) (lf 206715971502168) (lf 206715971502168))))) (node (node (node (node (lf 1335429) (lf 16913400032) (lf 118760544075846) (lf 1335429)) (node (lf 100617059360903) (lf 116561319460942) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702576) (lf 7896017207143898185774) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980353229) (lf 6125057697579801018376) (lf 16980353229) (lf 16980353229))) (node (node (lf 109960357789828) (lf 3522869) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026184060967) (lf 9298023790048298139676) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166964745) (lf 116560447045686) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 118756651761676) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 3178861) (lf 12013707411) (lf 12013707411)) (node (lf 16308953267) (lf 8265006123018195828766) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 123159664394326) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639757) (lf 9002983966861419020308) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269907) (lf 138551552344104) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 1135017065582231592) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 101166881308699) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566579) (lf 1044936279760633894) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 8707908156658962727000) (lf 4630585349)) (node (lf 57727649128485) (lf 14362001475) (lf 57727649128485) (lf 57727649128485)) (node (lf 581699) (lf 954858784151945262) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 8560081958509419560968) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 3020005387) (lf 3178821) (lf 3020005387) (lf 3020005387)) (node (lf 131403519221903) (lf 116558702215196) (lf 131403519221903) (lf 131403519221903)) (node (lf 119310502109321) (lf 12885540928) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 6125057700878335901710) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670547) (lf 3424633) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 8265105202209998159902) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400518164) (lf 10402988040) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298240007368015970476) (lf 107762206408726) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10551960982613777399830) (lf 11543273516) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564843) (lf 14362001448) (lf 1564843) (lf 1564843)) (node (lf 123709622509781) (lf 1507483) (lf 123709622509781) (lf 123709622509781)) (node (lf 134705544077493) (lf 107763951239216) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221798021) (lf 3375389) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 8855148809891132719132) (lf 1417261) (lf 1417261)) (node (lf 112713432342661) (lf 138550143057966) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581))) (node (node (lf 918820095354028164) (lf 3539277) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3288719401) (lf 86866653413406) (lf 3288719401) (lf 3288719401)) (node (lf 15772246155) (lf 9298113886230101524552) (lf 15772246155) (lf 15772246155)) (node (lf 108807456308923179341512744) (lf 972878684111962126) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5838725143) (lf 774708756574732316) (lf 5838725143) (lf 5838725143)) (node (lf 11437260579116744491030) (lf 1008900880973791272) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834406036) (lf 101164600221710) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 131957436268718) (lf 9002758795676143108132) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 15033958556) (lf 12214362166) (lf 15033958556) (lf 15033958556)) (node (lf 4094009373) (lf 7896017206044386557996) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 1130531063107223622) (lf 1810643) (lf 1810643)) (node (lf 135805928259766) (lf 9076870037741356564528) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 94568469331996) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 8265096207105371308084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 6493992581253686394892) (lf 7852597349) (lf 7852597349))) (node (node (lf 86871016292486) (lf 3318163) (lf 86871016292486) (lf 86871016292486)) (node (lf 132504104607919) (lf 9297942726354516951070) (lf 132504104607919) (lf 132504104607919)) (node (lf 1062970472097464516) (lf 131955086458956) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 828752501322055700) (lf 1941613) (lf 1941613))) (node (node (lf 963870385950048390) (lf 107212987547678) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 1135006070465789992) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653084887) (lf 1130522264732368932) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194289) (lf 127554355527716) (lf 16175194289) (lf 16175194289))) (node (node (lf 125906229502117) (lf 1135017070347386952) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 112161729380396) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 828739306377019400) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 1098997068683182168) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335431) (lf 138554573062336) (lf 8560262136579375169606) (lf 1335431)) (node (lf 819750800901554310) (lf 138546787237955) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575609) (lf 8264961095818015064110) (lf 12953575609) (lf 12953575609)) (node (lf 1826911) (lf 7969732104954111623176) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3522871) (lf 1138699) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 7822338307344378200092) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259970569) (lf 9298167919530025418806) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 8560262104693537964044) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161436819) (lf 3342701) (lf 14161436819) (lf 14161436819)) (node (lf 64324987297813) (lf 109961766567966) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 138553498501216) (lf 14430134419) (lf 14430134419)) (node (lf 132507057823949) (lf 7969741119849947774998) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10478164980977407000588) (lf 783720904101576748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 1135019264605519912) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 1130512369932877872) (lf 6510288983) (lf 6510288983)) (node (lf 8389566565) (lf 7969885243834116915238) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 9076870059731589120088) (lf 2483200005)) (node (lf 10920940892388331929608) (lf 16107044899) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1630403) (lf 1135002771931119662) (lf 1630403) (lf 1630403)) (node (lf 193520556818520) (lf 12349145096) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 5167620109) (lf 3293509) (lf 5167620109) (lf 5167620109)) (node (lf 131403384938639) (lf 8855446047466539712540) (lf 131403384938639) (lf 131403384938639)) (node (lf 972888033719779464) (lf 116561118134336) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911015) (lf 8781388847497343172622) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 8855446048566051340318) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 1130537656016338952) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856929871) (lf 8560181045397803286550) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14966579351) (lf 11677319203) (lf 14966579351) (lf 14966579351)) (node (lf 1400987) (lf 1135039055815114792) (lf 1400987) (lf 1400987)) (node (lf 123159866687700) (lf 127555698122856) (lf 123159866687700) (lf 123159866687700)) (node (lf 1103514964915290292) (lf 118759067680816) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 810733698323644444) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 7822284277342989189172) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 8560262102494514708488) (lf 1876131) (lf 1876131))) (node (node (lf 918828892453707908) (lf 3162451) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416605737) (lf 1134993975837786142) (lf 35737416605737) (lf 35737416605737)) (node (lf 12249124504285601153092) (lf 9298167929425630068808) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131957033582820) (lf 7969885230639977381902) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 47832447049751) (lf 918823944650850332) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 864786790262095912) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 16845537300) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 8560081973902582349860) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 417827) (lf 1080969474624847936) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 7527136367765052981292) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 16846094424) (lf 1827027) (lf 1827027)) (node (lf 1112522164304265398) (lf 13289062470) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884133) (lf 8855220867485170778140) (lf 130304812884133) (lf 130304812884133)) (node (lf 127007083520135) (lf 9298167918430513791028) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693637) (lf 6494001588452941152268) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739465) (lf 3473761) (lf 1006739465) (lf 1006739465)) (node (lf 1080969475564880044) (lf 7822230222052832739358) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854107422429315212) (lf 14362001486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722662989) (lf 96766955749396) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5972877321) (lf 10603749406) (lf 5972877321) (lf 5972877321)) (node (lf 9076653869361651925158) (lf 1008906378532012072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 1130534359360454692) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175145137) (lf 135250937036836) (lf 16175145137) (lf 16175145137))) (node (node (lf 1026915284114751620) (lf 13423370312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228243487) (lf 11543363628) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 6124958618387998687240) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 1108019661100728436) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1597579) (lf 3227907) (lf 129756868477016) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1597518) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 7822284274044454305838) (lf 12953559225) (lf 12953559225)) (node (lf 6376054863) (lf 828753600028393480) (lf 6376054863) (lf 6376054863))) (node (node (lf 11476770955) (lf 3350935) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 112160655638556) (lf 97318524510375) (lf 97318524510375)) (node (lf 12101532535098123517960) (lf 109964048269376) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986864231) (lf 81373390077966) (lf 7986864231) (lf 7986864231))) (node (node (lf 3556941843) (lf 3342703) (lf 3556941843) (lf 3556941843)) (node (lf 11363716799950764670996) (lf 963857187447881758) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 46734814781461) (lf 698140414741495816) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057627309) (lf 8781442895090918227990) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12684861589) (lf 918828892922937388) (lf 12684861589) (lf 12684861589)) (node (lf 417835) (lf 131948912164904) (lf 417835) (lf 417835)) (node (lf 6510288981) (lf 1130531061630828592) (lf 6510288981) (lf 6510288981)) (node (lf 7852433461) (lf 8560262118987189125158) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 10000343173) (lf 10000343173)) (node (lf 3020251147) (lf 16912769148) (lf 3020251147) (lf 3020251147)) (node (lf 46734412161093) (lf 116559910174766) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305049) (lf 1107986672530669576) (lf 15101305049) (lf 15101305049))) (node (node (lf 95118293049483) (lf 3260743) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 131951865233436) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044953874296242312) (lf 9298239982621621616704) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9076870068535266164902) (lf 828759097989267470) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954862087519248530) (lf 3441021) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424759972) (lf 138549069316126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771141) (lf 1130500272888872972) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856700463) (lf 130851950936086) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12953313437) (lf 864790095440904244) (lf 12953313437) (lf 12953313437)) (node (lf 1548349) (lf 783720898397323308) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 16845930564) (lf 761939) (lf 761939)) (node (lf 7986896951) (lf 134152230699056) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4764852231) (lf 3440927) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 963856087935942684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670170696942895236) (lf 8265042163909842763828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 5534689831825006821388) (lf 1892515) (lf 1892515))) (node (node (lf 3154239495) (lf 3539285) (lf 3154239495) (lf 3154239495)) (node (lf 7583703085) (lf 774706002561171486) (lf 7583703085) (lf 7583703085)) (node (lf 12249124504285601103884) (lf 963882476215320652) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449976939) (lf 130851414065166) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782145171) (lf 1134996726765027356) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 963865983540641832) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 747687708499165220) (lf 65426780905495) (lf 65426780905495)) (node (lf 1657386792662171696) (lf 12349374500) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1466531) (lf 13087801408) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 8855301941074556616748) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 16846274670) (lf 1728715) (lf 1728715)) (node (lf 7852597337) (lf 14497022040) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 73735) (lf 3457325) (lf 73735) (lf 73735)) (node (lf 8707655931444491223180) (lf 7527082315773431414812) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035937878814244998) (lf 864791189248278582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 96766418878476) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225005487863463944) (lf 3162467) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 3691421747) (lf 98966650126366) (lf 3691421747) (lf 3691421747)) (node (lf 12322920480632667160590) (lf 8265105231896812109908) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 68726792233005) (lf 972878684514615316) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 153937533648904) (lf 105564055535656) (lf 153937533648904) (lf 153937533648904)) (node (lf 9076653868811560468630) (lf 954868679756480552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 101166211096614) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 96768163708966) (lf 16577896691) (lf 16577896691))) (node (node (lf 30239724216359) (lf 963882483530252364) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 8855401020266358947884) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 7969633025762309292040) (lf 8389369885) (lf 8389369885)) (node (lf 16980549821) (lf 9076689904751377694788) (lf 16980549821) (lf 16980549821)))))) (node (node (node (node (node (lf 1106053) (lf 16980517057) (lf 135253084520516) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 13690830915) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702576) (lf 131952938975276) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832804045) (lf 828744803935240200) (lf 14832804045) (lf 14832804045))) (node (node (lf 4899282953) (lf 3277107) (lf 4899282953) (lf 4899282953)) (node (lf 26941189349415) (lf 864776895597117468) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259987013) (lf 112162400469046) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1062950676525318156) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 3211625) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 9297978755151535980574) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 138552693194836) (lf 7718215763) (lf 7718215763)) (node (lf 139104396091627) (lf 107762072190996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 221195) (lf 116561319460904) (lf 221195) (lf 221195)) (node (lf 12886417590) (lf 918844280247222312) (lf 12886417590) (lf 12886417590)) (node (lf 9076798002144061571222) (lf 1130531060959739942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16309182643) (lf 891813892429758502) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 872488965) (lf 3416479) (lf 130857453863016) (lf 872488965)) (node (lf 57727649128487) (lf 14227767363) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581233) (lf 7822320302841473335342) (lf 1581233) (lf 1581233)) (node (lf 14967038111) (lf 828759097586614280) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 10469621788) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502125705) (lf 1008911876090347584) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 82472901722126) (lf 6912794663) (lf 6912794663))) (node (node (lf 5704687637) (lf 3252619) (lf 5704687637) (lf 5704687637)) (node (lf 134702322573477) (lf 7896161313535881281566) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762089264516544363790356) (lf 1130500272620437512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298240007368016167116) (lf 1098979474215436310) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 14227767336) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 138001864130628) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 1062950678941237296) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 6715326497336932417564) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943859833552900) (lf 8855446057362144362542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 7969885227341442498568) (lf 827459) (lf 827459))) (node (node (lf 112711552835717) (lf 3391821) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719405) (lf 864777994169024542) (lf 3288719405) (lf 3288719405)) (node (lf 7181295691) (lf 963880277192065096) (lf 7181295691) (lf 7181295691)) (node (lf 7584161833) (lf 9002803819577788989454) (lf 7584161833) (lf 7584161833))) (node (node (lf 5838659603) (lf 112163272884259) (lf 5838659603) (lf 5838659603)) (node (lf 1499191) (lf 94563234840616) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1130533258238197772) (lf 134704470204565) (lf 134704470204565)) (node (lf 131957436268774) (lf 828753601907441700) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 15033680028) (lf 12080144436) (lf 15033680028) (lf 15033680028)) (node (lf 4094074925) (lf 95669054717996) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 1130538759554515012) (lf 680011) (lf 680011)) (node (lf 135805995245751) (lf 9076770958549554233392) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 774704903049543708) (lf 130303739125925) (lf 130303739125925)) (node (lf 56630687948871) (lf 954862082686828596) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 828744804203675660) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 3391835) (lf 96217938911371) (lf 96217938911371)) (node (lf 91882494649641645491191848) (lf 7895990176750040891422) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 121509793800333) (lf 8265105227498765598796) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 6493929535256949604372) (lf 16040943787) (lf 16040943787))) (node (node (lf 819742003734659206) (lf 13087506460) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 864790088797028392) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 1130512369127571492) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107185) (lf 107763145932836) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88255274414891845003001860) (lf 1008916280780783688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9298023808193998979228) (lf 7822338316140471222316) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9224371956932425629850) (lf 5460866824533992112136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 16510287990) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597573) (lf 16913400000) (lf 127556637229126) (lf 1597573)) (node (lf 127005875364007) (lf 117653516173347) (lf 127005875364007) (lf 127005875364007)) (node (lf 175926223028272) (lf 8264952088618760306734) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832738461) (lf 6493992579054663139336) (lf 14832738461) (lf 14832738461))) (node (node (lf 109960357789828) (lf 3359031) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026184060943) (lf 105563585773596) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259986953) (lf 8265105215404137693238) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 127552744914956) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161191059) (lf 3195245) (lf 14161191059) (lf 14161191059)) (node (lf 16308920467) (lf 8855301933377975222302) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 131955757547606) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639725) (lf 828752501456273430) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269899) (lf 327715) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 13422362664) (lf 499755) (lf 499755)) (node (lf 1777753) (lf 101166882185264) (lf 1777753) (lf 1777753)) (node (lf 7852679221) (lf 1098979475289178150) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8781695132953935151192) (lf 1409392645)) (node (lf 57727112224777) (lf 15033720928) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 963865983540903982) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 9002803816279254106120) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957888523) (lf 3195205) (lf 24740957888523) (lf 24740957888523)) (node (lf 96218744414351) (lf 8265105201110486532124) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595131529) (lf 8265096213702441074752) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 6493992582353198022670) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859493557) (lf 8855401012569777553438) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307530437) (lf 16845438984) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298226494919463764140) (lf 7969876227838769135638) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10551960982613777399822) (lf 13087637548) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056383) (lf 1080987063388209192) (lf 2056383) (lf 2056383)) (node (lf 119311441764553) (lf 2056376) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513980628) (lf 7969876242132420296752) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 9297870667660967264284) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377215173) (lf 100067638165556) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 129751499767816) (lf 1925349) (lf 1925349))) (node (node (lf 918828891447050372) (lf 3359055) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688745) (lf 963857187447570462) (lf 62125695688745) (lf 62125695688745)) (node (lf 1053954476615417994) (lf 116561655005256) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404873) (lf 1044936278150021134) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5838659591) (lf 878296495806578716) (lf 5838659591) (lf 5838659591)) (node (lf 11437512784544503578646) (lf 1080958476085461032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9002984002601856041108) (lf 10403037198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 131957436235950) (lf 828759099465662500) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 303139) (lf 918841539252813888) (lf 303139) (lf 303139)) (node (lf 8389107757) (lf 8264952087519248678956) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 1130533262130511942) (lf 1810635) (lf 1810635)) (node (lf 135805928128694) (lf 891820490707484740) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 7084333436405832597532) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821735768159698950) (lf 116560312827956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 828752500785184780) (lf 7047258181) (lf 7047258181))) (node (node (lf 95667109314694) (lf 3375457) (lf 95667109314694) (lf 95667109314694)) (node (lf 132504104607917) (lf 95668115193886) (lf 132504104607917) (lf 132504104607917)) (node (lf 990904631520952460) (lf 138552156323916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722712141) (lf 90169885884436) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 963870386419851398) (lf 954849988058832926) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505322663) (lf 12080021544) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881943) (lf 1044925283906158628) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175177961) (lf 129753378816036) (lf 16175177961) (lf 16175177961))) (node (node (lf 125906229436549) (lf 13422362659) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 1008900880974069804) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 76974940848136) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1108004267937939544) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 8707908146763358076998) (lf 1597575)) (node (lf 1035927981531652258) (lf 639011) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575601) (lf 100067235512366) (lf 12953575601) (lf 12953575601)) (node (lf 6510338135) (lf 8560027915313891016712) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739467) (lf 3359035) (lf 1006739467) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 7896125283639350624284) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57730333745161) (lf 123157516910646) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 8707836057283482812428) (lf 7986815079) (lf 7986815079))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464594523139899412) (lf 7896125284738862252062) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16309182611) (lf 138554572243056) (lf 16309182611) (lf 16309182611)) (node (lf 132507057823917) (lf 828759098526138390) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10478164998020038606868) (lf 810742501865848876) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 13690830888) (lf 516139) (lf 516139)) (node (lf 6510288983) (lf 11812429872) (lf 6510288983) (lf 6510288983)) (node (lf 8389566549) (lf 118758396592166) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331913224) (lf 16107462768) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1663171) (lf 11677581358) (lf 1663171) (lf 1663171)) (node (lf 193520556802136) (lf 972878683709308936) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 5167751181) (lf 3342661) (lf 5167751181) (lf 5167751181)) (node (lf 131404458745999) (lf 9298167905236374257692) (lf 131404458745999) (lf 131404458745999)) (node (lf 1044945627757707400) (lf 117660629778496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781959) (lf 6494001589552452780046) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136283269) (lf 3375485) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460757) (lf 123155906297886) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 1130538755527983112) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856929839) (lf 118757322850326) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12819095695) (lf 11678277678) (lf 12819095695) (lf 12819095695)) (node (lf 2056363) (lf 16107044904) (lf 2056363) (lf 2056363)) (node (lf 123159866687688) (lf 138005085356148) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041811574325428) (lf 127555160834096) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 4764803079) (lf 4764803079)) (node (lf 90671650296583557193433100) (lf 864776894657396764) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670172896167502018) (lf 8265006135112823734324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 9076770936559321677832) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3342675) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 10603528222) (lf 3288703017) (lf 3288703017)) (node (lf 12249052438445024641036) (lf 123158724870216) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 128108541542600) (lf 9076689875064563744782) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 84023517546408279781031942) (lf 954852741669879836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 900815587817930792) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 101165136306198) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946225) (lf 8781442902787499622436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1351843) (lf 1135012670153392192) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 864785691690139692) (lf 12953559197) (lf 12953559197)) (node (lf 1827019) (lf 15570526312) (lf 1827019) (lf 1827019)) (node (lf 7986913385) (lf 972886383511928902) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 95667980976156) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023044231) (lf 123157382692916) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 91268860657676) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288457229) (lf 3490145) (lf 3288457229) (lf 3288457229)) (node (lf 131954281685166) (lf 7896017198347805163550) (lf 131954281685166) (lf 131954281685166)) (node (lf 1062970472097415308) (lf 15033172046) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930637) (lf 7969786154746709934100) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5972860937) (lf 13087522846) (lf 5972860937) (lf 5972860937)) (node (lf 9076653869361651925142) (lf 12214255656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1130537657895387172) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367919587504) (lf 8560262117887677497380) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1026919682161262724) (lf 112163272900684) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575607) (lf 8265096202707324796972) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 6493893499862860808200) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050138345532) (lf 108864805060676) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1335443) (lf 3260675) (lf 130856380121176) (lf 1335443)) (node (lf 26940786663461) (lf 1008922877850550356) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581245) (lf 8265006131814288850990) (lf 1581245) (lf 1581245)) (node (lf 6376054815) (lf 91268592222216) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624254603) (lf 3375425) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 954848888547295260) (lf 97318524510351) (lf 97318524510351)) (node (lf 119310502125765) (lf 7822338327135587500096) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 9002677718788222386190) (lf 7449927751) (lf 7449927751))) (node (node (lf 5704425491) (lf 3408241) (lf 5704425491) (lf 5704425491)) (node (lf 101716973740197) (lf 1008893184392675358) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 738675560167014408) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590605) (lf 891813891356016662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14832345237) (lf 918841537910636588) (lf 14832345237) (lf 14832345237)) (node (lf 1007667) (lf 639016) (lf 1007667) (lf 1007667)) (node (lf 6510288981) (lf 1130533260654116912) (lf 6510288981) (lf 6510288981)) (node (lf 68727329169461) (lf 9076770953051996094502) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 16912449603) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943860034904130) (lf 8265105211006091182126) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843421) (lf 7305793433487435923464) (lf 1843421) (lf 1843421))) (node (node (lf 112710479093899) (lf 3293511) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715651726) (lf 138548935098396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663051) (lf 131954281152576) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 7305703364793423233038) (lf 1908841) (lf 1908841))) (node (node (lf 954862087049461892) (lf 3473789) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 783720896249823272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 10403020812) (lf 119311307415701) (lf 119311307415701)) (node (lf 13503521126143666995246) (lf 135249997512726) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 15100797085) (lf 918841538447507508) (lf 15100797085) (lf 15100797085)) (node (lf 4362575925) (lf 7822203208151649861676) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 1130522266879852612) (lf 761931) (lf 761931)) (node (lf 7986798679) (lf 8560262124484747264048) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2617434119) (lf 3473695) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 1008892084880736284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172895966150788) (lf 9298059832039456702516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 6493920523659648335884) (lf 1990891) (lf 1990891))) (node (node (lf 3154370575) (lf 3359063) (lf 3154370575) (lf 3154370575)) (node (lf 4362477609) (lf 8264916051025648255006) (lf 4362477609) (lf 4362477609)) (node (lf 130305886871749) (lf 13690847308) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 134149948997646) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488007) (lf 1135014318951071772) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 1008901980485435432) (lf 135802505339063) (lf 135802505339063)) (node (lf 103366625961301253300994070) (lf 1130494776941264932) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657386792662138928) (lf 972878685588357156) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1351717) (lf 918844288233209928) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 9298023798844391161900) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 16846323828) (lf 2056403) (lf 2056403)) (node (lf 206716105818216) (lf 15570763880) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 73733) (lf 3359023) (lf 73733) (lf 73733)) (node (lf 8707709976289488486540) (lf 8264952078723155656732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8486466154191170060422) (lf 105565330604086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 7969786150348663422988) (lf 16443580645) (lf 16443580645))) (node (node (lf 149534520999944) (lf 3195235) (lf 149534520999944) (lf 149534520999944)) (node (lf 3557187603) (lf 7379517371482252951582) (lf 3557187603) (lf 3557187603)) (node (lf 12322920488879339945998) (lf 117661971955796) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016382146554406048989228) (lf 1044936278552674324) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 153937533632520) (lf 109955994943523) (lf 153937533632520) (lf 153937533632520)) (node (lf 106115288719541) (lf 1008911876090232872) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068439) (lf 138001058676774) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662547) (lf 7969786164642314584102) (lf 16443662547) (lf 16443662547))) (node (node (lf 25841275035655) (lf 1135019264605519939) (lf 25841275035655) (lf 25841275035655)) (node (lf 12819292319) (lf 117659287601196) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 6493920521460625080328) (lf 15101305045) (lf 15101305045)) (node (lf 16980484317) (lf 118760409858116) (lf 16980484317) (lf 16980484317)))))) (node (node (node (node (node (lf 1138821) (lf 16980385985) (lf 8560262135479863541828) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 13691805772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702576) (lf 138550008840236) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980353237) (lf 82472499068936) (lf 16980353237) (lf 16980353237))) (node (node (lf 9195012228) (lf 3391797) (lf 9195012228) (lf 9195012228)) (node (lf 26941189349391) (lf 7822284264148849655836) (lf 26941189349391) (lf 26941189349391)) (node (lf 40136939708425) (lf 1008906378532208694) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1107986672799105036) (lf 15906676901) (lf 15906676901))) (node (node (lf 82814444134824463330082835) (lf 3309929) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16308936883) (lf 100066161770526) (lf 16308936883) (lf 16308936883)) (node (lf 5839151123) (lf 8855446079352376918102) (lf 5839151123) (lf 5839151123)) (node (lf 132507057873101) (lf 9002893894868871446548) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1286299) (lf 123158389325864) (lf 1286299) (lf 1286299)) (node (lf 12886417588) (lf 954873077803057192) (lf 12886417588) (lf 12886417588)) (node (lf 9076770979996205891734) (lf 1130533259983028262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056519836713138) (lf 12349390886) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 134155988795496) (lf 1409359877)) (node (lf 57727112241161) (lf 14228676692) (lf 57727112241161) (lf 57727112241161)) (node (lf 1597507) (lf 109962840309806) (lf 1597507) (lf 1597507)) (node (lf 123160269340830) (lf 96766150443016) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 8265096193911231774748) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595147913) (lf 1080969471202017344) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 7969669057857863204878) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801187861) (lf 3277175) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 9298113863140357341214) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 101165472743432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368016167084) (lf 1107986673470193686) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10551816850382935736334) (lf 11543085091) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056381) (lf 1008923970718318632) (lf 2056381) (lf 2056381)) (node (lf 794713) (lf 108864000450630) (lf 794713) (lf 794713)) (node (lf 139104664461493) (lf 1071957878195994672) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 15771984011) (lf 7822131141761518780444) (lf 15771984011) (lf 15771984011)) (node (lf 117111747322053) (lf 123156980039726) (lf 117111747322053) (lf 117111747322053)) (node (lf 827427) (lf 8560181037701221892104) (lf 827427) (lf 827427))) (node (node (lf 112711552966797) (lf 3457357) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695688749) (lf 900806791724859422) (lf 62125695688749) (lf 62125695688749)) (node (lf 15772262603) (lf 13422411848) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 9076590795872761413646) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080563207) (lf 116561319460899) (lf 2080563207) (lf 2080563207)) (node (lf 65424633258023) (lf 954857684640038952) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406084) (lf 1130537656284774412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1080995317913796782) (lf 91270471270436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 123158188507292) (lf 13087703092) (lf 123158188507292) (lf 123158188507292)) (node (lf 4094074909) (lf 7084360466799689891884) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608356753915930) (lf 13288824902) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805189939383) (lf 9003056039848619868208) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 7895981168451274506268) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834057990151) (lf 1008905279020580916) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 82472767504396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 3440987) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 8264925058224903012382) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 117661435084876) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 828744804740546580) (lf 15772246187) (lf 15772246187))) (node (node (lf 963857191810515078) (lf 819744752982736926) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968418983) (lf 954862082686615592) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 11007123492) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175194345) (lf 108862657576996) (lf 16175194345) (lf 16175194345))) (node (node (lf 88255274414894044026257412) (lf 1080973874818842696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 5534653800828964536328) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 1044953873154637912) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138823) (lf 16913268928) (lf 129755660517446) (lf 1138823)) (node (lf 127005338427527) (lf 117653516173379) (lf 127005338427527) (lf 127005338427527)) (node (lf 175926223011888) (lf 98967723868206) (lf 175926223011888) (lf 175926223011888)) (node (lf 16980353181) (lf 828752500516749320) (lf 16980353181) (lf 16980353181))) (node (node (lf 13422895238) (lf 3408183) (lf 13422895238) (lf 13422895238)) (node (lf 25841409253391) (lf 9298059818845317169180) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 8855401025763917086774) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074085041038983332) (lf 129751768203276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3244397) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 105563719991326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 138552827412566) (lf 14295916691) (lf 14295916691)) (node (lf 130307900154029) (lf 90170020102166) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286173) (lf 1335336) (lf 1286173) (lf 1286173)) (node (lf 499739) (lf 954875276826345512) (lf 499739) (lf 499739)) (node (lf 53332287348821) (lf 101166881923120) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415253) (lf 1107986674543935526) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 9076843038133824847960) (lf 2483134469)) (node (lf 57727649128457) (lf 15033172035) (lf 57727649128457) (lf 57727649128457)) (node (lf 680003) (lf 1008901980485697582) (lf 680003) (lf 680003)) (node (lf 1585320401457348696) (lf 882806691161735176) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1946263557) (lf 3227973) (lf 1946263557) (lf 1946263557)) (node (lf 131403384971407) (lf 8855401011470265925660) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 8855392024062220468288) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577847527) (lf 828752500919402510) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339626117) (lf 3539321) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 9298122870339612098590) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 1044920334828765192) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298240007367613317292) (lf 9076680872263355498518) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546511) (lf 918841538044854318) (lf 10671546511) (lf 10671546511)) (node (lf 1466539) (lf 1135030259721961512) (lf 1466539) (lf 1466539)) (node (lf 123709622509769) (lf 118759605100632) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 108863462883376) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1105927) (lf 3440925) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 86871887822876) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 7527136372163099492404) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 130851011411976) (lf 1990885) (lf 1990885))) (node (node (lf 918828892453707914) (lf 3457359) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362477615) (lf 1008893184392364062) (lf 4362477615) (lf 4362477615)) (node (lf 1679437) (lf 8265105225299742343240) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 1071957875914293262) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5838921751) (lf 810737553593761820) (lf 5838921751) (lf 5838921751)) (node (lf 11437512780695877238806) (lf 1135001672419213352) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002017000365523092) (lf 16845488142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 131407344877742) (lf 96768029491236) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 319523) (lf 954868679756505152) (lf 319523) (lf 319523)) (node (lf 8389107741) (lf 98967589650476) (lf 8389107741) (lf 8389107741)) (node (lf 2056413) (lf 1130534361642156102) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 13154844740) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511117) (lf 7895990175650529263644) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 8265105214304626065460) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 90169349013516) (lf 7047258149) (lf 7047258149))) (node (node (lf 95668115988618) (lf 3408225) (lf 95668115988618) (lf 95668115988618)) (node (lf 105564995961004) (lf 6715425577628246376478) (lf 105564995961004) (lf 105564995961004)) (node (lf 1062962225558880396) (lf 14227767374) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792478797) (lf 828753600833699860) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1543675913) (lf 1134996726899245086) (lf 1543675913) (lf 1543675913)) (node (lf 135801968320663) (lf 900819985864507432) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 1130531060825522212) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856689) (lf 130852890460196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 810742502000967812) (lf 13423108168) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309039) (lf 1080958476085739564) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 7969624018563054534664) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 1099005864776204392) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 9076843028238220197958) (lf 1204363)) (node (lf 1035923583015338118) (lf 1335374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1581247) (lf 7527136368864564609070) (lf 1581247) (lf 1581247)) (node (lf 6510338127) (lf 9002749773083725561864) (lf 6510338127) (lf 6510338127))) (node (node (lf 80396297311661228071944203) (lf 3391803) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 91277957943850287122169870) (lf 8265060165114212745244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12101460469257547055112) (lf 131953610063926) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047274567) (lf 6493920524759159963662) (lf 7047274567) (lf 7047274567))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 11363716799950764785700) (lf 112160789856286) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8929188018558074372242) (lf 698134917183275016) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104396091597) (lf 96767089967126) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10478164998020038606860) (lf 864785697394393132) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516123) (lf 117653516173352) (lf 516123) (lf 516123)) (node (lf 5973401673) (lf 16845766704) (lf 5973401673) (lf 5973401673)) (node (lf 8389566517) (lf 127554489745446) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630814725) (lf 3408145) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 16107044931) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 8855392014166615818286) (lf 1728707) (lf 1728707)) (node (lf 15101321433) (lf 1044936277747367944) (lf 15101321433) (lf 15101321433))) (node (node (lf 42334217805837) (lf 3162439) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 123155772080156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262138234951729288) (lf 8855446067257749012544) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 828753600431046670) (lf 16577781927) (lf 16577781927))) (node (node (lf 810733704834072708) (lf 3391869) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322458773) (lf 9298239963929923944478) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007239381) (lf 1130485979237498892) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856897103) (lf 127553416003606) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14966579343) (lf 11677491246) (lf 14966579343) (lf 14966579343)) (node (lf 2056347) (lf 16912449576) (lf 2056347) (lf 2056347)) (node (lf 123159866671304) (lf 135252279517302) (lf 123159866671304) (lf 123159866671304)) (node (lf 2023543) (lf 129754184122416) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 918820090991149084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7822338331541218279556) (lf 9298023803242437673012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 78074720927756) (lf 1990887) (lf 1990887))) (node (node (lf 2080497675) (lf 3391829) (lf 2080497675) (lf 2080497675)) (node (lf 4362477613) (lf 6420241643651337650206) (lf 4362477613) (lf 4362477613)) (node (lf 12249124496039062568972) (lf 131954818023496) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131957033582792) (lf 118756785979406) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 100615985488019) (lf 954848888547205148) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669491) (lf 95662746484776) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 101165137092630) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 9002803831672416895012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 16980123837) (lf 7822284272944942678060) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 16846225512) (lf 2056415) (lf 2056415)) (node (lf 7986913369) (lf 1044943977549987910) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 7305658333200028598407) (lf 3375405) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6936768500368374268044) (lf 7084360458003596869660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575462789314) (lf 131953475846196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 7969741114352389636108) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288457225) (lf 3514795) (lf 3288457225) (lf 3288457225)) (node (lf 131954281685164) (lf 8264952079822667284510) (lf 131954281685164) (lf 131954281685164)) (node (lf 61028197523471) (lf 16107044942) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 8781442893991406600212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 153933104447496) (lf 94568939094056) (lf 153933104447496) (lf 153933104447496)) (node (lf 9076626847213796245654) (lf 918839882200645672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 1130538757407031332) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 8707836070477622345764) (lf 1990771) (lf 1990771))) (node (node (lf 8412526040113556504708) (lf 954875276826345507) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 116559775957036) (lf 12953575599) (lf 12953575599)) (node (lf 8389369933) (lf 828740405888663560) (lf 8389369933) (lf 8389369933)) (node (lf 16980549869) (lf 7969885260326791331908) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1597587) (lf 3293443) (lf 134154915053656) (lf 1597587)) (node (lf 22542605918217) (lf 1135023662652096579) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953526449) (lf 8855301942174068244526) (lf 12953526449) (lf 12953526449)) (node (lf 6375989279) (lf 7969741112153366380552) (lf 6375989279) (lf 6375989279))) (node (node (lf 11476787339) (lf 3408193) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221931) (lf 963856087936253980) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595147973) (lf 8265060184905422045248) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 6493929531958414721038) (lf 7449927719) (lf 7449927719))) (node (node (lf 1946329093) (lf 3457393) (lf 1946329093) (lf 1946329093)) (node (lf 101716973740181) (lf 1080950779504345118) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 1130493675550572552) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127590573) (lf 12349259798) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12684861581) (lf 1080958479508570156) (lf 12684861581) (lf 12684861581)) (node (lf 94905178124558540946620442) (lf 1008922871206674472) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973385289) (lf 1130537658700693552) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 12349472816) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221568645) (lf 3391763) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 16913031292) (lf 11611234443) (lf 11611234443)) (node (lf 97926090784102505085681668) (lf 8855401021365870575662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843417) (lf 107761266884616) (lf 1843417) (lf 1843417))) (node (node (lf 112711552835723) (lf 3342663) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 774706000279437342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302231115) (lf 138551351017536) (lf 5302231115) (lf 5302231115)) (node (lf 7584161895) (lf 96766553096206) (lf 7584161895) (lf 7584161895))) (node (node (lf 954862087519248516) (lf 3506557) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002839869819446395028) (lf 864785690750451752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771093) (lf 16845471756) (lf 134704738771093) (lf 134704738771093)) (node (lf 110620845065368920025317422) (lf 8560262110191096102934) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 15101075615) (lf 954862087988478004) (lf 15101075615) (lf 15101075615)) (node (lf 4362575917) (lf 7895990184446622285868) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 1130531062973005892) (lf 1007709) (lf 1007709)) (node (lf 7986798647) (lf 8707836077074692112432) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4764917767) (lf 3490079) (lf 4764917767) (lf 4764917767)) (node (lf 97318390292645) (lf 1134992876326158364) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 109963242962996) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315))) (node (node (lf 5301854223) (lf 3424599) (lf 5301854223) (lf 5301854223)) (node (lf 62126769446953) (lf 94568603549726) (lf 62126769446953) (lf 62126769446953)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 135249460641806) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532423) (lf 10469269532) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 1080959575597105192) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1130500274499485732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792527921200) (lf 1044936279626416164) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 29140078370853) (lf 109964249645128) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 105564659515436) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 16846340214) (lf 1728667) (lf 1728667)) (node (lf 206716105818200) (lf 15839199340) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 335881) (lf 3522863) (lf 335881) (lf 335881)) (node (lf 8707709974640019669132) (lf 98966515908636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575395639430) (lf 7896107283534492270646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 12349177868) (lf 15638241477) (lf 15638241477))) (node (node (lf 149536802717708) (lf 3309923) (lf 149536802717708) (lf 149536802717708)) (node (lf 7717953587) (lf 7527091324072197799966) (lf 7717953587) (lf 7717953587)) (node (lf 12322920488879339913230) (lf 9298167936022699835476) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110016824881924623630434348) (lf 1071957876316946452) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 237595) (lf 109964249595944) (lf 237595) (lf 237595)) (node (lf 105565532897460) (lf 1080969471201902632) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 8560081975002093977638) (lf 16443662515) (lf 16443662515))) (node (node (lf 30239321546759) (lf 1135019269370642508) (lf 30239321546759) (lf 30239321546759)) (node (lf 12819226783) (lf 8855446056262632734764) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 828743704423596040) (lf 15101305037) (lf 15101305037)) (node (lf 16980484285) (lf 127556503011396) (lf 16980484285) (lf 16980484285)))))))
set_option maxRecDepth 524288 in
private def p38405 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1048e2c19922f1470e1a491b8a383107c0e151bf8fb63d6c1998f70804b00a40128e6e86f31a842ad846a86ef0ddc1d48378a37b00e48be51bb8cfa1b5202bc057012a000a8dcc1cf236511f62b8847ca36f00240028164a36b00140b351b38d32017410351b1886611da8d7c4af01210d0e037847a867f0d0c1d1833ea16f01d485b51ad8ade11da0b6c039010e003c066416982da00440b451ab83aa010c0f747b581be038456047b1821204da397c7b50c9e1ec2395c72f0c9a1caa8d4c5ff09e924f63f285f7016a44dc37d825b127a21ee490887aa34f1e5c3cd8cb0a34b240c49891a390da22dc10280e122d5468611c8296a33f14d42f2519d813203228cdc77b0f5d46663bd86890f5d465e0ab810f232b0d041c0519386ba0d5c1dc5191816a3a3a8c7c3fb06e146360848166a307460c7ee518b9fba3f843a98fdea313038439d8edaa30f407480c87532035461605a8a969f231a5c34c8f90a3073f6c3ed8fe2a303042409e517f82660cf28bec09901991f463f3880e8f9b1f3432b87d0a2f73edc7dc87531f69136e1fb84da9f773eec7da87db1f6522464968890a2f302640655177831a061c06551758a1a1e1a8b9c09901d545c618f8136a2df076411f8020a2db004c333516b8d4a11a621584689fe73fcc3ed8feca2d310ac030846aa2cf0c0c1dc51658fae3f9a8b1c049027145860eb86b30ccd220e4928882a2bf1b2c102874b120544560089114a2bb1f546ef515b847a0ada8acc5231276236649688d8923b1f9448e5157886212ac01f845aa2ab199c3f487810bc9454e21581cf10da22dc10387c108d5454635386d2a29f0e7c44e8943112924de49b8825904a23bc317492b92761f7c413c827125545362148440a29724c445b4823904622d20f1c1cd03c51fc63f287f0a293019404451478fd21df42f25145847a027c0745143821204e28a0c4bf0bd61352067c0cf000e034a89fc605088e13b289ec18107e205240d5513b83020fcc07181aca2130fac88451398f4a1e7c3335137879a1bec3fa51358c62102c899c8f511ee229226dc23d05ce0af226bc4d70b7a136a46fc55f11be216a09dc13b001204fa898c1d5007a1a2c19881f481230244002808ea25f012422b512d802e004431280eaa2571b8c266447f80e611fa423c92d108d11fe219857f0d6a11fa894c67f08a9449e33781e2a24b075c1af8218a24714fc2d945418ade11f2299c5330a821792890c6ad0431447e0eb86ad042d447604f82ad01d1446e33e86d2a23306bc88bc167222b005c07551138392180c0e1511186160ee2887c60509e144361818372a217012409e51098786102a883cfdb1fba1f647f251058c7e0722881c10902d5440621881d50096008287fc50b0bc943f611e8276a1f71a340258458a1f323ac45950f7835e059400b80e890cb24cc43250f5835e03ba3e7c77b0f9d43ce35590e8a1e3042c1dc50ef808e0cdc09e50e3835e438a435c82310d502960c680a4a1db0a8414d83b8a1d702840754479886611e2874c43308f5436e35886b90571434e21990da90af434c42b50e789f220a6414885ca1cb1a1c39447ef8fca1fba871c0eb21c3005c0b250df8dba1d1286ec4231e29436e35c847aa1b31adc10c50d7821e059286ac10902c9233646690d3928623b2868c13102560082867c23d057943363028548a1971ad4864c43308fd431e8598630a18b10cc35c847e8437075c35c821aa1871c6c27750c18e462f8a85fc50b0a9d20ce4928832a17b250c466490f924a243a85dc77b0f59222e2ff84ec905b20b444550b9926622b285bc6b9043142d64878925115d23764a188dc919f213447748299052233a43cc93910f142ce82788ee91bf209c46f50b1916623ac43450af8c1613ca856c3d3211142ae444892d109d42a645689331209429e0c4818d01d542963cb83c90fe5428e36e8726a1432224496893aa13f1abc3a2509d847a0ae236cc64b0f951b5e36b864b0db1426e32b865d0e894266325864d0e89425e429893ea12b029c3759088a1271abc3e55091826a114c2a8491f9052247a831c3cb20c541f61e3907ca11f0dec846c3af0581422e0ec81db0771422611e827ca10f13242f250858fce0f843918800a1071b143ae50578fca415a840c00701d541fe03580eaa0fb1f942fd87970fe541661f49058a0f7416c204507981aa41de414883901fd41d644f884d92722132203d05b080d20ee45280ff105720ac41d507387b209da838c89f110f24e4443506f886a10dc2f2506d8b22140c293506b863a417a834c2e30815419e08b87890a954196039847aa0c717ec37b87f4a0c30c0c82fc23d07b20ee282ec17f0bf6065282dd04f113d20be41788dd0abd416617d834ca0af17ec3f950558d12116a3a6c8630e9724c443640f18e9619543a640ef81de003c07848fb880e229e41688a690ff20b443f4817902e23ec324487d928621f2829c10900414146285854a923b1d6c3fa891d209f24e449b504d80c603aa825c89d2093250c42b485f91ee217a823c0a704f941161ec8278a0871924481893111f5214e4158852a08305fc0588197207f03fc81ec84d127220da207c6170c6110362078389081940ee0bf85ef0782065281cc1810c320fb40d54635898e13aa319c6350b7218ca81bc3e9081940d637483b30bc9) (ReplayFast.packedGroup 6 0x26491488b9126622b409f80230056009c7b28eed0862471401084e509be04342f281b70b1104fe356842b24021ab40eb8d691ace3d6c8928f0f042e08640b783fb055a0d4c77683b900820664905832b027d48a621583791e1e1dde0d791728a831aa43bb867b248a15047a751f3886619ec022849f23a3139c22c4541a3a23d9c2a08f6908fe47ca8e8d22923a1484e07c8e6f0056009c7b28eed09ce47128e8cf4724a2484c7b447778eee3d9c91f91d0a4a7139426f85e4a47f15047b4923f1eb548ae33f922aa46315d42f251d19e9e03dc75887771ece15047b48f5b02e63c3c2bf836323a11dde9148f470eee3da49098f4f00a63d6c20f92530709484e02980f701f23ac473792311eb544b689685e48eef48a47a38f6d24a23d3c3548f5b24261dda928d2511eb548c692986a50856014c0e7923105060814439889b117e11ac2ab90e31e1d494e352842b068a0d8c9088f0f10e6155c44d88bf08d5494607c8e6f01ee3ac404c86a500a6073c3548d691ace481c2968f650c6e478c102828301d9478e07c8e6f085621bc4398933113622b445f8441088611ac2678553238a1f3c8f151c98a423dc231bc42b00a60d141b192111e1e21bc49988ad239205bc0208eec8a5b10c433f84a9008a116422d84e509be14b42f2856b0c6e16d22a0c4330d52128c2a0522983ae1aa4914524f8dda485c7b7869d08d1471602080f7238a3ac2926c1990082032a925d23d0da63d943b786731ed9492633a8f70a48f1fdc406436d86ce0db41dc52458ede1b4a921c19906661ec2494c6a108560de42ad88bd0f8623ac49452238cf6488a920c1d7043148069008f68a47f05cc8fd8f0ea47b1aac24f923b8cfe1b5291cd1d31ee148de3b986d6a46b151419987b2a4671f5c7b85231813203b2909c345240e1a940e78055085635a46b3836306ae0d74787816f1dda107c1c3832b077248bc73792130cfe3d942688441116622ac475893110e2205445b820908d60a0c0a2800300ae024c0768eb0a45f01040cc809b04c20322916c1731ed148ae24f86d0a4533d6c913c36104314896214802b088548162189204a4471db436952218ae6440a90fc77b0fee1eb2900d2011eb548764268858a43709141dc5219894611ea904c5b30b6a14642549208a42f1bb41518f6f09ee3ac2902c0492409485635692138ee61b4a908c1cf0d4a081a418c6ad2249025e4188096a41f44947ad520da3e2482e28c853d2413110c7b25207804600ac0138eed1eca14f4218867f240b12a422d5203917a47841025201a24a47ce0b98f0e9f2310ac350855508d51bb6152911e82a3054402786ed1c2201a4032806700c63d9c7878f471f223ac48f991fd890202428cac3fd232947ce8f982251eb63d3c20f809109563da41c391bf02e23bb28f9d1f31ed212ac04851a3839e468a8f9c1cf0856155c23588bd11d621c448382050d960a443a891fc8ddb0544376807300de3c3c75880f701e63d3c73791f323ff05bc77651fda3ba3dba8f9c0050022003c6b48d670332032c26f84e51eb6107c0e581c30272188c8cf46ed82a23d6c8f986ed1dda05bc787806b1d6203dc7a7841f23f63dcc3ea8f710a7618fc2d9815f039147ee20f91f986c60e12376cd690dda479c0ce819b100247de21191f58c7e203a8f9c0790d7a001400a8f6909721f6c7b8868908b6151443651e983321bb600280110a7a04e20a8c1511eb63844376807300de47a478751f18c7e16ca376c1511eb638446b48d670dda08bc1138f4f1e8e107c0368eb101e60e14737820b06b20d4c17791b384de09841dc46ed9ece1a5c35e8151096a3d6c7b28e11092600ac214804f0dda01c40358f471d6203dc7a7841f23663da48f78f7322a624c4455863f088614642db51ef8ae647ae31f85b4a3671f647b98363070246fc436c1751dd91bb67b3869702a23db47ad8f651c22124c0158429009e3c3c8f58f47039e1bb4481893110da22dc8d991ed829e11aa8f5cf0f00da47a675880f701e63d3c737841f02e605bc7b48eed0c7e06640e551e39ee2148477641519eca054401a80311dda478c73751e7800a00448f2c53f066604f28f1c0671e8e073c0348f67090a018c7588f910852013c0028011001e06640658139099e146421e88b3115623ac4988871116e11a40708205041208941a28f5b234b3d3c3bbc41f070905467b280691ece12140318eb100ce3d1c0328f0f1f223db40278777044a3d6c7a78151234a39ba8f0c8eb10e1477e2ea84ea82a3073c214809509a2110445988ab11d624c44388815116e000c234846b02a2038410451a580d21af404884b1083e35a46b38387070a0c0c8d2910587fa44128d2c069012212c40318065000a003c31f81cb039206840cf81b90772175413084eb01991dde0e78485234a1bb60e7848508521b2c3a887531ede477443788731266226c47e88ad117e110423583790dda154c7b986490d5e1ddc3e451dd839e081c8e18205068a3dcc14186af212615b632e87468acf15b42b385e4a3b70d8c7b951d9851608128ebc72723ab19743d651d3885219d428e8442a3a306bc0b445899e9e03dc8b98eb08b0f161c2e98588a1a701d486951cf8a1616128e6c77b0d12199a8e5c6890a76455a82ac43120a947260158441099e05bc07b80f91dda3ac48e28e6ea38f)) (q (ReplayFast.packedGroup 6 0x24e047804f1ed63d9c2158f5b0126019403380631e1e3d1c75886a5063e46bc7b4855708d622f44758871039e107c1c2834504120a0c148917105e90c7e0338f4700c63ac47a78289009e019478786a5039e10ac002800f235e3da42ab846b117222f449988eb115a21c4104834506920e0c7b986a901a63d940b88eed06663dc48e9851d0cea00c421e8e6f099e2dba178c34508460e1214fd23922ae3d92049cf6b011e38447ad831f0c6e3d3c0498f6902ea3bb420f838723f20ccc9198f7281273dac7089207011e3d6c0498f471ece1a9418f86371e9e01ac75881cf009e35a46b3841f070e0e14181834506b60bc419583b90dca0824439889b117e1cfc7b78769053e0bd2372cf4f1ed60a0c1488f6f0d4e1da4372874885e31a940e7842b1dda0bc4104886f10e624cc44d88ad117e1cfc7b786a70ed21b4c334867f1eca445c22142f185060a447b786a70ed21b4c178867d116f0f641a0463780d603dc758452d9ede1b6c7b6431f81263d1c7088f5b1ece013c6b48d671e1e01dc0b78eed00fe48047b9852d1e9e107c1c38385063e3e42296c0931e8e013c7878f671c2201fc9008f730d5205cc7b4920702de3bb403b86a51eb610ac002801101f239bc296819923d204e47b2876f0c6e22ac8f18931242222dc8f64f9186ba3e422a0c1cf068a15041be820905060bba7c8cf9101ce0a740e183db077144863bd87c8a22f19fc33e91c91ec9024e70880711e1e48b40368eb100e23c3c7ad8f67009e0014008920702de3bb48f39117070a107c0495117885635a41b08f7306f222e449988ad0ede04e409e819d03360df431f8811101e1db4400476fa472482a39fc69d09ee11a2049c0f71e9d023e7b580931c224864047443f80760222047c0931c223dac7b3842b1eb646bc04780871ed212b40048023007600e47b28eed1cde147c88b883123b63d1c03086a50e7e11ac7a788b9126622b4890843f08863dc426784d10cd23db43b786d30caa48fe3fb8724a22f024c7088f6b010e00ec77691af1ed205c4787473f8d4a01840e78007001200e473780f51d6206bc0748165222e0a0c1a2873f1179486621986ab094e11ea8f9c1d7216d478629f85b6a243008c01f91d31ec915460eb91208a9b15342e58550923705c448d51db8aa615548ed816aa3a310c422d491b9dda246601d80868e7f478410446ed8d521b4a323c5db0baa1602322c3af056d190601c80868b130e9415b447d80720222069c4ad2475024e7b580930d56034c334847d1cde03e49258f4e88fb024c7ad80d30b123c3c23e8f6902ea3bb4020864124863dc2320c6710cea3db48f98f648b131624049413f886201148e840939ece3d6c48c8f4f00fe01f402a80d30c8e19143208643083e0e141c383450dda39bc079813f1d623d1c9088873113622fc23580931e1e06bc88b4093868a0154908886f126620641818d691ace48040b781451ee63bb4001835d0656024c1dc829d01d91bb620f8387070a0c0c1a280551ad2359c90c8eed02de3c3c8fc835f06b63dcc7a391b30dda484417782f71d6221cc14187510ed2226c7b7891b09ee1cfa91cc53d0a7e49247b2491981ee03e47588e6f12323da40ba81731eb63bb47878041033206bc3d890d506fa070a48cc0f91cde03dc758807f01a635a46b38f5b0a5a3dcc48c8f4703ae1ab4892821704323c3c15882ad06a605bc1dc8eed08320cac1c3452d8cd235a46b3852d1eca19d47b8877b24523bb40b78f0f035e48be2b9836302d148a6199853f0f65486620f922f0332070c1c3838507fa485e195831f07711dde07c8e6f01ee1ddc75852098db61bf28b8c7691edd3e463b982f496df0664065454186ae0d748d940d380fe01ec0698f670a823dcc7c88f4716de39bc01280f901e63d3c75891711e1e11f47b4920910de24cc45681751eb63bb420f923d070e3d941999238a4131a8c0e782052412081a8b8c1731ed2128c91b4b6f9f22034c7b385411ad2359c90b8eb101ee3d3c5b7847d1ed205d47ad8eed083e01040cc8109245e0e141c3917106b60cac1dc4b6f9ee63d1c787834902e605bc7b48eed1eb6128c0cc841f16de0e1c0e183fd063e0dea907c199038511f6355843308f918ee31d85390b6d3e460698f670d56483c7c8447d894611f290bc7771f21484e0d780ea827f03e40798f4f027e3ac27c8cf0f01a63d9c2c4c6ab086605cc90c8f68827f0a8c88f40d38b1204fc011802b004e00949098f651dda3d3c273819904e2034a350c6590cb6008209fc5411ee6015435085890cf615047b986ad248a04fa2c4c07d1eda15047b980550b121a867a392011e1e073c3508f911cde03cc75881af222e22f4475887124220814904c345050643da88bc42b08d6154c88b520188560d241bc92112347478445e4f918a823dcc48c8f4f0d4201543768eb1234624c445592011ed23e4445e8f5b11d6107c4388385068a4842900cf730d4201542158f5b083e0e141a2921110e6226c45f846b0aa618fc90446ed839e1a843764919839e1a8402a80f701f23ac473786eda45222f44758871242208141a28349050643dc78745898a823dcc350805508be01e4356813f223e1bb41419217249e3dbc45e86db11d6246439f87510da61b5c212867f102218fc259413f83ae01546b48d671e9e03dc07c8eb11cde) (q (ReplayFast.packedGroup 6 0x3dc40ba8eed011e1f647b982b11eca19b401585a10885150e83a84048a5b3d6c0118f691c22023c3ec87db1ee63dc43bd852d1e8e1a6402981731e1e0d8c3e790930d6a3dbc7b391d91d6201ac881886c8a5b1adc1b087ce84c3451c2f281110a2d009e2b687c8804b150c8cf4023811e384401382610ade3dcc2b88f0f1eb6008c7a78d691ace1f547b8852d1e8e470c4378933115a05bc776863f0a7e0ccc2db872f027612743fb81991eca3db47378025085219b426884408a5b10840eb80750d7242dc10b835321da0cb41c3402784c238447ad915704c214b478780731eb6008c7a78e11011e465c7b986950faa3dc421091e31e8e073c8328eed2372009c3588f6f0c7e44642da85b31d62127428c82911eca0814214866d10e6208c22151b98a5a3c3c13080732191465e130852d1e1e01cc7ad80231e9e1ad491783630f9e440c0b584210702465c459c63f07b6072a3b7c429088514b62968f731c22023c3ea8f7102de4194776452d8a5a3d1c708826102de3bb404791eb093a3d94214866d0056023c90688b311d621c48dc83450f9914b67088f5b04c2008c7a78d691ace075c03a86b9216e085c0b7836106a643b47768f73033614b4195813a840f073c10342619c223d9c02a8f5b011e1a5c215876f0aa611ac45e88eb10e2008c7a78d691ace47b42b98f730faa3dc421091e31e8e073c1038205068a0a0c1c0832d064218fc0e481af03623ac41dc829123a609847b7876b05e547b67088f5b011e008c7a78f0f23da3dcc3ea8f7108420e1c19991fea3db3c3c7088f6700aa3d6c047869708561dbc2a9846b117a23ac483887100463d3c2b591ed1e8e073c103834502de3bb420f838106663dc433586cb0ea218fc40851ed9e1e3d9c0118f4f1ace075c1b086b70432085403682a1054a3ac40dc8f6f09ee2dc40a48acaa3cf0f741dc51e386be0e128edc3630f9947660e7873f0522480a8e9c0f31cdd4716341921e804738448e28022a25b023c0b98f0f0afe44b28e4c77b0f954716047817302ea3d6c7878eed02121f6c7b8833301f239bc0208199026d44b63ec8f728eef075c896447b839e4762011ce11004611ec776816f0eee3c3a8abc05322ae075c7a3477780e61dda23dc0231ed23d6c23d856f235b3dcc04787d51ee20ccc211838688f73da47ad80231c22023c8d686570c961ad4914847b1ee546b607b88fd1d61455e02980511e8e3c3c896c35f216d431604e85e4a0cb14fc8f848fd80de4322412c66d0d261d5c365402380463da2178c82511ad008e7088f6700aa023c2468697085608bc0118f471eb61dbc2a9846b117a23ac43882f124211dbe7ad808f0d7a1dbc78791eb096a23f47b987d51ee214ec8f848fd884647e2236c7d51ee50ac63bd86892469008e7088f5b0562023c7b38e1100aa23f435e814102de3bb4011846d09693dae35b922691fb3d6c708876f05630ac4787476f9c22023c35e816f1dda47ac25a853d23e11a8e04787510eb21d5c7b690df1edd106636f85e485630d7c0388d691ace03dc07c8eb11cde06bc87b90d7223a0ac41dc819f0832070a31bd1ef1ee5159603a90c48a5b023c29f847b8faa3dc2236c0490862075c6b48d6701ee03e47588e6f00da02648e2802109ca137c086912c8047023c7b3848d0d2e10ac117863b23d6154c23588bd11d6241c236847b004600ac0128f65086214f4897845b09ce19a40698f6c88f7023c7b38697085612342a9846b117224cc45681d71ad2359c3b785b701ee03e43108eb11cde41bc2c5806d01320104289802088db47ac31d8d691ace15ac2b2906f0bca11b401580251eca14f426f912e88db023c34b842b091a47ac2a9846b117224cc456876f0dc910f634186dd247d034e3ac86ca811f3dac06986ab0866023c240843d08f6384221ec46d1ed6023c240852d044610f2296cf6b01a61aac219808f09024194296846d069247247b9457b8af648c2296c46d00a63dac06986ab011e12048dd923d0dae1b547b88f650cd219ec21484911eda3da431b852d1e9d18de23681cf1ed6034c3558433011e12043b48f6f235a1a7c36d8f73040e1de4439864911362402296c0d30c6e01bc758808f1ed648f47b284911ed2120435586d5085219a436b91bb1ee211b402981cf22ae0a247b982010d461de4437893311fa14b2298c5310bc941968328f0ea39348b48abcf6b01a61aac2199157011d11b67b580d30d5610cc047848108da3d1a23dc06908f5455e24091ac8c6f034c047848121e63daa236c07508f5034e8ab804f1ece10ac7b586371c22019403380631e1e3d1c75881cf0d4a034c35386a91ede3dcc14884f70ab60d2423640d3811e3dac31b8e111ece034c7b28483235e3da2492c403038514b632487670eda14b231bcf67011e121c7b2848b1ed2455c7b587491dda24947a7816f0c6e3c3a486c933121911b610491a308d9455e7b3808f0902455c7b4848b0906384444a8f64a2af455c492cf6b011e120491b4915924a24528abcf6b235e455a8b8c2510ce6134490451579c223d3c3bb8f6b011e121c7b28749222f3bb40b78f0e8e9319fc3a44f91835e059a5b7c0072425225601f80888e9314f490246e58c7e16da049c943112a0e7a047cf6b011e024c0378eb100d238440398f0f245a128c07b843da46e3d3a18fc6ab2455) (ReplayFast.packedGroup 6 0x225e48b8926906324c4418481592622052324c9010c91221647f86488b8f23a42e3487391ce171a420c8e30b8d20fe47285c68a132354284483191a614221cfc899073d207644b839e860322141804107907e041a001c81d0005206e40d8002902b2054001481f903e000a410c821000520663fb868323ad1cfe35891b080b7016c39f480180ca19023fcc06124210d0e21983428f9f1fa48ba478780c245aa3b2c43522551ba630f913a8dcb10c489746a3886244a231bc071224915ce036911c822b062c08a456d8fd21e1a124c1d90491085e0eb8216842b075c10a44cd886a13320d1c187034507de0ea81f683eb07540fa41f183aa07c20f9c1d503e5084e0eb821288af10c422b445d886211722b5c7eb0dd10c3e0ed830e8a2f10dc28b41ef83aa07ba0dcc189037115063f3880088b30f3c82b445588621162221c43108a90dbe038836e888301c4418421b80ea086a0aac43121f5023e305908480af0ebc1d583728047023c7b3805700460554032805b1d622dbc043443d8a161602047c02302aa023c7b484a50ad9023e0aa808f0fb21f6c7ad8f731ee215fc35a83630f9d106e19383b88503019c0eb82a3042d09ee13d83a505010556011815500ce106c7b48441087a015a220c02308363da40aa80671e1e017c7b3843d8d721294874441b80460554033891b1e1d0de625090e882ab3c3c0118f4700ba015c034815512363da214fc6b521d10556011805d00ae1294048802282a3066409b801701910416112906481a71ac487440578046023c7b3805701a6120424484851ed23d948e58f710faa18da069c0571ece008c0478f5b01a63da43ec87db1ee63dc422d83630ef644b47a340d39eb6023c02b80d31e9e47ec7b987d51ee2008c2108387065a0e141aa835b02aa3d1c0e7919f1dda3dac7b291dd00ca3d9c2158d691ace021c8f7810500721dac7588e6f1ede1cfc04a88b912662062069c0571eb6467c77691dd011e3d9c34b842b004605447b987d51ee2472c7b2803502aa3d1c112906522a63dbc49888ab1206110406986cb099e3db43a8843c84331b74392415580ae3d6c8cf8eed0046023c3ea8f7123963d9401a91dd00ca3d9c2158d691ace075c1bc835f11720e141c18213043224cc209841b0642195c32c864b0caa22b41dc84430882090c7088519099e1eb426687f90acd05467ad80570ae6476a02bc08f1ece008c6b38f0f02a23bb40b88f5b1ed2015c24084851eca00fc8e58f710faa3dcc31f84230b6a15ac04481c900c606e41d483a12329015e78781511dda05c47b48f5b0d463d3c20f8385070e0c0c0aa8057220a0dea02bcf0f02a23bb47ad81711ed21a8c7a7829f083e0e1c1c2830306ba015c0828eb0853f107c4598386820b008c0318d691ace0ee414e846c80af359c6b48f0f02a23bb47ad80230d463d3c20f8387070a0c0c1ae91ef02aa3d1c0e781711ed202442558f65006a4774082808f1ece1a5c215829f1136208443980570a8239ba14fcf67085622fc45a873f08823dbc840876482ab3c3c0a88eed1eb6008c3518f4f083e0e141a281711ed204147b3837908b622ec7b989170ab621040aa863f053d1a8e78781511dda05c47b491dd1eb604147b380230d463d1c1bc845b11763dcc48b855b108218fc2118385068a055414fc1a5039105467b38023011e0a7c7a788bd1ed21b942428f6523963dc43ea8150917b023c8df91a51eb51b9614f8f0f1ece46b47a38f5b237205467b98f4f00463d6c8ee803b011e35a46b3841f010e0e141c3830306ba47bc3b881508cd7019c043429f9ece023c14f8481091212143728f68853f3c3c7b3808f235a3d1c11292011ee61a8c334866b0cda0a7c7b88f651ed215143bd91bf0f651a8e7b3808f044a48047b98697085641947b786af0d46226c4399211029e11ac45e88eb120e474a8d6cf5b0046116c8d651f1810e00fc258413f8d0a04fa40cc035115a2064221811d000547be17a905f05ed47b60328086a3d70bd417b906187f641828f2c03f010d0de6011845b1ee6019c0478f670d2e10ac23583790aa63c3c1af8e10a3bb008c047866b0cda3dc48e58f648dcb3d9429e86e488b7019c22d51d3811e1a5c11290650d963dbc3a886af23ba1a8c8e1c89b10e5034e11280d2a373023c3ea92011ee208941998f4f234b10841c3519f804600ec0478065021247947b887d51ee60d8c910519787fe07228afc4c909e11d963b28f6ca2af0d4c1dc429f8046023c334866d053d44b604790931ede46940e7869708560894145820510e6226c45f846b0aa61f3288cc4230391445e0318088a1b3021c85bc00701d942060118d691ace133c268886f1cdd242635787c88d47023c34b89090d4541960e7828b0eae457a7b5c03f09564522708c02311af05ac004808690df46cc0b6436f83ae0dbc86c486d80ca4462411d081010d1a8e35186ca8a5b0d841c2447783ae0d8435b82148047384403f802288db027c076445b83ae3daa011ce11011e008c2498f65086212547b4848d1ece1204296853d0092116c32586891ee211dc2b7846c8a5b38440478023092a3da42468f67090214b42b6c57123d514b688b8e10856323bc015c93911ad008e015852d00463da48968e1080573d6c296855300463da4708808f1ece10ac34b805508d622e449988ad0fb6)))) (q (q (ReplayFast.packedGroup 6 0x142c2d68548857f0cdc15f531584860af2989c431086a13aa988c5eb25614c3e3d087a70ccd4c3616a930b80fe040a984c61519694c1e32b864b0f654c1625d84b30d564322981c5ef25c54c062f792e325ff233c31752fd8c2e4bee2f792e3119e18c297cc0df035a4bde42b8632a5eb18cc07f92f3907a23e2978c1a3127213ba977c6cd25db11bc25852eb8d1224e48e892e98186068a973c5db0baa1612972c1ad04bb215c317425984ba0e3412c52e3879602c40cb52e187f2204296fcfff1c96121c80652dd8dbe133296dc7650bc94b66037858a857f1a2c0fb42bb857e0eac15d48c58bd624dc46252d78e2e13aa02bc0570571332e3cb879b199549767d4925d1e99085635b8214a5ab17b445452d384720b1447b52d18a260452957c06d042524ee957893aa59f3e943fb8fa8a59b1a1c0f9487f852e21fc27e5283822e4a0a965c5f70fe94b261058382a58f1e0428b52c58d0e07c2961c7e519b1223e40e888f06954b0617d8316a57f21f414b52bd83e24aee34586870a814ae62cd8526a56f08e4163825aa56b17dc46252b387260c62958c4bf09b14abe46c8526a55b082c8c752ab903e2212954c7150e12199a953c94124d54a961e4879d0fe54a8e2ea84f0a5431b147d1529f8d0a4742203c4070fe549862f987df24c21fca94ec5db09e142861e490a10fe54a6e448885aa5331a2422a529786124a5628781149eff087c7bf529390aa236a948c8a7125d4a3e13b868703e94a3636282e10ebd4a2e1e785fb0dd61fd2944c7f704f14a1e2858582a50b1e6c3ef4a79915229e2941c78906794a0625f84fca4ff01b4010527d80e6435293dc82909f949e62c98632a4ef1ad48d8527582420652850d0a1063149ce82788a8a4e30ebc13c526f875609e2936c5f30f2a1fca935c79508b149a61fb82bc8a5f14bc2f25267829e0d32932d25f09a9498e356821490ff21fc4685261904e24ea92fc8b310a1226e44d893ea4bb1a2c0f8525b899a179292cc84d1089490e0239242a4af1a0c3d7865d0e4907be02381eea4ab1a040f8525180e611e2927c83910b9492e3409249807a07ca829c06b20a5479e3d987ad0606479a922c10b061d3e460358f90a487043409b523f8d4e1d9c369523980de034a63fc52118fd22c603688b0a46b010c0f945698d1a15a2908c047242148ce3bf830ea4631a3402591b8a45f085c8309240a45b011c345833703e948ae0228456a3bb19bc8ee52298d1a012c22e4765813a1d92913c65d0c9a1eca910c33103e915a602591d08ac715a42b185e4a43f012c8df4939809224e223dc69f08f548660cc919ca427010406452118d02483619781f4a41701cc87952098cf24532903c4c70ad548161818374a40712048e55201835e47fe0359172a3f71ae410b51f984be0ee28f5d14d21521b2a8eec02f049a078a439c8d910e5476e34581f4a3b30f6484451d78d0207ca45ac865120a1b2a435c8b510d607928e9c03d0111473601e827aa39719e40f190b10edd46fe35686812373490410b81f520c207ca8d6c68d03e9468e0338640a33f1a340f9519584d607ca8bac069243145c601e81eea2d701a48795165802e04f28a9c03911c944ee01e808689eb1a64113820489df13bc2e684f492071c6c3ba48b18566240a29cc3fd06e914c629c8530912f225c45851378aae3c32897c6e1214944b6317883f11dd44ae084910aa2530c0c19c51278962449601f866aa23b1adc10b510586161f3a87dc2450ccd43de2a2845ca1c7195439250a581360922848c6290391423e84c9150a10b1a9c33d87610da5420633d86d2a0cb0e148f58386a0c70ff40e45057a0c20e12820c629038940d621282f69ee71a1422e4f718d6243227b7c35502d53db62fe85489ed7108c0e54f69833204ea7b3c5ff09d53d96096811498ff19d43b74afd95fa2c440a48c7e95fb053c0a58afc9eb70e841bd4f4f807e3d1e33f84549e1f1aa436a4eed807e01a40444eb1813a032a737c30502293846033808a9ad31aa48904d67861204525b7cf5f1e8a08947a649438c0a24f62a485db09d9241e03389069273151482a493380d211e2498c4c9014924b61fd908e9253249c3368035120a42e43b7405980b20a2434c8204924f19b436547f9a3461fe2490c68508a9246e3b386d6922f426c4844907854a240e359821684c341bc1304901879641020a8c04102a1041634c8104804f1abc01348ff8d3a476202fc05f125123de1e6893c91eb01ac87b48eb80d6438a474c7eb2069239e036808a91cb018c04348e38eaa45c246ac67b2489234e21891cc91931f548b248c7839a449a462c7e5226d23063029090832b05fc0ca41a78302069a0d6c1810359079e0e681e683c307340f041e5839a07920cbc17f032d06460bf8190832705fc0c94445885211120d5c181035506a60c081a88413073c1044201839e0802235c42b08d508160e782048407073c10148bd8fca418a454c7e521491fce3f287f28feb1f943fa48939152224a430c8a910c121564548854907b22a441e48bb91ee23d244dc8f71191212647b88489043226c410481f91d6207a459c921118d22b649088c090eb248443a4839924220e2444c92d111120fe49c883e903b24e440e41079272041a04bc939012d226649c88c49083250c420488d92862232180c9170601) (q (ReplayFast.packedGroup 6 0x413c3fa545983160c1482f54578bf60f3ca278194a857039ca1553d58ee60aea930c7950b42498244dd2b511364f52a2ac12f25d14abe75d92af1ef1514e40081b8a8a3077419c544fa12e1162a26c87b10a1512e0f49178a893111c98b419d833a199c3d6860920dd4ec61ec826327614b6e13f877104ed06860d080c725b5511e3d6833ca16b42d437e5445825204bc01054438c3e44f2a20d04b034d50fe1f6935b272150f622384eea8771e248bfc3db22fd50e682581aca7ab17dc37d93d4a86f0f641d7832304ed50d606e81a6833b0f6419d833d03d606748378666966703745995433829e05e2a18c1fb1ef150be22493eca85b0ebc1d283b321f550ae0728020a85332340a58b00a84f0c1c2b6542586760cf402381f2909321244525423860a0082a10c3d920be422c1838666a83f181422393c10a8d507606a80faa72b019c9ca4d4d879a17ec6a693baa83718340d154199ab60d02a0bd3ed000a00fc86484b8a82b0b7416b8b4a905720ac45254138572500c15e541184860b029afc5d10bc64d7c278540f808a12ea87dd08b21f60ee2a06c2cf05ae2f02a05c04323ad5026021919ca80f321c0708c12a80b227c827938ca80701b49205401a0ea10329ffc07f02014ff618383b8a7f70ee484582410ccd4f861ec93e0a7f34fe461780df15cd4fe606e80e116394fde9ad913ca7eb41bc8b747b58f6a2e628fcc3d9063a47e29f9c04508b94fc600b816aa7df0b741678b5c8e9b1d340f247818f02199a9f6c4bb096201a486453eb80ce084a835c23d07b236ac8358276a7d3031c0e553e7888e13aa9f2c09f04914f8e06f861f03594f8613c93df863a0ee29eec13303454f6e1ec860d018e068c197827aa7b30b3c88453d78b3205ea9eac0b525614f4e2868546a7a302d407f53cf8482481a9e6c8a708114f2e22c81170f1215329e4c84d27114f1e1ef80c704f94f161fe83b8a78705040bd5195808646529e0c5db09d54efe1ec8133018e068a965c6f525954ef616e840ca77717ec97153b9847a41129dbc8bd0bf6425c97153b5864609fa9d9c27b04fe08f417a53b183320ce229cc3030a714ebe05380faa75b0f6417481eb275708f413c53a380fe2ec29b1c0b526194cc63a087430ccd4bc630692f0a65318249d152f98c2e4be2975c3cb26514ae62f492b8a4eb1a24975405580aa4d8a8e5c61d26613dbe1e39274906300dc8e54509821e3dba0c2c42f1061060e2178508820f060c0834097830a025a180c1d306014ea61e5932ca7170f3c9c55209806e48220f8c68b03e14a962f992a498ff00d463f4ff38d0207d202cc22500b13fae7f987d50fb23faa9c1c327270543de34490f6a6c310cc9b0519f8096467a7a7c4ad1e9d4e9e2f58630a65b17e499653a58bde0f1c2d3862f119e4c829d1cd5b0d0e07d49d0c13103454a0e1e785fb109a413c0ca928308b14e7e2f98123079e06529cec3bf05ae1012975c4430c1a4baa9cdc5f525c54e262fc9388a7333cec0b9901ca72f3ecc0b98f16a72b018c15d53938c2a17bc3174d419a8635042f248df91be06aa927c1ad249e04029c8c61d029606aa93fc2b9057a026493f538f87b249c419d538d878649b29c5c5fb032d3a9e2aa8ea6804b0124012929ea71302cc0cb538787d210121a8c4dd09c617921a7c35107260d3a39ec6db0e794e1630f90e703514e0e085923289eb014c27a50f7809243da881c0370cf21dba6f9c065220537c66f9821d1be14e067568eb5043e37d2667c5a90b4e16646674db3831606346d9537f8ade1f329bec6dd26f71ac43a25379800a43a29bbc4470975371e6e38db9090637429b7c679006e4dba47fc06111fd4dd601b867903c54dce38d80caa6e301b48b9516d802a45b29b7d14d2162078a863c725018a1c9a6d9c1d5008600826c1c005214d35ee86387f49adb36cc1178d8c9ab7010c9b74d2f80964da2690cd211a4d34766ad8d1d1a5d356e6ad8d83043e35b26adc227045a356a690cdb3044e35ea68ecd21044234729b7c68704ea07ca46ac6ad11a936ae9ab8daaa6db1484615536b830e06248e0536984da4b329b3c03b027148863459220a6cb1d340f15363890e11a29b0c18b031a075c03a8020a6bf178c0c385d1031a033c064804509d54d762fd83cf0fe94d6e8258408a3f701d48fd533d90f6228a6cac1870312070a6a6c85512821fd268bcd4d1b2a4d6c99e8d16a6b735346ca80f91a5535366ca935300c6353407a8d3ca6af061c0c49356a6b32b940708b1aa6af108c0e1535581662d0a9a9cd3d1b2a03d48538d4ca6a31ab436941c7830e06240e3534f84ee1caa9a6c6a926314d2e0c3818903890afe02382bea6931a9c3a2410580c204129a3c7630d5e437a8eec22b23b94d1602a846aa6871b748b05341810e12d299fc76d0e511a860c5818d0d414cf607c8d3ca677371c2458dd09223244487c914ca5cb1864972533987da102299bd337045608946ad53379ada08746c15335843a25da999c0b3133522d611588b5118d4cc60a581a8a65f1ae403a923083e30cc40f8532d816e065a995c7070e26199a994c5eb016e065c92f9310a64f1a143418546a64b224445053238fd61b8c2f253218bde49d298fc44b09754c760ac815f00414c6e38b860b0a1616b422392ef0a8e18d489c53198b0e162c28585b6a62f) (ReplayFast.packedGroup 6 0x8440ae94a6846306741ec80270396183c38182f50e3215043d481fb03920b0c65c8c95176210344508827108e228c41c87891a0201fc2d087df02f605f43e08141022e342c0d18625014e50740dc41fb804e07241fe8c951762067401381cb0c1e0f6438181c907fe0bd438c82c3075232e420688a1108e228c43a85410f52311c0fd8d0100fe1684118817d03ba533270cc06300ce0ada381c027033a1f9c38193ef004e465a381d34b0396183c70c87f707b252543818325875e0c9413c549587b209ec19b81a29c33183c3f383d90a8252541d78e1929720cfa70cc3d906463862a4ac3d90772099419d548b81e638929f7c02725423e7a957c2271f454a869f78b7d0596307270cc2750345009e211802694e30f6418e8a709c1b38341108e189f4f048c8364027833a1f9c013934b20c22ec401383f705ce067440292af1f4e4a82a33c3d903d25252a03c6590cbe1d12950c2e725413e9e11e86ad1f4e504a957c23d213a3e9c950d49d1a213e9e1ec9151210a07ac13c4b01801a007c09c40279762109401349b187b20ee412f83388427246401d80110271009e0ce821307f22014a6c80271602536a47ac6b30e8d009ea6c88f513620c0c1b994a7035e058475d802716673de41488fa6936326c4a0348f5a9b2311c64a81fb28624abc9f588f48ae718940af81b8842706743f383d9082e20140e294d9030e084c18183b9291615cca338ebb25422ccaa45c303294e522ca6d4213a9b2311ca618f7927d6084aa33c6ad28cd52fe35494bf0f9553760598192a9b30b2c1708c44a9af0f3c9c454d5845e088c7c5505d879e41720cec80f082e0674407546d8bae06e20cec423033a0b9ca368b0129a22ec2693cd6d1a4d534603f8e32a973066413b54b59e3e38cc0b78ef8a94b1214721546d88460674173823d056e4274a3680150026018c4058767294a34845d8546da14e51b2a53c30306e1527617092a0a8db202c5188a2d29494dce03f8e3a9bef02042d4817a833b203c211819c9b23029ca5a4d8d879e17eca364a7184ca0ee23dad37304ed067640783d914e252740ce81c5030e2c0410983030f6a2d7403f8d290e060ee42b98e251bee03d46f547b5838a0f6458082130606061c5d882cb1b220ee42b98d8c842707e410980710f6a2d746098ae700fe052470247b5a9ae536c3da54678da60f64a684d8da7f23aea3dac7b5255d29c6623949d033a29c41818d8d06ea1adc10b801517620b2ca03c07f294d3636a4e819d07b229c4181818900e2055c10b86570cb2192c5d882cb1b22519c1dc916f03d204d461ec7ad06752c0603394d494e307e49f58c4729ae4abc47ac0e129b62e622bec06502c906761ec949d1a2623d4181837306e2522c2be8b5d14e2071403f8e251a521c0c0ce8deb00d603d46fb4a7182820c0c1ec81bb02c229c461e807f250621149eb457d91ea0c0c1b8948b07b2527458081c517620b2c6c887031c4a36340798e78833b0f64181818728d652cc845870307724f74a0387c50f8e056c2be916f0ca20672a03c3d902ce4634a44833d03d642ea580c30306e206240d7948b17620b2c18183d91c4a36447bc8ebb043e03cc1dc8f4d04c639e247ad49d1a265364a6f94b929ba501c5809431159e052475d88f51e29501ea0394dfa9ae311aa03d4072973536c5ae5407a80e06ec0d794b929bb2dcca6dc07f1c4952e6a188a5d1c4a3c540b781730102053c9538fa1171252e45d354d9a93a5362580c7b501ba50c458054d9a9aa018c62394d7280f3aeca0380e128622e62a6bc2cb176153561ec89190c82021c0f4833929a70ebc13b53bf8c124efaa68c1eb0cfa0ceaa67c3b90bc20292a66c1170671532e35487caa54f0f3c82e8855254d5326361875ca98f145c2f254c5a71640f407d54c383f63252a60d29320d952fe32786d2a97b1cec67a54bb86460ee2a5cc5ad173d5276212949ca96f24fc429939ea9170f64032948b010d52d6429938aa91707a4a45549da93a32e2a59c3d903d204bc19c50d980c64362a58c1fb1c3552be03281b8924704043ae883d907a248a8a2cdab20c136366c68ebb077201ac8a2538f83d64e3a46bc06511ad52b610682b8a94f0c0c7128d91294e0dc41ba80672239529e181818902ba055ca5354ab857a0adc35994a980ce4902a52d3ad0e821d0ca529330a94f2464a3354a58fd25082a51ce7d1c5203cc76054a19f823ef43a98fbea93f003c065549d8806203aa4dc59f02f952668db91eca92f0ffc82f53ad8e2a4eb2a4ac0c104ed524e0a4834ca92302042d4817ca7bb18249ee548f9ca61dcc7144215842a086c10980710b0d52361f48408a91700ec19c5489860a042419c548787861fca9d8c89d08191c0e0c393b107711bfe106918e8c871c0c32186fea8a3514412a47d38d5e1f4aa42c71b04f5520e9f180df20ed150e2a19388a43b48749c454818fee09faa3fc7f7067d51f61d5827ea8f70f049c4547987da4f8aa3bc4710b0d51d62e585db09e551a642682d728d151ce0ee833ea8e3076ca11546f89a23f3aa36c7f5212e4e2a951c5c9254551ae3f58241077120ae415810096672ccc622541b818e506aa34c89f0815519e1ec83b9067207a48b75077a0ee2172a32c48d1fb9518e23084f8a8c31b2411a545f814e443a489c9130df951761f981aca8b7))) (q (ReplayFast.packedGroup 6 0x9ca9290ff084a027c1fb825524ce4f6c73c4255884a009ca9290ff259e027c1fb83dd0f52095419386d919250956a958e2504aa35240588e79207e0104a78552d801e0014066550f966a2ec467a807f2a1d54ae109951caa53006c00680c8aa4f0f743d486070a81549640292ceaa47114c09a90ccaa43181427985db0a9d547e01f84eeaa3b53bc01e8338aa3712049044cc98b52168466455198cae1b4a876c18907f60d7c876546d8cb21abca088020a1db0a8ca3690eca59f4b3c407551788de12e2a8ac243017a24c2a89c0cd03454b3e21292cf101d5446a0a9507aa0e2f62967c423259d543e30f80df23cd2cae0a78149165554362d6850b2a17111c86654cf804250ac12194cea55b057495655098d061c9aa83c2d516f907b60f6833eaa0b01c415d5503aa0204bc094942b262a0aec1078020aa0307640eb82b8a9ff3e947a682531cf153f61ed93dd026653c29b8c2bd26e20ae2a7cc22d1c4953ce34484f2a9df0ce4a5c81f2a9bf018c8b9521b8fd6486a967d2cf1f3d5156156918ea81b142c2d68605088e151a9fec0df20ee510a9fcc15d02ae00829d1cf6b00e20ada99ecfeb1fdd4b3ea6682d51761499e88c903ea25f1fa49fe51198082010c19f50ffa1fe2d2c16d8baca1ff0b541708bfe9ed73dac15e503fa33a03240078243262a3dae15b86b324812f9e30290fe94d33dac53480b317cd352603f8a5c993f190401c800f0191095603f8b4a813f40fc0e48d49193e183c0c3802710ee0f743f3911906060ff417783b904aa150489786e103460924007809f123249667138ebf01e639ea12ac255207e009c6a48c9f07ba183c43b83330346029c65c93a3081a461682b88a299f7168467d511984aa0e1481fc42304a93dae05891849aaf1e2c40b4d558c1a0f6ca2a4d49993e4fe46a44d4b923219040d14d49a2320952656c84d25c5327e7b582548db32adc0918d0086931dec36c87ac85271f049334255a9e62044013887724b20954a77860f0fce0f6c0c38c47299a0a4c18183fd29f20ee41a485410b7e1bac3b88705225e092404f94e50b66327c1f583bf29f64cf481f4c9f995a327c2d080b51cf90d2612a94ef188e53cc0138877299a08e465c83eb077e53ec44f82ef259d0d1e28985e4852709541ed94ef0c1e53cc013887710220a4c2a087711f3d0a4e01394f310ee311ca6f94ef24b2533465c94fb1142209c44e887d113e0efc11c87890f52325468085a10fbe0d2467a80e11a92352c149834710390d2606a81af05260d1c1a48d551aae2072967cd8f0f1221e430783db1b164b3c40e82f9281a068c73c82bf04a63d3281fc303207d53cea799258a9f70efc20554f98f5245faa7bc84702f153d68a387aca9e706ec12a54f1a97248d419c54efa4b209549fcc1bb101d49660e4925927f203bc2128ebaa9730ce4345833c84c306cc130503f87fa40faa28c07302d550361ed80a7033251429e2c303278921dea0688771839527e82491caa07f0cec1dc81dd046e095a43dc33b0d0e509212ac255156d16fe30585be90ef0b3c1628bd884ab09540e545bf8e2e150212ac17f10ee0f7481f802729de311ca5c94cd079602c411c8255293e0be418194df012616fc68892e310a221ec95b86eb0df215043058ce8a9df201443b54eda89a096a43bc877156d51ce0b094a6a7df100c0e5487790ee072a649c4251de13006035816490ef311c1e8817f207e009ca768c0127de0f2c1628239293e0be412a8c93180208e416283ef012610946c742558796212c43b819128e60952a4fc3cb06760cf40ee8117293d53b662383d102fe40fc3f283cf299a02c416282392776212c428887b04aa077419d82f90606537c04954eb80fe05f2a4fd49f032151ce08b9472a4b3009c92c54e9808a4672a71c6250371536682d8458a07f2adca7187a9004e311ca748c0329b202c4162903ea9d3038467a54e78c0a13aa649c30319254a9e09192a6a9c7538c55b54e58c4a05840dc54e3a99a1e24a278d12a9c31ad43e554df87de3252a6cd39b1a0153360138c02a9871adc3e554b985a20b145ff544fa89e4eeaa4fd44d04a952561f98b34a7df30040588ab4a7b72adc0588c02a4b3496416282cb169549665ae82d51781415e41c81029eff038407f4f53a0ea102246fc61d11bd3d0e81e81028e0749640be41fb8bea1c0a0cec6410072527a013c1fb004e06743f3934b20ae067401381cb0c1e07249a581fb0fce0f647a182f50e3215041c2833306420ff48d981a29e8706740138f431c571c644084e0d9c1a3d4c7bf8e2a9e87009c950819d27de072c30781c9269607ec3f383d90a824f6ca4a87890f521e9c198832101820e1413c93f5176210344508827114621d441c83fd08ba029ca5c86bd0d923d0c8fd84772966530c2d986250372035407f54c3896e33527a1d4c31c1b3834113822d1e85530e0538079020552e63ee87b706f607e403f8232a7eb06cc0ae815727e952ce8f6864100ce0deaa4ec6cd0ee939d610f8e74a83b1684423817ca7df009c65c51e787e2493a4d8c5f507821c0e091819483f71c0c01381fb05d22042118c20f058107ee0ce87e707b24d2c0fd908b004e072c30781c90e060bd438c85410f521e843d382310606479c4d8946b296608fc0948211002a196483782170366529a108d30f0042) (q (ReplayFast.packedGroup 6 0x50e29efc32927bd579e0d78114abcb5794af38221045a386aaf3ce0f044e3d12af2cf5f1f16087c71b55e3abc65794110822d1c3d579670982271e91578e7ba8e53043e3e6aaf0c6890f59577e1d783a506814abe7bc92af1c494ec682493b0ab8718a40e554a780d601b4a534abf85ae2afa531c0b314c52ee6ae18bb8abbb0f6c0c39423a116508c1dc55db81ee39225dccbb905960b1459f4bb997720b545a955d98cae192c3d64c3d83aa076c61e44078786101aaebc2cf05ba2b0261ec6650ca630f2aead38d078641eaae9cfbf2ba339f41298f50ab9f18c442b81acab9b02d497a55cb834600842e58114ab930cf43bd9447a972511aae3cf191c5205bc77a55c5917618caae1c2d7059e0b7459e5397a72e389aad8cfa11c4a05d477844978b4a020424b482b90561032765cecb1c6a03cc74053f1801e4fc2147c3f303020a3a83ad3a920ea53ea996c0b70df24cb2a72c18929ca06e2962d19f258a46ac27754cf8f36533aac9c5f91edd0a3e824888d0126069c147834aa8531e24ac94b2b965650a2a49c3f1292533fe34587ae98e756c467f8c72ab631e5cad85513802e0024a8954e587724c961b495c29cbf37b474581751cbd3bf61f493249047018c4114eef807245e2775c00729c93b36003800501d51e0683787810bc93ade7778efd04423baa757ceb71d5e088476655c3821e1e0c187415387e2054aae0c1df16f9506e1ef941aaaa30524aa855bf9c32021a985c83926154e8630483df01824e82adec0b31e864e22addc07121ad56e60d1922d04ed56de1108e4aa49f037492755b5906a0402553c121154d56ce31291ceab631e5463555af923200ec008813cab5b0ef418c423b847602ac12d55ab88060722ad4c04704ed569e08b81dd062956961de83bf1799568e1e187f4ab4301148be559f8a221792142c2850695455635a9154ab3b1edc3ef559b91ba1572accc12520d9524e42d88912925565e1f88c94ab2b1c6c9e3549385f6524aac9c1170631564642c8887063145960039164ab1f03040d150a3a1461b74ab2558da1320862ac5d4011edd487690e93e2ab130f841dc55878d121ecaa67c3c7299e54c2074c019002603a2ac2c7390d7e1d72ac1c0a10999560600b801101d955fe3cd906c99ff1e6c67f54338b3250caabec77f0f5d54961e79524aaf705bc7125579808204da3c2c7850a260c3aabbc3e10e46522c047557587f6427228ac5150ad955ce32d86610e8955c600b8009019555be00b80caaadb00248bc556b859e150e1e08542862f0bec18b4aa7824a2a9aab4d531212e4a92ab3cf531edd555eaab8c46a99f049ca6755658c961d1aab1c30906e955863e09058aabf0fa464a555d829605e241dc83b0819554e8249552aa73037c8e550ab884654e273cc4231cf11e662fc92b08f1b42ac0c846498f1a1e64324555b8f360c62aacc6ab0ccd555ea5e8d10a9cb0014076544d87fa5392996d2b7289a4cb2aaac77b260e1f2a1cfc889073d554e44e939caaa30fc444690490696069c0fc80d5056d553ea7b884eaa9b0b5c206553982421094a9c554baa7654d2a9ec1df2a7955261b282b6aa8f08f4844954584f2550e0218ff2853308b47d1429585320e5414a55418cfa1b4c32b87aeaa7f1bac277553d9c4a45c47a6553b90aa250483e55399cf254de0a88ef0a64b4c9482c529ba5363bc2a9ac5fb1edd54ce3569402a64b4c942025531878e17d40938194aa5f227ca465095879e17ec426904f212954ae01d8136aa4b535c84b92caaa23192c3d75095a71642543fa550f809646b294dc9190076004409b415382a618741a6929b03550c5e2029071062d540e05384eea9e308dc04954cfa1560c62a66c0090022021aa45c27d04f24b3e02191daa4cf08ac1148e36a1ff010c02083389a933254649c7c11a15095673f8e3301e63b22108ce7929163aea013c255004e204204fc6dd0d661d12013c02704aa544487f8187259e0f743f3809f03920ffc845860f19260c0c10885410ee21d8c93381a3025e04a46a482bb24b2082c48c526783325062108c09f04aa07241ff90ff030e4b3c1ee87e719260c0c1dc82432436422c30794cd03460ccc097812914620842649d2cf004e095404f81c907fe43fc30783dd070a28c4933854124261dc43b18c93075e504ca8181a2a4cf09549678a3121fe061c1ee87e7013e07241ff908b0c1e1e843d387f7266253340d18327025e04a487d94cf1a92540c107877324ce13c497885d508e606e435d815f0f99499e12a8027299a0e1493354cd814e0954013951119721034451883918064c345d853db877e096a933cc0319d202d473f50ff8396095621182548dff45cc037806309690afe002813884ab095418192cf004e027ca9286ff07ba43fc36c8425259e009c181860f057e484e1ee887b0a810afe96783dd0c1e068c01387f7057e53fca6646ff884a1bfa81fced71d1603cc7244a69a28653ba37fc303038a0f741fb934b24361f9c8458a690dfe0f74006930f16030cf4023833a94d30c0c10694a706e606bc35782ba8dff0f7418187e70772090c81f90ff29de1bfc43d85410c1629a473d46ff86060f743f387a90f421e9c58091430dfe43ea81fd21329e135260db906f2855324e0cc8d5b067d0956013952504aa06ec87f950f19291b660cc94f084ab) (ReplayFast.packedGroup 6 0x47dc6ec4b878d02262e3f587e723a51bbe9168ddd0cea36a422f83b70fd60ed43f483ad0fce07546ad8dd9249a365c377868112fa12cc5c3898b0cce1ab43538d810572376c1458b60970f16343f587e92d2e1b343338795130925f63f3878f970e1e545c546ef88be10ac3f38dd7096a1a5c3ac8b8712fa2e2c5c286cb0f1e1bbc821524d9b52117c1db87e7232a09ac34084b517162e1437d8b409b87370c6a9520d84d605b28fbc4d117272e4c3ca8b8e9b87011c6e18daca2ab34fc043800f24994536018914c820b48b46ee8675008e1fac3f3868726d21c946cb876d1bae04143b18dda820b0edc08291551b01474e3b6872490e7140c439906ca2ab019c89d4dc58fd21adc1b087ca9b870cbca66813c91eb1fac15288f49b7b011c9064d579aae22aa69ac28b16a91d263eb8d34876f12048fe874902aa0edc69684871b750ede1db8dc88e9312043a485691b5317842e78da88e9317842e787491b5313b46ad84ea8e9336a46de91fd076e1d248aa8dc89b5336f424083a70b9e1f9c1d885dd0dae370caa18dc51b52152c8fb833c9b5347f41db83310a7636a48aacd2d0916374a6e2cdbd09021b5c6e18d5b0bc2173c2754dc38bc2173c6e1919f09d9370e2f085cf0e3613c26decdd7076e47f46d2cd2d091a37222b7cdbb1ba6120c6e443b78902474cb4d96b5092a15bcb4683b70faa5a44b528ddc876f175c21981d50b9e1fac2f083b70d1a45546ef456f8fd236f46d2856f1b8936963ea8da52d4a370a37ec6db0ea61bf2b5ad69b092612048e9d1d31a595aae8e18208ad37375caacc1d50d025562b13c7eb0fd210ccb1350a9a1525aaa493c697124e1d44b4d56b38d6e1f22b58c7e90add5abe3f494e0ad5b121463f456f8d6a15bc3e456ab8cda124c91256a9892636ea02ccd9700b211ec6ed8dc92472353ab52c7e90fce5a92b53c06f01d95a961988cfead47108c3e856a1a22a3e42b4fc1bf02d15a5eb4b8dd28ff31fe48b455598fd61fa42199558ad3b010c135917cad231f9c3ea96911b6a14ecaec569bad2e36c28a6c4d122995a6629d87acad2f1f9c31f880aa9971fa4a6556959ba6123c6dd56939b9212146dd56918fb236c2b47c64b0f915a363f587e903aa10c43468666ad17093c73856898d124142aa4c3af2a91573e06e95cead0f0f3437b8d7aab9f18642f695ce8cef0f4c84a4033806619dc0f3568586624b3ab41c4c709e15a06135919ea2d31a948b4491189a200c448888e2acff00dc0f3567d8bfa151ab3dc1df1e9959e62ed85cd0a8d59de3109286aceb18142a3567380ce085a15fc011057d4bfe97f819285e317a430a82f120d959c60a483f12bd159be30181a2a0a317f42d590508c5717ec31590b308b154fe477884d209e4e2c9ae80a72a7d106699387250fd61062b36d3cd11f124ae4959486acd71d6c48f88f2acd3169c319566788125996ae288a4acc7100cae156618e16481ab2fd13324f1597638e87a50a81596e1de8408a4f7038c93d493b8c2a164c317479da54a1e7449d565980da447aa6ec5f929b94c861e393208a2b0c3428a527faa0249fa6bdc5ed1af5595e1ed944528e20d02b20c44f0a1e0082afec3c12c813e5e115821d1f2d384e70995fcacab44f45ba5653a54e2ca29c7c67d271d59461f583e91829593e2d2859d170d581e21981d72c0d59361e687f2ac97005c09c56498bda17bc4ae56478796065ab22c61915a9590e1d08374a8b70f0ca2d56419ea6065ab1fce27043e3deab08c67f2c2158f630c86151661539e29e94e6ac7721349cf56398d121172b1bc0710d7558d684b92b4ac670fb49c8563180e24632b17c84d2716029c1ec827d075e4a0a823d28327160ebc823545d81ba5172b16cc0729ae29aab15d25901ee03d46f65629801e001406456278d72199aa51d5db1f6537eea5196271bf603e472c53f389ce4fca718c22d043e3e5a123c2470ad538be71784851c613f467e884871fad576eaed8ed6ac4f03d407b8deeac4b176c2e6854aac470f742a0562187520e8419d561f8c6644ce899840cac3b005c00480ccac37043409c5619843a08a470e560b83aa582aa25c3d904f2512c13e56178c1e1502a7ac68929e958561d7830328254f760048305025a53ba938c3db27b93c3e36a8f0f0d564c627b2c0cb03d249c487f450f8a1e3d923e7c3070f9d584e2498ffca78b06249e254d58e32549a480c5ef12014abea6a92aeac2301148e8560f8f96162ab06c3c1032d5826b049007090e404ab05c1d904f1582624684931fed2afe16e8abeab970f6ca2294712b95581e35c932a9d1f093c1268e8ea3ab1a0c8ea872cac0b19f4340833aac072a340598ca2ac031674555497b8bde17a452c432587b20c924bbc97705ae25eaaffc3dd261e1502afecf511efa087c71454d5a9aa57f41128e1aabfb535471b55fb8c1613aa70fc3db28e20cf419d81d52889384eafd8e1f043a384aafdc22904463d22afcc60d09d5264e16b82cf1325527ea4f88ec9ecb0c147b255f78d0e4922afac61904ba06a2af7c1552bdd57ce2f685ef0bd62a623e7c7a30f9d57c609a8086abdf152419b85468a6f4c9c396452f8a6e14ba9fdc3d927f52aa62f685ef0bd22aa2a37d46f1fbd57b68059019091a39229f9c68527e557ae01d8340a3a701a48e955e98c3209740d5543987da))))) (q (q (q (ReplayFast.packedGroup 6 0x7c24086590ca210cc21884271fea12344e0c6d525bd26f66ab905c935f12044294945ac6a4ea2493c2e30819168e2d1863290a7005400680888de323bc319443787e6573a01ac2e923b1007e01a801f086e338228dc51b1081007e31f863d001a063c00d8c7f0196007c3788b871d16281c00f84d1296e4d72378c00d031e006c63f80cb086e27e40598d3d1a7e18e48374467886600540068431010e12ca21bc9df08ce16c421b4467806a552c4e04035acd2119c01a84312a7d119e00f966911de109e426904f271613449ae4035acd2007c4ef843111de23c4426904f13c6211c82e938b26ba27e401a892713c222ac2c685ad084e27ea232c0d52395109e82e81192716251421380a9102a01ec0a6817a815b02cc932402dac7623ba00fc853003e3f1405389df0fda194421a8663086202cc01689f5227e1eb46e18a0a805b214c00f80a7016610cc2188ff513be0f3c2fd84270c2e18c447788f9109a413c453905d08b24d7493688a9005a19c43c586eb09de25144fc89bd13c216b44fd811908ca119c4d7899d015a1bc495549af886213bc6dc8dbb13023f3c2118385139a418420682c9135d400e211962e9f8b4e2c78cc84d1e0f23bcb344a1d85a2420a429c4311b7636e44f2401f803e17ec3f686510cc610c44e080272ad222a43d78a1d127e1534429811720b9007e3f686510cc618fc4e080270f2e1ebc0c7801f001a10c409081371e0d370e3ca90029b53213c46c852499c34a9c50e49c1804e27024f2c6390c7a41ba4f0c84d209e4f2c82e49df93c22794b3489df079e10c4477884d209e417422c81170f1215346704d57a12e4d724f1c84d209e41742908458886f10c421b85fd13c6354c2a449e193c2277463fc5ff18fd354e3c4811728ad27864ef83cf271221544a084590f12278c93689e093c710c421b967c93bf0f3c2c68d5313ba277c9c4884d11de4e4c31f89e493bf16346a989dd13be0f3c2fd89e31b52279431793c911dd277e4ef89e31b52355a4efc61b13bd36a62d592a713c1354e6a98c7f0bfe355e4f2861713bd354e2fd843118fe17fc4f2953f0c5d33860fd89e098ff10d4218931309da2e4e3758b8b814e36325c3c51d0a3e515a5c2c4330862122c7fa4a538072503a4fbcfc50ab63c624c5ce8b004609347d9435986b2455a4c2c125024229624becb670246294a365c66f0d95251e1e686f70bda1fd233bc2e70ced249e339914c915f152494c854a910b08ac7cf478f8dba5594392476f806e1dba37ec6b511a50cc6025803126c24cba018c6fd1ba600c4b46950f1b5a0cc46ee87db0fae377c3548dd68dfb10846d6469788de160233ac3cf20f64d72210c63f2d450ede314880a854b12b404841f18fce202a082c069227500c60188dc92ab2375c3c780959bba016e3ea87db1bbe5ac46e940319b5204146dd89271bae07c46ee82a50062108469f8043235607cc6d6832f1aa65ab4455914b00b6365c1178225012a34b202dc3b72d3a353c02d8ddb0ed64262210cda9020a36ec4938dd703e2377415280311bb21a5c21583b7084207bc1978dac884319b48a690f909a237742e787e70bba354c2a7852117ca27dc67086f10f162212152c675054900c61258dbb124e375c33683b71bb200c46ed86db0ea6108469f84d1216a4532210c9271bae0414021826b1b2e08bc1128d2d0cd63602018cda9020a36ec4938dd703e237740188d3f04d60a966cb822f044a34b46d680959b02116c8ae40319bb2092c6dd89271bae19b408283b70fd60ed41d385d7075a029c01884d1229a09f445782a5106636041138d2d1b5a00f42108d4f012a02e40c791ed037247020f8c66d076e1fac345897d1b2e19d48ca8dd91a7e13448a688af121e07c412586fd1bb60a946c08227128d07c60f88dac92fb08bc4a3cd2d226236b2493cda90d02262c3408dbb020a0edc3f583b50fd20eb42e785dd03aa37644938ddb0d3a1b6c4a386670d521ab46ef8d8112fa34fca05826b1b2e0ae414582231a5a36b421091312422353c6ee8d530a9e13dc9b6497d839e19cc215914d1156452c40b87b922d1251e6ec8dbb0d0236a44a391951a7e13445034947801a475c6ec89271bb61b6c34e8dbb0ce610ac1db83b5074e173c3f385dd04fa36b490896851aa6153c6ee852118fe28844a38d56924f1d9c3f593488ddf1fac1da83ad0e8a03c435982b6854b0a94359874e8ceb1fac3f3868704da1cb2210c03d11c904166dd84210d0219d40828da9076e0754377878fad4a36b2377c1170fd61fa42e787e70bba153c6ee897d0a422e4c5d189850dea199c3668ba0884319d408281171b520edc2e787e70bba1084345854f1bae1a5c6ee852117462e3c37a89288843375c33a8da90842465469f84d11729108634b8675020a0edc3f487e71b2e1d642104675820a36a41db87eb0fd21f9c6ec86870e4a1d443b68dd70d2e108649485190a421eb46ee41059aa604146eb92111b5904166a9922d0bba173c37785470b1a14646d483b7020a376433a8d97084234fc906924c884313445c285b10fa210846d646758a3216340828dd90d2e48b46ee8675008e0edc3ac86cb120a42e4912914d22aa34b2082c3b70d0e04146de8d2d2152249a377cd53245a36a422f83b70fce37746e186ef1a7e2e1c25a878e970f48b46ee87e7170e) (ReplayFast.packedGroup 6 0x4bda006c00d0376119c51885a7002a18ca00dc2e127fd003600d8a1b08ce28c4045846714624a440068435086218c4477884d113225942d389c70df61c8c30584f32a4e029c63f8a268df747dc50392eb2a4e1bac988401b88ce006c40546638b4e0fcc97c448587ea121232fc37d221919662d390828ca30fdc173909c803f3b1c7c182911f95006e40291c1100a19442338a31037625ac318801591da4124006801f002a006c07584db143626e437489748ca300342338a3113fe3384b24448586fa4812219c42508463e8a213ccad11dd02365b792ff045608747c5408b8bde2592006c08d0116119c51884350862003427684ef227e12142f3860d0c161bac94889590b3618bc477884d209e10cc213895c801b023432c8a3913d6119c0458805001a006c064899d20de197c32880150cc6006c31280eb0b5a1eb45138a3f143625d43ca80df1db9197e0dd86268cb31d44906808d8116023424280a70cb2266432f84672cd228c232fc8f310724c344bf46598cbe023432c86510da2430a32fc08b011a121400a847c890b10d421884ed22b613ba219c7f526ba0f344a6408d886627cc045800d0862006c064808d09dd10ce0458435086257e44f9808d90a61db4861408b922210cc00a800d08620234242900f2002022c72684870df51216242865f0ca24cfa242c65f0ca2121439688050e5112160468911086610c480790012046121437dc9dd1332003400d80cd2321023648889a1011a201496b8990811b26844888015001a023437d49a19222196432886d4932326644ee86f913cd2446328800d122207cc011491193223f7c48889ad001a006c12980cd1d1924467ef8911003e26bc4d0936d884a3ee24d0c24f0eb226824d7cfdf086610c44c884b512221d4c4d08253049e109473d8faf237a26bc75f4fdf8cbe1944488872908463f7a989c253049a3eda4c8c6511222196436949118902007c32f865108660034218801b100a1cb40669313096a07cc01189910ee64db47278e271bda38fc726867312214db611484231f3d4c4e0068015010d27ae219801508621904259451d806235ac6b1851d1ae91bee4ee89990df627aa4cec01f0866376c6e4899d1a9e13dc50d499d933a10c42e7843509da005400d93132a5126763f3865f0ca21cb46ec800d003603340188431004636ec4ce8d3ea69300c4011824f1b2d48961da9224a68313dc6a7532f80465864b1f4e21845208741158e20a65b00c413b4f459e8a3d341118e0ea5ff3de41108fa2a5d7281c0598964803f007c94cca3108cf18fc2334b8580fe37e200fd4072532276c4028a3f003e25941ea8b85140e4bfc218843325d61d9c25a87630cbe196400a874f1436226c4d6864121114c4e0dd80eaa5ff1daca0352eb93e6214ca03876721854b5e42990c2a533501c5c28a070ece1dac3b1929925970b744c85299886610c494c89f3096212d42c6807908623edc7d5863309a2415e82b88f2a53310cc2188fb51f5612147d7408d811a430a948c6171435420e5109320938f286c4b289c70c2e420a939c59d18fd47ae16a81df1cd52e16a03843508622e143b195f8970b501c5c291c08cdb19b401b822b23d5456e32f865122b61ca2932c6170c59483632c86510866005400684312419493eb358632a49b0e541c4825aa44b00c413c5211ad5622fa906c6d3268147de5038965144e475e09194dca3a70f2c99651c1947e007c4b251b980620ed41d382e704f145a637c92eaa2bb0b9c4f1515b8c161c9a8abc3c3259545561de948ca29b412c99c51318c5256aa861c4330862430c96f8485091b123471f50c3886610c47fa8987201942d60fd81230e0542b645988f2a153165412e9632a14316540a595e8919f167431688cf03f522164428fdca12f49cc47749ff8bda17ac4ff496b8c2e18644b550838c5a233c990506f830e1834837507b824205e2821c8572cd13fe61f9924e9fa300c48dc4fcd8ee215025c2c60b17093f16a9892930a4d3ec60be884711421022717ce2f1fa238da670c43508621c6c6704f9b8f2e0f0c45490a112820e4c9e6439f873e0c527abc71927553d2e94887e29d2b0f8c0d14e59878650fa6e3c3d11b8d38be717848d09263f32720c2fb02a71f040a94e179eae3d2c1118e169b8f0c0c1be833c9b870f0ca464db986060df41fa83709aaf4ea4510c8cf0c652566510801f12b134f694090bd1095338630680c709e531fe09192fe970f05040b781b901aa03f24c0c0e11cb1119e2338980970b10d421892d694230efca1f4a0b9f3213dc75c49fb85ce42b24fcc6210b0126064c089f293ef08ac10e8f9a93eb27dc7d849e58c42160a4f1c3f722b51116267844493c3093c9ba499d84a626724d7c4f7142126064d7898093bf093474a499d89a226724e6d5c5127d2696b04848b092a12447fc44898906122472049819302392421984311ffa121c8054427824610d421881fb03260f2c05390c31349007e00f84270c7e10cc21889cd1b8e27924e6c433086215ba4c0c981086610c44e6498789265292213c01f09020054006808d003e109c4c349cd9c7e27062418e42930f120432c8651086610c471f8e43090a2702213c01f130e109c4778633130312445c24427803e10c4426904f084e4e2c9ae80a70dd613bc0428980930f007c0428986884f)) (q (ReplayFast.packedGroup 6 0x2eee93d86e896df0f047a981fa824f17d40938fc4840f00a410f805326ca081a139c26504e60ee25aac4c901d92d1604c804100192d0e8cf95f709dd2d0616b940125c52cf60909401032128fe037847894731b743588666946317a43174a278896030c2764a1b81be12fc9c2443d8c4210f2503c04527e61174344854093ff1b7c04e84cc801b003482949f3801a59024f5c00d1c3d279e006965693c300349fd49dd801a57fa4edc00d28e1271e00695ca933b0034a114999801a577248dc00d2889242e00693f891eb0034a1548e7801a5082471c00d21f5231e006942c916b003493f48ab801a36ca44ac00d2685220e00692a890d300349984833801a4c72412c00d26351e76006932a8f1f00349874779801a43423b7c00d22dd1d2e00691608e93003489c4667801a199a010c00d00411cb6874865509990de603483788e57011c8df4727807a07d2377c53d22551a6e29e910a800300046d6467580824862339c5f30f3919b601f84568adf00c46b082211af913d669480310452358223ec0311ac236d41898d5088f719ec0e64445806213d46af8d3b04a63672210ccd915224a9c666422d8d5a52a2101c21d1af907363b68726812b185c9d2405b806208ac1128d5c8003000402d856f012a2e3405cc031044e08b46ae4095812234b202dc1cd1bae016c048809501725aa46964095812a369202dc09100b502e63f487e70d125a6202dcd2d092a374a02cc06923c9000600081cd00b2016c3b588f480b7366c2108d990fb237146d04059839a375c0e680011b2e434c02c8031004637246ed8b8d045a34b402d9341198d016e03388e7054642da02cc05921a65a4c6eb4059a1a644946d28dd6800307343f587e70586016c2228059007e11f43758685027e248439384cf0ea21d8c7088d3f05860ed41d682b90062376c011851d1bae1f9c6c091dd10ce220c41988630e961a4c126802f051611ec5e1820305ca00041f4867501711476115821d1b0911f602d8059058611141da85d7075a11f4033806500c636040dc82b71a9e0a2428e8bbb01be2b5a23ec05b112a0166161805b088a0734018805908fa008c6eb8da504562d0223ec03108fa04fc011824d1a7d11f6161851c80b30b0c0e6805b08fa016428ed3491bb1016622f82c30062375c0118d2d045600a402c88c689eb00c427a87491ae113d6127824d1a890166431874b00b236040eb96270d121bba02cc05300b111f609f8d2d01f234fa222c031076a0e9c13b813f2449016e0e68dd70a3a0b0c01887eb0fce008c6dd80370cf208ac23e8ddb0d261d5c27a805b104a19b448284cf21722194396876f03ca1a0c28c8ccb1bb9016e1618031004608ac23e8ddb09ea36ecb4984931a5a01a402d91dd0ce5016e01880230cf200dc3f587e90fce21a487c805b1bba1a0c3d6872d0a32111227ac031004608ac6dd803705860ed41d3824b04ee231c4328905104a5a4c24989991a5911f66dd803100461fac3f3876308fa34b4249877904961cac8519509099e0a0c6ee920911561d2c27a869a8ef3124c3b18031004600dc3f587e726de231c26788630f1e1c943a582830d0613d4377cddd0d371f5434d447d88fa1b6e01883b50bc20e9c2e787e709da4d3a23ec47d00c61bba28ec2c3039a00c41da83a704f214746b18dbf1b82093c1158b411b7e1084b4a451d9bb215bc28e86950d321a6e6ef8dc51b0115be0e68dd68a3b173c2f084eb00620ed416183a704f21474b498493004634b411580690ade1344339c47d1a7d15be16193491685147601880230eb219cc01b824f1169073600680310fd60ed43f483a70a3a075c35686670dae488c8dd867f0ece1dcc13c856f1b2e36ec00685cf0bc213ac3f487eb03ae199c3348dc51bb237746ef87791bb600c401181cd08521b6c34d88171216218c47189e11a7e08a48de8d2c8e93094469c456f8dae1dcc6cb800d0a3a1ab436b8773076a1d9c1d682bd223e019c86987e90fd6075c333867f23763714210856f2bb62e3448d82290e9234ca48dc031004514764ce891b0d56108436b922323761dcc6cb923d22d60ed41d682b900620e9c13c8dbb1bb614746e984911a5914764e3851d049e26bc69a8d868a3b17742e785470062357428e828b1849271e2ee85cf0a8e2d045f089af0a392676210899c935f08741148d22935b00c46bc8d5f043e34924cec99d135e26b24dcccf318861cec68649af8bba175c2c08031076a0e9c1d686d70ece1db43b982b904f2365c6c089af1372271c1458b5516ae11845ad49c7806235cc1278de2937300c410e8022935f00c44d7821d1ad635cc6bb855505162efa4d7cb45168211845a449ad80620ed41d383ad1aca35fc36b87670eda1dcc15c8dcf04f237346c9828b049e087459e49a1884620324cec5d70bba532c4ce83630842160a4cec7e90d521f224ccc06908f9264628585ab0a8d26160d185490a96011434484df08a925fe091819292fb0ebc1d2833892eb012c8cf91d9235925ae4c2897c92cb4fccac3854092bb0034343934292b300346d99352929b00248da4911a0363a2c2688ffc90a7073433c803725551ca61e0948c801b003494c46fb85c61d7a006c5a7001910c6314880e801b003421889da88cf18a4408443585c6587a218c63311f2229c965840c811759946e140158b2a) (q (ReplayFast.packedGroup 6 0x25562d3817a929f28e44aa89be9293072c473880e9157169c2f6926488fb183c74a4203933e274c16d8996839b3ea47a683131de1034620b82031b3a03440e686530cca1f9c3d7800b003211f406484450dd635344a7895b1bb911f610180d108fa1e5c4e1447d839a034432986651b3a1f9c3d781d703aa35d46c48d9f049a08742118d47033211f44bc42039b3a1f9c51d41cd83aa034432986651b3a1f9c3d788ab1aea367c0eb93351b1103464c48d9d0bc20e9c2e787e70cc2194c0eb801d03b6075400c842306760ce461e81cd0a8a04cc4a48d7901a213ac10184451a72266c6b884d11ac535e60eb8dad135926266ce851d131d25264c481db03aa0cec19c8c3d0f12045c0999457129114760eb81d500b6366c6af82211af1016e0eb81d500b614746b74d9d883a36726e6c1d703aa39cc6f4821f1cd536760ec81db1b3a0ee26e4c7970f2a26fa6e2c2251c292d1670b8b451f02087c7164dc19e9208947ba495b8f2e256a6dfcf611f4a09347424dbb9e8a36ce712821f1ef136b60058013010d367600580130032061c0649352886707640ed83d3086535b639183e12c15346e1fc83d721152d16114821d1c451ed61e9800b03b2075400c82ed0f6a582a4aac12112a927064e08970933f0b5c171899e95fb037c07f4ac7834a070a55cc3ed12e128e60918125129d254e040949a9297252c05a895293d7554c9f149c1a7c6285a4d1c3c72acd26561748f5691cf061c3f383e3211522ae4ca87971345225630c861f19e91bfea1c840c8dbb0e841b8467787f608f415e818707be0ee4184830b17c202ec06080208c271aac47e4323a4b258ac6fc80f91cad07e605a80b314d5034602080d1027213ac2a2919f0675054e6d5815283d72dd43e08baa82a736b41fb9459047a0f44845912f20be418417c8153014e1bfc36e9045064a07ac02188b510d20c8c06380bf011e26740fc8613157629845278a81112a2a92309c5ef115623bc3098677193122ae3188619081e2c8a309c8ed11de412433b8b3b288633e20fcc3f7047a23d415b81f900e206e430986251156239c2f7863111da23bc446884d0cee065c1c48d0f1932053c1a548e791ce18c4479883914c201fc4d2c2e10205239e2f68abc915722ac2f785ed157122ae31888ef1a2a19dc55d4323847a36b4830815307ee417c36e904500860c9419189a5017627ac70c94b500e223ac4f1489585c24ff236ec6ff0c52054c1fb8dad047a0f44897908b0646516413a833f0fee1a0c3a586dd0ca222d406287ad112a1db4441937113fe1adc0db852f220d2256191815304ea0cfc3fb83b70dfd1b7613a833f0d061fdc84594590dba1d8c863872511ea031c0e2474b857a225415b46ff82a60c8c37f874b04ea51fa3a5c3f707a21bfc0a98dad20c2417c11e9045064a1504021808f0c1e269237fc8ab047a1bfc82281eb0e96239a4d2d17912bb35fc7b548e78dfe009c6d683f720be0c9431f91828dff054c1fb823d07a244bc6d6832328b209d419f868312ba02fc06284e70e1e267445a88e71c321bfc44a86a7096a02340138b8d0c7e12224aec32302a609d419f868311560fdc6d6905f0e4a195436e9614915720240134153847a0f4413b81532276174673f8e3301f23e7a0aac7231015054e1e8823d04ee07a41fb8dad20be476434382f920c244bc84594591c321bfc4558be10dba1d8c4ae88f500d6239c9a386a7255e26942c385d10972054c0aa8489158d26961e8832323b208f413b86870c7e269439287fd034607124d2c63f28360712455c4db00da19422e8d1d907a208f413b86871b5a0fdc38785d111ce1adc357865082ab0fdc11e86ff1c3247641e882770d0e055425c876d0e974d448a886508ba30fdc11e86ff1c320f4413b81e91b5a417c8ec868705f2418484594590e1e239c10789e30ca223d403586a709724abc6d94323847a36b41e883f7064650dc219cdab07710c8e6d683f728b208f402088b5086641140f5923f07ee08f4219904507a236b419183b91156174437fc06f00ea0ada2e8c23d086641141e883f71b5a0c8c1dc88ab0ba21bfc2f184eb23d238648a281eb008212e48e8874b267634aa3a5c3f7047a38642ec8189171a4abc6b680711a364a1c57e46ff87ee08f4219904507a236b419183b9031a06647b24433808236b41fb9459047a22d41e886dd1b5644bc21984e70d0a471c6ce4489934a57b44e084891c7910ce37f83f7047a01046d69459116a1d8c84c422f845e10cca7c8f4c845f499c7af822f1c1d1bfe1fb8dad1b56417c17c9061047a0f44897908b0082516445a82750dba0664473874b14721abc35389e3011a23d45a286ff222e36cc31f81c49b67161c0a98ac71b4b16a4af6415396ea054c5d54da1857a540447a4d9d8e960ada6ccc031076a489413b87631169364e6038bf71b0f4a9c5354d7f801e00140654d7da6b606aa6bbc4231fb535ce2fe8447111616c42ed85489ad717e405995fc9acb1f942f9883e9a7b34f49c44d61848a59826a7d1332cd135161678f7e9a7f412c3744d3ba5e6040269ac615146134ce3cd85269a4b144c0ac858499c316549c94ccb8c325172656c3c1016251a4b234c7f87c6183c09892e8984b0b3c89a4be1847a0adc844895d04ed12662ad849889a742b42694bc3909a413c82e90670fe5) (ReplayFast.packedGroup 6 0x17ac5ca490187c6023c39180c7283648b49d948fb87da4e72473c0df293e49e243fc5ed176d1f762d392f88f6b08f4aca472587d616e42de84fd10fe23441c688fa8cc359b4317401f803e26d4165898e8ca71f9cac442118166363200fc7dd042207640ea82c30ca6063c00f866113aa1c9442a894126ba1bac822954b13751c962fd81d903aa4e2c7b780a720e626ea330c1d70ca21ed4ab9401f8fce007c4734653803a0844330865b03ae076400981d50586194c32883d313c609dc3a2917303761ed2329c7dd0422198432981d703b2004c0ea8019058625441ef960b04ee031c392876305760ae41ff80ea8fbb1f7410848e783aa24023eec40303aa1f740c788e712030f844ca8a2291cf1f740c7840300b6072a3eec6610ca6075c0ec81d5058600744b083df2c1609dc06387250fba1d8c15c47dd858600744b083df2c1607640ea8277018e1bac1fd83ff11ce1f741e18a3a91cf25bc4b489671b8617dca2d889e8fbb4ce444f8a031476413c2fb95a284230b0c06882108ccb196c32986d28867075c0ea84159e8a08741148e1a880310cc068420385f656b20e3c3e11329007e1fb8432803b00743f3801f07c2080c8458433038d080e20b87dd07fa06c41f38203003a2042101c203003e0f8400581d90026075438c827f0802066404383852969100605389d712c217bcafe4203803a28b200fc00b0032007c06488e704060844053840113ae10344518839142e35144da44018016006400f80c911ce080c00e91968407105406841db858a0384480401f803e252c00e92e108020074518401f803a28b4200801d1292080c38b801f074216fc4bb847d0a8a13ba00fc40113ae080c38b860b0802199400e802703b21f9c0e381db07ba0ee44a583ff12ee11f40da93c512f20bbc00f4665803a194c33287b30a820f8c51689779352258497e8a1692971f74200c01d1452346c20a88e70389080e101842508011f7600e81c88e8f0f8c3078fcc880336b4200894b131e075c0ea8ded1cea008a200c20305de00748cb88e68407002c009808701a20844101860f0801080e068821104063a54200c94b1b9a263a101c0d10422007410181cb0392239c0da801e842325dc16e82d5132d080e068801d0396034400e906311cd0076401801c803f004c48c8210803b35d400e88e7003e28d41ff83e705c61034074c89d2092270200fc01d037a35d4201801f0f12007447386610cb61d1c2008a3505c61034450882701d21edc1ae87dd0d7a1fdc8c540e99aea100c00e88e707ce28d420081d701d2080c1bb4971859e1bfa101c14105c6103444e904912e250d44da40e9803a35d420186610cb61d1c074801f07c6180432981d70026075459982f50666068c32086d30fee582c4da82031c1a260c8c48a34966735d42018386803f35d420182f50cc2196c00e87471aea239c0eb8d7907fa03a400f835d136a0b3c5998eba803f00744738d7907fa03a46ba86610cb61d1c0eb863f136a0b3c00f897101ba3b143eb8ec09af300746ba840311ce06f42004d75900e275a6b6c3330701252e6ba894a9a9b0f749e24211870a0842511c00b00320b0c6bc82031ada032a4f7c3fb06f5007640388030fce002c0ec81db0032070c0c49573003a03241f083b907fe06d450b8a35231226d200ec80713ae200c4038d7912c2366c31f800b003a280c6a6840d13de227c4268a23227e35cc22381370f5259e26cdc9d71b275004a3d4d8987822cf26bcc1d903aa0b0c68d820307c209da68dc1d903aa0f5c13b80d0945306243f38d1a9393332c06e90769387037437f494f878217e40ca48b7909a23bc670405b8c7e258451d805b1ae226a21b1c3fd28e5016e51d89c312c2194c005801d0cca0d8c51d805b145225823d7c1612b65016e51d89c312c2194c005801d0cca0d8c4b089c314761ebc02d8621116e142c2c283e9157205844e448b792c2194c005801d0cca04e43d688b71ae2364a3d7c3c1081230f444f8789109a417408b90510782366c20442918f120a4202dc05b06590d8e3d7813720a2253a196c4031019016e4b083c10cb6002c0ec801d0cca1f2c1ae83631b12016c3c4832d147630f41f58ab91ae226d49e289a905d2366202dcd89138618844b08d790bfa26448289287022e48f451d83c103ae076c0ea905d131e21346b8889f1352102420683eb15724cdc02d9497136935e66c489610016007409c88b71af2366e44f884d144536264e189610ca6002c00e86650f5e04dc828894f147535e62068d9305a6263a6bac0b1266528a61ec8a28929f37244a79456916f076c0ea88b69ac702c46e64d478a06049a514c1db03aa0cec6a98338938725846b186650cb61f2451d8a290bf607640ea8d71135235d4426904f27164d7445480a70dd6351c4e14d758782075c0ed8845113e10241f3837b028216640bd807f131d35c62fd8b409ac725841e081db03aa28ec4e483e90e5230f444f87890f2e21344e1905d022e0d041ec93bb135135360058013090216a404080891c91351e1ec827e9a4708846914d39a16624ea61ed4d9081128e62cc87c10fbd288e4d88a229463239c0e549d3a09e4b524dfc6190b4e267e2f6862e8523045c828428d85220a347bd499b8bde268a4c9c0b1032126262ce8a3092f3264c10183ff100607224adc3db2cdd)))) (q (q (ReplayFast.packedGroup 6 0x2894214842f0bea048c6d489b09be30e2c149482d914e20b44b6d2b30809255e4b6858d0b6237c46b28e170356255a6f8c5b10b1a37c4512496d92da35f66be8b8b837a258a4b6cd6512da4a9c512496d8e1602b60568a048e17111c3858789283e59e43758b8b227d255e4ab81bd12d9388e3c487f50dd6507a70dd29303f537c62fd8429085e49ac3ca91589afb06ac4b94d65835627640df8972835706ac6b28df0815b10a4216947b0bf202b26b2ca1907da187c215842d01be439c9f14a0f8c6a007a504c1a510bf063c0e141ab947a386c0d547f1826641420d5c1ab10be2b1c4ec83ed078635f40c087e51c4624fc2fb842d085e359482783ed029624d444e904927c628241e18a050fe2283a711c89f12691fc622389910f1206643f886eb2351217e4ec81a51c46217c0e14e238fca0604217842d1082274644e893490bf17cc51285f70c060fb44e8885f27222814a2493e3141d27464528934939f0fb46be41ab835607044b1493587864ce20d5c7e5030210bc21685fb079e210441f884b113a24d442c905d03f63dbc3f9913d022e1e2471181ab02964ce44e7905113a106ae0d583ed13b1388e08b89c51c3f371c4e54e1b8c3e286270bc429085e1e542f991592719380e3c4940c9be3201c4ec4de38c4a4a1a295c3d122cd14a629485bb0a552c7e6f180e101ba2c7a6f1cc3101be2ba21bcc6b506f137060cc95a902791c9607083eb0c2e1c9489a840f071a4afc47649f793ee37026efd44d0f91364613188c69aeb1ab400f4d638a3a06e262dd27102660f6ca7e8263067128863c487e293e749c41ed8303026627740dd81bd101d279e31992f326192776a9387a92831271e181923506810b7e16f840c936b08f41d1830904f23724021801c932f0d7c1b092e6802b037c00a81a8932b08f41ec82e904ee00c4a338187275a516482f912f286e104cb378da1039124fe216842f107d24f61e78d7a8e171814a2b8459022e24fc6c8893c8ce71c2c00f45c18b3a4a94339893f0b8222ec4c4498f8c0215024b3ce8f1ae9006601b801892a30b6c48f887510721b1403f930d251a094c11a491b893a162a485d39f0b3a288247ac3091169234e6d69148910715642aa8f1c90d7009c62d48699c6a087c7ae4833808e3fca412c23d05811e761d4908c8f0f018490887868cef3c7479385551e41002e00586768dfb002c37e400d801600323c7c00b13e51e0600589e68ef3002c4ee47498016271a33cc00b0f01199e005891a8ccb002c485465b8016265228ec00b11e910ce00588828827002c4344401801620ca0ecc00b1049075e005879c83ab002c3c740d180161de202dc00b11a500860058748803f002c333401d8016008200cd1030cf221aa009c4bf12cd002e4c781d5003e075c00e800b0026021c70686650a3a200c28e80190cb6263c20981d5003e075c00e800b0026021c706922303b203441c3904500b6100200cc00b0026263c043851d0826007c0eb801d03b203441c389ad086600640de899907f626d228ec413131e034400f81d7003a002c0098087070e26b421981d90392072c1ed93c48867104c06883848827002c009898f003a021c219440180160064064898f003a265c4a882d51ac503464c7801d0cb603441e984012c16488c28e4401803a104c2004d3f9be2088c1148eaa957305c478a4a3b82e205d47014a2d8c42432250bcd3f221103a637b80e8923b44f4825903681d317b448e401d9bc628ec00e82c301d2377c50b8ddd145903a651d8de307860b0c55c80e9081538563b582c09477007451d4e118c325a1a6f6c0df0c3e1bfa6f4d037029251024ebc3df039526d64da8a3b13ae2ae407493d89bc710944eb4ddf837a016a6eed1331155101e3cb84069bb70f0ca02840a9bb3142c2d585849b670ffc329443383ae07547a284331b65375e676938915791b1e305854081071b1c041849a9ba707a44ed4dcf80ce00f43458fd086d70dac1b283b89b9b0c249684dbd8d1a36f26e4c2e92111370e1f196169b5b0024002816a86a70d7c1a981149b3f2db45308bb1175622de45b93209b3b09eca8784ee910b22140114d9b8782227444f9049109a40e40b881949b1b3bec0b78e349af30fec1d7830b0e9535d69898e7a862f0ef418b4433858610ca6b7c60527cd09ce0188272944f18345134d5f877a50fa4bfc5f512fd1cae018872a9abb0624a4b4d4587525522692c0d52c55347e018921e9a3700ec8f6443d8b5610f2599c6251a49197e1fa865e932317f44c84a718c16597251ac6792cfd28c633e919a80670c4c019473187561cc24ffc4e113fd1c9e340872694530e9c9124a2383ae589a501c70f279d278e0188d5c93ab00c468f49c1806235ba4ddc0311abd0cae195819b027526a601c94b2932b1adca36498387664fd20d0c18703410c5e1f4831692f30f7cadc46d987b61b624bbc3bd1df925be1a990ec92d300c453849678c36518a4a5c03123f12526b46923091cf19ec9c748c780624f7a398c3b5118d179e0d28629039217a45d2887f100a239c5ce80df0a16252443f801d0b72179c2de85a72cd24be447683f307e2412485e8b6316ea06a427e84f902821cc422f8d611296111c2d685470b0e1f1c3a4494b81221b5c5c680811296392a473cbab11ce2e724b0c30b0ad9252e3618bb49293) (q (ReplayFast.packedGroup 6 0x387caa58f1d18e12c6e9db8bfc92473684558833d037e03bc07889b91246310458d8e2c924726e4078892316372e4c588c4231d9d248e5728b2d16222c6c16880e1124538b69538b249c47310c3748cf29b430cf44048da09c3f3244a218cf29b472b947bf8b1a9a7b187c06f8d3c9b432ac4686952519cd34261ff81b899e340f407e403587fe062438d83d9047a0ba49d68035225e28a4062841328b23682491c0810d86248a620c5b10e152f2e19e81c119692e4e06e80df18592cbe38d80c7254514a621c8528867b0cf46854a3d8e36031ca1e433d947a0cf23dac2e90f6928f66a78a3785ba2eaa515c3090a3928962078cf2943f0b3c16e8b5a867b0cf465a430585d208f41ef83ff03124eb4897946708260af46d0812928b20c142ee95e6938b031ca42472585c61cec39248c785ae353a19ec8c71a120cf40dd8aad004e552c6374955aa763dba074c3cd01d1231e4e28d0f067a287c0dd895505ce231a4aac95517f9287e4e28d0f067a06ec17588c787f2062455888c7143e0f4c84a8f06943f33cc97e954b1795231e1e88a13047a054c4638279172609da509ccf325fa2ff2502c2d52cf527f625e945e93d312f427e49d9814e045c3c486eb2a42443c4e5c4470b6a58924e2cd0f067a202c0dd85ed18862ac44e288ab19e527169538cfd079e23bc479884d209e21d49dd938b29ae1fd45fe80a719ce1bac176827b287a2eac0ee8cd100fe0b2ca30495595624edc686433d867a0722448ce230fe510de84a88ee867b342c9a581c5067a10dc6878b310c3217b41fb83d51a1a5a1c3188bfd11da23cc11e82e7209220e489e8c9117560b8403f81010206035405384db211209dc5f0830b04e5216e8218cca867b071421b8d0f166218645d5807f067a32440a4913d10b6211c4aa433d975601fc2f682eb07aa169c4df88ef11e2413c42388a929d605ec638811702820df4181833d297212140a994fd217510de4488b31086e310a4b9c0dd127f0fcc2d392e491232cbc62083f3112124de6378bf9174e01fca9e48918b4e4be4678483f8bda425c4df48298b4e17b4215481d890a58c432f44d3886626d2142c85910b62074448828481c7187c39d80e30dd220a4940439da92644f2087c10f073910be1c38376885b169c330442b926e22a2214d26d216626221cec07102d50e663bf841305790e3e22593048117022c1c7818f146d0e3e7a48e8f011617bc217842d071e10a43f2817f1d8a44b21c7cf4901163a3c1c78a25024620fc01586f0871f0e3c4b98e8f073218942858ec50c0e0e3c4b981890fce022c74785ef02fe10bc216862f225a4e944778391138a21340ca95270f52045c269854f06a228121ccc08b1d1e17bc0bf842f085a3d14515862f225a4e9447688ef07320e441ce89c5111a21340ca87a90526045c70f44299d1e169c7478a1301163a3c2f7862f11de2134217842d02fe44b41c881fb143e23cc456842908564e2424b89fd13d2111c2118da2871f0e3c7478619011617bc0bf8a3d0fca24fc4778630871f3a3c30c808b0bde38b47a48e6f0c5e0e4447688ef209221340ca81171ede44f44e289cb071e1ea46e389d889a73a3c37584d29c5b022c74785ef1ea60e447168e6e9ea738b40458e8f0bde186431788ef109a022c0fd8a249e93169c7474f459d1e18545154f1d86fa054a77ec2fb299d3bb61f5956a9dbb0fb4aea408b81163a3a4f5c3ed13d53b1e2ac8ffa9c2f189420081b8945f41c41014a198d520e5e4b186d2815b0f8c1cb9275015a11f24dbc0bd018600724b1c67d0cf6370a269c429085a17ac26993a6927359e4276408b8b4e022a466c805039120fe214842f0bd214921cbc04912724a7c6e1413f8a1618244db87a92a4e04cc938813f0a9d02b69f98dc2811702b451788cd0bd628144b1808b147a20fc1cb89d8907f06ec4b9883f1431284e30b8a12919b258c46681bb12e639bc1cc92f91431233646689d8936f183c28587a9026616b42a548cd9d8a0e3a41fc0df119a26da045ce8f107e25cc0dd89d91c2e3b1c51289c513e6022c4e54ec78bda27344544ec58c2e2862737c42f085a060430c912c9a73144c0ac81291cdd20fe30c883e946f02b40e548cd919a18ca4dbc42b085a185c27c483f830210b421787e50bda20fc477899e935717b469c88a8872f10d451b83e30e2e353c16b82cf135626dc0638dc8871f18bc47c88a7085e10b4762912d072e0e3c2044ec587320e442044eab8f12023a74ac3e30c1e281c23e804921ee11743428dc29c8f391c24e84a1093e394a723ce951c8a12a47234e95895612b48094e8f815a28ba4f8c12513e13a36263801e9d0b029c26a4e6b82c60dda4f8c79b0a510a46827884d20ba0a4422c40ad9cd602b44f84e6b8b5218fc05680811cd537663108dd89ceb1ea40474e6b885210ac7354e7380021792735ce4920163bb47fe4d7da36211e4325800508a91b96372922b2cdd359635a8342971719342664977881a21246fb495785c6150a0d5c14f12ed02b60d58973171635f46b289570c02200c71680ad146e0f041718599081a28ac44f884d1c7b111ca24940d022e1fdca8181909c5b1684512495792ae28f26becd7d12ae38b451e8d650852200c51b82e3081a227c426947b140a111c7fe4d7d8b1a16c47168d7c824f1e6c0934e2d9aca) (ReplayFast.packedGroup 6 0x225e05d8896952b0f7c0c3823d07f6102c4088719038e370c34587b294cf1c646e44a138bd2284a52dc3090ca52926266865d0caa1f2a51bce2b1b85289611e82e904ed284e2f58ce2937301bc00e498b8c5207340e2427583ce017440388051316341c13a8bf905b6073455680b1004e42ac637498b839a079c02e880504ea284c5338aaf2cd223cc4a88a5a8d2b17bc78c92e284eb079c212842304ea054c11e841700ba201440381cd07ae1f9c9a583b90d2a341c6378aad0242262c1848ba705c201fc778952b1c49262e6378aad02421f346468c931e064e0c085808f026e339402080b31d0d1a564c58a491f3d09d60f3805d100e342c0e681e700ba20142128ab1100e09d434a898b8cb231c234ac7232a4e16cc4a98a37137203c47e0427580ba079c40381cd04ea342c5588ce72cd223bc426959318e109d60e6805d03ce28946bf8807100a262c211842507ae2ac434a8af504ea44eca938a370b6656c234ac1cd03ce01744038027152a045c34a819295eb25f4944833e944b20144c58a371393109473c498b956202cc673497988260aea0e6c05d039a20140f349378b4e571a338ce971d3e05bc6fa42678022001409e41cd83ce070468581e7084624dc02e83d7039a370c1338a6f12f228da133c05d0ce2099c23e497982a62892133c0a7175659a498588f2839b079c211841700ba24dc338847d167a061c1eb87e7039a29bc51b80bb0e3e03041338ba907720c246bc88b5003a3e44036934706ed0736338805d08fa079c59e87f72cd2108c6ad833f082e24dc05383d712f207344c58d0d17f62ff24c5c0a7030e1f9c38f82672cd20ee447990791af1073659e8671126e01740f384230fee11f46ad833f039a3244b3441cd839a2bd24bccb31139207346054937884a079a338c1e70ce206640e0805d0c1e1094211898b0fee25e4891922d14de310449b81171989310693889531885262e0f38423084a19c408b81c100ba370c6208a6f131624dc662c5a719892fee5fd88f2998b18cc478884729d62eaa648c8ed2092387a4c5c05d03ce19c421284231b8631040cc81c124e204bc2d98953259a262a620c3f703320f5c11e815304ee4ca46204c4397fa29bcae94ba9ac7a59a4476904917522cc2620c187047a370408586529317079c0a9898b17f925e6173823d12f119c659e80ef0ce226e40788eda97973a2c7d980f51dad2cf60dd81e692a7169c67d41e780ba079c401895293df08344f749539a1a254c65a8bcb03ce01746208ab1167a2ff4171840d11462fee4a88baa967b023c3d4872305c631c420688a1108e0f040908b3d2922029c5fd8cd098830b8c5588cfd136350044d84c2d888e16c42594bfb888e46a25e5cd0d196a254c67382e31b262ac24a9ccb503ce06f41718cf31bda2cc2424c3bd024a10144248952821f043c15b41e783ce342a50fc08f038e0f8438b8dc9008600d48ed41e7943e32d4b3488f9114e079c2064a1f8396072465a881100ba1c646e183e1143e071c6e48bbf860a4b3a50fca1f1a9d270e16789c2975344f46484a25847a522a44bc0c100391a5642688ef14490bfe2d08b250f36049494289f105fe0bec18d87e329221a543e1d209112e1f0a5cbc79b024a4ae25c9c0b50df2096a5adc73b23412a562f785eb15292d2603f817a862701fc36294eb046a0c4c3f1470d8e3e1c3400f4b258f360494ad646f38d821bcc3af4b1b8e764a02566c1171f35287e50f8cb494df29bc5a482db175129be17082d517f5292655782e114b528de51b8b5b05c230fa51bc2d105962ea2506d257291527465299178934717b431890b32569248e42690468ce32e4c9ac426984be09a41dc432d87da37a202ecd0f00ba248c196867117fa0b5c50694fa880f16c4a0f432d867a01744918bfd037a553444f884d27762ac20f3c2d705ba2d2202ec33d1246017420381e708060cb40e181e71562268c1718d0d006a552c63849a3831217ecac592a719fa3104000906118e10cb619e892300ba101c0f3840303860cf402e8407124627440f3832d006a2ac42fd89a318e127461f48c90865b0cb4491440b8fd244420f3c1bd0ce20f0c3da81e7081525de02381f4880f248c2038671146e0b74566897713a128de33883c30817102c506c89d166225de82493e319e519c61f68b30880f248c19e81bd146e2ac46c98ce683cf0b8c686405d92460cf402e81e7177e29240de8d7114dd079e0f393d9113e21345fe93bb179501762038923067a0174524805d03cf33cc1678a171661017662182cf07d606f49ec889f11462134827883910ea2ac42fd89a32c1a26c482e845926ba02a405781190ce233f4620805d01c2214c668405d84962834662897701022e5c36482350466079c02e8ae5902a218a429c0810201101e49184070679022e04588528c93022c324481b8116206a001c08b000520860458820902b022c40a48178116205a40fc08b103d101e2038ce728f6213444f8eed277a2d6a203cbcb14920b3c2038b15142e336a524cb1b07862b94616914d27c5101e16793d9113a228c82488391492388c2034a499492285c54f44078bee2c6c6d195d5080e029c592927115e92f2e0de8ab096370fb41f58ae492470cf45e58cb510120cf45588b1b1245368636187e0963734340df8b1b07a60b9c84a88591662))) (q (ReplayFast.packedGroup 6 0x10940174ecf84fa1a1c13b47858bba1e141dc4ec581be30d274bd46b003d3a461e483c715153a3e17d8121063139e647a93fe9cdf12542478e3e919f17bc4674e518f1256b2016c02d131130667288c191611394606f80e115c13936258803f097138b62e593c09c57058c0ad86429c471ad435484b881a71d8c3b580d31afe09f2605c7ab1815387e285858100e6473a5afc2e3059e0b745af4de987d630d26d9c2cf1869368e0918ce29b3b0b3c5394d938c161de26c8c617097e13e228dc5ef02fe185c9c480b3097e53741c8851b2281354ea068d532a19306606e8c189ac7114c06284ee9a1f3bd42908fac9a1b08f46d94d07808645e2660cca318b2564c5464c5d87860f0455e4a8f99822a3cac98c5c99fb03146ce434783160d1a017c02f2b85190e32180bf003933ee25c84b30cfe1172679c0c70e4613ba66dce331f0e088c7cf4c8d80d64352615c0dd01be30aa619ce911ca203cc76f4b8b9c96393c3a98e4c952b0c3496849a98dc6560a498c16302b6007248dc3031351243e61980df15d524168d38c570f2a314a294c52909dd219e1878657248121961d793b48e1f0c0c1bd46cb8e421c3c00f46439262007210ac7c70f8a45b20d0cff32a1e12da017c3df0c52072431281a11a720854063941b277e35545aa802f03720eac40781e18e46023c877827e805f068410a8d550c52072469c862507be061c0da802f00de246c3b7912e805f18a40e481a11a7208540da80c7005e2a54407402f8c5207240d08d39042a06d406a80c7277e506c267831107be061c125855300c601b421887ed0e46023c408832721de1e843d383330ea227143b9946b22da0b0caf2869125e2120425c858d00462fec97a802f03c2218c43388652296243c48293450c861b2c80a4b3d895213ba48dcd552836031c30683df030e01bc333876f09922cf413f87210e1e007c2378001004b13b401284f091eb0b741658c22842b18a40e48cfb0c4a246c0d08d391716030432a88f5086228dca2680bb003a06640538cf3191a488410a80692969085610a807700f2169c66d8848991b072431281b9075251341ef8c8c99e718a40e486251236068469c8b8b0182195405385a719e523d667d86290392068469c8b8b0176030400e86251236195447a818701aa06d4037806300da161c2c185dd0a2210c474a8a370f4e341c0cc818719fa3644a5a4cfd814e33f2683c3030f8e278267ec7cb19e60e1435495e5096e593a67dc6290392068469c8b8b0182189448d8655014e163431988f9114e33cc6488cdb081933ce31988f310724bd407e8cc519cb01fc5c14cdb9922331616e8c93859e2d8a648ccab01c2308a646c38506712fee69d863297172e2c23e843097f3185c67c4b8b91ea18a45fc85b70392068469c8b8b17f610c2637c7950a4d2fee0e481b5030e1f9c74a8a37152a0c9c3d087a713c2018c03784b50d9a20425fcc1a1086218a451b83331753169c7ed4b8b886218a40e48625123606e41d581a11a7223d41ef8a3721de520259ec0312975246e31481c9034234e40af81b1123610c454ac187152a11f24c3c76f0ca5123696f8987091a3fd254ac12f146e1dbc1938652923702ec5fc48f58c52068409f880e834318a448d86290342203a32ac3ff1ac5170609285c087cf543c8ed8546834306842c686550c5207240c386250fce183c51b9227155e4c1c54a874f0b6e3a541f383df10221fdc47a81a3014e02ec26691470ac6007c4b184b50eea01e4161884891eb0f7c0cc813d008e2cf413f83ab0371212682b86328cab18a40e481a107ce183c3f3862507be061c28593a10b5a179451b853f0f3e068c05d84cd0caa0904424801d0e5a0454184960e909318a40e4862507be061c47a858b2392464c42448f580d201bca26838129690f9e30787e707be061c0b0815902be06c42b38bfb1716001c266865d061e51aa0d0c60f0fce18a40e4862507be061c5d481a3017603042008a371022068454a9227070e476c26685e5228e144c3d98b8b12c60f9c2c395551093513403194b487cf0e1c2d38a130c4a47ec238806900de57940dc95db17060f9c42441a181760304200860f0fce18941ef81870a1656cc6f187a50f3e31bc0d086b5003e1f2c1ff823d05d223d4a354ba98c1e18a40e483df030e06645d48a371022299c63782670b4e2cf41c389191d9531be3f386250a1656cc6f1879f0bca1ad43e58021289a132cb534849881a229445d840f18d233bc4248cc69753066431481c902c205640af81af18de2e2c5d483810b4e3b2a638c72d0bc931be31481c90362057c0ac816117f7061c9d0876f17f6194a59ec2672b022cf248dc91b101d310e9918a0298171144b3a4b5582be06bc20089318ede24c248dd41b018e18340e486250e46023c60582671886204450f8b5518de16dc27885db123613ba5aad307244e555402d944d16aa42ba637c6251666161488594749887506c0e48c0b0e46031c0ac8c41a21613ba605c08f0fce506c3068625030e142c9d0853f0bca1324263840101a2008423a8de297f748cc51b4bf9818210025d5c7f729152ea60608ba7807611f25c5c13d003a02ec23e4b3da16e04f257ac30906e12abe00b851324b52a5611e83ff0c4a061c3f3860f146e2a543299233061a005c28987b317161792556c7b51201) (q (ReplayFast.packedGroup 6 0x11f20fbc1f7008e010c23e4ba780722e9a065c23d01953ad62d691ce9247413c49144d389a6008a756c03f08b939ae7e28fcb010d248e94589229c1746042c54d07912e066496846d192c61b425f0c23d041a3e041ac4b55889612d253cd199262d25662198a28903f1f143e38b548ffb406c2c3478591ce1b4a269cf9709a51ace7568ec304423ad2269cf7b04423ed2112c0d901ae207a065c20b09a625641dc402f819600bc11282e7047a18a40aa93c707ee0f4c13c89fb018a108c70581c501ce06bc8dc851d1c4244eca5a40cb805e08941738dab047a0f4c1fb80cb081618a421181530d661ff4766878505664dc47b047858c5200bc11280cb05ce36ac11e83d307ee102c3fe87850d66071421186510ec627ec0cc91731c32058ca5a47fd87ee0b9c1e984db22ba2f841058fbc8f0b18a40178225019636ac11e83d307ee102c35981c50846202c3f3860f00161e143fb870d041a034c32889a90d4e159c8c14785805e18a411e83d307ee102c35981c510161f9c005865306120b9c21189fb26e239ac0cc917306d23864a5a400b85ce4574105800a8d67108c0dd944d02c21bc406984332029034e1069022819700bc11282e707ee08f421181530196034c187c4db26e23b347b040d38196089401782e70846054c6d5823d07a618a406986b31d9a4454187864f21361d8c0fa82788d6718a401782251b56034c06581c508464574add87850ec627ec0cc86b28f0b45741738dab01a656ec0a983f707a6426c9228be10d67468ca5a40cb805e0f4c11282e71b5608f41fb842302a61e1431486250376032c26d865101ce06bc3598a790ffa45e253cc0e71ec21ff600488668de30b9c11e83d31a0d1ace1fb823d07a6194c1dc880b0fd246e438a94c31446162a065c02f037618941e9822505ce36ac11e83f70846054c3c28629019626a406983b10bca1acc3b18d068d67202c84d87fd1e09034e1fb823d0ca63c743a1880a819700bc0dd862507a608941738dab047a0fdc21181530f0a18a48ae81b90d66056478e83b1061e48cc327909b100a1d8c3b389fb04f2010c06580d30b5a460a069c02f044a457435982e707a608f43b18279295227ec02180a7100a57cc3b386251b560fdc06984551f8612342c68a790de13c761fb823d07a6486c1dc87450ec646e2735c4231e3a071444b820b1cd53c76a26816105660dda782c30f2ada27ea0aac71b02a9134e185820d09a53a5e105915c97531e6c5934acb81c22b2a5aac3571d2d2b262f79272847f2edc53094d71729089611280ef005e06ec87a842321b23bacac0823f0b4e52d409c85ad1fb5239e23786a90b0d09062e491de844b00bc2128423048208fc8148ba9095e089212ec11729d509060178241100a105c21184250b4e18cc478884704ba18940dc81411f3e3b2407b817a84bb21fc12e4241805e40e412084250846105c4738fcd05c23e7a473c6250372200436dcf9f0bcf3b2407a8e7e848340e401784170846109411f86290482382c80085e7038a506c40586118e46023c916827a8bcf133ca66848107a6092c0dd81b916aa346c01e803f2a1a3c1413b897d12d5090681c8079005e18a412080a710023c740dd85a71092409458f82d116ae037c56042418482179c2d3825d84ba2d8a2f3c5eb0bce2b22120c629269640e40178417084a08fc1e98625037606e48f688e7000e00f401f82770db6090426690450b5a18442b35045884a2f2a821c4b9096619fc8a84f0f876a09da76fcb172ce23212112c8852276019c7cf8fdd044a3e1a473c801239a47b231dc51106a114c65db928314c108fe314904301de189401790f508460624048800107a6169c11f8fdb296a16dc31d91e10a621504047874f81424b7211fc02f208603bc76f80910c52189487a842303763bacac08001101652d409b823f11ce3c3a11fceeb005e03bcac081390a1618a431285a707f206241e9823f1206181462192390e9e1abc98c423f9dd6560409c813701de06248bc94371fb651ac1dc823f0a61410e0489038a07b211ca7550399dbe00bc21190299d923e7c07b8e32a04b18cc97980fca0471f1c1bb501b8a221f2a308c7fd0c214056386880aa01f142c7e58fc5011140060aa92a29ff733b4ac98c789fbf1ad48e44fcd963e3b227e5c03f007615227e2c06500d24a1a547c7c5003d2586288896094f329e44268a8e94f3413c426938b14f1382e0628e0a9f8753943c285809f7b51340e28fa5912e3e0e0cc8dcd82b63732705c0bf018e382a5e5c5a7179525863e289609efb46dc6bf8f829ea3161c28890928197184406591772189341e4fd8d0704f127de4fb8f511efa08847de4ec59f4a03747624fa5964603845764f9b802e0024ac08e16847f08fc266427daa8a09f27c5ce491d1603e47d94f83aade0592687cd0f1f853e063f486cb14513de62588f79097121a64348f889ef300fcb1c4f6580463f741108f869ec30b9c11e83d3251e27ea7afc4590fde2a6c37a8aba9e0b008c9b78f049eaf192c8714f538bbe1e127a4c1af03893d168bd8f4520461d5c8144f458eaa1d648124f1d838a105ca714e21831643c2705c1c5082e385a6e2c07f1b892c660708b1884bb2b5430c825d199537167068e211b8a382a783c323033252d2781cf091c9205bc79a4ef59c4e38741128e4a9dbf) (ReplayFast.packedGroup 6 0x53ac08b817b1b8e05043c4959d090914c605989a4862717ac6cc85950c2a18b44788827108e23cc43a883911de21343148d9f00fe14c455d8a7f05c20c4a298c0b32b26040c1708c76851b0edc11fc8050bd636642ca86150c5a23c442388ef109a23b4446828d0a622a040a78b49047d14c69c494d707120e2c1498c98851b36642f585950c2a18b4477884d1ff60bb41e9837d1f2e0c0c146853121530b2c7cf4ffb9ff62af44d58a7e9ff7535c7fd50a3812e09d284bc5952ab9422e59c905f189141e63c48a38a0ef1f045835075829e052c583506f961e308c65a905f87e642827e1c3e91909395e2ce8434872b0fb458b4097805e0e5404b88c717d5366e1f693f6970f01fc16a8bfa872b0e5404b8ca294cb0f042f7861907da366c330493f9ede313a1cac097072a00bc675966911e62fac4a88b94922b045c28dc7a91b8d109e2138632872b0e54017809717d624fc2d385ed0c6623bc42692e313010e56017809717d624fc58b85a70bda0f3430c8edf0c6610a497d88ef19c62a6c82792d52c9a318c3c48e5685b31be416c8394812f025c01788c71a9e064e16e8b50812f146c0c98097099706ec2334193832602d46ab85a713ce29820c9c915005e025c31284cb07fe17ac0fc8a6b0cb259a45e788ef11e623c44268839108e25fc0c98bf7022e2e1c28586070f52152c6fb85ad17c528ce0c4944d02c2251629582ad1b7124561db851b8a3600bc04b81bb17be169c05a89e717051a761e282fb024a556a28dc51b005e201434e451b805e245430b851a922b17ac31888ef109a58b44d193a91579206e4d4906f09991cf630b8caa8a37146c5f9469d951a169c7e1451b954a251467c4395877e41d41ca851a812f59a4532802f0bd623bc44c809715be2ce405a86f920ed025e532802f012e132a0a3c8f1104e23cc48f928d0d8a1bac51040978bd60a0c04b88f3107223bc44c8147016a4d8c37c92b11739051e479883917e6037c00d8b50812f1864479883911de226447690bd209217ac67b8a33180a12fc9f180df2502364405a8395035203f434e84d9012e051c0a1807d0e7a245440d4a65acd218a40e4905f11de413c4028a64a0ef4ac45914a65805e299282fc62920be0722839c3fb22cd417e402904107aa23b48248619227a00bc2d3907720e6108c82f908b20f1423648c951ca1170c0c478884711da412406f81a902821214ae4811729d62edc44d8b50a0f333e44d18bf2a0ef32644d18bd0a0e7108c82f9063860653f282fc8ef209e169c2f5906320be301c67c83c5016a1864479883911de226444388ed209217ac97c80df25620e4c97a81a901fa093c0b78314a0e3083c15d506f848a0ae2510ca211b85419e01880ca938f1f9c0c383e307f60c0c1dc82432436183c106820b0ef2075476186670e22271a831d05f18f1366e1e08d9b2671417e95a88a9179d415e7b793a9179d3e5e1be815281d31cec16380e89e0b0d1c00e498183762a6a331d38b2752301a28dd3a9016e53b2265c51b1852132c28d8981139a06ec66e8663162d27362f78a9a928f27344a34e578266371a5f8c16109092606265851b12e62c5c0dd898095b70f3421449818a3600bc66e8beb03b62a6a49fc80519d9146e49f802f0a36312c5e2889b1869146e49f84cb0a36169c0dd802f0c6623bc82788ed209226043748a6596764ad456f49818bd625cc56d92d31641146e5f89041005e033c49f85a7005e18cc47690bd1302035487a8a651b22146c22f8de2930300bc72b81f91301395e7828e8a97e316348208625005e395c265451b91e620e44778899109a23b47cb8a6b0a362fda532c8f3107223bc4268f0501fe0b145f894d714c9395e0679057084a395a82bc63311e620e4477884d07f243d482b81f91cce2e1c7cb94dd14d5415e78284231cfd395e82b81f901c2395a82bcf051cf60b145f94e8f8c2e2c8a440cb3b11522bea0c2c18511010a3631988ef14ea0a3484183d1181d0a368278c4b14ea4ad496a8bc51246303a145ce8f051a3afc1458eb88dcf1b9c26641ed8f5604d40f6505395024ea45e85047825a04d400e4fb985b61be405a924c9f3316746774d578b4e355a782c0b3016a299249fc02f0bd6132c4028f990b4e18cc476904901de03c47828ec51db624fc2128bc505b63afa7ccc4cb100a00bc0dd80cf01e23e648238c489f3310948258fb91cf63e6405a8c04a0970b141688c049e0b3c146245047986a29d48b48bc49f331cec55291d317e51b9e37383b8927f1cec49f8b229e0b2ce43748cf69d1f3ee47cc82891db52e4e16d8b9293bb0f744ee4d9b8bde366a117c423045d17362ed85cc9a7f34fc9c04d35859e3c124f8c3c71d1d21961ec88648b1f163c69a47878b4227c2352c6a50f0d316e1d78c5a8a570fd4295504586ca56ea748c3bd1d21299e1f08a669b3300bc13a415385ce054a61ec3ad1b3126161e08c3c845f109411745cd8b9a2612178c59505e1260e1da8982a07328a49f050238c3a42a280dc3e10e3215027e6c59d0bd23f3280ac3c307822a62800c3eb18513f361de86609f97208445f4c7b829231ea7e1c63311de213465193a917bd3ef62d396669f2f02d41628f7e9ef7048c6294f1d99d6251c6764f0585a20b145ed44cb805e2ee46a785a719222f7cae68ca2848f132c1234ec38cce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c5c0dd8a9b1ebe41747b78789022e371c63147b987a617b449d88ef209e23b4824859502964e4482f95f5071230a406a87f505ce1bac84a8a2900162a6a330c595086909cea9387a90dc20cec13990e48857181c146c7a92425089e21290dc80ab004c1138055012e339c2ca85bb0b7219840dd8ca3085632140a787c10abe23844538893051910ae009822700aa284c33081bb1946025c67389f318c610ac379c8a5117649e2330c013044e01542f68ced1426025c67385950b762c5c0a586930cc23212349c3f10f82237a330cce70526318c6af86608cc71af43b68a20885b1c9c13d4055812e004c673893b11f2229c02a8ca3277a2e52215d65b081a40042158fc280ab201402a442b89860b5c5f5405580aa004c6518ced002610ac63182270376025c0098ce7127623bc82785950c2a2c5c76f90a106060df41c484290fe650ec671442b812e004c4d58ce685a7169c2154227802627340098a9b012e004c113842d0fce0f045328ce7127623bc47c884d10f2229c81d8f6f291a045c58b8c631b4632141ee952729aa1ea418193c50dd62fac1a0823703ba095c1698b94885b2a6c80a8a6519ce185449d88ef11f2213482788a72c1a3dbc6768b1718c6568ca468c850606029c216840d20020b0c12880cb17d5089e00982270bde57cc4028a82844f004c85182270cc3201465142278cc2328c1138a9a869f090c00e4227927623c4413884711de413c42688ed111a1654676905d08b2045c3c48dc7190a053c3e0817b069e1f841138b948cc3198449d88ef109a201449f8a828cc324ec477884d0cc23dbc6314661953226ac53d462d877a10122f5c1212a9d158633381a289870ba41fe83df031208f426145318cca1952291c8f9114e553228dc3d9278911de1f5965a88cb001c00280c11d8510c61be91288717108c0a9430587124e22149c30302662774938428d87d237c4a46425986721034a4682d717a1079612190728027004c04b840303ce49e447c88a703ca4ef420682d716a1079600980970806079c93c88f9114e4ef42ca81e504b20a341499131060a10d45da4293a4f223e445393bd16da45545ba428d8806079c93c88f9114e23b444685eb2ca2165430a840d0cc20b3c1c582931829096600980970806079c93c88f9114e4ef4477904f0b2a17ac81181e5086217ac56a8435176a0a3412c86eb2b462eda218c013012e100c0f3927911f2229c9de8c9308190ce61df83bd179d096638c828c81970f6411e932d1ab9017e25e912c80ab100c218401380aa119c2f5809700aa079c2ca93090c5a23cc41c801317be4d8c5c1401384b21f9c2f5809700aa079c2ca93090c5a23c441388ef0056213431483e10e32004ca6a8cb30b66140c02f81871b861e243d387a11472149c2918c7d022e10ec181906108fa326c83780c101760ff49e2866513c246cc1318b830d9a27dc19c88f508ee246c49b405f951a580c4bf40138e321d442f58595261218b44788827108e23cc41c88ef0056226442688ed217a41246608c591b861e2451c95990fbe1f8c63e87bd0f72032c6558c91097e39e40098d9100be05e408b89291d0a11f2065c3df1b9202ec1748a29047a09e41fd828d01962c3c23282b689870a3420587150866104ca5644c19c4204f2146c2e9047a0ff41ef81871b9209e451480bb01960ee415b80e71369096602a843083cb570c02ac055037613042f5809700aa07342ca86150c5a23c442388f31072079412c85eb0b2a185431688ef10f22ed456a828d16a1130602a81bb012e01540e681e5100a16542f586150c5a23cc41c88f1108e09645db88c516a10a367dc90a084b34d8c03f8adf047f052c0bd41e5812e01542f581e5047e09640dd84c10399096604b851b039908fe0f2809700aa073414685eb0c2a165431788f1108e23cc48f8313047e325c0a3928d0dea326211fc097039a18542ca862f0c523e5c0dd908b028e202a0f2c09700aa073414685eb0c2a1654317823f04b207940dd84c18b2a14c20f2c7e70376073414685eb0b2a1854317823f0c2a165431788ed20922b540f284c284b317ac12c423f91e2211c477904f00fe08fc0a3817b0376052c59c428d8bd60a34260851b037616542f5853195aa59c45ba451b9f2e06ec261cb6320be2b52260c28d05da18542ca862f11e2211c03f831302f606ec0a58b0706fa3e5c8548aec8627053c5a4428d900a09662ca86150c5e23bc82788f1108e08fc5b689ab176d07960f291ca847f01fc0dd817b029622020f2c0d50015015604b823f03f217ac189828d0622146c55d8ab112be29ac16d86150b2a24ec37c89e71092493c47688ef11e601f403d88dd10f2226448f82592562136426b86f30ebe079426084c30d26218c8a58817102a01543dc81450ac1146e6ab8bfd180a18546709525159223b44778c0717ee223442687a9271253741c4838b022e0a4c6e39052851b18a41468ab114d616544f38d9e862707e428d8ab114d618544d183128a373c6440286628627201455e428d8bd63c6482b423f847e17ac6cc85950c2a18b4478884711e620e4477884d11da2234146831314c24e241c4838b05262dd2189c07f02f6053c5408531192d0a36146823f0bd636642ca86150c5a23c4413884711de213404b8313134a2984a6e8123022e146c5d249a580fe) (ReplayFast.packedGroup 6 0x18a42318e751015118e477802b07a229d42f7846306060df49418c3b18963aac7d3446391da237430a8c3b08c6305219ec1bb0c6623bc4268a7526062f12176c02d0252303c02a8805189617b431488050b360cf40dd893b11de18ac38d82ed200629d2315c5950c2a29d49808bc48b3706ec0178a75178a4bf461a4129805a04a461144fd90a6094481244978cae5442041c5ad112100b601681290b3613f46cc8615005e125c63b8a7f0b4e0b4402a96690bde23b447790bd005618ac04787230f123e9c636808318d118aeb3488ef109a01542d38a7f0c2a18a463c86930c5624f482e89d92715125e27e8d99005e18a402a8c5914fe20146708c7911de4a9c24b8c6c8ff3169c4a3459b805a166c380cbcf14fe4bf4634469398f229fc4858c6c8b3700b409484fd8376316214ac08d22e24aba030c73b0c2e166c4c488ed11e621f485e891f163613fc9278295143a1d7427e80610d821b0c34984c50ff222e41f7890d16b61c0234ac6cf285d153e39d82c7249d125e302884d209e41749c5845926ba045c05387890dd613c414bc5db052d118e281838d829e1f042af4313826a44a214bc6051396153a139c0e109f9020e07080830e7627f427e405f8f564464064402d805a04a402f418381c234ec932405f830606ec2d3805f1549076e39d8caa8307169c64882731705020e07092f480bf03841398a60805b04a40418055005a076c2f7840f11de00ac1ee862900be20142df81e117be1e246598fa71b31017e2d380f10bde103c477802b11da42f443e80e103b6182c3f38617031218a402f8183005e366404785b30f121e8414b84fd1dc212f4ac081b7298d0a5e39d8fa71a05060e07081db0c2e30148258bf70e76233c1c68389052d017e3d49527011e1bac602904b0e76493a016c055076e17bc20788f1108e23cc41c88ef03b618a40168d990b2a203c02f831319b2060c682812329d62eda0c1c71b287a029c0c18f7e86270384429818385962eda02fc2ed0e36400a016c5ef081e23cc45688ef209e213430b817f031218a460389a70fca0f3c016938b20ba1fd43f985a717ee029c05780a9022e046437587890f1650f4a90800117c610e424b846108c60cf4410862517ce060c02f408380aa04a40418cab100a33e434a859506251a564028cf90c52366419e8bf32606213447785a3198e354c9538cee86270f4430a8ce1260223bc4788bf3108e0bb4491837d19120c4c5ce408399ee020c67c899f0d2a2fca4cfcd99011e1e243d48cef02460bc2041c3cf276e242c5f98cef1b3218542ca8ce11af618ac47788f30dd61e2442688ad2716417405381172a4210e42238b9d0106331a0f0c3dd03c1164e3058592911f2ff43e08bd090cb185c55245938f52549c2858351217d11960ab850e8253223c0948c0e83c31ea42df88108253223c232812903c1119644781e11b3218542c9966308ca0f0c214899f11f2229c9de8055277e2d62232cd4f05ba2d820f0c8c7178904a620186291022598c017862929aa16cc02a860f20361e9c3d094d50e3211941ee87e70312031ca0d81290c2221940f0877307561dbc59792f113c211cc25c90d9295d31be01c919c911f0b3c6a74289957a22ac5524287957a4c0c60342858302052414281a705120a1c4474c6183ae2bfa5e1c88725810e7e17d83ef073d2dce375945e95ff13bc88784511d192bde56e8e4895cb0e8c7ad4add9cde2292564c04908a92a0e039816694f738e4780816f1e491e1656e878515ed299608491629477571c51d8ee502e637f252dc005026d078e57281e292a716644a94a218aaa156c0bc48c58e3e1e946e148178c0e231216fc81705bd284e09185f52981277601085be8dbb0e8c36e433b82420cec0bc49cd96d20bec5b949b586fa0c0cb0286d326a21aa432f49a592c645424d1d4bd188d260625a85b4867717ac19d884292bf108c778493f8f52503249bc245213d13ce29984f28f0b077c56747378b2e3682399c71d1b251916322837a83ef0f8c30792bb03ed19261d783070e9516463fb887a83a71e1436b41d18e6e1ccc32441278a061644093409383a2074c04949298a0631ba48dc5ab250d24561e78bc291c33b3488b4849909246c205bc5f90df202dc9d4925f2561237e1818340918b0f842a0952729150c96192948a91770f8438f867d0a8122967ff90190922392a449c38720e60e12424ca3f1091220611e83fb14b52126358882fa1a60aea40bc6c51e951ee625d86ab09651afe23784b68d271afc361846a8cc34e840689297003917ae2f58f6e867716ec41742cd829e052c57f427380fe0b2c5fd41fb83f629ec0928a9283f704840918c6080ab004c04b8ce703f6328c02a866119d507ee04b801319ce07ec642814f0b2a09cc54d81bb190a025c6738b171dbe16ec3494273812e004c67381fb190a053c2ca881719c107ee04b801300aa1ee40fd8b171302004c04b80550f7207ec58b818907ae1f9c1fa8ce70b2a33ac31485ef19c223bc426802b1ede318c1be8303278a09cc6718da3273641b45f587891f2e0cec2d98c29172a097c1668fa083f7339c0fd8a9b0b2a33ac31981471729205e478884716922e520fdc5ef19c242844778389109a07ec7b7819519c6245463147b9812e004c673805519da17b449d88ef109a413c78e8beb0f72)) (q (ReplayFast.packedGroup 6 0x18a404b85cfaa2a35541ed803507fe06ec40785bf0f4e1e8420982bd05760ebc39889c7041e0e1433394ee8b931d0c3b18d93101d0c9e01785530c52072c2d38423064d163e6aa89988aa3245c15d442b8aca163c15d42618312098204bc0550c52025c408428da9420a343aa875720550a3681887592059025e21180970622089c314828d0856143c28e8453026a1814017855310161ea414b911909d910ae211802f0aa618a42d383278b663f6a146c1af012d0656804855b1e59025e211809707a20c4411383ff0c52054c40584250856549c5388648821f21342e74097884600bc2a98311044e0ffc3148153012e06e440585c9032a0c4411383ff012e06e42eb85d5084a00bc2a985a70c5216cc3e690211e6a043c2ad88492015025e188822702a60f4404b83030376055c53490ff160220642779163233e44a204bc311044e00bc2a9842502a60f441ff81bb012d0656181918f090a484c1069120821f10940dd862910160c44113815307a20ffc0878195010e084c70c83af29dd065621281bb0c520c441138153005e154c2d385b307fe06541d78f6b2c5237ea0cac4250376054c1e883ff03120ee412180c91bf5043e002844b1ed60ebc2c890ff215d025e6d68a69075e043a017c28d0aa2224404b81950622089c01780e501ce04b41468091035e143c211851d026a52d2017c097032a18141468551100a0c44113802f07a206ec31282eb07fe0624a718423064e05040008be70992385c09a82c708a642fc2c687ab0f46104c93483af0c6623c442388ef1692213453085cfa6064a0c5a744a988464abc11791f3233e12d20cac311044e0a342a88097005e18ac0dd85a7100a18a40ca84a90b6e35da254c5cf1aee039c175865b0eda1b3425484af09de4904a04932e8cb7039c175859b8846221489d919f0d7e166a2e7c80507a20c0c1be8bf102c228cc06987c52b92173c2f081d70cea13c2315c311044e0a3401783d10376154417583ff29c65134211815f1ed60ebc53490ff211a0c8a2a8d0a30aa209d22cdc423084a336a096c5ad2a1a0b1c0964593884a4aba193c50b07fe538c0ac815f0c4a06242d68327281a0b1c605921b0f46007c32d8696832b18cc477884d155206522a8c3b7051a169c6bb81890c4a0c44113828d1b32154407280e70b2618a42cd85b68b271f9c8238592825b04b400e459b8b1a0c44113828d1b32154407387e7146606ec49f863311de213421184250b3618ac257953319b518ae2cd88852276467c31586bfa3e612d22a8c7e70622089c1ff94e302be28cc1e881bb0c52108c21285510d7e0c441138f6b075e10ac53490ff17951afea71860b0fce18940c485670b6e13242c981351c2d154621284230622089c1ff94e302be1f9c51983d103761ff42a886be8ffb0ffca71815f0c161f9c0c485710ace132470b844b1ed615441d7908d09691546847855105751afe49f860b1ed60ebc1229213211a29a40ea844b0d7d1fe63fe85828c574abc2cdc97b032b29840ca812317490656530819507962d422c7c2b721364264358873085db0e14a77428d8622089c31481e7012e0a340e542c78a16548a146c3ff1a72355428e95151c2d089e03082ed067a00b4113859507e64bdc9c8422780aa18a42c7859b051a0df41818227100a163c1e882c710ae24ec59d88ef2506293a146c0550b1e18a42cd855302d22c1c3158ade844f163c02a86290b36089c2c780550c520a3440542c786fa418a146c37d0606181414642278c522ce4405858f0aa605a402a8e75160e2b7c163814f044d18ae0a782c5044d166e9df81c48b1f01542ca858f100a18ac49d88ef00562cec30a890d165210a449483cd022e506c56f458f8c52163c3f6880a8b1f01542c787f91276293c59d88ef109a00ac594939b1f4e3aac56f458f80aa2ca459d859b0b1e23cc59c8adf1247254456a4891900a0172009c4cf00250186016806113150a1e82e8b4e80c30184176833d005a248c19e8891012e2014017861928ba2164824884d11da25cc2f685a319b20a1c099950c91230cf4402889112e5248e1db8629038a04fc30c89730b7a17a46818cef0e762eea193d50d064e5032074cb3915be03a459148cf96461cec59c406185da0cf401688cf00c12436b298a4e919f0cf401688ce92170974a7748cf812e201459d802f15be0f342f68e8f0b4e18bc47788f3209e20e4b2684290f122ca4a068ec516260b144294061a08201841db48b9884a3e7a030c02f15be04fc3f68b2316722ca476282c700c122462f685e91a0921f604c801c90af17b42f78a4c8ff317bc2f48a468c5717b42f48b268c231654308433d867a303a308c6112a710cf6016833d05d9184642b9264867b18a40e2833d15da18444df88ed209218ac6cc86939d8a472a315c611137e23bc82786190c560c0c1be85ed178a0f34b2684290f1245fc61d462b8c22169c2f69671182918464028c4a867b0154820833d0c2236649df941b0b4e185431581170c5e23bc478802b108e425c575892915c518463088619178a3124b438c4a8c5717b42f48c388c232bac57487f915ad0cf631481c5067a166ea0d80c7084a1842231c1f3067d0cf62d3863311e62f14624895116c50bb601690908253099413184ee805b00b4607812905da00b402a85a7067a06ec2d386331b32) (q (ReplayFast.packedGroup 6 0x56623b4cc2307de31f23acd65b20b64b52029c719102d00a6014805284e7185c139438d8b320e3202bc3fb00ad1d361e889b4864b0ebc192462b85d218aa3a4c5f51f4d1cce2c68adc84d300c413447258b4e33222c8c3ed0b211b660c588808d7f062468646a5867a3032113c311044d018618880608d2f181c71e46959b8204ea32dc35d103d19260c58aae802b185400a462b874e30f2305c2fb2b22510a2ebc9670045173e4678aec8b97172cae882512d15172e7bb89df1f7d17261e281df2581166e517938681d303a4576459187e6308a2c7d13f09de1fdcb3c45518d6a23f2286cf171f66155c7d744eb9e7a40842ab9010895333bc61d8cb30e4a340a231c64b0d2910ae5fb92fd19dd10a61f58a7488371cc42b5438ba5f6293a1a7c9b703450cde8f992410d5a12e219ac06b2a090c9e30c8e8e83cb06340f242af866a106a017c7690581006600c8629039200bc188838b044d00be0178054852f18a4466425d87f6082c387420f841a1c3a017c20f0b4e13ac1578327005e0c0c1be94fd0bda186431788f1108e23bc827825d17ee10a41c492f917e509761be83031aaa0f441e6926d29de09745d2402f855e17b419386190c5e23bc82788ed209213ac306802f0622089c17580190c520cdc9388133014e0d3c0e681692142472c287838901aa26dc3fa87f30dd61e2414b8d6f0b6a152c2a6850d08a2104c254434face254346448c8101be020481243378bda59c430c8c8b15b62f42193c32709d6006456f801924e2029c4f38ad4864f0abc00c8adf079a2ca47478428855f169c01782af09d60c9c319837d0606355440283d111e2211c4858bb6864f20142d38c9907e24be467c42af803200bc4028b3a841f18a400c81c8805f00bc02a4201a3e652a435b858680a7014c10f874d040107c6325864d0e65075631a8744805f00bc3148019038a07241e884231016355409987a914e2118a017c0190c5207242128311044e00bc31481f1269614ac121830307ee0f4490d8019038a3554405860b06fa0c9ca77820f055e154440e402f884a108c314832704ea1f3400c81690b4e16cc188822707ee0f440e28d55055e00bc21589f5066e0754aed43378622089c15d82b700ee423c84c83af2a3a07cca12811713ee1e241788ba4864f109419384eb055f0c44113862903e2061c6aa8019222a0cdc2d382ae866f0fdc1e8837d294e0d3c83942af9aaa239400c82af2806192c35681f3045e163a157cd5511ca061c314880b0c1607c4188822707ee0f4400c8423055e0ae41d78591242653bc36c83370b1e57944348b3d0dad163eb22863311da4124b2a8ad4855f0abc84783b9255e0be431988ed15aa55445ba420f8b2253bc3bc820f0ccd13ae00c9040864f18a44058311044e0fdc1e883270d8e1c74324842310f50c9e314880b03e20c4411383f707a200643d387a1064e0c0c1be81c52696545436c88e31d86058c0694327884618a440587a10f4e1fdc188822707ee00640e28d55064e00bc25490931e0e024403494ab0b0e0ebc25586d909dd12a693482bb041e1cc2193c62910161e9c00c8311044e0fdc0e28d5503e605049d1897d022e169c31994f711e10bb672a8e090ab63912120c5cb253908c68a9951e83db0b5c5a641e1807a57aa0b5c2bb056e1a9c398410f80e2490205ec34f1ed5006600c8054812f091415e405f9e6a156c805404d8e8641c2017cf6b075e090c36c8748803318a40b580970622089c00c82eb021d00660b5801913e618a40e5816b003211944f98303012e0c441138035005e154c1ff81890c520f44211921b255a423405e85b500be111c0d7851d128a04d487f8031009902f61e883030622089c05e80010a56090c00e813508a643fc4a1405f860616d402f94ef003a132498a876329cd017e18181ed16021e8c00f820d00bd043e0f0880e817b111c9828c9f2be2250a00cc16b012e0c4411383ff0c5200640dd92710b9e1f441c280bd01ce316c2c740198c52072c0b586050a32025c1888227006a00bc2a983ff07a2108c3e693dd0f9e090407381af0a3a04d422981ed003243342ed84eb0eda441a00cc5530c5216d400c876d046100662a986290b6a0c4411384130f9a20143ba86eb03ae043c2b284b5227612042cd802300323fd4802855b1e55043e2c685530f9a108c1e886150d760ae425283af0952509443f87890c5e23bc82787ef021e2af2120c7cd0f9e108c18882270c5209042da910707a21d9c93482bb075e09143569605003d0906302844700be15940ea84b50eda1b3c118c6cd141d0756033913b1ed624644be405f85760adc3b184130486017ca1e416b812e0c4411383ff0c5205ac07280e703aa0bac14e87d10b1e072a0eac311044e05ac07380e5005e154c314809707fe06240d7832707b635540dd89db0fa2486c4cc85c9055a0754387880f0e2e16fc6b4877483ab0c44113816b01ce03941938d550376025c1ed89db0cce00d4176416b864e00bc2d38311044e025c31485d70ee21dac17595151aaa0f6c2a985b3006a0ffc141816b0372203c95182410b7e3584056919f03aa1204118838512de0d1449686fd1dae40748058f9509ee1a92118c1990db225f411889da82d71dac3b982eb006a19941c2880f0f9a16fc6b087a703aa07cca44816b28a258da2ebc311044e) (ReplayFast.packedGroup 6 0x50e00c825882030f8c4ee40e99b9a0d3a06dd50d2852503206bc08109f9020e04180d7037617b419382d281af020c65588ab012b274c477408380a2020c00980550f6a201460385a703762cec67c80df170e2eda041c05100aa32fc2d383e30b7e1e2400987b517be18cc4778887010631f42e48b828107014402a8cbf0b4e0f8c31988f1104e198c00c80130f6a07dc5ef86290392020c0e6944d01aa2e1c5c1408380aa16fc3c480190026022c6598a710f3e104c6b08021041a2e0c1c38f6480a3119c1db81bb002601540158051180a2ce42d3863311e620e45da807f05aa040467b4051837601442d380832cd101462d3863300260154015814716a226340288b9c8107051c56a406196922e72016c3df047a506c06382e704ee3b3c4bb402b818e2ab439189fa802b215c00a9371041608340038a251d9e3f42012c23d07f6102c209801585d208f41fd840b10ae0834833843304f1004e009801503760094009c013002a00b453a8095186900960098c23004a36645dc8d4e804b119c02a8013002a00b461183bd24f223bc47c8887114e596c206839305862ee44e295a72835004e00a802d00aa004c3f685c1079200944d58d9900ba00ac03093211aa6213447785a31156331a030c5ed0fda01541448aa514d623bc47980e1058a413c41c88530fe6380c548402b88562aaa012c015037600540168013079200ac03081cd1b322ee401285ed00aa32ac455818311de020c64d4061802a00b44d58012805700540168013079217042f68cb300c233ba012c3eb0eb1004e00a802d002606ec01288050055009600a8013037600b4012802b8cb22af2012c015002600940dd802d0fce00acb348055031223b447790bd109a4c8455d8865154a2ac407086250e6e2f9a015c0550c2a22dc2ca8abb154a18cc16880e10e7623b497a924f217a029c375893c804b004c00a802d0376035c6cc8025100a2af460392fd19f1009600a802d002606ec012802b081e3e64319402b91da23bc85e884d00564c842e28abb154a1cec139402b80f60094426802b26422aacb008d3281af22dc1588aaa80270054016801308ce035c0a180db01d20fac4cd8abc8287035c00a802d116e2a34167965e81af119c0098015005a035c0748143197d03a66cc8bb900aa00540f3802d03b2169c31988f311f220e445384771922214c64d40d788ce004c00a802d01ae03a465f40d7802a00b406b80e98de611da06bc0550e2e1654648927911e623c441c884701ae2ee497a8853014e50f464d40d7a83628f408b94911935004e3148013039501ee09281211555004e00a802d00f6004c5fc80d68027004c02a8015005a0f8c38b85bf0b4e1e240748125011636645dc81d1077a11dc416889f114224bc46d8887108e0bfa0e8c5e900aa1cf46558989119e23bc053802b0a5103a60a18cb281170494178407b80f632fc6828e571a2901ee00a802d062212a407885e90b3a01ec6cc81f705e6022c65e8cf7077a0182045cd350c6623cc47c8839114e11dc5ef8cab03b6153c7bf82531ea901ee09280550a060bc4755859500f617a465984351a0501ee2ca8d35127623bc47988f111f221e4015891f108e229c23b8cb3197a2f7c09282f10a4a08e41e287890f2201ec6e186eb0476095c3ad87350e7205e40a2808a81b700540168a8d0e7a4e9206bccbf1a0a0fac7e640618c2e0fac6124015802a01845764015a08201841138afb00aa005459d85ed0b820f2459480d715be0b144d581cd164622ac0c188ef1626020e827808281af26ac6cc4061802a018419e883f1895018600a8ccb209223b41f989bf0fba33e2012c5ef0bd22aaa00ac297002a2ce40128d99002a2b7c06b806101d22cea06bc3270715018600a8aed004a36648258adf00c207dc0778ec501e2173c2d392f51d66094c9274025802a009400c8afa804b005457680d700aa00944d58b3a804b165431988f3123e20e447690bd116e293c0c382d10aa618a43f38627004a2c8a06bc0d71b32018402a84cf002a2bb45948afb15be412c2ce863311e2209c42388f3123e23bc0158887024a0f143cd8b970f0e1a74ac29491063614143e187de81af006400a8b2905622bea00ac85b067a31244d980151b322f140288c34802b216c62489b3067a186406d85bb0b2a052c31988ed11e623c482488dd115a211c41380152396157c2ae8499047e05e406c80d70f7a11a403e811b1f95036e30c863111da412434940258c0e3dfc39d80db014e09cc223847d097a00920a1c3bd07d63ef2055c3090a61014616d83c52cd223cc41c88ef110e23b482485a70c32037c97c810115fa06a41c9816f00fa01440558143062a0c64410825303a2493a49fc94d23d90c3e11e82e7061d036e168873b1efe09cc3ad80a7097a1baca3a85e480f701ec06d8bfa927b443c39bc73b13d112660408df70d86126439b490f921e038406e8b208203037c080423f8b2a08fa494c1d709e124365318bd29217510ca3c8c7c91c702c48f545a5ab36210a0c1c0810b4a060a3d5c7ab1561233e7bf92f324c923368d581ef0345220681e884e90ff2c64571487b82963a7a434c06502cd215e174909c903f26a42f2481d8746590a3fec7d11ef51fbe3e08c7c8fa304840928a868f571f0454047a3951a357c52742b18c2a26242f4879b0562)))) (q (q (ReplayFast.packedGroup 6 0xef4b2d86f31786227a352c09b003918be35282cf0c5d18c609186308bd717e42f5471d993a02cc54346738e3a19ca247cfcf1fb6123c7ee49438b4e02cc2d14419883209fa49ec6d30f721b5a49dcf1f1c6605cc7ed47218e4211248d4492f804638c4adb8e1c914b229467541db83b632f2495c70f085d237e1ec88de91f30d04181838491e73e4c7ce855b1e25220e4418fd891e315542ab8f4091df3e341108fee91db0e84a3e48cf8c0222ea3decb7714ae26c45c74313a4520d0434287bc83d30f640f4831291931f045ba48c7859a052458a48b7a47a01cc98248ab8d12263a452cc290e7633720edc1db18450086010801e8677166419d48818522227a43bc3c1287d0cee19d85b90bd521ae28585130279219633295630039216e0228f4690a71fbc65a45798af229242f2483f8242220482e45f38f2a17cc49547af8b561eba417c3e920d11f0e2d381bb0bdd1e36090878d0f8520a619e85e48feb381479081751dcd075686f81d48bb32e045b28b7b2ad229520c5c3f7076610940c6818b1b06007403682b900de01ac0c38189038a4d5c2ec47f38296053c58145d9900e17642ef863f1012160c02e89171b4e36bc2aa8db68e6718443998a050d491fae5d3866a8fbb1844070854e8f870bec09083148f7b012422e47a38746534a107c3fb0f8e083a009c013154d1e4600995568f0f004c4d14785802627323b0c01318e51d6e009886a8eb3004c595473d8026565a39cc0132abd1cde00992a08e6b004ca4a473380262f02398c01315cd1c060098ab48de7004c60946e98026337a34ec0131a011a4e0098d0a8cc7004c5854659802632da319c013179918c60098c6a8c5f004c62a4629802631d2313c01317d918660098bfe8c2f004c5fa461580262da2308c01316b918360098b4a8bdf004c56745ed80262df22f4c013175d173e0098ab68b93004c54b45c5802629f22e0c013173d169e0098a5c8b47004c5c8459d80262eb22cac0131711157e0098c868abb004c652454f80262e62298c013188914a60098c2e8a4b004c60e452380262aca282c013163913f60098c668997004c66944a9802632e224cc0131a2111de0098ce888d3004c6014467802633521e5c3cb1325109e54580b319410fce1f9840f084e088479185571fad10de6ac8de10aae372a21ac5b10a9910ae9f684710961109e7c285571e21103e7f382211f110fce7ae91371eb10f1640681c11015009638a8dab00490ede374873b10ba247ca64429f8b060a7c2c2438b88260d3e39882bc867b1fa43f5801e864f0c9c52880b514ad0c9e058935484a3004c623424f858636fc12782511cd90c6618c8af30f2a2be218cc79717510bfe99e878911923fac7f842f18a66027406642d380265052162caf70e66584c45242b180262f64ae08c54852f004c43b428980261e1213ec343105d09ce00995a484b3004ca83425797720bbc7d4423f847e2e8c3cb8b66847f1e543cd8b6a8477004c5d842398eda09f2113c76104f907460098d12828f3e8c3ed8fa082870ef42cd40d780262cd2013c013004d032e0098c94812b004c6a44055802633d2028c013100632e200cc60f2036130c9c186be80270064009402d847a0f640658dd304ed004e0098095005a1c02009c0d700a2004c402809500aa31e2009c051002602540168a7f18ee4edc5e780559b3216540a1401380a2035c2f78095005a004c3148c790b4e0154319842711e22f3c4138083028e313206bc02d14fe02562d38094804300848824095812a420c06b41438026366417383d3086e4e4a06bc02d157a00b44328828812b420c0168143100a035c55d8a810c6623cc4788827012a051e02a8d9920f2023a0a1c02d151a10d455d8143118e29aa0a1c055005a004c6cc8a1f0f45035e0168055002618a44028abb0c6623cc041809594d6022e4a88a6081071f9c39181c503120fec11e83d313f60ee406280bf0612147474b801c80a3570c016c0550026020c3da805100322f3c01688c718b100b60dd802c8107132c016c01900a22bec31495ab00a2006462c85a70032004c02a802d0f6a01445e7880518f20f342f68619010618bc47788f3209e20e4b2687f50f12022c0e6940d18d2317c06f80d68117014400c802d100a31e42f6861118d1020e028801915f6020c1f687dd003201440418c650c32004c02a802d0f6a014400c898911f2229c47d8bc88107014400c8afb005a186400980550f6a014400c8c5918da2f3c4028adb18f100b631495ab0106014400c805500262bec62c8c771c2200b45e7408380a2006463b8c790b4e59a40a38b6c80a3050c0418051135607342f68055012a168c2078cc7159a5432028c05100aa004c04587b50106231c603414380a2015400980830f6a022c0a185c117ee0744677414399f2185c6828c070a462622074c3ff0cca08344968a2b06f5022e04184030c52169c0e4863300aa014404583e30b7e1e2400987b501060ef430688ef11f2221c453840902860e4ca2695ad01ce045c074408b87c6015402885bf0f12004c3da8083080618a40e68595011631fc538879f0826358408081c9044e18cc00983ff077a23bc47c8887114e1024206814307260b0c332820d2b5a0aec15c81170a3a0ebc94a408b81162fdc16b965e844f0394a8a41d185ae37720c1c2e31769) (q (ReplayFast.packedGroup 6 0x33443e08c8085fb021c048806909610ac682a868900b614cc2638454828b181419e801f03ae14cc31a4107828a0bf408d8507020d036e17383d32a8e421433d8650816f032c0e582b107f2173c19c82fb1dfa1a74090954b0032074418b805506760504a7180d508460edc24080db073220dc23b801b016d0ede23380811df238cc031843e873318942d68eb5281a3f7c6f1433b862e048477e869d05f60cec2d4846701b621141018176816f0f1c05985f9271202dc3c68851106222cc4d540db878e2134443959301b611da19dc121078e17ac0bc8477108a2134443819113e202c43c4808f08d10c5e3498095029e0cea158c5cf01ae032c158831704a2009c31483c70e7a225402a81ad243a21648248477110e413c44e907d0e5200640e884a907ae10941cc82db08d208f404787230f1209e40ee92c08733108c45c4317804e18a477e869d1c821a4c17d83c70e7a225402a81ad243a216423b8887209e036c83e846700320b441db42b181be0152139c3d10861020e041944c838f153c27e81df0c4d050e0378f70815b14a439880e10a0900660e88531093202b400c81c70c1e050c80d878900a21034451883906720ac408b847d014e03ec101c07f047506ae75d81af1e29050e25483390392009c13984990e7218b444f88a3110e20e41c080cb05f6050c0d58b250406185c9e886e88407189431688a31072227c443860f030e1f9c28585e5062e1e24101811708fa029c07f43179b861d1c38295831d75050e17d87390c5a228c41c889f110e227444683e30b7e1e240a18117024a11f405380fb010205bc82c80950d3a036c23341c78a62072a00cc1d10a6212640e582590c1e406c0e48019062e071c5df8a66862f009c31740198622183c80d8019128a0c5c8ed81c6862f103c02840198c1e406c3c48719058600640cc894704f607743798050815b07442988499015a072c18b81c905861c646e180d507321014207c2cf04a10e660e3823d07fe1afc3458398862f0c5c19cc0270c510c5e0e587191b861e2402880cb062e07740e383388357079c04a81aa8673015407082508563050c06540ad83a214c40e582b10392009c1c080ad05e302543e68fe4815b12643a3802707021dcc0c387e70c4a103c23e80ad05e216dc297853b013a0ce40028ba701861cb47178466867311f404e80d50b92385a178c7470b5a0b0c013878901961a7431484a9067204942cd40ad88fa189424c87470ee60f8c3078187015a294c17892ef085712ec215864085e31f9c178963912ca144492942f18fce076417840ad87c6061c3f38525015a17342994525891e119a207c625004e0e043a387730c1e03540a8840f0b1a1494392900f04a914969c1862507c6183c3f3855d174e21ac2af92ef239214948c085848abf21ac2a280592302160a2aed517097647242a28b332215103e3a39383004e0544312838103ee1dcc1f1860f01aa1f9c20787b70a4a489c2ae91e10abe167402485c929c615c425a45c987fe0bba2cec7e710d6460409e858b0c92127438b84ee8abf2e9c252886b1c1515767658b33174e04f2292c625030e142c29f8e1f0bca161406881b10147028c1dc440f81aa14943cf853f1fda3d7476590932392530c35a8fc5087e3fa42078f891faa120447f4525aaaa3f92202c55d01c21492169c5991fd90ac60e482b1004e02543e683811fc90ac606a81cb0c1e0f8c2af83ff29c6057c9d18d4b046e009c0fb82b104b30b4c12c42b1804e0dfc6c78d8b1e9a3894158807f0e7209cc2028785229d157e0e582970fba01fc01381f706fe1ccc71280e10fd650c42af452981ba037c2944531893220140e84523829e55820f7c1ef09eb06ec40841ef83de167214ac66515ea00720f7c523004e31dc090807f038a07bc0138c770a464fbc32c8425083a0a5400285311232190489d8ef111c60b2c27a45319c4a37fc16582d5008e010427ac53121fa186214ac3fd031207bc14a87b1026e005c0088309299a21941b88e2509ea44741b682d5047a186214ac3fd03de37fc778866b11ca47b41658377126e14c20f7c4231021020e1eb8805031610941fd8f49084626fc20581ef01061bc438680d3041a26d415c41ef87f61f9c1eb818b1e92108c4df83b905f241cc4028633100a3d2421181c507ae062c3f389bf20e607bc0d284250b920acc1bb8295268e1f0c30a859d0c1a267c09082db2a6d26fe1d794548b930f5c3f3842507f641cc20583b905720be410685c883df45c40f794b48b93108c23481c5034a0f5c21285c91ac219cc00f899f14e2327c11789bb8f861854a6785c08b93033c23485c91cfd18ce21283fb211e495415c820d26a2446c33d86c70a82033c303899f14d618cca678616936b0acc48bc91706ed26ce17490ce935712fc26a4651a6a21942463d0db21d10b3646382cd190526a6327968e934f125c8904937856e24dc15d422393c626ec11189d4934707444048d14933f093ca7f464587f619124cdc8ed0371266626181ca93271904a6d45c9816a02c42e4498d9d0239940b98dea9317262c0ba81711bcd262e72d81731bc926267d08ab91de11ff673e8e5d02e2398a3e8c7fd0fa229da4bdcf5d1e1a05cc707497385c620aa4b7cfcf1fa6121c71949678b5610f49929286928f12a41f58250928b0f7cac746f3859e) (ReplayFast.packedGroup 6 0x1dfc205837506f64b2485241138e2e57ea080c15d000a004491383fd07c606242ea84df0caa06e49f2806f00c6102c3d98963015712d424680028113009c1f185bf00424c1c3f6875100320ff43f380890bb617542648113224202ac23e81011c42042418481b906f60ab407640ab818626dc33280aa8227008404484c90fda1d4400c83fd004e51340b080ed02263e0c4db411387c61fb43a880190fce11f40808e21070e26fa080c47d0e2e3102044c71707c616fc3078189004e1f9c0448625068e451c4db94f30f65022601383e30b7e489c98387ed0ea2006489083e30b7e0ff430781890fce098404481b90bca451c28b810d022611f4a0d83b906f60ab485240898ba602244db80ab8332359a044c7172545008638b87ed0ea200643078c7f004205740ab8665136e457a010c10118fe0f8c2df879f0e2e1fb43a8801903121f9c01087c91ad21ad404480ab00c605146b780030b6a12240db8532828b040438b83e30b7e05140cc85450a7e50f40ecc489000505162ed860f08fa137c4c08548815706240db81450bb6028407680d1003a02ac08a408987c616fc3cf81010f921ad46b48c7f0e2e1fb43a8801907fa06e42ea8d6f000616d40ec80891b49076635a86b7012201da010c101039a1c5c3f6875100320ff40138021037217546b78003199e16d404081d912660e1c71a41d981220bb2010c3e30b7e1e9463f879f0e2e183c0c487e703b206dc01083f90142026427943f981da104c07441459ade14bc299800308f2022424440218f4a1e7c01084c702890766036842e82030f8c2df87ed0ea200640c487e7289a0584312850b17ce076416384c723c2040423e8dcd0f8e4b644db43f18876000a1bec0a113710c5e1ed856085b3105c20e83b8832f18142fd83cf109a413c48a819726ba176c5b9400385b2000c64d42c782c251346f18d652b65000e18b81bf062e201c21083f91522000ca9a8cd88007317c18b880700060fe4548842119b24e7c666400387e20df41fa83170bfa10841fc8a91000210fc82e938b022e029c00182731b9a18842d5850b2bde0b1c212900f1a2e4eec191852b17c6529c3b7443f887e0c5a1f8c421062e0fe454883f1022e417421fc80719b10fc60018b1319020fc418b85fd08420fe454890510b56142c3d48cd90bf64e2c48a80a710b205240d383170b5617f4310900f084a3492210c317100e10fc42a8941062e0fe4548880919b210842fe800318be335c31085ab117a2f8c211842502a6403c6138b8d05a2536a210c3f9084110fe42a8941062e0fe4548880720fa3362218c0b30f31103eab89578862f0c5c1fc8a91100a132caa5875a862f126418b8425081d0c5e2118316881f165404882e129b50fe623381c1062f0b6464d43018b32052c79a42f983ca459216cc43f08ce335c1808a9110060b6461382cf0006119c66c82f911024f62180c46719ae0b6461382cf1006336466381bd142e2c4a17cc2d9184e336466683eb1bb50b6616c82f913d6331a16cc46716260c5c16c8cd91ae20be216cc46705b2200c66b42d985f2119c58981bd152202c416b81890fce119c001862105b236246618c5f136233343d49527132213745f342f997c60be4589830118be0fb4207965a86030be4589823d00020f642188a91030e41cc640830119b20f0c1fc8d9a881f2274824840e8863063c17c8924881f51e466342f989f22f8c54881890a0e335c171852519b21afc17c840f18be562c09085f9081a330c44f808f110e3942207ca910a4a3364000840320c210c42078e7512ae330a292c2e3000600041e084670bf6562c62f90611902103c4178b6f113e0a44666450788ce2a444018cd90a0e00d4aa58c5e8a0f330ca3d884d113e4ef45c6445388a6100227cc1bd08cd0c5e0de8a908007141c64d831700062e3218bc46719a20c5c548850719361664292852918be200c66b82e32b1610346c485bd0b7217e444e88a10162330c85e8847104e2f8c0be808f01e61e2466384f914421f7a294c5250782119c4018cd705c626c42068ccd113e549c426894f0322330c05890c08a4b1f9c43b8b130782119c090812318be33341ee952710061bac66b82e3081a227444f88dd109a21e4a3d8cc30e462f8c05892e304b616e42dd8237071a4f14640450788ce141c0df8b128a0f33442cc814b171a2d2442190492a72331a18bc467062e070464d431799a20c0466c84671cb206f4589430188ce200c21f8cd68007334466c84671cb22c4c0de840300061f3418b8091070a4dca001ccd9152217ec6688e5916260624000954b18be000c1f58c2720c22d045f1400399b2334472c8b131522552c2cc85fb07864b0c20489852bfa227444f88a10f162134423905d0232047c5a48c5f068a05fc4f68001029a32b40548be30006146c18094f08a0b07e454980b117c913f64c58e608027004c31885c4887f1d4436b8091171a01fc72586c517190cee1af80710676490204bc4cd0dc6025a202c4552d12115a1fcc61f198d0cee1fc833b08820d7c03895170d721adc6d284050c4a1604285842308ce06f4218cc9b1522103c5b78ccc881f0fa4640440582ca04442c0862108cd0fe604887770882449a1dbc04106450cee2b2844106760edc25c846706be5a7c8f143b786be235a19dc44106be12044698da4862f))) (q (ReplayFast.packedGroup 6 0xa2b1c5970005122e2458002890f121c00144838906000a24ac4950005158636480028abf1b0c00142398ee608e2284c3bd105913e628484f8884310847ee4337a1b60cda14ac3fd052915761fe886487330e6490943a38c42259a192c3a30649118630384608a9359443b4454587321de21f7c3992c450a161f782848a7f17ec48a438f800a0e3a29ac0a1103514c619e86788a5f19fc564452b8022296a27fc04724860f9a158c5fd0c42376428590510d6a15248748005056113ee27f85c309f514a62cf80028a4b022405585af0b56110a284c8f11e7e156c8174507847a0f4c1fb83b889f33ccc8098559202d13ce6ce8a8889d31b9c2f244e589ca2b2c56044e581ba037c5ab40818102000a271c15b0a1d13864b087c5228e4b9c264893089973c8c7f381731c6d130e12092a309e216142638a8e89771ae403a8a2c81f356c407c8e32897341d4702448d85ba123225ac0231c6608a47cf449780060e1c048896e891f3a640b88ea0891b0b841658c1e86f7177c2ed857b0aee0dea244c0f103b6214c819447d91ce4bb2233c7f51b1a05c40b98dfe88c31e7c9e9443f927a0b12217cf03085e05c40ba8e0688771ae435680aa885f3c2477481731c010b1616284bb000510867cf87571fc101ee03d8a7e883b1fdc4c843f9924222ac22a43998c02009a19bc56511fa0ada178c46100050bae16d82e10c190b3e40283392a961d444d142978b3241ea0d9c23d0e2a0094072874a83570ffc86d88c710920d0c2b9414387da3ec204dc7950f2e31b2017c72f12d608fc78040218ea206cc0108623052d0086017802109ce1c6c04d800307fe050c1cc81bd2c520fe49828c6f0371050e0d980210e2e47d2017c1b30042139c27084e90e2e026c00181890c4a00bc97785af101d00be389841d03ad008604d8003004206ac2b2814303760bac017806f22ba58a20a1c0210356159404d800307fe0b3c31182f1066e06e4073814310ae467431f8c6f071d0cde1ff83f900e623ac7b889b285e306f416741ab8136000c01084710c8206ac178833707330514167433788de18940c485ff0b5e2ccc52984bb0caa112426f857710510bc60d5809b000600848f986250946127c71685850ee623ac0a341ab8136000c01084710c8247cc237862507fe06940c496af0aea4dfc2bf91c924a6538c1cc84bb0ee606ac0df81bd10060e143b3909d057219d4a0495df1fc608fc48282dd1b7506ae3a88019004e1fb43b09543101e2d143c289ba805f3dc4a4e90c8804306ac175802f066e0bc40de802085e30e141ff8c9f07f2072c31181b90cea52d20d5c02f066e0ffc1788623037e06f41c28c9f07f206e406a867503561f347f2885305ae223a0d5c1ab2af63bc2178c02f004e0e0c17843378f6a02dc174823d017a026c00183ff0c4606e4073915305d218fc04483370ece427205ec3ff11d64e8a017c42f0136000c2108751005e112c0618041096654342d78019004e1fb41c1872f0ec2004c780402f80061b343a883ff087623ac0af81590802490405e8243005d10ee00184210c4a195428985830b5e16b400c80270fda0e0c7b4872f0ec229ea217c09b000610843128751031202240558b550b5e16b426f84e500321fb401383830e5e1d846da8567068e1952210c62507fe00e48f691530371107619e959e87f34fc46d680c886d718ec0eb409b86d6026c0df838486d7026c0a281b7804e0e0204dd1fd013606bc0db82ed8c7e24ea07cc0f91cfd06de178809b01ce0dac0db83f90902009c3a880190fda107417681af0cfe4d3436a441d81ce0ffc0c4923921e621241a188c70eea1ad424b83b509ba138c2b182fe87f312044b790f321a64abc11d436b86d6120404d83430d6a0fe407390f305d60e143a88771052e189431f8b33091e14740d78045048216121b5c2eb070a1204048836a87f30bac24080910136039c23c838506d71dcc176ce3328ca3f4a167c751052f00643f6880e84c325d413d409b8902026c04882eb070a020471940218042203a12bc763057906ce0df8144828f1d9c15d409b81360e141c181bf004d05160dd80b682031db4277409b890202448144085810a000a044c4b91b4a000a02dc0731ee1014601087ed0ea2006474a805100b6022404d80bb0cc1026e010805100b602240228e950fda1d4400c83fd07c6183c0c480270fce45f406681b929c6026c0cc85d3039a0ee40808dc30e8e152c38889211af212ac14b8671070e264c3ee410187c61f9c3f6875100323a5429d814502020d6408941458fda1d4400c83e30fce464c089c5991fb504063f68751085e006204ec59913e902260228e950fda1d4400c83fd07c6062401387e702ae05843328897013a026c0fb83b906d6142404481b30a6502266e187470eda023411d405b80a2008474a87ed0ea200641fe847d01a2151409585350a7a01246e187470eda1d8c02d81611f2247b4191405b946e183c3f3805b036e4c5414b8fba80b706242f280a1037101460108e950c1e062401387e7001e014423e85450a6a14f451b8dc30e8e1c143b68763099a17940db832300ce0aec39b8387028e095a028c7ed0ea20064053952d098601441288055059e038441d40218fda1d4400c83fd07c6183c0c480270b7e008498392270112099c0ae847d28360404089896500b6) (q (ReplayFast.packedGroup 6 0x6243f390612aee060a0d5c0fd00a607b42ac88031701060e5bb86eb08622de207ec2d716a212040c4802d058603f48308465030503f6029804d030606f45308b6d100655a45db405384b21204029802c809b1204016804d04b2014e4cc8810809b014c16e8481005a062416180fd0bce06f40268617150e11942fd906112aa186209ac3cf1939013624085e7047a03f43118053005a0b0c02681ab026a058448d4135858600b42408135012201fc0de82dd03ce158c28f8a85107e314209ac18900024182026c05300fe17f424081bd01fa1fb401682c30b620134a2681611bb204d4073851d070e246427f85d312f626441158a311c6d0136161802d090203f42f385b100a617f411e87e50c460b8416e83fd0312079c19b85e90c3606cc026817f0bf61c2c67580b329ae12fc108884b10a2215442086eb116625042808a29135611642f284390f1259e20d9c5b1037a08f41fe81b303d213ac2f6844f1ac63934259819d085917b6adf8c2d0ba245e481444eb8eda1d8c0448e4d0cd6215a232c3fd074e1fa427541e98312119483081e90c5506ce11e83fd03120e1c81c83d9225e06ca2f4c2dd1955179e07e805305aa0b74240802d05862f5c03f81bd14d6552c5e3813503ce179c2d8870b019e24342cc8e8a8bcf079c0488bd50a3f0bc44248e4281fb014c16a82dd01fa07b40f7c80317b903f602982e105ba120401683fd03120b0c11e81ef196232ec28f8ca900fe06f45458c571d2204842e080fd2712064465080a7084f098427740fd837a2a2c6548c571d221704090862307fa21444278839108e05f40bb858d028206e406a80e701ca03f46b183870aba0a542b388b1283e28c448140fd884e03f22e0c6eb0e3632849c483a3a4be10c20f7c481047a00b41fe818905861f9c31988030d7e0f8440b90610616224c38f870d1af2083486d81af213a0e8c48b405397061564029818310062eda029c559090200b416182590b8217b42f4823d05c6014c0f745d3889e111c8bc85d08a3b17f453c9050805f04ec017413582c2083ca2680e501ce18942fe85ab250e138c1a1878f0a3a04d498b45599706120401682e30ab209644cc81ee8ab30b5c1718481005a0b0c5da83fd03122d4411e81bd14c2552c5b6851fa0c20f6489784eb836628a2240ccc511ea2e0a15ac5a1216901360de804c836f22cc218404d94aa0b84544402d809a1cdc12c823d005a19d40e4402d809a06dc0169153009a009c37388eb0ba652d2016c04d04b21cdc161802d11ca06dc2e8402d847a001c0028ecd005a44ec4eb8276809b0e14026424d8cb23b5a02fc4eb00be15642aa8f30817b1c1405e85590ab63b4a05ecea71d45013637986610cc616bc31083850902200c02690d90bce19040328fc500d2161c3fc834911ce460a026c481070a188433185af0cc20b0c02680870c8244ec48c80bd007e0e9411e92ef2cde52a47e780231fb63e1c77c8e7f043a147c193824d1ae62d1a026c06300ca013403487f8817b120433185af0cc20b0c043803f25de52a405e82bb05720ffc76640bd870a02f41ff82b50bdd02f63308663090216bc043803f25de52a41c282c3227602f48ba808d0c8252ac2df81bd0ec608c413d83271cfd02f62d7803f25de18843fc80bd2931120631086630b5e198416181ed090208f43888649010e190489d8e4d04ee08b484783a1057119260f68481047a0b0c03186930c921c4a388c23d23e611c42378641227609dc13d83a121be4272330c6630e2216bc1c2866111d624ea389c3851d911c461c286f383ce1f343798fe48e0b3b5477185571d511bce46482dd0fdd1bc60cc84668dd335740e146e7a7d209621e7ccb1150e1c741e78cf127111b2647584668d87031c0e1469387fe4e8c0dc402d8ba200b41bf467996f61e545c0466381220e140408e328c4f189c17182dd15a117be3308ec901ea39fc4008f1f0cc60b742f780df02922dc22f7c66305ba19e42f746638d2619e433146938cc23b2407a8e7f10023c7c06f8c7a8cf3198476480f51cfe070c0cc8ef910023c7c0b8863f1fb519de1ff862328a5198616186608ceb0b0c1ff80bd037252ac311802706fe40a2338c0cf047a2572330c3852051196676885571d49192632c82e305ba192232cc65101be189e3138b0c8ca32de41708ca68c932e6c06f8ad08c7729541658a6c8c67200c30b463187c22eaa317c243047a0322316c7830f910df62fe850b250e0df42f2448196be12020f6c1ed05ba0b8416a8bda83db07b416d82e3167d07b60f68b7e8c4f0b84562461998a60b745b346178c2e0b8c16e8ba08c2f32bc1708b7a8c1f06f401345eb80d219022eac62117cd174e0cc840e8b9b06fc07745c986b6485a2e2c6770b8a3f542ad8fec8b8b155c44145bf904652aa2dec61b10e516de162804908cd0bf617e82c48b6b119c87b82c48b5b16645a445618ace1584a4745a98ac21f822cfc9610ce516768fd926327d602aa29dc0890a7602aa1e6c3cf079a29aa2cdc3c105c656f22cbd3bd05ba46122cac3e10e1a4eca2b9c0b301be03f441a883720922134182c30527c515c67448e8b0aae399a24dc5fd115d0ac631082b1250d06560ca8ff68903120424682d116a512062468b7e85930b246ed446b890211aa001c49b0005124624880028927124c00145678b52) (ReplayFast.packedGroup 6 0x4ec6e64019858a467c7064015aa1e20cc1624013800a3d1a005c00b08d2072c05b80150026009c212823b03be0b540d640158406072a009c1cb013e0712005c019002607240e5842526960714041800b015a009c12881c704760b2c6fa80150122506c51e95ae802b07240e58019004e004c0e2809f084a4d2c04181ab00170fd41e98015047a002c3a1840b12b1020e0e58019002607141fa934b07a6009c0e4842501de3b3400a823d1ec21d0c20588e522e610cc209806f2a8e09e434680aa803307240e58027070605140e281c707a6109400c80cb01060fdc11e80d7061e08e42df81490e864abc0878e048107072c212825101de02b41658eba80ab454c13b4019828a006402a85530eb205a404a87cd1e7900660e487510032072c01381450c520f240e287e5084a506c4e287b52b2a045c0ee8251046e032c1cf818101ad015606581c90ea200640e58027028a18a41e481c5038e1f9412584030f2e035c02a84770302225406f94430c16020c8f385f7097e0e74430812502360b942e387bb030905160a281ca816f071400980b6839307244088203802605120e4c1c50392027c40541f7858a19ec21f41c78382080a0ddc06f21d503de74d80f71de506ceb0e8164835b0f540118423119a49743048760813f1f9c0dd8187100e2014013809f084a06cc14183cf0fee06b4283842309323f8c0e385d10f461c9c2108fdd268e1f547f241c7a4020664a6f94b4835b201c0d641b3837603bc04fc807100a126401381bb07ae0a0c1e7809f03ee008c0dd828908d20b6c21281c701be06ca04fc4db013e45721ebc807100a06ec07884990f0e02b458843a38142026444543398d0a3ab217dcf4327150bae28581d708664c9c29b833d0dbe15ea123c6cf0eda1d9c1238530859f401c749825320550a3e24a8e26850b172c4888bea83a320642cf41b79ba2375424a8d2a82df13c412084ef25ce131c37e89e482ab10e403c86bd058903760b78e68810703740a482fb01060a3cada408385f60a12028c0e52821004e01385970026055440583d70c0e014495e84a880a305542cb81b7004e165c0aa8499101601440dd8013084a205c11e8423010506de24c828305a21e44078936c82ab165c0dd82cf0b9d01462cb81bb0b9e1bac0288805036e11944de405182aa126417580270b2e06ec2e7801303a202c4306807f0846119402841d190160f5c24c82eb1392327c06784e714e210fc2c6833908ca0f1c0c8884f108e53ac11d41558dd6009c2cb81bb0b9e1194167849902aa0e8c29081d11392103c4af41d183760b840e84521858609c44e443a38932165c0dd8465004e250c03f82e10846014621280508107119430882e100fe014694d8e248027004c0288810802706ec2e7802706721484009827512a6351c34e401380a206ec09d801301060e8a290c051004e1d840dd813b0026020c4a985b308463bea041c1bb01061e4407884231dfd014629080510b9e009c00987ed0ec2515a290c1cb100a072c0dd81b6877b0ef44228847110e22844b640038a42000a0e5c1cb092207222cbc491039513a64778f628147028c2744491837a0146013805109224b140de84a889eb0e1c2e84491837a01440dd80c7092213bc679871b1025124602884912836031ca87844b088e460488584f50f6a1c6c5979581133513d602881bd0376240440944a983be008a028c60f00a112460dd809101020e1c719405180a206f423b4051895206f40dd880f037a06ec248838709ea01fc02680511f3e165c3b8946e895306f40dd84a8892306f411d41df88d208ec0ef862888cb11942e7448b8bfe457a129c4d104a62faa243c3a124dd120e2418ffd1c7e122c7fa448389061244243900a8907390c2418e488b1318fc7d644e3870e0e14271801d048e007c3e287ce88a3192c228800f21d1153e162854f09dd156647c838689273f3c71984931fb9153e44586df08f5150631f82c48a3f4ec4b19451d88fe15941b944ffa4ee1cfc928892c8147028c2f244eba8de39fa228c64d08a21332260c123024a290a232c121067110b62b385a8879f0f3c0d6c0270c5211a401381f7035a08ea1e7c1c904a2109411e8dc3004e18c21d1c4230e5e004c09d87611e01088e11189af13590c96263847a856b08f41fd9061098109663fb8e2c83df0e842c441e98c0a24e20e8c5a30a9e18542d383a32b2506de16787008367108c75d41ad83be008a0d5c251015a035c39a81d1112a06b442c904f0c5222a42fb8476802b0fec1ef823d0029064e29995e0830704442be40fd87f608f470c405380a603f416a8bde81fb2e0c029c2d703250136026805301fa0b7416a818303da07bc0de8d86830703f416e8053037a2a3407e807f05c20b74029804d0902062401682c3030606ac5149061036e32ec30086bf07c206ca0dbc80318ae0f1c15a41ab8306014c24081bd01fa0b740c4802d058606ac4018465195241842e08e9118ad06ae375818301fa0b8416e8481031200b465d87e70e4641846758c772b2621440db865083074a9c02640fd80a6013428c8481005a0b0c07e81ab037a29540c18b81273e21544a081e904b20f642ec4259847a0ff40c483b9251628a20f4c3032ad22d920c1c1bd14aa06243f386010d7e0f848308b652a622144459818303670c942a04183847a))))) (q (q (q (ReplayFast.packedGroup 6 0x202400541ad900e002a0d5c1bf001504f631e800a826318e4005410b8c06002a084c6010015034e2ff800a819723f42b282ba81771aac13e4071801617fc35381d4808f27e4005400d8212172402086a48013002c3018187037a08f41ef8095001a00240238d4b00e259bca0d8945112e02ec1fd8309077217741a9800b1aa234a40ba863f1b6102ee005924106fe05a432586f1087611542d8845c80e3002c004800d012a06f41c3811b00e247cc060407180160f7c11e8071008e061c006836d023602541c381bd001246340f385650b8901c60058095037a0f7c0c383b1075a483c05d40478016011c1338095001a082c1bf8075002200240de80c10d3616c424b4047801600340338071012a082c1bf83df037a59bc31f80148013002c006809507be06f430180092cde506c4a2866b008e032c105807106fe00542d78405092d032e00580471f4a490432586ad0a49011e8f980751f490026005800d0012001403a807104ce21ac2d589e48013002c004800d012a0f7c0de8187112e032c17482a10016034c05d8867061641141068dd9027a011c2ca880c81970f7c11e80cb02621a5205dc23d0ca602ec1dc40d3847a1adc92083fb06da0d9c32980bb8062034a004c00d012a0f7c0c380090022144c085812b021202ec92082b50db200c468380d3944a203205dc00b0c421adc35c858a804b0ba45144015a41e119a006c00b001a02541c0811b01760f7c11e81bd004a0ba400a91b70196034c01695b081a7002c0de800d02d246dc17487b50176323486a810924fa21ac31580d2802b0f7c2338015241e4b6a012c095004a20320c2c00b0c42180c0c389e503761792069c00b037a180c0c38077057605a43b286210bc902ee08d800b012a02ec00683df037a180c1bf8d4b00d2030205dc00b001a02ec1ef86030c42034c01d886b0b0606060348d4a828b43ac15d40d38016003405d809507be08f4b3780d305d209ac320827100d227942c38f53055252fc1bf81451eca2ed20a2c37f2315034e00583df2cde06f430194df2836188400680bb047a061c15d82b70eca0ea41d68d070bca01a47a840bb801606f4a4c4025801600340de802b004a02ec0058621174e0244a4c80870b5e01a43fc8fc511ce3a5417e40bb80162e9c04a8381037a021c034863f0181009608d800b004a003404a8381005606f405d80c183ce05a43e685c48177002c4018603017622eca5f80d28177002c31087e70c06061c0608e95087a59dc2bc800f21c10096005800d012a0e0401583df10061f9c0de824b0c06061c22f802501763a5418f849d089a543caf281450c4211c428585e521d606040a090d52cde27fc3b2918b19d62e6c50d8ad083031bc412a41458702079c0b487cd03d6051426586991f1d02ee0058025001a02541c081bd049602ec348864b0d561ad423781e702d218fc0a2c46712ee132caf2897b119219bc7938e3b1f1e053c10340bb8016200c1cb80b78a82002a012c00b001a02541c0802b1006009405b86d1092502de01283810d56124a012c00b07be3a549d083f8801b002c00686d907f6061c11e86530056200c1ef8603004a02ecb378945112e47b4039806b1a8a0b0413889a51b8614ec05b40bb80160fec0c3823d001a194c01283690db200ac40186031a3602ec1cb88bb134a1aac1608f910c7e034e21e8e95087d02ee00580251a3600340158095070e1b640c3823d07f60f7c20581bd016e4e8446281f50016346c401920f0b2a02ec37785b1092502ee00582c501120fe4a8b8a82816f002c74a8540804b002c04a8387001a200c1bb8a19004a2e9c31f85b6804b002c0068803012a0e1c1bb8a1907be1f9c0c3823d07f6102c1a281bd0496009415a88c503ea02dc2ca86910d5e034c16081e711ca579456a814b1e223c8c7028f0d0cde081a05bc00b016e0096005800d100602541c38377143200ac36c8187047a0fec1ef840b2cde225c012809111ca03f403482c104e2370c31c863f12123f147bc402580160f7cb37863f0de1003600583fb07be08f40de800d2cde02ec1e2885705d2009411382b704f2454c075950f00de02aa08dc63f0015030625b81d8816f02540de920e806f00dc90140ad93aa348c698400d830e08f41fd83df0816025400680c1016e2032006c095070e0fec1ef8187001a0ad48c083b106e100360058095070e02b40c383df0f6a031c00680cb0556046c0de812b028a0ddc68d8a8301ae1b5c087c10f001505160c3823d07f60f7c20589088237002c3da8603030e188443593231c56034c3a240cb847a4a3c844400d80160e1c1fd823d058223940658109230200347c884c90baa44fc00040cb80160fec1bb837107620c2415a80cb0aa2035c36b810f8c7e022206bcc2d0015032e00586210b560df2056c00b012a0e1c0c3823d07f60f7c20581bd241e02dc056837706e20ec415a80cb058223941c382ed0015032e005809507be035c9d9950f19fe032a06bc00b24ae086434280cb9322242205bc85708261c546e440ada302346c04a8387015a1b5c05b853d092502de00591810212346c04a81bd241e08f405b8a83011102b600591810212346c04a81bd241e0fec11e85b1016e3e4405682c0816f002c1ef8603030e188443583e7083102b600581bd1506410a04ac1c10015020e20a8dba804f) (q (ReplayFast.packedGroup 6 0xc72208c1bd22ba03c2204c0bf283611cc350899d08220c7620d838484cb0f0c8cf804b089209a4237847304c909a6069801f0d965a0a132c3c300960edc082844b093a016486486a11b7a467ca0d950f063a112c06982650482457c00e8423022a070c0d881af04d20c8a132d19f1b7a543c18e844b088e00c469784dd12d2099438d8409002e145c215c13103191026a0d801d08120fd420d440981a610240888169037e1792204d41b0822070c6ae848d14750f0e02583b7078611cc08d913b05890f0e02583b704da007c34384ef023610aa136c0d304d90ede06986ab093e1a0400f826d898e18d46ad81d8820b041408d826d0062012c06982c506621124225950f233e3484957919526d209048af92a31886007c239831713b60edc37482f4876f0ba4076825484db046c1db426b84da09ac27743b7820a0b14198859284bf007c50181f28097046c12f804b01220b1212fc6ab0daa1a0491b917521a64cba025d23d076e016406983c300021024346804b2a1e07cc2b4919504be49c408d8aff09e21ad42128437147e10940e1851b08770e1412a443788762ccc0e1440980b2434c49743c380b2434c697892e876f016486980851de908fe11f8fb4872b15bc21b4299867a11240004229804608a471b822b1c4908a6114829885b3124416c83952cb622748248b1728f2009216cc1bd19450a3e259848284ef552c67640f781ee3802133ca3b067656c211fc28f1f65086e069833d2192007c00884c7298d084628b818c832f193ca8c418395563414681952519c5059655d8277154900960de8cab02ca06f40e081830922062467c8aa52a9617ec6348b4117e6065c66e8d6b04220fa46f486eb1912009483041978382046c0de8165030612445528cf90bf62d045f9954b18d24a9c6778197006a227c29b840c8307079c6558cf91cb22c8a0b2c11b038206f40c1821b047e05940e181870ace02041558267078633e2155c3ed1645099e00084091f62228408b8847278609f20b2c165030508fe0c181650236124409e821b0a16060c0e082c719f231745528c890a7e54ba10dc1c10436124467c8cef254e2a9210dc1c119f2060c6778edd1645060e0de8caa82cb070467c8131023606f41e1816516460fb449a95d5113e33bc827850b04722a940c185b90bee273c6cd8cdd02823224a8591cf0f8a1f1c0cc8c60830722a4a43826718d105962488aa5254e33bc11c889f009a1032094c1d5038e04a425385810b0e06ac0c14129838e075409485810b0e144c0d58c01205104a615581c703aa04a42c2809508ce0edc2014129835611c424f8129038a435498b4129835611c46d581bd04361aac24f81ad0a9e025486a91b702ca435c00b855101923e0416c812912fa020caa0823e8aa34204277454f835602547be83228a8314bc0ef41f98a8207e40588a988a8307e45f4453d8a220ee229dc9b3057a4c541d280cd03bd07ae0f5919903e914de6d98caa879f072c1e74013858a004c0444525821206b445d82f68a4309ec4cf841889ef13dc7644507886a13942d089f68a07071c2b244fd9c6605d47ed44cb921e306472c85f3165112ee90b813a896f0c8c25b84a10ae203d607a824c896f0c8c250850c895306fc0e1449b83ae0ee206ec98b09fa03746f7449981a613c224bc48310b6022214fc1d5053d12560ea90290ba245cc90084710ff1124e19e818c89171a240e090ba88ef560c8a344758f9a1abc3e4878306e111a61ff823d05d24764a258d7f289a3daa133c78904cd11960c781a508af06b40e14455a03240342ab8f3688a306fc0dc44438a06048c4bf85f51b5110f63f98c8f02922cb221dc4c70992007c23a801c886b30ac43f42778e7629d20c5c0ef04ee0f4c1fb818b05ce08f49b88435210a551a21ac23d05ce0fdc0a99085207109de1e980ef05ce08f476682771fe60f4c173823d04ee00c41fb906b02a510c6a8d90b1146908fe09d84e512d608fc74e441d85ee209417a441b8a36070a20cc4eb17d5105622484ee844b0894438440787f624da202c3870e1e0e12201c50b2c350fe60098f4701110f9e6b2820c85ab36e4a874195832a0b542aa85571e5d0b567638f28836f046c0408e48802706dc00990f2836f0f5c6be80010a1607540e281b70bca114422a8ac9000a0b521ebc6a3088619b422b864b26f202221eac09109050f3e0ea81c5201d0f262b182f120150f1674087d91d0d0ee600f841308350eb60ea85db0dc64dec2c1428584f60a121d1cbdb01622a22167c2cf1ee90b560e282d5036e001c638418d81a6063484343058862230c465904910aa0c121cfc68321750de61768379041900665dc8018873b239ca8b43978d6a576417f400b8746002a1c1c7af001505be0b7800a86fb101c00543778916002a1b4c8cf00150d4e2a7800a863f1624005430b8cee002a176d67700150b964f2800a85ab126c00542b59eda002a158c37d00150aae2e6800a8523107400542898976002a13ec2b1001509e67b3800a84cf1fc400542518e42002a11dc435001508e6148800a844f1b940054219931e002a106cdd90015081e4ad800a840735cc00541f5887a002a0f5d0510015077eb37800a83b3222c00541d58c42002a0e5c5ab001507262d8800a838f16bc00541c58bfa002a0e0c803001506fe311800a837b) (ReplayFast.packedGroup 6 0x71c21281130386061c41180390cd6021c8f68fc50b0e0b942ed85dd032a12c410a84f12d02483c06382f7004a07040c984e9067e0c6406f8eae842b34bc3b89347238a0bdc20e96210011065615281d303b100e601d844b007239345138ba728360c942774113812210940e381d5022623940d782311c9a1dc433d804a82270ffc18581b923da112c0f68e4c80e30154048800d022606fc1ff819503560c2c0dc91ed089601c40f6c4ef0202421446a841c832b0154048915311ca112c118819502020d1a0cac09111ca112c00680708227046c02a8113054a06540e98101063a13ba0e9c7730d860bda0cac42500a9044e02a94cd10d20274048800d09623934335811305ce467c1f982748227027408981e6813b0154048800d0236107c04e82f70ee61dac2588e4d070a11248cf866b11ca021c8f683fb125a0b04122821503ce008c006802501731154110859914163e4a04ec0550236107c048800d05d202740df83ff032a074c0dc830b23da0cec05c41d3812223948a981af1c9a09440e9419587fe0ba420f94cd0122065447291531f220a8c72682510dda10120cac3ff037e0ba420f809103720c2c46b91ed06be02e61288e4d0896086c20e409d80aa107c411809d0122070c004941b018e346c1288269041e0e1204ec055299a21a408d841f001a027415489071212101204ec41f03ce0ba41258091099e280c04e82a504d60e141c3802307f60c44218841d08b6065204ec41f012212c472684490cd6007c20e86bb07f61f3202ac055017200fc00680910cd6021c47284ab08920aec0328413013a0aec2248413001a161c49b83fb2125027615d81e700be101c3e94055817200fc006805507ee0274048866b010e23942558449037a457403281f3126e161c011822b09f229ba04ec3f7017200fc00680910cd6021c47284ab037a019449b8587013a09d205cc091001a0154038c11b09610156152805500e2086c05c82bb045a1ab41fd834e8173454c27781d90bb6131c00f86a9012212bc366804708f609d443681ad017101c633d84ef22a6190403382bb01221b3c03840b983da027202ac0b9047a015433d93b919fa121cadf40558172086c5018d7500a9086e209807080ab08f484e82bb0742015205cc03d0d0209b400f86a70d5a239415d40b7891a0272025c6ed0b0d00c6005904c80330aec1fd82b9075e090c83f89ee801b012c10d8449001a006405c803101a602dc00f8269098e13c43708059088e127411782f7045236ac224833d04ce47cc1ac8637065610ba133c059065102de025821b00b2003400c80b900621ae4af283090096086c00680190172016401886b92bca02b4239844b0d4211bc35a86b104ce0dfc098844706a21fdc05b851686ff034c8af8399003a0ca4af280ad04f623b417a81c301d251641bf439986520f7c9d9437d82620d42133c0191019086e025800d003202e401884ef04361ae4239811b04ce02341a3c425063b40d4391880c84cf0b1421184ef101a1ffc3fb89190ab1086e025800d09de006405c80310ce61b2c10d90351342023210dc56523e607640e38997101a109444240b98d56127c2a84019801a012c00c849f02010066006804b00321124088846f0d7202e2088c0d3003e131c49440b9809606f400c8059006257941c383851a3a111c224800d03821eb422580d301724a8c8af821b0d6a11cc3c081c307fa199420240b9809606f400c8059006257941c28387060602b468e8447089200340e087ad089613740eb86b508e602e400b851706a206fc541840513de0eac07780a4817357941c380ad1a3a00743c080b709520d4205bc3850222043457285588033003401884ef2c0e13bc3b884d2801b17ac025831d04ce02e405b803100320bbc08d82c5088e112426f84e70826126c9af86b50d7211cc0e095e5015a1eb41c2838707f6101400685592bbe0f6ca7482c08033046c18e8267017202dc02582c50892139c3ba841323f6006218ec04b006202dc05c8267063a0bdc1a381c70aca37121a3c04b017200c405b8267063a0b1426f844914a60bdc11480d306520a242b280750d7247ec5118637020a0d1c32a91732a2a070a194c2f700a6383218ec4a1094a00e417e42678bd6099a184c41f1b89099e05c8031045d02e602591750d56127c05c82630cf609e40d58423084a06ec814426381a6098a05cc04b093e1aac05b803101a602e4131c01f0c6a1c1c36940b98946127c8ba867d0cf61b3c1be827901720bdc0418263260a0996b148199033e1562131c4a30cfa19ec367837d093e09e405c917505ee020c264847104c60e1400e8dcd101a06640f8813a84c7010406181ed05ee020c51d81c301b705841c240b9899245d42b2807523e6265c05c804103da0bdc13340b9803a3734184880d03320e6409d40b78062012c0698263016e1aac36582790c6a178c2f0801f0d9e0da405c807523f648bc06d880c817345d405c821f8846109404140b986d21b3c40640b78bd6098c05b40ad815a02e44e0821f1b09098e069804b018a02fc02c849d0892127c26f810500621594af1859904e904160ea951708e20cf478240318096034c01883c30896467c13284df017e04140ea84711e0904161e1919f04ca098c02583b7020a543c1948dbd0896112419880310812097c47e84112836))) (q (ReplayFast.packedGroup 6 0x7c9918f3b1e721d4c79b42039f823bdc0b88f1a83eb011443e41ed82e23c5a05ed44d0356071c05e415197be2fdc4d88a6a825b033cb1481c703aa02740a8850b01ae04b4605846f092504760d681c1151a2aec53093bd12a2228a06cc1cb0102159c2af83cf0dae394a045c1c101b20b5c08e8abb081a022c451411d93d6070408e84911671047624889eb05ae103449188a28007103445188a1115a211c41385a10102157c001817c81b32a94248807c8007000c3f1407d83820f8c16b840d1142211c2d0807d014e077c08b94eb173901f63f3818707c607b42d08cf700fa1bac363878905be2e7203ec2ab16460b5c20688a1108e227c4438879113a22342d08a15077e4adc12d8c35046e0e6c5928c6920e632240a4832d069a0d2c5a4817b02f203643df820500fa047411241ed96460b5c20688a31072227c44c888710f233dc1df8cdd03b203fc37c85f11726136476282370736170c5928d9b18d241cc64441d9816a33720e9cb2913d633ba0dcc1c926ed0686069915f09e224c426187c725cd065e1fd90c921960cdc1d789ee832b2af45308a7505922aaa0c9c40305c904a6925919f051d043e1d38f0e819315941448584816f00947e984f71fc102ae0128ca6813b0104b2580c8810715ec865406d9c361d2202acd05040633b2025c6ad067a0fec15e9315289a0e2c1d785110f8a0dd449882bd07660e941d7876d037a04f405184ef0186070a00cc00d0032046c044931f00950066706801903862714029404b81a60a242b291f326c2138200cc00d032e193c00c80550096020c198844b233e543c0d0800d060e0f6432b809d1a4e02dc0369028813b0e14910852d17c2177c2b640838156140c21f404b80aa0064006819704520e1c1c283610096020c406820b0f9e1fa432e86570f4215140e883dd0a2a15940f28b550039020e025800d032e08a43f4865d0cae085c007880d04920f746d583588097012c00640558032003417a82f705420a6c0c983d91b5644ba00cc00d032e1fa432e865700320bd417b805504d634bca8785451019015611e8d1d2bca070c1ef88928033046c00c800d032e4abc1c3804b8cba195c40687230a890066006864f087e065c8cf892e801b003402a811b0096043c09480d7051e022433f844b20861b4c9a8809d032a388c0418223070a06e48cf8e1303a600640778d3f0b4210d20e9c385037e0ff4202866502ae058410841b9870a034caba81a107fa146c4c18404834303bc36183228253015408d800d0112043c36b4083870e3fcc041410f801a046c02a828f0112043c08986a90eda04a40c5c1f5008e584412041298236043c0068055004a09d417881290ac63912094c10f0101044e044923b051d043e02a811b001a0224366828f0cfe044426f849b0896035c02581c10ece1dccaf0825f021e0e1c0419659205103061c280c0821f007c0eb80d30ece04c42b5825f11d2577c0cc961a809706ac0de804b0372015408d800d051e112c087828f0cfe1bb40948423022504a6147867f26a205a43a681a1043d012e0dc805502360034147844b021e19fc02581ab08461094376904326a2020c8cf818b09b638ac09441b9821e06f436b410f80aa00340874195813a0e141c38d9505ea0bdc11e83fb0606194c40641938012070a05bc0ab129208a204ec05529a101c608d8fda80ab046c02a807121b206fc04e81b907fa4fac1d083a9035653340488491001a02dc0e080f5070a12c42239163288e543c7b240b780e206fc048805521b202740dc83fd074253340d58491001a0bd424680b70962111c8b180bd870a262205bc0b70cfa19ec363880c816f012c37680b6813b0244038805521b247b4225880109de346c032913b036206ac006811b0962031c0f6848d101a491c3ff85591f3d01c608d8071013a0654a66886900aa43640068193121202f20cac89103cd02f676280bc83270244006809d01ea393433584b100aa06f40c9919f05de134a0c9c09d038201c404880f5037a0034726866b08c6015486c8a03003e1aec3db81e70962111c2cc84cb1dad03d615280c6813b01c40488055001a027408d84b11c9a111c07a94cd0cd621a428b8193038603c40988275084a108c7a283951b560d420c9c1cd012a0bd4246850c81eb01c4a66886900aa2c7c04e8091001a046c726866b21b212c4223843901ea064c17a841f035a017405e83f305aa1f3207ac48d059630fc61b80f50b3202542218a7283273b0474f8ebd0d6610f42ab950f1b72079a04ec09100aa01c404e84af127e1bb40068193084602de17a80b704e9064e038809d095e24fc376800d0227171413a409d895e0154038864b0cf61a0420a96730c82008c03282750f9200342cc88f30b8a087421181d313e901c60068071054a027404880c7022619ec20a8e2d10020b92089c04b0dda200432381d8818f1b343678262813b46bc038c071038e0242038c055001a02442588e4d00e2111c21181bd012a1094078821321b247b42108fdb163e123a038c055001a393404e807105ea0bbc8f6871b04820b92038c09d001a39340e191ed05ca0904038871b12022032038c00d1c9a19ac02a90d90962111c8cf8070813b003425884471c9a01548a9920f038619aca0d919f05de01c65dc85070d65015600680d300aa024404e807103aa) (q (ReplayFast.packedGroup 6 0x3b3402284b6807300cc24880110032046c06083fb008e02243b9876701360a3c67d80a10a76119c88a81f50071028601980d10256090c45a821081375a844a68335231a14ea023c11b0922208c00c810b006603041fd80470ee61d9c15e9395074a352a023c49100320304a668869104600440198e4d096219ac043800f008e1d043a1876b099a1914025c1310216061c4d48530808f1244a668869104600440199395013624b43ce82e907f626a41b8816d1d5a00e693883868033071c01c8089003212c201cc1c703aa1244085818700661dcc36686cf0eda1d9c19e80bb0bca160c023833506de051200cc491038e07040ea8011030e0094019807910463d3c10d803f1ef23ab419c866b010e47b432582e50ff217741fd80190eea1e744d982c1058621bc11b8207022e00e46f6840d165250744504039994632fc47b8bde803300cc3b580fd00a63eea008c4910066004400c804b0122208c05081c701ea02dc01c84b10cd611244bc40b781220164034846f0c82075c277404b8066004400c81d50922042c0c380b7038e012ca8b8089058a0a64224836b0176179492981bb0645012e00c8491016e071c0ea80330022042c0c386cd0d9e1db43b3833d01761794025828f089602e205dc5db0a7902e600c81d50922061c0c692530b0641fc0d0809a816f046c01987b50022006405b876d0ece02ec089828f0d52062a05bc053047d012e0e381d5006606ec24f82bb23e6265c02540a180320044248810b0066533441180a100b201a44db8d4b09de0e841d28256814302440e387e903aa14440c684910b0600e44989498803300cc3da8011038212440f380190ece0284a6682a5272a26dc08040a1816e014c03f8e26803300cc3da8491038200440f380b7001a193c05c80a10032046c424808881734b146aa81f2816f085456a40a183ce00cc3da80110922533441188690142014c0128ad501be21ea050c0330f6a0044006864f0cae4924048811b282e19ac26940118262046c008409b870a02da008c0330136545408587710ed6004427780a1062e0e1c05b805904a9028600880b901361dc427780590ee602840f384710ace40fa050c03300ea01643da919f0586124405085992bc502e601987b50ee20044277919f04821dac3b9808900ca160c0f3802301360014044866b00ca0b0c2488025017202860128b831bda2b52008c76b0ee6042c04d81c100661ed40c380c305fa467c26f80a100220224048844729ea099405b401181421dcc06182fd09be00cc3b5809b0216061c03980750f3a0044739800104120fec1bd84fe802302843b980c305fa004426f80330f6a467c0858187088e11c422484730532126c9299147258e099417f40a189221dcc06182fd09be00cc3da919f0216067c907809b2a2a070400e8641011202842238449020a432486595d90ab20bfa050c10b030e39cc28984788137124408588230ee2046c3b98089037601bc8b984f081271294048404f870a0ff42024033809e06ac240811b03820654019805517062edc5b189b107d6150c5d2870b1729015608d80810122159c72440338236120403f803301221582019c07f032a120410f89b1277a227c451884d209e21d402a859903ce024caa5938b20ba4eec22c8239015202bc08b81190f121f6c1198235039e07740198863102a07fc0fe8c11177a237c604409380aa16640f3821f277a227c42681950782013c24089b100fe06fc08d81c10922312c6eb8d05088e028410d859d070a52c464c4055843e06549de889f109a51ec4508847114620e424089b100fe0704a75811701260094625805501c24eba049c195043e4ef4450884729d6047c08c81171692050444f884d28f6413c453889d009e12044d8807f023612440c4938b277611649ae80a701521e243c986eb004a024c67180d3001a13bc120915f02a2026c1ec8307284e4a0c1a08115070a0d744a5910108a2018c7144093a09e11643c4935d0bf61f941e0817f0ea2071411c870b0a96079c80085010c36053404985c710421314489421f832a087c03f8195009e046c0e084810922009411180e1197e32cca62870b2c05088e6108c1b0e16305c05982fa832b013c08d84810922088c20688a1108e08a41fe81950142079c530807f0b5a050422880d51055028602781bf038a0ff40c4850b04360584a26838305ca1f1c1f3806f1f363bac07682b101420cf4123844d058906560278223092210a40e081948453088c0278491085207040ca804f0922046c1118385044a120420688a1104e06fc10d82290f6e08ac03f94db085a38d43b98e231c6e47243ed8e388457013c2488a608453013c0df821b2b6606bc8148773220d08960f387cd0f560b4a111c04f09222a3210fd2a7038232fa10dc1c50a1639aa104c091070a24ea0b8c1bf031a114a042c767247a02da027c1bd004a013c5c18ad516c6187c4e1404f837a03bc027876b1d8a23d475f404f823606f40429113038603bc10d8ec51d923b5c76d8385070e0d141ed8d4b009e019c03480651d723b441268ea50d3e11ac0b888bf1d36470c197820900460a2c11087731db1086e0778ec517090216048821b010a159c10ec11b1c91086e07784e5012202046fc4217870a05a403f84b8842b2edc72c8b82842349c427a420783be081c1c386dc840b) (ReplayFast.packedGroup 6 0xb148cf8001011211c4a8b813d037e06240e080050066112414c844b088e0dac05d818d24a6100400e81a102de04441868a95070a47cc08b813b2bca50941dd85d10586004444f840d14aa19e45c0944f167d0046426904f0022297c9368a5880230f2c143400f800200cc36686cf067a0044251849f094e004c0378613214e07540e087730ece1db405d800f07fe00548f99413213a0ebc1d2813d014600841a9401580660fec00880130c26000436786cd0eda02ec3b981d500de429c253849f09460cf40b0813d0b0a17943e280c70a6a265c233801f0e561482009c0010022129c2518033001e0ffc22888b7289a47cc00b4011800a070c00086cf0d9a0cf40028033031200443b9876d00260e141c39061023604a400a804d0046006447282a504623edc73d82531f5500663b9811b002201340d79396802b454ca74828e8027046c3b68773006600440738005003200a400a913b0025005600280110066039c00c8029002a1db43b98189051e347c009c27b002500a68a9957103ea0a3a00fd153238e119a00cc0330022005415695330eda1d9c3b983ff037e062400086cf0d9a034c90381af003e102c40e85310032109c8a984df051d006600086cf0d9a1db43b38033002200541569207003e54cc0d7818907fe102c40e877b283e1dcc0e0800502520f9419f8213013a12d42eb8b50802b1d9c3b9801100660ffc0df80010d9a0ae40d789bf0ff21f342e281e680270014067876d0ee6174415285208023046c01983ff08a2004440082a500ca040489d877300660ffc22887670eda0aec2208520802300cc1ff8451051e0044220808480231d9c9ea80328003001401980910236070c1ff800100220a3c33f923b0cae1ab43b9816b0066046c000800503860ffc0088091051e06bc073801303ce1aa4356804f0b89004e33f876d053e161c35480ba8023482c879806f08a1000608d8005038600cc1ff80910112434c0008343035e1ad44958208800300140e1803307fe024408d80890022004c00082c503821144a26815f0aee05c41c2839721d100469288a3f08a1003e0e18005802a0094008800f01220f8c1ed80050236004c87983d507920f5c29781eb03cd0016008800f0122001401940158022003c0488033002a001608d800500260fe414790d300de005e3b98146802b003c04880110236004c87983d5092e1502007c0110922042c0198019002e0ba400a8385070e0f6c181800f0052071c01c400f803200541c383db00660e141fd81870606486c008800e805300541c2838706060f6c019801705d200640088491021600a401cd0c9219627bc01c8a828053006400a838707b6010c019801705d20044248846f0ee61dc43b582c5233e00a49078a530ab258e434484e2805300cc00b82e9233e006400a838707b6010c0088311070a0d14085828303be49c418b812f08ba0be412186690bc202941518d2d1b0200a401140438216060200ac033002e0ba400c80110922042c0128015008611c43b8804b1a9605b402c83db09d60b645f58af113d6313a025c4910032005402181c71276005c24880150032010c2bf8773038e441a023d0eb0bc9010e01983fb0aca010cb50805b0f3a1472021c56500660fec495918f0d6a18b200ac0190922005404981c726fe079c10b802d91923f9200ac01923e6005c248802d0086005488a8c011275010e248810b0066208c0348d4b074a3852016c0170032042c01983a1054e060400ac491005a05a400a8254805b0064019801705d20044248847104aa06cc00a40178032124408580170086011c01681c708de012c1d080568097042c023802d003211bc0e391f30086005c248804b00af352c24a404b892200cc1d281ef033616fc36440478066042c00c8043002e0044248818707f6011c0ea80730aee012c1d3819f0bca06ec04b8007010e0c8a025c04b00e60d940198019002e010c023857700ae042c23781c703aa0fec0e08011030e352c05187e9067a1b3c162844d2bc20bfa039c0570066006400b8043008e071c0858491103a352c00a85d080af012c00c8033002e010c023846f0216071c0ea83fb0022061c23f857506ce015c03980a30106066c04b8467000e19aa039c49102160e9c6a580150645015e0e381d50922042c0c380331d9a03ac87581850566091c19e87750d0a0bf2025c0330032005c0218047038e0fec248804b08fe15d48c783af0762061415b404b8066006400b8043008e07541fd80110216061c1b9892b00ae0ec42bb881f1a89011e2b290cb1ee2015a021c017003200cc039847300ea11c4065802d07f611d44954017803200440c38033070a0e1c1fd83db0606486c00b800f801e01cc239847104ba13340254017870a0e1c1ed803307f6042c00b8317132a07940298d96802f00cc248801100320e141c383db002e071c1fd91730086090c0f282b70bba0d7c1b080c8808712448b98019006600441c2838707b6005c237810b07f6061c181921b0cce133408d81311f4a03340218a53008e156200bc3fb002e065a023c6cf228e0e2a00bc10b2d4225340b3918d06be0adc00b81a3047a033201cd18d2a2500b60f38491070a05a401690751e29006600c81e700221244019804702360304147808907f61dcc3b3809b014233ec01c820b00ee55d4ad082108143)))) (q (q (ReplayFast.packedGroup 6 0x5ca928cdc83af282400b811b035a075c67c92a719f2034c67741d78abe07562b380332031066e0cd863a82cf059c00641d198c629fca92812c83370b8c0cd41cf8aee10ac20040298bf202cc0bf87e529ae212c4288855108222cc4a0850109aa116421c87890051006600c81e681c30b8c0b28a750eba038435e897309f601e422f80888383455c54d41bf87d235aa00cc5630102154c00c83c881e740fc0ba8e5f01e63a6a009c02f020a00e2000c0010025003e000800e826304c410d41bd8262081206cc00101b106ee0008524830700040c141b380020e8a0d1c0010839068600083ac833f0004ac6419b800213ca051c1310145008e0008022832f00044524165800205920cac00103b5063609887f8831700047ab4185826219520c0c001163d05c600093b282df04c4929416d826214ca0b5c00126f905a6098858482cf000484d415d800242620abc001192d052e0008cbc828f000462441458002340a09ec001195d04d60008b368267000459c412f80022c32096c00118ed04ae09885e482530004602411f80022aea08cc0011495045600082f281e300040784113800233aa088c0011975043e000880c808f04c485380468217000457080ef01e2462458440fb844e03ea082c187020903ee29480fa820b418400441018262142c0e58eb529c2160a07ed3991c9d03ee1f8811b1ff903d6a868199025903ae325867d27d903a606280bf003a1004a3b4099803a190c04c837681cb0f7418187e7041e418490d80c90a89037608d901881a7072438540d18fce3532066c1311a11032e1fe845080cb018c0328450819307040e840c781a605ba061c1cb04f9030600081f68177000484740b983960de205bc001087d02b60e3839c814b0004a5f40a18002189a04dc1cb058d025e0e3847c8127071ca8b408d8212281a042c0012069020e0d689a280ef071c47340758392542a039c0010dd9016e0008bb480b3034c31a405780021b4a028c1cd153d013e0008bb2809700045bf4025804a2fba021c025186100f60128aa08073000417b403583960bb2019c0010dad00be00082f4805b00048f74029838a151a011c7cd091100860008a0c803f046c7d940199266392200bc02519ed00563918d6e80270fb4b199049113a4e744938c048023070c2178133070224ea007d36b20c9001613a87cd000a06b404a814f0296291458292a72a962ca457787cf001e06f421e400faa4a0b340068ac2800b1f340b48f3c800306f400281c3037e062400780010066046c00882e90026240c38d8427006a33f43a18a29004202fc17e86650892494c05d8016802700cc008823d05d204f408d83ff0382003c000800500260224162833721b611c400c846904c20e1c4e880150ce10066019823d05d20ffc0df81890ec610cc38482bd282611dc4b04013806608f417483ff037e0624002819d1c32007c89d8087066e436c13d810f000e4b74acf84328023046c007801100260e143e691068027004c012801103ce186c09e811b00660ffc0008017028206bc0ae8157003e117c23f85651ee2432402880190cae03a42808517089e1ee403c85990b4a05ea00bc03307fe008a009c011023600cc1ff8013002e008e22880e7003e1594865892a802f046c0078001006606bc0ae801f0aca005a00fc00f000247c4044401782ba0ffc23f8f7121920aec02880e90ee2294ca8f931e802700cc1c28021002606bc46b8254802700cc3e6838503ce0ffc22885c511fa195c006802c8023046c01983ff037e07040078001000a0044a668c9f04364d9c0098385002e2d0c00f84510caa0804726823108de1d8c3b89413011a25f4017401f8236003c0008033035e47b4726803f23e613bc3b187710575005e0008013070a00140088c9f027a046c0078033002e06bc0af91ed2276393401f91f30aee00643b1876b0a4100661ff81bf03120b043ce83a5076a028a00bc385000a53340df821b26ce327c019800f0caa080401f803d00321064275824f1eca1ef2009c011000a53340df811b04364d9c64f813d031207040078001006651340b080e711ca44ec726803f08de005c00989bf0032007c397836305460acc3ba401f801e001401989610d1e0cfc19e83b907ca4b9c01784eb06da07ec75b40198ee201344c4401791ca00fc2768231016e4b9c1cf896080270044019944d01ce44ec4728161000a53340df811b04364d9c64f81c10026005c02685050ff9005e01f8005299a4d9c64f85a1050a47540268d0e80270044a2688e5007e00cc073913b01aa058400281bf0236086c64f80790382003c16182a30ee2013c3db80230026168448882cf1ce239dc11087bc802703ec41c88a3081a04d2008c13d023600cc1ff81890382003c00080052a2e022416284710022033c009944d02c2039400a83870f1e005c02787b70aea006414e801f004707e41e692610a09007e06e84bb1a3234dc0b98d428033003c162848b00260c0c00280cf011200cc1ff81bf031214d404183a7015a0c4c19384451a8216845a340178002003c0448471058a0584019944d01ca0e1c3c7800505460d84599916300a628ea00ad44d01ca05841628089031216d42db89610aba0a5415182b30eea0bac7b94013800a033c00782c5233e02241c291f32bca0c9c741898d08fe0f12008c00f0236) (q (ReplayFast.packedGroup 6 0x57c89d81c7007247b401783e11c9a08f40b891f302d60b0202cc10f031e115c0d7803906d248540d880bb0345015e05980b117d5014e0878025031e033c138826f043255c40e387e708ae06240b081b1236648cc3d487a7011a067405b4037832a255c0cb4025804a02140878027006e01440c781c7004a015c02c8053042623944c4844b04620e1404b80c880b3015c0878027006e01440c78457004a03345dc82130179015e0878037031e115c0af81af02c2013e320804e80a3071c098404f870a1b6a01bc10f004a009c025818f08ae071c00480370b42013c0428e27272e05d40d78ef3013a0c8a027c2e305b62f5a025c0f5003100de013810f031e115c0e38025010a3e2ca51809d035e10ba013c1d50011009600481d5021e1c8c04783e10fce00240c781c708ae365400a8021004a13bc716805904f202fc062840125ce0b9404b877b08e215143e58027013100966ca81c7089612b401280bf02de1004289818501e200bc7a2402187c2005422b81c70e46023c3f3801d089600940b7961b00410096063837708010086224844b038e02fc0b784010a261444056846701d2196c3e5401d88ae071c391808f0fce13bc02c828f0f720b1405f80c508e2073c2a28369003a04ec54a87b2802b071c06c400b8fc2156c7234009804a002400a813d254e0442004c0150042009409e85f50012211442691d71ede044c096808f0f42002a004c025002a04f409185a1001100a60e3882711b2149c280959d02d1009600a814513620b7402d4021802a00840a280531361008600a818f027a06cc2d0812312fe213c4238008802b0054087401781620b5c6c44015804204b4090801702960f0428c80150052044c2fc80b328f635acac58b4110a2213c1c982dd1166222418a8025006e26aa014c019014e014c6c44019888e07242c740158042063c0e1801907fa005c0e480290226111c3918d63002a38b426482b50cca04dc22886d92b0100a60c781c3004204b40a585f9009a562a010c019031e070c00b814b021e034400d81130bf23bb45a08147047a04a200dc7a907de1b840e484471cea23040f4862f214900660ab814b003206fc0894019802e052c1e0844702ae523444f88a1109a211c413801904ea1a5c0874019a86628e408b87890475005e08d85670102063c0e1801b0032005a00dc3cf0396026c1c28e34801700340254009a9d6012a000c1a50012063c0e180210002159c0db4001835a002c00480010036044c2b9807f009e0004005801b022612fc0d68009031e187c9538183039200a2018c5d122e640a2010c0210002037c0d2856711c20182010c00b0012000403c85730226006e00580090106034c95381448017002c2328008801700240c781a50036002c0e1401b8002037c0d2856701020144030400b80360024211811b0042002c68293b717ee00c4aa5815318d900c600081a501de03c48c48c3a801700240c7800101be06942d0812300c23c2488a91630015008600d800101be111c0058ec8803700240008021031e069400d8ced04ee07449db8beb0846054c07880ef231230a2005c1a5222a3b340058031003a01bc147402180120004059830500421d5457e9483106e0e249e440218012000406f861f1a7a4a041c488d110c24f8a00dca090013002408f80090002037c30f80210352217441c801b14c10086000800901be187c0d2802101de29d403082d102e63fe2010c0090002015c54681ad02922a040108abd01be01f453586f714c2006c41e928c80fb0fd47cb8009034a29840b3830e80430fd40048001157a069454d80e311361bd453a8a6b05ce08f47cb83d314fe298418780210f2e0b840cf8fc880c3046c76b405191c20872004c00101be187c00486ff05ba015c02d4009812a052c0308bdf00a601440048ca280a3000406f93d1016a20dca4188791f71002604a814b00020184029800901be01f408d80c30ace0142061c11b018606940e696a10601030e08d83e3018603662238a71026202da061c11b00a632cc2d080ab80723eca03ec05300723afa030c095029600243f38001034a0184651802b01de03c48c48c2280c302540a5800101be038c61181051216217441c801b1705015e00080df0c3e0b8c37f4051808648dc7d940438abe037201ec1bb00ad000600081d2801302540874001812a00043f6810e8003079401e81ad000200240eb805119560b8c28f40018002075c00480510c3a06940214001802e00040eb800900a218743f38aa519560414171891d191100060eb800900a200045ea4009958e01f45f987e7020a002409f801719563224677892702921684450884700c1010e055818112e2010a03ec017034a03bc2c88cab1d8a14dc493889d2092069c08d8927114620e44b980ff00f205cc053903e807b077c0f281d902aa075c03e8a85007a0b5c06c8003153901f60ec81550102159c3f381a5030e07ac1df88fb1142050c423811702f60504061807c83d707640aa80ab03ab157c08d81d483b3075c0288a11195505560aa8caa83a7075c552415582aa069422b81a500fb01f40e9415591f6228c48f8839113e22640d281c702aa111ca868291241e13ba0aac2d7002e33740ec86f909ae040c0aa86fa83cb043c0efc1d7035a025455141dd82363a2a0edc42305fd075e23281d719f2) (ReplayFast.packedGroup 6 0x16640878007124e228c48f800305c607540e486eb0fee1d7c80f87d500160a4c3e6902080170004003892705c6000c0ea81c90b32043c3f3889d111a2bec2918025160d001e00081328007043c001849100022c3c0008b29000604cc00089271146247c2d080070dd6370c3c482df15a9001e000928d15a9000e0048a8d0012047c00c85a1002e070c00387e700120b8c49380031146228441c891f108e209c54d801d03ce01c40c48009070a29841fe830300fe1b149468b49005a040c00584d1063d00762d080710fce071c00e401980122aaa00bc0170386005c0038019004e0004594879b024a0f8c2d08b17026617c407d82e3124e0ef428488a102f2236c0a0957f00520732013c00115f5006600b8001161d005e24880170276002403d8018802f00242d08aaa800f005c004811b000e2a1c2d0802f1f66009c0478038804f002400b8007004e1e840068a54804f002400b8007150e168408d87d102760e1c77d400780aa005c004803d002e002408f8007002e070c00488a3123e227485e811b15560474552807b0b4229ac070808f0d7e0c84038401d801e3eca003c11b1b2a005c0e18009000e079c2cc801d057e04ec013802b006601e40be8041908e228401ec927023d00ce3f381090256131c004930506fa15141f78e23066614e4112402b821a586c9b3838e804f0afc8a18a6500764c1200ec00703ce166400cc11b1e11001e08d8017038600240038019003a0334073802700461c8c0478641018d009e00b811b1b2a00240108a6b05ae00e451d401d8fce00240cd80f102ca080c0078efe803336540e18009028205840d78a81003201e40bb8847114200bc81b401981ee008401c40078236365400b81c3001204ec0f88007003205645329367016d0066004811b002e070c6ca82bf02760064066819b004e112c01d8041003a04541914027802e0024b0d819302d211bc8e4808f023a0542003c7e7000e06d40134007800e586c215402782760f7415f811b0fce03b401382af133a0fbc225803b0181009e11e8023823a29aa00cc3fd01a20584a2680e508d9005e000801700321244594849100461f9c08d85a1004b004c7d940198002005c24880191651008e0008abf0056575a00cc0010b421244004808b15be506c0478d6d00e1005e24880011652168400b8001021604ba00bc001025e00ac56c82db023602aa004c00100120064021810f004e00cc01281e70b32005c03c89271142211c0be811700362ca49eb814f0282322c06580d512e5006e0e4844700ea09642a640198066005c03c8027004a079c2cc810f003631641e38121024e05f4422884d0322029c00c8cb28037005c01281e70b32063c01e801b193e077200dc18f021e00940f38599004e005c019885f003600f40478cb30f12284c4bf401b8392111c00d8e750f5200640688c6f047637cc0668022807b043c0138033014e006405880a717be00cc01281e7021e023c6598789008a01b2019c02503ce16640c78049002e01e40048033007a010c2cd8ce2807b00cc00b8079004a079c2cc8cb30246328c38191d68067063c01281e70b32005c019819d03b900ce059818f2c06005c03c802503ce166400489271142211c0be93d7024205040a7810f07c2005c42f8c63190a06243d4850f07fa0c0c03281e1130d005e013802503ce16640878009006600f40238043124e227c450884d110e211c4139389002e338c500804d0496013c05480af00a61e243d487e305be318c3608121052e041c18d814d03c5014e49388a3123e0f8410c86eb251a2e52027c04319c6072417185991b12077463195270f5209c47dd404d831e0126067805703b9005e0048047124e227c43c889d11ba010c01281e705c6217c01980270b32043c0c781b9009a05440588017168231b42dc85bb071a322c068823727b61bac02483ee809b06e40218599011e01263c482df17490116087808f0f121c8c01383c1072200940f3817f0032126465984bd0bea048c2de8caa807b00940f38599043a01fc1e08b828067009c01281e70b32043c01980450392035c3558613007a528a022c02503ce00240228047804a079c2cc8ce5043901162cc8043043a01fc5d24033831e00cc0e1404385c626c2019c027004a079c2cc810f0312010c3f3818f0236528c81f80331afe09c41f09305043201140468eb102d9010e012861303ce06bc08d828f00be19fc0394033831e033c02b8e8a804b002401285670086009401940378fce04240358046805f000402680a0804b063c0e1802f01b600dc0c781c3004a071c0269396806f071c0c78037031e070c01281c7009a3ecc0f68ef2805f063c0e18025005e06bc0af8161009e40a2017c18f0386013401281c7005e262401bc131042500be0e3893a804b043c017802500ee00f2012c037005e0094087818f03861f9c00781c7220e460c3fd87f7009211bc04b80b91ef101263bd91c91bbe0ff47778063050244ec1b883af04fe00e201bc02f038e009408787e7021200240c780371b2a10bc16280930092100c09581a12b061d3c32e864d1716461c0b981bc806f00bc01281c7021e00240c78457289a03340788549006e03f2017c1c7021e063c029845702c206bc02c802f011211fc619903f220e1f5c3ec83811c96409c19980f2805f115c0d781b102c2))) (q (ReplayFast.packedGroup 5 0x4da006c007012200040e48131127e002c13a8003012a08ec223844f033a239421284b6801300140098db900ce57c2000d4cd0006002c0488007001e00040048dc7000a15f40e38587094e076a004c00f02360042000c001000e2ca4001800b035a003c04a8009001a00548d780170632006436282e11fde46947e340198002001c56a4017801e003400580031b8e1f3200ac00b0006001c00880139b8e0012008c001000602540038b290b42002c0d68010801b0004001800f012a001c59485a1001606b404881c7001a004618c84c11e150036a6680070006003c0058dc70afa0f44048800d007e078418380970f95003600080a5000e000c0d694cd0afa02440e380951652021c03482e5031a14443578011001a29049538ad2802300040038b290b42000c0d680950012062c212828c801f53340078002801702440018013038e5334098800b001f00ec04a81388017004c04881c7026200440078003001642ec34582730691003e0098091038e000c098800e80270044009800b134d004e00180110f9a1dec00396b3127e36e2008c007002224fc0098003000e00440028485001d004e0018007002200140098485012207241fa8423035a0dd4abe844d01d5004e003893e802302440e38131000e000c008809f08ad00460008011000e2ca42d08091038e000c009858702d2129c3be87ad012a10940ae8683051a0022009c00729310046001800b0e5e5764242865f02b602549b38dab1b9e09ca007c1ad0e5d002e0d68002800b0014000907716610026000800702324a9c09a40078356000e00380030015001e24880068007001c24880110012000c546811f124e227c82781c11579000e004811f0006079c0048a8d0fce16641718071001e007a001c003039204c400480230006071400880070a160f843f38189025607240098161002e24ea009c0110006004ca9389ff0e9e10ea009c007070213f449d8ef9035e103c12a4011800e062400180110922043c00980510042012a009c0130022000c087801b022e07240038491088e00240f38599008205f40bc943300f2050454080d70f7223f406540138006004422381c9021e118400680070922002452a4011800e1244005c00903aa047a003c001161e070c00381d50006043c005850b027e07240098381002200dca4c84fd04aa066477c40118006001c0ea81c905da040400884a108c1004e001800705c6075408787e7030e002c1f18015002e004c7cf40178a16071400b820d06b60d54051401786ba0d5c051400b8002079c00382e30b32043c49388a1104e000c0ea800b1b861e2451c8b070fce0724012400b83ce) (q (ReplayFast.packedGroup 2 0x3600184250846001c006400b800610942118007035a0154005859900ba00340b184710069002e0018417084a108c08d800f000e0004a5194a70015003e0038003012a108c212852b001b0004018400b8002528c8b98f8a8013025400140018006002c0488007299a00040e48131127e0024006803b012a) (ReplayFast.packedGroup 1 0x3084600140008003084a046c23380f9205206ac8ff40058012001415f800c800b000c2128423000e00040058005001a40a4646806f0069)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38405 : (runProg 6 (evenMask 217) (s38405,get4 s38405 0) p38405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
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
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h80 h84 h103 h104 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38405 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3209,(R (R Z7743 u40 40) u104 104),(R u1 Z8 1)⟩,⟨Z957,(R (R Z4617 u63 63) u127 127),Z957,Z957⟩,⟨(R Z1604 u127 127),Z5501,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2358 109),(R (R Z6756 u40 40) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3545,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1147,(R (R Z5137 u63 63) u127 127),Z1147,Z1147⟩,⟨Z1818,(R (R Z5671 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2552 113),(R Z6985 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3774,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1278,Z5253,Z1278,Z1278⟩,⟨Z2083,(R (R Z5846 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2759,(R Z7245 u28 28),Z2759,Z2759⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4280 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5371 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2236,(R (R Z6420 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u113 Z2933 113),Z7575,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,(R (R Z7801 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z993,Z4668,Z993,Z993⟩,⟨(R u128 Z1650 128),Z5540,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2409 109),Z6812,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1179,(R Z5168 u103 103),Z1179,Z1179⟩,⟨Z1848,Z5723,Z1848,Z1848⟩,⟨(R u49 Z2589 49),(R Z7057 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3830,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1337,(R Z5290 u103 103),Z1337,Z1337⟩,⟨Z2156,Z5978,Z2156,Z2156⟩,⟨Z2779,(R Z7346 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z712 80),Z4356,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1484 93),(R Z5399 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6488,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z2979,(R Z7636 u28 28),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),(R Z5057 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,Z5575,Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z290,Z3656,Z290,Z290⟩,⟨Z1200,(R Z5194 u84 84),Z1200,Z1200⟩,⟨(R u45 Z1879 45),Z5759,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u60 Z2639 60),Z7111,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨Z1358,(R Z5317 u84 84),Z1358,Z1358⟩,⟨Z2179,Z6074,Z2179,Z2179⟩,⟨Z2817,Z7386,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z819 80),Z4452,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1503 29),Z5426,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2302 45),Z6552,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3009 60),Z7669,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1124,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1124,Z1124⟩,⟨Z1770,Z5618,Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z6910,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3724,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u8 Z1220 8),Z5224,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1960,Z5800,Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z7154,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z557,(R (R Z4186 u63 63) u127 127),Z557,Z557⟩,⟨Z1395,(R Z5338 u84 84),Z1395,Z1395⟩,⟨Z2214,(R Z6360 u28 28),Z2214,Z2214⟩,⟨Z2867,(R Z7517 u28 28),Z2867,Z2867⟩⟩,⟨⟨Z904,Z4564,Z904,Z904⟩,⟨(R u93 Z1535 93),Z5466,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z6632,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R (R Z7708 u28 28) u40 40) u104 104),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3310 128),Z7752,(R u65 Z21 65)⟩,⟨Z962,(R Z4623 u103 103),Z962,Z962⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5514,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2362 109),Z6772,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3566,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1154,Z5144,Z1154,Z1154⟩,⟨Z1826,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1826,Z1826⟩,⟨(R u113 Z2556 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),(R Z5260 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2107,Z5855,Z2107,Z2107⟩,⟨Z2764,(R (R Z7265 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4306 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5377 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,Z6440,Z2240,Z2240⟩,⟨Z2946,(R Z7581 u28 28),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,(R (R Z7808 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z1001,(R (R Z4690 u63 63) u127 127),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5558 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6822,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z249 8),Z3620,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1183,Z5176,Z1183,Z1183⟩,⟨Z1858,(R Z5730 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z7066,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z491,Z3856,Z491,Z491⟩,⟨Z1344,(R (R Z5297 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2160,(R Z5988 u28 28),Z2160,Z2160⟩,⟨Z2783,Z7353,Z2783,Z2783⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4366 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5404 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6500 u28 28),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2991,(R Z7640 u28 28),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1091,Z5067,Z1091,Z1091⟩,⟨Z1750,(R (R Z5583 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u49 Z2505 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3677,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1206,(R Z5199 u84 84),Z1206,Z1206⟩,⟨(R u109 Z1906 109),Z5769,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2648 60),(R (R (R Z7120 u28 28) u40 40) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4126 u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1380,(R Z5321 u84 84),Z1380,Z1380⟩,⟨Z2184,(R Z6125 u28 28),Z2184,Z2184⟩,⟨(R Z2836 u103 103),Z7494,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4510 u63 63) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),(R Z5435 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),(R (R Z6572 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7679,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,Z5097,Z1132,Z1132⟩,⟨Z1788,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1788,Z1788⟩,⟨Z2522,Z6925,Z2522,Z2522⟩⟩,⟨⟨(R Z347 u72 72),Z3741,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1231,Z5231,Z1231,Z1231⟩,⟨Z1970,(R (R Z5810 u63 63) u127 127),Z1970,Z1970⟩,⟨Z2731,(R (R Z7180 u40 40) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z561 u76 76),Z4218,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1402,(R Z5347 u84 84),Z1402,Z1402⟩,⟨Z2220,(R (R Z6372 u40 40) u104 104),Z2220,Z2220⟩,⟨Z2873,(R (R Z7539 u40 40) u104 104),Z2873,Z2873⟩⟩,⟨⟨Z926,Z4583,Z926,Z926⟩,⟨(R u29 Z1554 29),Z5479,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),Z6719,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7714 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R (R Z7774 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z982,(R Z4636 u103 103),Z982,Z982⟩,⟨(R u80 Z1638 80),Z5525,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2381,(R (R Z6798 u40 40) u104 104),Z2381,Z2381⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3575,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1167,(R (R Z5156 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1833,(R (R Z5697 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2575,(R (R Z7014 u40 40) u104 104),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z447 65),Z3816,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z5271,Z1307,Z1307⟩,⟨(R u109 Z2121 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2771,(R Z7321 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4312 u63 63) u84 84) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1472 29),(R Z5385 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2245 60),(R Z6452 u28 28),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2956,(R (R Z7597 u40 40) u104 104),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3363,Z7823,(R u1 Z42 1)⟩,⟨(R Z1010 u28 28),(R (R Z4708 u63 63) u127 127),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5562 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6830 u28 28),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z261 8),Z3637,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1191,(R (R Z5182 u63 63) u127 127),Z1191,Z1191⟩,⟨(R Z1865 u104 104),Z5736,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2613 113),(R (R Z7087 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z503,Z3866,Z503,Z503⟩,⟨Z1348,(R (R Z5302 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2166,Z6008,Z2166,Z2166⟩,⟨Z2787,(R (R Z7362 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z756 80),Z4404,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1495 93),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2279,(R Z6508 u28 28),Z2279,Z2279⟩,⟨(R Z2995 u124 124),Z7653,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3455,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,(R Z5073 u84 84),Z1111,Z1111⟩,⟨Z1755,(R Z5600 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R (R Z6861 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z298,Z3688,Z298,Z298⟩,⟨(R u8 Z1211 8),(R Z5204 u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1943,(R (R Z5778 u63 63) u127 127),Z1943,Z1943⟩,⟨(R Z2675 u124 124),(R (R Z7137 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z528,Z4146,Z528,Z528⟩,⟨(R Z1385 u28 28),(R (R (R Z5326 u63 63) u84 84) u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2188,(R Z6192 u28 28),Z2188,Z2188⟩,⟨Z2840,Z7505,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4531,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),(R (R Z6602 u40 40) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7691 u28 28),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1137,Z5110,Z1137,Z1137⟩,⟨Z1800,(R (R Z5642 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z6952,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3760,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1249 u84 84),Z5238,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z1974 u104 104),(R Z5826 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2743,(R Z7227 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4250 u63 63) u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1407,(R (R Z5355 u84 84) u103 103),Z1407,Z1407⟩,⟨Z2224,Z6384,Z2224,Z2224⟩,⟨(R u128 Z2881 128),(R (R Z7543 u40 40) u104 104),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4587 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1565 29),(R Z5486 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2334 45),Z6734,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3180 u64 64),(R Z7721 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3319,(R (R Z7797 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u80 Z1644 80),(R Z5534 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2386 45),Z6806,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1173,Z5163,Z1173,Z1173⟩,⟨(R Z1843 u40 40),(R (R Z5707 u63 63) u127 127),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2579 49),(R Z7042 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3824,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1330 u28 28),(R Z5285 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨Z2775,Z7336,Z2775,Z2775⟩⟩,⟨⟨(R u80 Z708 80),Z4332,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1476 29),(R (R Z5392 u84 84) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6468,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z2961 60),(R (R Z7608 u40 40) u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),(R (R Z4720 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6836 u28 28),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z272,Z3644,Z272,Z272⟩,⟨Z1196,Z5188,Z1196,Z1196⟩,⟨(R Z1869 u104 104),(R (R Z5746 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2617 113),(R (R Z7099 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3875,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1354,(R (R Z5309 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2175,Z6048,Z2175,Z2175⟩,⟨Z2794,(R (R Z7372 u40 40) u104 104),Z2794,Z2794⟩⟩,⟨⟨Z776,(R (R Z4420 u63 63) u127 127),Z776,Z776⟩,⟨(R u93 Z1499 93),Z5420,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2297 45),(R (R Z6538 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3002 60),(R (R Z7663 u40 40) u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1118,(R Z5081 u84 84),Z1118,Z1118⟩,⟨Z1761,(R (R Z5607 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2513 113),Z6894,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3710,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1216,Z5211,Z1216,Z1216⟩,⟨(R Z1948 u40 40),(R (R Z5788 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7146 u40 40) u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z551,Z4164,Z551,Z551⟩,⟨Z1391,(R Z5333 u84 84),Z1391,Z1391⟩,⟨Z2199,Z6272,Z2199,Z2199⟩,⟨Z2853,(R Z7513 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4551 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5459,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),(R (R Z6612 u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3060 60),(R Z7703 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z141,Z3528,Z141,Z141⟩,⟨Z1143,Z5117,Z1143,Z1143⟩,⟨(R Z1813 u103 103),(R (R Z5652 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),(R Z6971 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3764,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1254,Z5245,Z1254,Z1254⟩,⟨(R Z1999 u40 40),(R (R (R Z5837 u63 63) u103 103) u127 127),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2750,(R (R (R Z7240 u28 28) u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4262 u84 84),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1411,(R (R Z5365 u84 84) u103 103),Z1411,Z1411⟩,⟨Z2231,Z6404,Z2231,Z2231⟩,⟨(R u49 Z2895 49),(R Z7567 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z936,Z4596,Z936,Z936⟩,⟨(R u93 Z1582 93),Z5494,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2338 45),(R (R Z6740 u40 40) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 Z3196 128),Z7735,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3304 128),(R (R Z7745 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z958,(R (R Z4618 u63 63) u127 127),Z958,Z958⟩,⟨Z1606,(R (R Z5502 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u109 Z2359 109),Z6767,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3547,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1148,Z5139,Z1148,Z1148⟩,⟨Z1820,Z5674,Z1820,Z1820⟩,⟨(R u113 Z2553 113),(R Z6986 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3793,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u93 Z1281 93),Z5254,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R (R Z5849 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2760,(R Z7246 u28 28),Z2760,Z2760⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4282 u84 84) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z5372 u63 63) u84 84) u127 127),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2237,Z6426,Z2237,Z2237⟩,⟨(R u113 Z2934 113),Z7576,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z35,Z3328,(R (R Z7803 u40 40) u104 104),Z35⟩,⟨Z995,(R (R Z4670 u63 63) u127 127),Z995,Z995⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5541 u63 63) u127 127),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2412 109),Z6815,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3617,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1180,(R Z5170 u103 103),Z1180,Z1180⟩,⟨Z1852,(R (R Z5724 u63 63) u127 127),Z1852,Z1852⟩,⟨(R u49 Z2590 49),Z7059,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3832,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1341,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1341,Z1341⟩,⟨Z2157,Z5980,Z2157,Z2157⟩,⟨Z2780,(R Z7347 u28 28),Z2780,Z2780⟩⟩,⟨⟨Z722,Z4362,Z722,Z722⟩,⟨(R u93 Z1485 93),(R Z5401 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2259 60),(R Z6495 u28 28),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2982,(R Z7637 u28 28),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z5060,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1736,(R (R Z5576 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2491 49),(R (R Z6848 u40 40) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z291,Z3671,Z291,Z291⟩,⟨Z1201,(R Z5196 u84 84),Z1201,Z1201⟩,⟨(R u45 Z1880 45),(R (R Z5760 u63 63) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u60 Z2645 60),Z7112,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u12 Z513 12),Z3881,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1359,(R Z5318 u84 84),Z1359,Z1359⟩,⟨Z2180,Z6076,Z2180,Z2180⟩,⟨Z2820,Z7489,Z2820,Z2820⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4466 u63 63) u127 127),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),Z5429,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2303 45),Z6560,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3025 u63 63),Z7670,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,Z5091,Z1127,Z1127⟩,⟨Z1772,(R (R Z5624 u63 63) u127 127),Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z6920,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z320,Z3733,Z320,Z320⟩,⟨(R u8 Z1221 8),Z5228,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1967,(R (R Z5801 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u113 Z2719 113),Z7156,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z558,(R (R Z4187 u63 63) u127 127),Z558,Z558⟩,⟨Z1396,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1396,Z1396⟩,⟨Z2217,Z6364,Z2217,Z2217⟩,⟨(R u128 Z2868 128),(R Z7519 u28 28),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z906,Z4568,Z906,Z906⟩,⟨(R u93 Z1536 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2326 109),Z6676,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R (R Z7709 u28 28) u40 40) u104 104),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R (R Z7769 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z979,(R Z4624 u103 103),Z979,Z979⟩,⟨(R (R Z1630 u16 16) u64 64),Z5515,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z6793,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3570,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1155,Z5146,Z1155,Z1155⟩,⟨Z1827,(R (R Z5692 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u113 Z2557 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3810,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),Z5263,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2768,Z7275,Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4308 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5380 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,(R Z6449 u28 28),Z2241,Z2241⟩,⟨(R u60 Z2947 60),(R Z7582 u28 28),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,Z7818,(R u1 Z39 1)⟩,⟨Z1002,(R (R Z4691 u63 63) u127 127),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6823,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z250 8),Z3632,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1184,(R (R Z5177 u63 63) u127 127),Z1184,Z1184⟩,⟨Z1859,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z7082,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z492,Z3860,Z492,Z492⟩,⟨Z1345,Z5298,Z1345,Z1345⟩,⟨Z2162,(R (R Z5998 u40 40) u104 104),Z2162,Z2162⟩,⟨Z2784,(R (R Z7354 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4367 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2269,(R (R (R Z6502 u28 28) u40 40) u104 104),Z2269,Z2269⟩,⟨Z2992,(R (R Z7644 u40 40) u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z5069,Z1095,Z1095⟩,⟨Z1751,(R (R Z5586 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2506 113),(R (R Z6857 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3679,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u8 Z1207 8),(R (R Z5200 u84 84) u103 103),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 Z1917 109),Z5772,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2651,(R Z7121 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u12 Z519 12),Z4130,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1381 u28 28),(R Z5322 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2185,(R Z6127 u28 28),Z2185,Z2185⟩,⟨(R (R Z2837 u103 103) u127 127),Z7498,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4511 u63 63) u127 127),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),Z5437,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),Z6580,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7683,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,(R (R Z5101 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1789,Z5633,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6947,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3756,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1236,Z5233,Z1236,Z1236⟩,⟨(R Z1971 u104 104),(R (R Z5813 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2734,(R Z7204 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R Z562 u76 76),(R Z4224 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1403,(R Z5350 u84 84),Z1403,Z1403⟩,⟨Z2221,Z6376,Z2221,Z2221⟩,⟨(R u128 Z2875 128),(R (R Z7540 u40 40) u104 104),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z927,Z4584,Z927,Z927⟩,⟨(R u29 Z1555 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),(R Z6720 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7715 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R Z3316 u124 124) 128),Z7776,(R u65 Z26 65)⟩,⟨(R Z983 u84 84),(R Z4643 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u128 Z1639 128),Z5527,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2382,Z6799,Z2382,Z2382⟩⟩,⟨⟨Z194,Z3579,Z194,Z194⟩,⟨Z1169,Z5158,Z1169,Z1169⟩,⟨Z1834,Z5700,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z7016,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3817,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1327,(R (R Z5276 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2772,Z7325,Z2772,Z2772⟩⟩,⟨⟨(R Z693 u16 16),Z4314,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5388 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2248 60),Z6460,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2957 60),Z7598,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,Z7828,(R u1 Z43 1)⟩,⟨(R Z1014 u28 28),(R (R Z4717 u63 63) u127 127),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z6831 u28 28) u40 40) u104 104),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z262 8),Z3639,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1193,Z5183,Z1193,Z1193⟩,⟨(R Z1866 u104 104),(R (R Z5737 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2614 113),Z7091,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,⟨Z1349,Z5303,Z1349,Z1349⟩,⟨Z2170,Z6020,Z2170,Z2170⟩,⟨Z2790,Z7364,Z2790,Z2790⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4417 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1496 93),(R Z5413 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6510 u28 28),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),(R (R Z7660 u40 40) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R Z5075 u84 84),Z1114,Z1114⟩,⟨Z1756,Z5601,Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6863,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3697,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1212,(R Z5206 u84 84),Z1212,Z1212⟩,⟨(R Z1945 u40 40),Z5781,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7138,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z531,Z4154,Z531,Z531⟩,⟨Z1388,(R Z5329 u84 84),Z1388,Z1388⟩,⟨Z2189,(R (R Z6204 u40 40) u104 104),Z2189,Z2189⟩,⟨Z2841,Z7506,Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4538,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),Z5455,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),(R (R Z6604 u40 40) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3051 u127 127),(R (R (R Z7697 u28 28) u40 40) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1139,Z5111,Z1139,Z1139⟩,⟨Z1801,Z5645,Z1801,Z1801⟩,⟨(R u49 Z2528 49),Z6959,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3761,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1251 u72 72),Z5240,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1975,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1975,Z1975⟩,⟨Z2746,(R (R Z7230 u40 40) u104 104),Z2746,Z2746⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4251 u63 63) u127 127),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1408,(R Z5358 u84 84),Z1408,Z1408⟩,⟨Z2225,Z6388,Z2225,Z2225⟩,⟨(R u128 Z2884 128),(R (R Z7544 u40 40) u104 104),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4588 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1567 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2335 45),Z6735,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),(R Z7730 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3321,(R (R Z7798 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z988,(R (R (R Z4648 u63 63) u103 103) u127 127),Z988,Z988⟩,⟨(R u128 Z1645 128),Z5535,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u45 Z2393 45),(R Z6807 u28 28),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1175,(R (R Z5164 u63 63) u127 127),Z1175,Z1175⟩,⟨(R Z1844 u40 40),(R (R Z5716 u63 63) u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2586 49),(R (R Z7045 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z462 12),Z3825,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1333 u28 28),(R Z5286 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2145,Z5966,Z2145,Z2145⟩,⟨Z2776,Z7339,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z709 80),Z4334,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1477 29),(R (R Z5393 u84 84) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2254 60),Z6472,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z2962 60),Z7612,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1050 29),(R (R Z4730 u63 63) u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1723,(R (R Z5571 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u80 Z2474 80),(R Z6837 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z281,Z3647,Z281,Z281⟩,⟨Z1197,(R (R Z5189 u63 63) u127 127),Z1197,Z1197⟩,⟨(R Z1870 u104 104),Z5748,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2626,(R Z7107 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R Z508 u76 76),Z3876,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1355,(R (R Z5312 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2176,Z6056,Z2176,Z2176⟩,⟨Z2797,(R (R Z7373 u40 40) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u80 Z806 80),Z4426,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1500,(R Z5423 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2298 45),(R (R Z6540 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3003 60),(R (R Z7664 u40 40) u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3463,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1119,(R Z5082 u84 84),Z1119,Z1119⟩,⟨Z1762,Z5612,Z1762,Z1762⟩,⟨(R u113 Z2514 113),Z6901,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3715,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u8 Z1217 8),(R Z5214 u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1950 u40 40),(R Z5790 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2682 49),(R (R Z7148 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z554,Z4182,Z554,Z554⟩,⟨Z1392,(R Z5334 u84 84),Z1392,Z1392⟩,⟨Z2209,Z6350,Z2209,Z2209⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z7514 u28 28) u40 40) u104 104),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4552 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),Z5460,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),(R (R Z6616 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3066 60),(R (R (R Z7705 u28 28) u40 40) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3531,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1144,Z5118,Z1144,Z1144⟩,⟨(R Z1814 u103 103),(R Z5655 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),(R (R Z6974 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3765,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u29 Z1255 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2000 u40 40),Z5838,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2754,(R Z7241 u28 28),Z2754,Z2754⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4270 u84 84),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1412,(R Z5366 u84 84),Z1412,Z1412⟩,⟨Z2232,(R Z6406 u28 28),Z2232,Z2232⟩,⟨(R u113 Z2921 113),(R (R Z7570 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z941,Z4600,Z941,Z941⟩,⟨(R u93 Z1590 93),Z5495,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2339 45),Z6741,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 Z3197 128),Z7739,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3305 128),(R (R Z7746 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z959,(R (R Z4619 u63 63) u127 127),Z959,Z959⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5505 u63 63) u127 127),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2360 109),(R Z6768 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u12 Z161 12),Z3559,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1149,(R Z5140 u103 103),Z1149,Z1149⟩,⟨Z1821,(R (R Z5679 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2554 113),(R Z6987 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z5256,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),(R (R Z5852 u63 63) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2762,(R (R Z7249 u40 40) u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4288 u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5373 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2238,Z6428,Z2238,Z2238⟩,⟨(R u113 Z2939 113),(R Z7579 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3331,(R (R Z7804 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z996,(R (R Z4671 u63 63) u127 127),Z996,Z996⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5544,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2421 109),(R Z6818 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3618,Z244,Z244⟩,⟨Z1181,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1181,Z1181⟩,⟨Z1853,(R Z5727 u103 103),Z1853,Z1853⟩,⟨(R u49 Z2591 49),(R (R Z7060 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3854,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1342,Z5292,Z1342,Z1342⟩,⟨Z2158,Z5984,Z2158,Z2158⟩,⟨Z2781,(R Z7350 u28 28),Z2781,Z2781⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨(R u93 Z1486 93),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2260 12),(R Z6496 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2989,(R Z7638 u28 28),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z5061,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1737,Z5577,Z1737,Z1737⟩,⟨(R u49 Z2493 49),Z6849,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z292,Z3672,Z292,Z292⟩,⟨(R u8 Z1204 8),(R Z5197 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u45 Z1885 45),(R Z5762 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u60 Z2646 60),Z7115,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u12 Z516 12),Z3938,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1360,(R (R Z5319 u84 84) u103 103),Z1360,Z1360⟩,⟨Z2182,Z6084,Z2182,Z2182⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7490 u28 28),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4467 u63 63) u127 127),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z6564,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3041,Z7671,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,(R Z5094 u103 103),Z1128,Z1128⟩,⟨Z1782,(R Z5625 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z6921 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3735,Z340,Z340⟩,⟨Z1223,Z5229,Z1223,Z1223⟩,⟨Z1968,Z5802,Z1968,Z1968⟩,⟨(R u113 Z2720 113),Z7176,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4188 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1400,(R Z5341 u84 84),Z1400,Z1400⟩,⟨Z2218,Z6368,Z2218,Z2218⟩,⟨Z2870,(R (R Z7523 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z907,Z4572,Z907,Z907⟩,⟨Z1552,Z5474,Z1552,Z1552⟩,⟨(R u109 Z2328 109),Z6714,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7710 u28 28) u40 40) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R (R Z7770 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z980,(R Z4625 u103 103),Z980,Z980⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5516,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2364 109),Z6794,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3572,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1158,(R (R Z5147 u63 63) u127 127),Z1158,Z1158⟩,⟨Z1828,Z5693,Z1828,Z1828⟩,⟨(R u113 Z2558 113),(R (R Z7010 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3811,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1299 93),Z5264,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2769,(R Z7309 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4309 u63 63) u84 84) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2242,(R Z6450 u28 28),Z2242,Z2242⟩,⟨(R u60 Z2950 60),(R Z7585 u28 28),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,Z7819,(R u1 Z40 1)⟩,⟨Z1005,(R (R Z4706 u63 63) u127 127),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6826,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z255,Z3633,Z255,Z255⟩,⟨Z1186,Z5178,Z1186,Z1186⟩,⟨Z1860,Z5733,Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z7083,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨Z1346,Z5299,Z1346,Z1346⟩,⟨Z2164,(R (R Z6000 u40 40) u104 104),Z2164,Z2164⟩,⟨Z2785,Z7355,Z2785,Z2785⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4368 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5408 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2270,(R (R (R Z6504 u28 28) u40 40) u104 104),Z2270,Z2270⟩,⟨(R Z2993 u124 124),Z7645,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3452,Z87,Z87⟩,⟨Z1107,Z5071,Z1107,Z1107⟩,⟨Z1752,(R (R Z5597 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u113 Z2507 113),(R (R Z6858 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3680,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1208,(R Z5202 u84 84),Z1208,Z1208⟩,⟨(R Z1920 u103 103),(R (R Z5773 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2660,(R Z7122 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u12 Z521 12),Z4132,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1383 u28 28),(R Z5323 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2186,(R (R Z6138 u40 40) u104 104),Z2186,Z2186⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7501 u28 28),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4520,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),Z5438,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7688 u28 28),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,Z5104,Z1134,Z1134⟩,⟨Z1791,(R (R Z5637 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u49 Z2525 49),(R Z6948 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3758,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1242,(R (R Z5234 u63 63) u127 127),Z1242,Z1242⟩,⟨(R Z1972 u104 104),(R (R Z5816 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2737,(R (R Z7207 u40 40) u104 104),Z2737,Z2737⟩⟩,⟨⟨(R Z563 u76 76),Z4227,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1404,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1404,Z1404⟩,⟨Z2222,Z6378,Z2222,Z2222⟩,⟨(R u128 Z2877 128),(R (R Z7541 u40 40) u104 104),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z929,(R (R Z4585 u63 63) u127 127),Z929,Z929⟩,⟨(R u29 Z1556 29),(R Z5483 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),(R (R Z6723 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R Z7716 u28 28),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z7782,(R u65 Z27 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4645 u63 63) u103 103) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u80 Z1640 80),(R (R Z5531 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2383 45),Z6800,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1171,Z5159,Z1171,Z1171⟩,⟨Z1838,(R (R Z5701 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u49 Z2577 49),Z7017,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z455,Z3821,Z455,Z455⟩,⟨(R Z1328 u28 28),Z5279,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2128 109),(R (R Z5871 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2773,(R Z7332 u28 28),Z2773,Z2773⟩⟩,⟨⟨(R Z694 u16 16),Z4318,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2249 12),(R (R Z6462 u40 40) u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z2958 60),(R (R Z7605 u40 40) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1015 u28 28),(R (R Z4718 u63 63) u127 127),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6832 u28 28),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z263 8),Z3641,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1194,Z5185,Z1194,Z1194⟩,⟨(R Z1867 u104 104),(R (R Z5742 u63 63) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2615 113),Z7095,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z505,Z3873,Z505,Z505⟩,⟨Z1352,(R (R Z5306 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2171,Z6024,Z2171,Z2171⟩,⟨Z2791,(R (R Z7370 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4418 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z5414 u63 63) u84 84) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6524 u28 28),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),(R (R Z7661 u40 40) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1116,(R Z5077 u84 84),Z1116,Z1116⟩,⟨Z1759,Z5603,Z1759,Z1759⟩,⟨(R u113 Z2511 113),Z6867,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3706,Z300,Z300⟩,⟨(R u8 Z1213 8),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z1946 u40 40),(R (R Z5782 u63 63) u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7143,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z538,Z4162,Z538,Z538⟩,⟨Z1389,(R Z5330 u84 84),Z1389,Z1389⟩,⟨Z2197,(R Z6249 u28 28),Z2197,Z2197⟩,⟨Z2844,Z7508,Z2844,Z2844⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4546,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R Z5456 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2319 109),(R (R Z6606 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3054 60),(R Z7698 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z5114 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1811,(R (R Z5646 u63 63) u127 127),Z1811,Z1811⟩,⟨(R u49 Z2530 49),(R (R Z6963 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3762,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5241,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z1976 u104 104),(R (R (R Z5831 u63 63) u103 103) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2748,Z7231,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4252 u63 63) u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1409,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1409,Z1409⟩,⟨Z2229,Z6392,Z2229,Z2229⟩,⟨(R Z2889 u104 104),Z7546,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4592 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1580 93),Z5489,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),Z6736,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3182 u64 64),(R (R Z7733 u40 40) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3323,(R (R Z7799 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z990,Z4656,Z990,Z990⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5537,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2395 45),(R (R Z6810 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1177,(R Z5165 u103 103),Z1177,Z1177⟩,⟨Z1846,Z5718,Z1846,Z1846⟩,⟨(R u49 Z2587 49),Z7050,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z463 12),Z3827,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1335,(R Z5287 u103 103),Z1335,Z1335⟩,⟨Z2150,Z5974,Z2150,Z2150⟩,⟨Z2777,(R Z7344 u28 28),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z710 80),Z4336,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1479 29),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u12 Z2255 12),Z6476,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2965,Z7616,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),(R (R Z4731 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1733,Z5572,Z1733,Z1733⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6839,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z282,Z3649,Z282,Z282⟩,⟨Z1198,(R (R Z5192 u63 63) u127 127),Z1198,Z1198⟩,⟨Z1871,(R (R Z5749 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2628,Z7109,Z2628,Z2628⟩⟩,⟨⟨(R Z509 u76 76),Z3877,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1356,(R Z5313 u84 84),Z1356,Z1356⟩,⟨Z2177,(R (R Z6070 u40 40) u104 104),Z2177,Z2177⟩,⟨(R Z2809 u63 63),(R (R Z7375 u40 40) u104 104),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u80 Z807 80),Z4436,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1501 29),Z5424,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6544,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3007 60),Z7667,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3464,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1121,(R Z5083 u84 84),Z1121,Z1121⟩,⟨Z1763,Z5615,Z1763,Z1763⟩,⟨(R u113 Z2515 113),Z6905,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3716,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1218 8),Z5217,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1956,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R Z7149 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z555,Z4184,Z555,Z555⟩,⟨Z1393,(R Z5335 u84 84),Z1393,Z1393⟩,⟨Z2211,Z6352,Z2211,Z2211⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7515 u28 28),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z883,Z4556,Z883,Z883⟩,⟨(R u93 Z1533 93),Z5462,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2323 109),(R (R Z6620 u40 40) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R (R Z7706 u28 28) u40 40) u104 104),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3536,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1145,Z5122,Z1145,Z1145⟩,⟨Z1815,(R (R Z5662 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6975,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3767,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u29 Z1260 29),Z5248,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2001 u40 40),(R (R Z5842 u63 63) u127 127),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2757,(R Z7242 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4273 u84 84),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1440,(R Z5368 u84 84),Z1440,Z1440⟩,⟨Z2234,(R Z6408 u28 28),Z2234,Z2234⟩,⟨(R u113 Z2927 113),Z7571,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z942,Z4615,Z942,Z942⟩,⟨(R u93 Z1591 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),Z6752,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3198 128),(R (R Z7741 u40 40) u104 104),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3306 128),Z7748,(R u65 Z20 65)⟩,⟨Z960,(R (R Z4620 u63 63) u127 127),Z960,Z960⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5508 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2361 109),(R (R Z6771 u40 40) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3564,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1151,Z5141,Z1151,Z1151⟩,⟨Z1822,(R Z5682 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2555 113),(R Z6990 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z429,Z3799,Z429,Z429⟩,⟨(R u93 Z1287 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2096 45),Z5853,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2763,Z7254,Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4296 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5375 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2239,Z6432,Z2239,Z2239⟩,⟨Z2942,(R (R (R Z7580 u28 28) u40 40) u104 104),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,(R (R Z7805 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z999,(R (R Z4672 u63 63) u127 127),Z999,Z999⟩,⟨Z1659,(R (R Z5550 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6821 u40 40) u104 104),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z247,Z3619,Z247,Z247⟩,⟨Z1182,Z5173,Z1182,Z1182⟩,⟨Z1854,(R Z5728 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z7061,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z478,Z3855,Z478,Z478⟩,⟨Z1343,Z5296,Z1343,Z1343⟩,⟨Z2159,(R Z5986 u28 28),Z2159,Z2159⟩,⟨Z2782,(R Z7351 u28 28),Z2782,Z2782⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4365 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5403 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6498 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z2990,(R Z7639 u28 28),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),Z5066,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1749,(R (R Z5580 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u49 Z2494 49),Z6850,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z293,Z3675,Z293,Z293⟩,⟨Z1205,(R Z5198 u84 84),Z1205,Z1205⟩,⟨(R u109 Z1905 109),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2647,Z7116,Z2647,Z2647⟩⟩,⟨⟨(R u12 Z517 12),Z3946,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1375,(R Z5320 u84 84),Z1375,Z1375⟩,⟨Z2183,Z6092,Z2183,Z2183⟩,⟨(R Z2835 u127 127),(R (R Z7493 u40 40) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4468 u63 63) u127 127),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1506 29),Z5432,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2312 45),(R (R Z6570 u40 40) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3045,Z7675,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,Z5096,Z1131,Z1131⟩,⟨Z1783,(R Z5627 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2521 113),(R (R Z6924 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,Z3737,Z343,Z343⟩,⟨Z1229,Z5230,Z1229,Z1229⟩,⟨Z1969,(R (R Z5806 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R Z7177 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4206,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1401,(R Z5345 u84 84),Z1401,Z1401⟩,⟨Z2219,(R (R Z6370 u40 40) u104 104),Z2219,Z2219⟩,⟨(R u128 Z2871 128),(R (R Z7531 u40 40) u104 104),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z908,Z4576,Z908,Z908⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨Z2329,Z6715,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7712 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z7771 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z981,(R Z4627 u103 103),Z981,Z981⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5520 u63 63) u127 127),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2365 109),(R Z6795 u28 28),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3574,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1160,Z5155,Z1160,Z1160⟩,⟨Z1832,Z5694,Z1832,Z1832⟩,⟨Z2574,(R (R Z7011 u40 40) u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3813,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,(R (R Z5267 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u109 Z2116 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2770,(R (R Z7312 u40 40) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z671,(R (R (R Z4310 u63 63) u84 84) u127 127),Z671,Z671⟩,⟨(R u29 Z1471 29),(R Z5383 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2243,(R Z6451 u28 28),Z2243,Z2243⟩,⟨Z2952,(R Z7586 u28 28),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3341,Z7821,(R u1 Z41 1)⟩,⟨Z1008,(R (R Z4707 u63 63) u127 127),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6829 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z258 8),Z3635,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1190,Z5179,Z1190,Z1190⟩,⟨Z1864,Z5734,Z1864,Z1864⟩,⟨(R u113 Z2612 113),(R Z7084 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z502,Z3864,Z502,Z502⟩,⟨Z1347,Z5301,Z1347,Z1347⟩,⟨Z2165,Z6006,Z2165,Z2165⟩,⟨Z2786,Z7360,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z755 80),Z4388,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1493 93),(R Z5410 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2273,(R Z6506 u28 28),Z2273,Z2273⟩,⟨(R Z2994 u124 124),(R (R Z7652 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3454,Z88,Z88⟩,⟨Z1108,(R (R Z5072 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1753,Z5599,Z1753,Z1753⟩,⟨(R u113 Z2508 113),(R (R Z6859 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3684,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u8 Z1209 8),(R Z5203 u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨Z2666,(R Z7124 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u12 Z522 12),Z4138,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1384 u28 28),(R Z5325 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2187,(R (R Z6140 u40 40) u104 104),Z2187,Z2187⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7504 u40 40) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4527,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2316 109),Z6588,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3049 u124 124),(R (R (R Z7689 u28 28) u40 40) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,Z5109,Z1135,Z1135⟩,⟨Z1799,Z5638,Z1799,Z1799⟩,⟨(R u49 Z2526 49),(R (R Z6951 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3759,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5235,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1973 u104 104),(R (R (R Z5822 u63 63) u103 103) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2742,(R Z7216 u28 28),Z2742,Z2742⟩⟩,⟨⟨(R u12 Z567 12),Z4246,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1406,(R Z5353 u84 84),Z1406,Z1406⟩,⟨Z2223,Z6380,Z2223,Z2223⟩,⟨Z2879,(R (R Z7542 u40 40) u104 104),Z2879,Z2879⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4586 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5484 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),Z6724,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3179 u64 64),(R Z7720 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,Z7785,(R u65 Z28 65)⟩,⟨(R Z985 u84 84),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5533,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2384 45),Z6803,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z218,Z3591,Z218,Z218⟩,⟨Z1172,Z5160,Z1172,Z1172⟩,⟨(R Z1840 u40 40),(R (R Z5704 u63 63) u127 127),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2578 49),Z7041,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨(R Z1329 u28 28),(R (R Z5284 u63 63) u127 127),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2133,Z5954,Z2133,Z2133⟩,⟨Z2774,(R (R Z7335 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R Z695 u16 16),Z4326,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2250 60),(R (R Z6464 u40 40) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2959 60),(R (R Z7606 u40 40) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3393,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z4719 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5568,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2468 80),(R Z6833 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z267,Z3642,Z267,Z267⟩,⟨Z1195,(R (R Z5186 u63 63) u127 127),Z1195,Z1195⟩,⟨Z1868,Z5743,Z1868,Z1868⟩,⟨(R u113 Z2616 113),(R Z7096 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3874,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1353,Z5308,Z1353,Z1353⟩,⟨Z2174,Z6040,Z2174,Z2174⟩,⟨Z2793,(R (R Z7371 u40 40) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4419 u63 63) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6526 u28 28),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2999,(R (R Z7662 u40 40) u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1117,(R Z5079 u84 84),Z1117,Z1117⟩,⟨Z1760,Z5606,Z1760,Z1760⟩,⟨(R u113 Z2512 113),(R (R Z6893 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3708,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u8 Z1215 8),Z5208,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1947 u40 40),(R (R Z5785 u63 63) u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7145 u40 40) u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z550,Z4163,Z550,Z550⟩,⟨Z1390,(R (R Z5332 u84 84) u103 103),Z1390,Z1390⟩,⟨Z2198,(R Z6251 u28 28),Z2198,Z2198⟩,⟨Z2847,Z7509,Z2847,Z2847⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4550 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),Z5457,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),(R (R Z6608 u40 40) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3055 60),(R Z7699 u28 28),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨Z139,Z3527,Z139,Z139⟩,⟨Z1142,Z5116,Z1142,Z1142⟩,⟨(R Z1812 u103 103),(R (R Z5649 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),Z6964,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3763,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5242,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1996,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1996,Z1996⟩,⟨Z2749,Z7234,Z2749,Z2749⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4254 u84 84),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1410,(R Z5364 u84 84),Z1410,Z1410⟩,⟨Z2230,Z6396,Z2230,Z2230⟩,⟨Z2893,Z7547,Z2893,Z2893⟩⟩,⟨⟨Z934,Z4593,Z934,Z934⟩,⟨(R u93 Z1581 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2337 45),(R Z6737 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3195 128),Z7734,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3325,(R (R Z7800 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z992,Z4667,Z992,Z992⟩,⟨(R u80 Z1649 80),Z5538,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2397 45),Z6811,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1178,(R Z5166 u103 103),Z1178,Z1178⟩,⟨Z1847,Z5720,Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z7056,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z470 12),Z3829,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1336,(R Z5288 u103 103),Z1336,Z1336⟩,⟨Z2151,Z5976,Z2151,Z2151⟩,⟨Z2778,(R (R (R Z7345 u28 28) u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z711 80),Z4354,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1483 29),(R Z5398 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2257 12),Z6484,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2978,(R (R (R Z7635 u28 28) u40 40) u104 104),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3403,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),(R (R Z4732 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1734,Z5573,Z1734,Z1734⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z6840 u40 40) u104 104),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z283,Z3651,Z283,Z283⟩,⟨Z1199,(R Z5193 u84 84),Z1199,Z1199⟩,⟨(R u45 Z1873 45),(R (R Z5752 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2633 60),(R (R Z7110 u40 40) u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z511 u76 76),Z3878,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1357,(R Z5316 u84 84),Z1357,Z1357⟩,⟨Z2178,(R (R Z6072 u40 40) u104 104),Z2178,Z2178⟩,⟨Z2810,Z7377,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z813 80),Z4442,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1502 29),Z5425,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2300 45),Z6548,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3008 60),Z7668,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3465,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1122,(R Z5086 u84 84),Z1122,Z1122⟩,⟨Z1765,(R (R Z5616 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R (R Z6909 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3719,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1219,(R (R Z5221 u63 63) u127 127),Z1219,Z1219⟩,⟨Z1957,Z5797,Z1957,Z1957⟩,⟨(R u113 Z2713 113),(R (R Z7150 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z556,(R (R Z4185 u63 63) u127 127),Z556,Z556⟩,⟨Z1394,(R Z5336 u84 84),Z1394,Z1394⟩,⟨Z2212,Z6356,Z2212,Z2212⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7516 u28 28),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z894,(R Z4560 u103 103),Z894,Z894⟩,⟨(R u93 Z1534 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),(R (R Z6624 u40 40) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R (R Z7707 u28 28) u40 40) u104 104),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3543,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1146,(R (R Z5126 u63 63) u127 127),Z1146,Z1146⟩,⟨(R Z1817 u103 103),Z5666,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),(R (R (R Z6984 u28 28) u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3773,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u29 Z1261 29),Z5249,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2002 u40 40),Z5845,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2758,(R Z7244 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4276 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5369 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨(R u113 Z2928 113),Z7572,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z944,Z4616,Z944,Z944⟩,⟨(R u93 Z1593 93),Z5499,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),(R Z6753 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3199 128),(R (R Z7742 u40 40) u104 104),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38405 ok38405)
