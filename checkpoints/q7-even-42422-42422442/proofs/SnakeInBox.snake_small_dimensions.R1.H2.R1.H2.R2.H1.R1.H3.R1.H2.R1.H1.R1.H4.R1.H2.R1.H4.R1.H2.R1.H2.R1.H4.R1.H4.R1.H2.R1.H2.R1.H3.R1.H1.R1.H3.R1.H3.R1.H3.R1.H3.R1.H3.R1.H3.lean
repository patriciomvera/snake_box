import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s35428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 9076861061328427384936) (lf 57349)) (node (lf 15637880999) (lf 123155772080156) (lf 15637880999) (lf 15637880999)) (node (lf 680003) (lf 698136016694919176) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 8559955859918876213260) (lf 14967038111) (lf 14967038111))) (node (node (lf 13490004101) (lf 3408241) (lf 13490004101) (lf 13490004101)) (node (lf 91276186993368266130636814) (lf 7379481350381815316524) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125705) (lf 101164599435278) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 6494001589552452780046) (lf 16040911047) (lf 16040911047))) (node (node (lf 5704425491) (lf 95668451000366) (lf 5704425491) (lf 5704425491)) (node (lf 134702859493557) (lf 963865983540903982) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135158341) (lf 1130533259983028262) (lf 64327135158341) (lf 64327135158341)) (node (lf 131957436235950) (lf 1062950677196406806) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10551816850382935736334) (lf 14227767363) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 123158187999296) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 1130537662458789992) (lf 6510288981) (lf 6510288981)) (node (lf 7986815065) (lf 1107986675215024176) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936280432230536) (lf 8264925058224903012382) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125907571875973) (lf 1130512367248523272) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 7305703363693911605260) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3539325) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715618958) (lf 8264961094718503436332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772246155) (lf 738675560972320788) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 1098979473678565390) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087519248530) (lf 12080144436) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424633258023) (lf 9298023803242437673012) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 1062946279485440048) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194345) (lf 7969786163542802956324) (lf 16175194345) (lf 16175194345))) (node (node (lf 15033680028) (lf 7822131141761518780444) (lf 15033680028) (lf 15033680028)) (node (lf 4094074909) (lf 9298113886230101524552) (lf 4094074909) (lf 4094074909)) (node (lf 1007709) (lf 6051171642093026263048) (lf 1007709) (lf 1007709)) (node (lf 114852565098911132447113276) (lf 8781695110963702595632) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 7527136360068471586846) (lf 26941055082509) (lf 26941055082509)) (node (lf 118210990497927) (lf 738675560435449868) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 8781541968785162420236) (lf 7852630117) (lf 7852630117))) (node (node (lf 3154370575) (lf 10940022812) (lf 3154370575) (lf 3154370575)) (node (lf 12953460911) (lf 8855355984270085161004) (lf 12953460911) (lf 12953460911)) (node (lf 1062962225558880396) (lf 1130531059885998102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091627) (lf 828752501322055700) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 819742003734659206) (lf 109962102161480) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 138550545711156) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 138005219573878) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 8707745998485074772004) (lf 8389566549) (lf 8389566549))) (node (node (lf 12148121765) (lf 7895990175650529263644) (lf 12148121765) (lf 12148121765)) (node (lf 1564735) (lf 131955086458956) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 7305703361494888349704) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 1107994372333289542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577765) (lf 1080950779504345118) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166964745) (lf 1130531059214909452) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 828744804337893390) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 122889) (lf 783720904101576748) (lf 122889) (lf 122889)) (node (lf 8929043885775664726162) (lf 7896026214343152943150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 794701) (lf 1062939682415673380) (lf 794701) (lf 794701)) (node (lf 9298240007368016167116) (lf 9076861015148939018260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1302683) (lf 13690830915) (lf 1302683) (lf 1302683)) (node (lf 12953526453) (lf 9298167919530025418806) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 1130531063107223622) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041811574325428) (lf 7305703377987562766374) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 11745419399) (lf 8265042150715703230492) (lf 11745419399) (lf 11745419399)) (node (lf 1441187619047702576) (lf 8855446078252865290324) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 8781623031379431981064) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 8707836088069808390212) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 1204357) (lf 1204357)) (node (lf 15637815461) (lf 7084324430306089467934) (lf 15637815461) (lf 15637815461)) (node (lf 1728707) (lf 1130485978969063432) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 828744804203675660) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 8264925065921484406828) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 1130511268139532302) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 7231916388498450808846) (lf 15503777959) (lf 15503777959))) (node (node (lf 5704425477) (lf 1080959579020197934) (lf 5704425477) (lf 5704425477)) (node (lf 103915996881045) (lf 11677581358) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 1130538757541249062) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211053) (lf 8560181045397803286550) (lf 7584211053) (lf 7584211053))) (node (node (lf 86441664369572064459407374) (lf 15033172035) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466523) (lf 8265060189303468556360) (lf 1466523) (lf 1466523)) (node (lf 794713) (lf 1108015258960576620) (lf 794713) (lf 794713)) (node (lf 206716105719896) (lf 8781532981377116962864) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 7181017131) (lf 7379508364282998194206) (lf 7181017131) (lf 7181017131)) (node (lf 7822338331541218279556) (lf 1130531058946473992) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 8781442889593360089100) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093893) (lf 783715955829489692) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719405) (lf 7822284272944942678060) (lf 3288719405) (lf 3288719405)) (node (lf 5167947789) (lf 1130500273425743892) (lf 5167947789) (lf 5167947789)) (node (lf 15906726059) (lf 8781541969884674048014) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080563207) (lf 12214362166) (lf 2080563207) (lf 2080563207)) (node (lf 11437260579116744491030) (lf 7822338320538517733428) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134704738771141) (lf 1098975076504469552) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175145137) (lf 9002803831672416895012) (lf 16175145137) (lf 16175145137))) (node (node (lf 303139) (lf 86871887822876) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 123158724870216) (lf 8389107741) (lf 8389107741)) (node (lf 1827037) (lf 6493920521460625080328) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 9003074054247129382960) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3440975) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 7896107270340352737310) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 1130500272888872972) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 9076770938758344933388) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911371) (lf 878296495940796446) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686381) (lf 1080958476085739564) (lf 16174686381) (lf 16174686381)) (node (lf 7449731143) (lf 1130494776941264932) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639725) (lf 7969786154746709934100) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870386419851398) (lf 963880284506996808) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505322663) (lf 8265042165009354391606) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 1130522266879852612) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 8560181053094384680996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15369412773) (lf 7527082315773431414812) (lf 15369412773) (lf 15369412773)) (node (lf 4228309039) (lf 1080980466318344270) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 972878683709308936) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1098997068683182168) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 9298113863140357341214) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899512329) (lf 1130537656284774412) (lf 4899512329) (lf 4899512329)) (node (lf 7047274567) (lf 9076473702282449567758) (lf 7047274567) (lf 7047274567))) (node (node (lf 401421) (lf 900814494413422636) (lf 401421) (lf 401421)) (node (lf 11363464594523139899412) (lf 864786791201767470) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 925793) (lf 1130537657895387172) (lf 925793) (lf 925793)) (node (lf 9298226494919463764140) (lf 828752501456273430) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10478020865789331144716) (lf 117653516173379) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499755) (lf 138550679928886) (lf 499755) (lf 499755)) (node (lf 9076770979996205891734) (lf 1130534361642156102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 1107986674543935526) (lf 7986667575) (lf 7986667575))) (node (node (lf 15503515783) (lf 112160655638556) (lf 15503515783) (lf 15503515783)) (node (lf 175926223011888) (lf 138552693194836) (lf 175926223011888) (lf 175926223011888)) (node (lf 16980353229) (lf 6051171644292049518604) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 8560262136579375169606) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 12416589961) (lf 8855211861385427648542) (lf 12416589961) (lf 12416589961)) (node (lf 97926681079912863791333380) (lf 1130494775062216712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843417) (lf 6493992581253686394892) (lf 1843417) (lf 1843417))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 105015105872015) (lf 7379508371979579588652) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044945627757707400) (lf 1044920335231418382) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 8707655914397899292686) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108525670547) (lf 864790095440904244) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 123156980039726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 882802294390292528) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584210993) (lf 828753601907441700) (lf 7584210993) (lf 7584210993))) (node (node (lf 12819095695) (lf 16107044931) (lf 12819095695) (lf 12819095695)) (node (lf 2056347) (lf 954873077803106376) (lf 2056347) (lf 2056347)) (node (lf 123709622509769) (lf 5239505895649074839560) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 8707755012281399296048) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 8264952079822667284510) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 1130534357481406472) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 891813890684928012) (lf 1990851) (lf 1990851))) (node (node (lf 918820095354028164) (lf 900809546141335580) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362477613) (lf 105564659515436) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 747682760361295894) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 9076770939857856561166) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832447049751) (lf 954868679756505152) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 7896161325630509187124) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 138001864130628) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 972878685588357156) (lf 16443662547) (lf 16443662547))) (node (node (lf 1400995) (lf 7527046286976412385308) (lf 1400995) (lf 1400995)) (node (lf 16980123837) (lf 963882476215320652) (lf 16980123837) (lf 16980123837)) (node (lf 1810587) (lf 7969669054559328321544) (lf 1810587) (lf 1810587)) (node (lf 16175079617) (lf 9076897059339120836656) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 918821190637289502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 138001058463756) (lf 4899528773) (lf 4899528773)) (node (lf 15638241477) (lf 9076897039547911536652) (lf 15638241477) (lf 15638241477))) (node (node (lf 95667109314694) (lf 864780749256523806) (lf 95667109314694) (lf 95667109314694)) (node (lf 3691421747) (lf 117659287601196) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 138001058660388) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823917) (lf 9002803822876323872788) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5972860937) (lf 13423108168) (lf 5972860937) (lf 5972860937)) (node (lf 9076653869361651925158) (lf 1080963973643878454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 1130533261996294212) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 9076689887159191650340) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229436549) (lf 7379517370382741323804) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 1080987063388209230) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 1107986672530669576) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 1108015263054217324) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 117658348077086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047159881) (lf 738675560569667598) (lf 7047159881) (lf 7047159881)) (node (lf 7986798663) (lf 7231862345302922264590) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013707411) (lf 107213927071788) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 9298023799943902789678) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 138001058676774) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 9076536757075279380502) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 85837127663780156267462668) (lf 138549404860494) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 112163071557696) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 1130531064315183192) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805928259798) (lf 9076861025044543668262) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 8486322024707295297670) (lf 10469621788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581245) (lf 131956428636256) (lf 1581245) (lf 1581245)) (node (lf 6510338135) (lf 7969633027961332547596) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 9076843028238220197958) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3506487) (lf 1335435) (lf 1335435)) (node (lf 828759099600830600) (lf 7527055295275178770462) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125907840344261) (lf 138001058430984) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 9002749775282748817420) (lf 1892581) (lf 1892581))) (node (node (lf 3020136461) (lf 3416479) (lf 3020136461) (lf 3020136461)) (node (lf 7010555477762724118670) (lf 9297969755648862617644) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663051) (lf 1071941932995690510) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 891813890819145742) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136348821) (lf 954862087988478004) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 7896026217641687826484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530437) (lf 972874286937866288) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584161841) (lf 9076545771971115532324) (lf 7584161841) (lf 7584161841))) (node (node (lf 15100797085) (lf 16913031292) (lf 15100797085) (lf 15100797085)) (node (lf 4362575917) (lf 1135017065582280776) (lf 4362575917) (lf 4362575917)) (node (lf 123159866687688) (lf 828739306377019400) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675347548) (lf 8781623053369664536624) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 8264961087021922041886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 1130538755527983112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 1071957875780075532) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828892453707908) (lf 954848888547205148) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11216124835161333678124) (lf 8855337969871575646252) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130305886822541) (lf 101165137092630) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 9076870019049658892302) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615985488007) (lf 12886237248) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 117659824472116) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 129754721378412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16309182643) (lf 1107986674409717796) (lf 16309182643) (lf 16309182643))) (node (node (lf 10773348927599370608674) (lf 6715398554930970476572) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12684992669) (lf 8265096220299510841420) (lf 12684992669) (lf 12684992669)) (node (lf 1826971) (lf 6494001586253917896712) (lf 1826971) (lf 1826971)) (node (lf 16107962560) (lf 1062957276547874884) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 112160789856286) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286983) (lf 1130512367516958732) (lf 5973286983) (lf 5973286983)) (node (lf 15906676901) (lf 8781316789903305113614) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739465) (lf 1008913529518686238) (lf 1006739465) (lf 1006739465)) (node (lf 16308936883) (lf 131952938975276) (lf 16308936883) (lf 16308936883)) (node (lf 7584096335) (lf 1130512369127571492) (lf 7584096335) (lf 7584096335)) (node (lf 139104127590605) (lf 1071957876316946452) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 153937533632520) (lf 954875284275494988) (lf 153937533632520) (lf 153937533632520)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1130538759554515012) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980596) (lf 8707908128071660404772) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10847144912193109418018) (lf 7822284264148849655836) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819226783) (lf 16912449614) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 7969885227341442498568) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 8560181070686570725444) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 9298239963929923944478) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502125765) (lf 1130494775464869902) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 8707601871202370748430) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161436819) (lf 1135001675037114412) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573477) (lf 109962840309806) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 1130522264866586662) (lf 14430134419) (lf 14430134419)) (node (lf 131957436268774) (lf 8781442895090918227990) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12684861581) (lf 1597518) (lf 12684861581) (lf 12684861581)) (node (lf 1548459) (lf 8265096213702441074752) (lf 1548459) (lf 1548459)) (node (lf 6510288983) (lf 1130538760896692312) (lf 6510288983) (lf 6510288983)) (node (lf 135805122822326) (lf 1044936280431722544) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 15637733541) (lf 8855401011470265925660) (lf 15637733541) (lf 15637733541)) (node (lf 1581233) (lf 16845832219) (lf 1581233) (lf 1581233)) (node (lf 6376054815) (lf 6493920523659648335884) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 9076843038133824847960) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 9076870070726705397868) (lf 77978150488493595035746308)) (node (lf 15637733513) (lf 131951865233436) (lf 15637733513) (lf 15637733513)) (node (lf 1614019) (lf 1130481580922486792) (lf 1614019) (lf 1614019)) (node (lf 123160269340830) (lf 9002677717688710758412) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 109960357789828) (lf 3482023) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957943850287122169870) (lf 7527055302971760164908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147913) (lf 101164600221710) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 7969741115451901263886) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946329093) (lf 107214061289518) (lf 1946329093) (lf 1946329093)) (node (lf 101716973625493) (lf 1008901980485697582) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 1071947981182058534) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407344877742) (lf 1107986673470193686) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10551960965571011592206) (lf 1008923977362178134) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 131954281152576) (lf 1564827) (lf 1564827)) (node (lf 6510288981) (lf 1130534364192292972) (lf 6510288981) (lf 6510288981)) (node (lf 7852597337) (lf 7305793455477668479024) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 1044936280432214152) (lf 8855220868584682405918) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 125908377247941) (lf 972862740790706184) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 7969786150348663422988) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093899) (lf 3383707) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 100067101294636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 1130493676355878932) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960491) (lf 1107986672933322766) (lf 7449960491) (lf 7449960491))) (node (node (lf 954862087049461892) (lf 100066497511478) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307581975) (lf 105565196386356) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470319253) (lf 1130533260654116912) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175194289) (lf 8560081973902582349860) (lf 16175194289) (lf 16175194289))) (node (node (lf 123158188507292) (lf 7895918118056491204636) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389107765) (lf 116561655005256) (lf 8389107765) (lf 8389107765)) (node (lf 761883) (lf 6493893499862860808200) (lf 761883) (lf 761883)) (node (lf 16980549869) (lf 9003056039848619868208) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 864777995108745246) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023044231) (lf 1130493675819008012) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 8560262104693537964044) (lf 7315693637) (lf 7315693637))) (node (node (lf 5301854223) (lf 10469531676) (lf 5301854223) (lf 5301854223)) (node (lf 16174686383) (lf 9298077842039919706156) (lf 16174686383) (lf 16174686383)) (node (lf 1062970472097464460) (lf 1071941933532561430) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873101) (lf 7305649324896429572116) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 963857191810515078) (lf 109964249645128) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968418983) (lf 105565330604086) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 891820488761327684) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 9002893903664964468772) (lf 8389566517) (lf 8389566517))) (node (node (lf 11611185285) (lf 9297942725255005323292) (lf 11611185285) (lf 11611185285)) (node (lf 4362592311) (lf 138552156323916) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 7969786148149640167432) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 1044953873154637912) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 1134993975838097438) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 1062934733606715404) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 7305586271203111387150) (lf 1892455) (lf 1892455))) (node (node (lf 401423) (lf 878297596391964716) (lf 401423) (lf 401423)) (node (lf 1482805) (lf 8264961095818015064110) (lf 1482805) (lf 1482805)) (node (lf 925773) (lf 1130533259848810532) (lf 925773) (lf 925773)) (node (lf 9298240007368016167084) (lf 9076897043945958047764) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269907) (lf 116553870327843) (lf 1269907) (lf 1269907)) (node (lf 105565532897460) (lf 123157516910646) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061571270) (lf 1062958374113345606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 7969786164642314584102) (lf 2023543) (lf 2023543))) (node (node (lf 15503581351) (lf 109961632350236) (lf 15503581351) (lf 15503581351)) (node (lf 175926223028284) (lf 9298167936022699835476) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832804045) (lf 9076770936559321677832) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 8781695121958818873412) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1335429) (lf 1335429)) (node (lf 12416491657) (lf 7379472335485979164702) (lf 12416491657) (lf 12416491657)) (node (lf 1613893) (lf 738675560167014408) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 7969669056758351577100) (lf 15101321433) (lf 15101321433))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 8855220876281263800364) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 891797947900542990) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 7305703364793423233038) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5704687637) (lf 1135002774548742190) (lf 5704687637) (lf 5704687637)) (node (lf 134702859460773) (lf 116559910174766) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995510293) (lf 101166882185264) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946225) (lf 9076770944255903072278) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546511) (lf 15033983072) (lf 10671546511) (lf 10671546511)) (node (lf 2056371) (lf 8855355999663247949896) (lf 2056371) (lf 2056371)) (node (lf 729161) (lf 1130537662861443182) (lf 729161) (lf 729161)) (node (lf 206715971502168) (lf 9002893910262034235440) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 7181033515) (lf 7527082316872943042590) (lf 7181033515) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 1062934733338279944) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 9002803818478277361676) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 810737553593761820) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695688749) (lf 8265006130714777223212) (lf 62125695688749) (lf 62125695688749)) (node (lf 7315496973) (lf 138001058529300) (lf 7315496973) (lf 7315496973)) (node (lf 16040943819) (lf 9076689875064563744782) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691241495) (lf 13087719478) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503578646) (lf 112162266251316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 1130537658700693552) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587504) (lf 9076590807967389319204) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 319523) (lf 6420241642551826022428) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 9298239987019668127816) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 828743704423596040) (lf 1810643) (lf 1810643)) (node (lf 16980517089) (lf 9076861030542101807152) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 7231862348606289805445) (lf 3457359) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90671650296583557193433100) (lf 8855337962174994251806) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 101164465217548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 9003056020057410568204) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911367) (lf 783715955963707422) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607917) (lf 11543363628) (lf 132504104607917) (lf 132504104607917)) (node (lf 5302181903) (lf 792723704772952100) (lf 5302181903) (lf 5302181903)) (node (lf 130307900154029) (lf 8560081965106489327636) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1543675913) (lf 1008916280780783688) (lf 1543675913) (lf 1543675913)) (node (lf 135802505322647) (lf 9298059833138968330294) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 1044942876092203076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 8707755005684329529380) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15369281669) (lf 8264952078723155656732) (lf 15369281669) (lf 15369281669)) (node (lf 4228309023) (lf 1135023662652096590) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 1044936277747367944) (lf 8389402717) (lf 8389402717)) (node (lf 3514795) (lf 1108004267937939544) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 116558836432926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745221) (lf 1130538755796418572) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 6125057700878335901710) (lf 7047274535) (lf 7047274535))) (node (node (lf 401417) (lf 918828892922937388) (lf 401417) (lf 401417)) (node (lf 11363716799950764785700) (lf 7822284274044454305838) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12396716473472877428808) (lf 1130538757407031332) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 9298240007367613317292) (lf 7231862349700968775702) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10478164980977407000588) (lf 117660831105102) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1007677) (lf 8265042170506912530496) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061472918) (lf 1130537660177088582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798700558169410289718) (lf 7969885243834116915238) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100617059360903) (lf 963856087936253980) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575609) (lf 123159664394326) (lf 12953575609) (lf 12953575609)) (node (lf 14832738461) (lf 6493893502061884063756) (lf 14832738461) (lf 14832738461)) (node (lf 3440927) (lf 8707836089169320017990) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 15637881009) (lf 9297933719155262193694) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115941660810297348) (lf 792718755695558664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 828752500785184780) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 7527082324569524437036) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262138234951729288) (lf 1130531059349127182) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145191) (lf 8781442890692871716878) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136283283) (lf 918833290969448500) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 131953073193006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 1130511270421233712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 7305658340891777351716) (lf 7584194665) (lf 7584194665))) (node (node (lf 14966579343) (lf 16107724912) (lf 14966579343) (lf 14966579343)) (node (lf 9224227824150015983770) (lf 963880277192065096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622493385) (lf 5460866824533992112136) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056435) (lf 8781541988576371720240) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 9297969747952281223198) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 1098963530357309448) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 972878683977744396) (lf 1990819) (lf 1990819))) (node (node (lf 918828891447050372) (lf 918823944650850332) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446957) (lf 7527172396562072010796) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886871693) (lf 792718756635082774) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 8781695092272004923406) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 963875879145463872) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 8265096207105371308084) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 138001998348358) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 1044936279626416164) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 8264916049926136627228) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 1008918473160114252) (lf 12685058221) (lf 12685058221)) (node (lf 1827027) (lf 9076473698983914684424) (lf 1827027) (lf 1827027)) (node (lf 16913400032) (lf 891820490707484740) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 7896125284738862252062) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166964805) (lf 882790748511567884) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 6051198666989325418510) (lf 15638241445) (lf 15638241445))) (node (node (lf 95668115988618) (lf 918823944785068062) (lf 95668115988618) (lf 95668115988618)) (node (lf 7717953587) (lf 8855446056262632734764) (lf 7717953587) (lf 7717953587)) (node (lf 6510207053) (lf 882795697320525860) (lf 6510207053) (lf 6510207053)) (node (lf 139104396091597) (lf 9076590799171296296980) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 153933104447496) (lf 13422362691) (lf 153933104447496) (lf 153933104447496)) (node (lf 9076653869361651925142) (lf 1135007169977630774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1071964473856475204) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664330421) (lf 8560262117887677497380) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8412526040113556504708) (lf 7896026204447548293148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 15033172046) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 7305793433487435923464) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 1108016362565845102) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 8855446048566051340318) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973286921) (lf 738668412469018638) (lf 5973286921) (lf 5973286921)) (node (lf 7986798631) (lf 7305649321597894688782) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161191059) (lf 954857689941966892) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 105564793733166) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 882796796832153638) (lf 16309199059) (lf 16309199059)) (node (lf 13503521126143666995246) (lf 7969741119849947774998) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10537312397) (lf 639011) (lf 10537312397) (lf 10537312397)) (node (lf 94905178124558540946620442) (lf 1008911876090347584) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401685) (lf 1130533263338471512) (lf 5973401685) (lf 5973401685)) (node (lf 135805928259766) (lf 882806693846089776) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 11879637157) (lf 8265096193911231774748) (lf 11879637157) (lf 11879637157)) (node (lf 12953526449) (lf 138553498501216) (lf 12953526449) (lf 12953526449)) (node (lf 6510338127) (lf 8781289767206029213708) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 9076861042636729712710) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 1044936280432230564) (lf 783713201815928862) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 112713432342661) (lf 882790748243132424) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 6494001588452941152268) (lf 1925349) (lf 1925349))) (node (node (lf 5167620109) (lf 3441021) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959783715651750) (lf 98967589650476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302231115) (lf 1130534357884059662) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 972878684111962126) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136283269) (lf 1008913530995081268) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 100067638165556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771155) (lf 1130522265537675312) (lf 134704738771155) (lf 134704738771155)) (node (lf 13577312605488510992432) (lf 828759099465662500) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 15101075615) (lf 6346391615862070296604) (lf 15101075615) (lf 15101075615)) (node (lf 4362575901) (lf 13422411848) (lf 4362575901) (lf 4362575901)) (node (lf 123159866671304) (lf 7969624018563054534664) (lf 123159866671304) (lf 123159866671304)) (node (lf 14020088513050675347516) (lf 9002983982254581809200) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8855256897381701435422) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 698136016963354636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 1098979473544347660) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 1008913529384468508) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 9298059827641410191404) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629901) (lf 138001058545686) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 6493929535256949604372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171532423) (lf 12885450816) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 9298167918430513791028) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 138004548485228) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 7305793448880598712356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348923200854310916) (lf 7084333436405832597532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980091053) (lf 117661435084876) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 7969741112153366380552) (lf 1728715) (lf 1728715)) (node (lf 138554573062336) (lf 972886383511928902) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 4764852231) (lf 4764852231)) (node (lf 130303739125925) (lf 954849988058923038) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047028807) (lf 972862741059141644) (lf 7047028807) (lf 7047028807)) (node (lf 16443547845) (lf 9002677718788222386190) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288457229) (lf 1134996726899245086) (lf 3288457229) (lf 3288457229)) (node (lf 12282388627) (lf 138550008840236) (lf 12282388627) (lf 12282388627)) (node (lf 794703) (lf 972867689868099620) (lf 794703) (lf 794703)) (node (lf 139104127590573) (lf 1098979474081218580) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 237595) (lf 963882481382768716) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 8265105215404137693238) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 972886381565771846) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513849524) (lf 8781695104366632828964) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10847144907794593103878) (lf 9298023790048298139676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 864796144030826654) (lf 8265105231896812109908) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 8560181037701221892104) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 8707755023276515573828) (lf 3375389) (lf 3375389)))) (node (node (node (lf 73733) (lf 3244397) (lf 73733) (lf 73733)) (node (lf 61026184060967) (lf 131951999451166) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 792718756098211854) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 8781388847497343172622) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 918829986730311726) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 1044926383417786406) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 9076590800270807924758) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14832345229) (lf 1008922877850550356) (lf 14832345229) (lf 14832345229)) (node (lf 1548443) (lf 9298113881832055013440) (lf 1548443) (lf 1548443)) (node (lf 5973401673) (lf 1062977065811017832) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 1062950678941237296) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416589991) (lf 117658213859356) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 138004682096667) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 828743704692031500) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 8781713147352444665944) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1106053) (lf 3391789) (lf 9076897092324469669996) (lf 1106053)) (node (lf 12416589989) (lf 138548935098396) (lf 12416589989) (lf 12416589989)) (node (lf 1630403) (lf 698139315229851656) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 9076464693983683182604) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 7822203208151649861676) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906181) (lf 138001058480142) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 8781397854696597929998) (lf 16577781959) (lf 16577781959))) (node (node (lf 3557007381) (lf 1008901984982138926) (lf 3557007381) (lf 3557007381)) (node (lf 134702591025317) (lf 1080959575597367342) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 1130534359494672422) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 7305793441184017317910) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399830) (lf 1135024764781297750) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056383) (lf 138551351017536) (lf 2056383) (lf 2056383)) (node (lf 5973385289) (lf 1130537662727225452) (lf 5973385289) (lf 5973385289)) (node (lf 206716105818216) (lf 7969876242132420296752) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 9297942726354516951070) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 1130522262853320712) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 8560081960708442816524) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835723) (lf 774708756574732316) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 7527136367765052981292) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 9002893891570336563214) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519248516) (lf 1008913531129298998) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 65425170161703) (lf 8265042163909842763828) (lf 65425170161703) (lf 65425170161703)) (node (lf 134705007239381) (lf 1071953478740197424) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175177961) (lf 8707655926492527198244) (lf 16175177961) (lf 16175177961))) (node (node (lf 15033958558) (lf 8855148809891132719132) (lf 15033958558) (lf 15033958558)) (node (lf 4094009373) (lf 8265105225299742343240) (lf 4094009373) (lf 4094009373)) (node (lf 778323) (lf 828740405888663560) (lf 778323) (lf 778323)) (node (lf 16980484317) (lf 9076843016143592292400) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 105563719991326) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789314) (lf 1130494775330652172) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 8707836057283482812428) (lf 7315693605) (lf 7315693605))) (node (node (lf 5301985295) (lf 13087506460) (lf 5301985295) (lf 5301985295)) (node (lf 132504104607919) (lf 112161729380396) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854107422429315212) (lf 1130537656955863062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 9002749779680795328532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963870386419851410) (lf 954873085252239432) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135801968418967) (lf 7527172402059630149686) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 1130512371275055172) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 9076680879959936892964) (lf 7852433461) (lf 7852433461))) (node (node (lf 15369347237) (lf 95667980976156) (lf 15369347237) (lf 15369347237)) (node (lf 4362592303) (lf 963886874261880910) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 882806691161735176) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 1062968271664152664) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 10603839518) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973286981) (lf 1130533258238197772) (lf 5973286981) (lf 5973286981)) (node (lf 7449944167) (lf 7969669057857863204878) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288440841) (lf 819749701120606252) (lf 3288440841) (lf 3288440841)) (node (lf 64324987412517) (lf 100067235512366) (lf 64324987412517) (lf 64324987412517)) (node (lf 794697) (lf 1130534359360454692) (lf 794697) (lf 794697)) (node (lf 8855504637150434525356) (lf 6125057705276382412822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269899) (lf 116553870327875) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 9298239977124063477814) (lf 516157) (lf 516157)) (node (lf 8191327264458147414166) (lf 1130533262130511942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896951) (lf 9002803832771928522790) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282290311) (lf 7822338307344378200092) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047702576) (lf 123159530176596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980353237) (lf 9076861008551869251592) (lf 16980353237) (lf 16980353237)) (node (lf 3522845) (lf 9076843027138708570180) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 15637880997) (lf 7527046288075924013086) (lf 15637880997) (lf 15637880997)) (node (lf 97926681115943860034904130) (lf 1130493675550572552) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843423) (lf 9076473701182937939980) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 9297942734051098345516) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296258756) (lf 1130512367651176462) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 7969786151448175050766) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 11678277678) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460757) (lf 8855401021365870575662) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 101166881923120) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 9076861016248450646038) (lf 7584211049) (lf 7584211049))) (node (node (lf 12819095703) (lf 1135039058432458864) (lf 12819095703) (lf 12819095703)) (node (lf 1400987) (lf 9298077857433082495048) (lf 1400987) (lf 1400987)) (node (lf 123709622509781) (lf 1130538762373087342) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056315) (lf 7969885249331675054128) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 810734799580200990) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 1130533257969762312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 9076590794773249785868) (lf 1925315) (lf 1925315))) (node (node (lf 112711552966797) (lf 819744752848519196) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477615) (lf 8855301941074556616748) (lf 4362477615) (lf 4362477615)) (node (lf 59928551661581) (lf 882790749048438804) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 8781623034677966864398) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838725143) (lf 918839888039215168) (lf 5838725143) (lf 5838725143)) (node (lf 11437512780695877238806) (lf 963869282075787316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134704738771093) (lf 1107982275759226928) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896947) (lf 882806693040783396) (lf 7986896947) (lf 7986896947))) (node (node (lf 1351843) (lf 6641602571436743295004) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 131954818023496) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 6493929528659879837704) (lf 1810635) (lf 1810635)) (node (lf 16980517057) (lf 9003083061446384140336) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1105927) (lf 3539279) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 9298059819944828796958) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 101165472776204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 9076842996352382992396) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206178758790) (lf 810737553727979550) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564880044) (lf 9298113870836938735660) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7449731087) (lf 1130500274499485732) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091621) (lf 8707655917696434176020) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5972877333) (lf 1080973869248479299) (lf 5972877333) (lf 5972877333)) (node (lf 135801968320663) (lf 109963377180726) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 1130531062973005892) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706483601589) (lf 8781541981979301953572) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517413499013) (lf 9297969746852769595420) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 14227767374) (lf 4228243487) (lf 4228243487)) (node (lf 6510321693) (lf 1062950676256882696) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 1099005864776204392) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 8265105202209998159902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 698140415144149006) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 6493992582353198022670) (lf 7449927751) (lf 7449927751))) (node (node (lf 1225005487863463944) (lf 918841537910636588) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 11363716799950764785684) (lf 8265006131814288850990) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728595) (lf 792724804284579878) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 7305649325995941199894) (lf 1957999) (lf 1957999))) (node (node (lf 10478164998020038606868) (lf 123158389325902) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516147) (lf 109964048269376) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 1130538759688732742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 8781623047872106397734) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127005875364007) (lf 1080949679992717340) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581247) (lf 131955757547606) (lf 1581247) (lf 1581247)) (node (lf 16980353181) (lf 828740406157099020) (lf 16980353181) (lf 16980353181)) (node (lf 3473695) (lf 8781623065464292442182) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 15637815433) (lf 94568603549726) (lf 15637815433) (lf 15637815433)) (node (lf 97926681115943859833552900) (lf 1130500272620437512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 7305649320498383061004) (lf 876647) (lf 876647))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 7822230229749414133804) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296258696) (lf 1062934733740933134) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257865) (lf 9002803819577788989454) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 918841538447507508) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 138550143057966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974708232082422267924) (lf 891809493645049904) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695729) (lf 7969741127546529169444) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8191210140077751713934) (lf 16912769148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 1008916274136858696) (lf 1548349) (lf 1548349)) (node (lf 123159866687700) (lf 5534653800828964536328) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056427) (lf 8560262124484747264048) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 98966650126366) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821735768226848834) (lf 1130537656016338952) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8929278100447367282850) (lf 1044936278015803404) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828892453707914) (lf 918841536836894748) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583703085) (lf 900814488709169196) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629957) (lf 1130500273559961622) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478765) (lf 9003056021156922195982) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118208171532435) (lf 1080969474624847936) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669491) (lf 9298113875234985246772) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 138003206307928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880275) (lf 1062950678135930916) (lf 16577880275) (lf 16577880275))) (node (node (lf 1351717) (lf 8855211860285916020764) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 1080976068271784012) (lf 12685058205) (lf 12685058205)) (node (lf 1827019) (lf 6493992579054663139336) (lf 1827019) (lf 1827019)) (node (lf 16913400000) (lf 972885284000301124) (lf 16913400000) (lf 16913400000)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307602444) (lf 8855355976573503766558) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 1130511268005314572) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 6493920524759159963662) (lf 16443613413) (lf 16443613413))) (node (node (lf 95668115988614) (lf 954849988058832926) (lf 95668115988614) (lf 95668115988614)) (node (lf 12282405043) (lf 9298167914032467279916) (lf 12282405043) (lf 12282405043)) (node (lf 647245) (lf 1130511269615927332) (lf 647245) (lf 647245)) (node (lf 139104396091565) (lf 972878684514615316) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 153937533648916) (lf 13423370312) (lf 153937533648916) (lf 153937533648916)) (node (lf 9076626847213796245654) (lf 12214452278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 1130534361507938372) (lf 135804250415255) (lf 135804250415255)) (node (lf 134705544077493) (lf 8707836070477622345764) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 1135039055815114830) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 7969876220142187741192) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 1108019661100728436) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 9298167906335885885470) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028745) (lf 1130493675953225742) (lf 7047028745) (lf 7047028745)) (node (lf 6912794663) (lf 7969732108252646506510) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 963864889196724268) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 900815588220796974) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 1130511269750145062) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 828759098526138390) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12684861589) (lf 1335374) (lf 12684861589) (lf 12684861589)) (node (lf 1564861) (lf 1080969471202017344) (lf 1564861) (lf 1564861)) (node (lf 5973401685) (lf 1130534362850115672) (lf 5973401685) (lf 5973401685)) (node (lf 135805928128694) (lf 891813893100847152) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12416508069) (lf 9298113862040845713436) (lf 12416508069) (lf 12416508069)) (node (lf 12953526449) (lf 138554572243056) (lf 12953526449) (lf 12953526449)) (node (lf 6510338079) (lf 9002650696090946486284) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 8707908156658962727000) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 1044931881714614408) (lf 7822203200455068467230) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125908377215173) (lf 1130511267736879112) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 828753600296828940) (lf 1990885) (lf 1990885))) (node (node (lf 5167751181) (lf 3473789) (lf 5167751181) (lf 5167751181)) (node (lf 8781442908838841073806) (lf 7379517379178834346028) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 1130537656418992142) (lf 15772262603) (lf 15772262603)) (node (lf 16175145161) (lf 1044936278150021134) (lf 16175145161) (lf 16175145161))) (node (node (lf 810733704834072708) (lf 1135006073083625524) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 7822284277342989189172) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 1044931880975925296) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192107241) (lf 7231916400593078714404) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15101075613) (lf 6641539521041959993372) (lf 15101075613) (lf 15101075613)) (node (lf 8389140541) (lf 7896161336625625464904) (lf 8389140541) (lf 8389140541)) (node (lf 778333) (lf 5460875831733246869512) (lf 778333) (lf 778333)) (node (lf 14020088513050675216444) (lf 9076770958549554233392) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 100066161770526) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821735768159698950) (lf 1130481581190922252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 1107986672799105036) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080497675) (lf 1080953531236483100) (lf 2080497675) (lf 2080497675)) (node (lf 106114751783085) (lf 109962706092076) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097464516) (lf 891797948437413910) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 828744804740546580) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782210711) (lf 918844286085726280) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 123157382692916) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 138004682702958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 7969876235535350530084) (lf 2007157) (lf 2007157))) (node (node (lf 10773348927598900822020) (lf 7527055294175667142684) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091037) (lf 8855446073854818779212) (lf 16980091037) (lf 16980091037)) (node (lf 2056403) (lf 828759097586614280) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 1044943977549987910) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 2617434119) (lf 2617434119)) (node (lf 130303739125901) (lf 963857187447881758) (lf 130303739125901) (lf 130303739125901)) (node (lf 4899528713) (lf 1130522263121756172) (lf 4899528713) (lf 4899528713)) (node (lf 16443547813) (lf 6051207674188580175886) (lf 16443547813) (lf 16443547813))) (node (node (lf 122893) (lf 10940039198) (lf 122893) (lf 122893)) (node (lf 16308953267) (lf 8264952088618760306734) (lf 16308953267) (lf 16308953267)) (node (lf 925775) (lf 1130522264732368932) (lf 925775) (lf 925775)) (node (lf 130307497500845) (lf 9002893894868871446548) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 253979) (lf 1008918479804039244) (lf 253979) (lf 253979)) (node (lf 12416639157) (lf 117659958689846) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 1130522267014070342) (lf 135804653068487) (lf 135804653068487)) (node (lf 1103514964915290292) (lf 9076861023945032040484) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10847144912192639614982) (lf 105563585773596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581121) (lf 8855401042256591503444) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 8560262102494514708488) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 9076689904751377694788) (lf 3391773) (lf 3391773)))) (node (node (node (lf 598025) (lf 3162479) (lf 598025) (lf 598025)) (node (lf 61026184060943) (lf 138549069316126) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514274869385) (lf 792711607997562894) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 9002749776382260445198) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 864786796906020910) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 112161863598126) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929188018558074372242) (lf 1130531060959739942) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 891813891356016662) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 8117414155484147122316) (lf 1135023665269669972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 116561118134336) (lf 2056381) (lf 2056381)) (node (lf 5973401673) (lf 1130533264412213352) (lf 5973401673) (lf 5973401673)) (node (lf 7986913385) (lf 1071957878195994672) (lf 7986913385) (lf 7986913385))) (node (node (lf 11879637129) (lf 8855446047466539712540) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 698134917183275016) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 7231790286609372577804) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 9076861052532334362712) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 1138821) (lf 3457325) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 6420241643651337650206) (lf 11879620745) (lf 11879620745)) (node (lf 1663171) (lf 698140414741495816) (lf 1663171) (lf 1663171)) (node (lf 6510338137) (lf 6493929530858903093260) (lf 6510338137) (lf 6510338137))) (node (node (lf 9597722763) (lf 3277175) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 7895990184446622285868) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502109321) (lf 882790748645785614) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 828759097989267470) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704491029) (lf 1008913530592428078) (lf 5704491029) (lf 5704491029)) (node (lf 134702591025301) (lf 1135002771931119662) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1130537658029604902) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 8560172038198548529174) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777399822) (lf 15033720928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 918844280381472840) (lf 1466539) (lf 1466539)) (node (lf 729173) (lf 1108015258624950299) (lf 729173) (lf 729173)) (node (lf 206716105818200) (lf 8560172052492199690288) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 95668115193886) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172896167502018) (lf 1044920334828765192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 8707655913298387664908) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049477) (lf 878296495806578716) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 864785691690139692) (lf 35737416622125) (lf 35737416622125)) (node (lf 7315497029) (lf 792718756500865044) (lf 7315497029) (lf 7315497029)) (node (lf 15906726091) (lf 7969885230639977381902) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 109963242962996) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237781) (lf 1130534360165761072) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175177905) (lf 8781442902787499622436) (lf 16175177905) (lf 16175177905))) (node (node (lf 15033958556) (lf 9297870667660967264284) (lf 15033958556) (lf 15033958556)) (node (lf 8389107757) (lf 117661166649416) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 7969633025762309292040) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980484285) (lf 8781713125362212110384) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 13221666949) (lf 13221666949)) (node (lf 33538124849165) (lf 900806792127774750) (lf 33538124849165) (lf 33538124849165)) (node (lf 963880284776317062) (lf 792718755963994124) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 9002983962463372509196) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863667727) (lf 774708756708950046) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953460909) (lf 954857684640317484) (lf 12953460909) (lf 12953460909)) (node (lf 1062970472097415308) (lf 1107970730551590934) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639757) (lf 828759098391920660) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870385950048390) (lf 963880282359513160) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 7822320307239519846454) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 972885282054144068) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 7969885242734605287460) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12148056197) (lf 7084360458003596869660) (lf 12148056197) (lf 12148056197)) (node (lf 4362592287) (lf 1008922871206674510) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 891813890416492552) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 1071975470918910040) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 7896161313535881281566) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028805) (lf 1130534357749841932) (lf 7047028805) (lf 7047028805)) (node (lf 7986815079) (lf 8781325797102559870990) (lf 7986815079) (lf 7986815079))) (node (node (lf 106505) (lf 864785697394393132) (lf 106505) (lf 106505)) (node (lf 64324987297813) (lf 7527136368864564609070) (lf 64324987297813) (lf 64324987297813)) (node (lf 925769) (lf 1098968479434702884) (lf 925769) (lf 925769)) (node (lf 9298240007368015970476) (lf 6493992586751244533782) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1286173) (lf 116561319460942) (lf 1286173) (lf 1286173)) (node (lf 499763) (lf 131953610063926) (lf 499763) (lf 499763)) (node (lf 9076798002144061571222) (lf 1071965573368102982) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 972878685722574886) (lf 7986798647) (lf 7986798647))) (node (node (lf 15503646887) (lf 9298077833243826683932) (lf 15503646887) (lf 15503646887)) (node (lf 175926223028272) (lf 131955623329876) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832803997) (lf 5534662810227242549260) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 9076861041537218084932) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1138823) (lf 1138823)) (node (lf 15637717129) (lf 8264916051025648255006) (lf 15637717129) (lf 15637717129)) (node (lf 97926090784102505085681668) (lf 747682759421771784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843421) (lf 6125057699778824273932) (lf 1843421) (lf 1843421))) (node (node (lf 13624270987) (lf 3539321) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 95669054717996) (lf 131403384971407) (lf 131403384971407)) (node (lf 972888033719779464) (lf 1130522263255973902) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282160193960349040712) (lf 8560081961807954444302) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516339626131) (lf 13087653934) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 117659421818926) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 138001058758704) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 6494001601647080685604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14966579351) (lf 16107462768) (lf 14966579351) (lf 14966579351)) (node (lf 2056363) (lf 112163608428616) (lf 2056363) (lf 2056363)) (node (lf 119311441764553) (lf 1130538762775740532) (lf 119311441764553) (lf 119311441764553)) (node (lf 1024123) (lf 8560181059691454447664) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 7822230222052832739358) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 1071941932593037320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 882806691430170636) (lf 1925283) (lf 1925283))) (node (node (lf 774704907278172292) (lf 864780749122306076) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583703087) (lf 9298023798844391161900) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871749) (lf 1130512368053829652) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 9002983963562884136974) (lf 15772246187) (lf 15772246187))) (node (node (lf 5838921751) (lf 107215269249088) (lf 5838921751) (lf 5838921751)) (node (lf 11437512784544503480342) (lf 12080234548) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134705007206597) (lf 1130538758212337712) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 891813892295540772) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 7379472334386467536924) (lf 1368227) (lf 1368227)) (node (lf 12953559197) (lf 138551887888456) (lf 12953559197) (lf 12953559197)) (node (lf 2056413) (lf 828744803935240200) (lf 2056413) (lf 2056413)) (node (lf 16980385985) (lf 9076870037741356564528) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 90673421184014633310388236) (lf 109961766567966) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 101164466003980) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 9076861010750892507148) (lf 16443580645) (lf 16443580645))) (node (node (lf 86871016292486) (lf 819744752982736926) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466419) (lf 116559775957036) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 101166076878884) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823949) (lf 8781442893991406600212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5972877321) (lf 1080973874818842696) (lf 5972877321) (lf 5972877321)) (node (lf 7010591510958326464662) (lf 1008906378532208694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 1062957274601717828) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461525) (lf 9002902910864219226148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125906229502117) (lf 98966515908636) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 14362001486) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 1098979473275912200) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 1108013064030961768) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 8855401012569777553438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 738668406630473742) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 828752500919402510) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 94568939372588) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950764670996) (lf 8855301942174068244526) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5839167571) (lf 1130500274633703462) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929839) (lf 7969732112650693017622) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10478164998020038606860) (lf 131954482479182) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516139) (lf 8265060184905422045248) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 1044953871208480856) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 9076770953051996094502) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127005338427527) (lf 1134992876326469660) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953559225) (lf 138552827412566) (lf 12953559225) (lf 12953559225)) (node (lf 1826911) (lf 7305550241306580729868) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 9076770970644182138950) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 15637880969) (lf 7084333437505344225310) (lf 15637880969) (lf 15637880969)) (node (lf 117111747322053) (lf 101165472743432) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 7969732107153134878732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3020005381) (lf 3391869) (lf 3020005381) (lf 3020005381)) (node (lf 131404458745999) (lf 8264952087519248678956) (lf 131404458745999) (lf 131404458745999)) (node (lf 1044953874296242312) (lf 1130533258372415502) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789388489) (lf 9076590795872761413646) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117108525670533) (lf 98966985883700) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 7379517383576880857140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 1130512369932877872) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194609) (lf 9002758795676143108132) (lf 7584194609) (lf 7584194609))) (node (node (lf 12953313437) (lf 16912449603) (lf 12953313437) (lf 12953313437)) (node (lf 4362575925) (lf 1080973869248528456) (lf 4362575925) (lf 4362575925)) (node (lf 119311374647496) (lf 6493884492663606050824) (lf 119311374647496) (lf 119311374647496)) (node (lf 2072701) (lf 8707836077074692112432) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 15771984011) (lf 7084369466302363254814) (lf 15771984011) (lf 15771984011)) (node (lf 98530627489893313900199942) (lf 1107970729612066824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 1062950676525318156) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 954852741669879836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583834161) (lf 7896107278036934131756) (lf 7583834161) (lf 7583834161)) (node (lf 121509793800333) (lf 101165136306198) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 9076861011850404134926) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782145171) (lf 1135012670153392192) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 116560312827956) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 138004280049768) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 1098979475154960420) (lf 16577880243) (lf 16577880243))) (node (node (lf 10773132750418740527108) (lf 94568469331996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16980091061) (lf 13690847308) (lf 16980091061) (lf 16980091061)) (node (lf 2056415) (lf 7231862342004387381256) (lf 2056415) (lf 2056415)) (node (lf 16913268928) (lf 1044942878038360132) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 1543626759) (lf 1543626759)) (node (lf 97318390292621) (lf 9298077834343338311710) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 891797947766325260) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 828743704826249230) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206178758790) (lf 963859941058854942) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 123156845821996) (lf 12148170899) (lf 12148170899)) (node (lf 647241) (lf 891802896575283236) (lf 647241) (lf 647241)) (node (lf 132507057627309) (lf 1062950677062189076) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 153937533648904) (lf 112163272900684) (lf 153937533648904) (lf 153937533648904)) (node (lf 9076653869361651826838) (lf 8265096208204882935862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1130537660042870852) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980628) (lf 9076770951952484466724) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 30239724199943) (lf 864776895597117468) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292319) (lf 16107044942) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 8560172030501967134728) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 7969885260326791331908) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 123155906297886) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 747682759824424974) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 8560027918612425900046) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 1080958479508570156) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 8855337970971087274030) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1130512369261789222) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 7969786155846221561878) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14832345237) (lf 639043) (lf 14832345237) (lf 14832345237)) (node (lf 1548467) (lf 12885540928) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 1130537661385048152) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 972878686393663536) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11208532105) (lf 116558702215196) (lf 11208532105) (lf 11208532105)) (node (lf 1581241) (lf 137997836312584) (lf 1581241) (lf 1581241)) (node (lf 6376054863) (lf 5534689831825006821388) (lf 6376054863) (lf 6376054863)) (node (lf 3326245) (lf 8781695132953935151192) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 1044936279761125512) (lf 7895990176750040891422) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 117111478853765) (lf 891797947497889800) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 828759097855049740) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 7822239236948668891180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 1107970730014720014) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 1071957875914293262) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 954848892909928580) (lf 12080930868) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 30239992635415) (lf 8265006135112823734324) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 1130531061630828592) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175194349) (lf 7305703376888051138596) (lf 16175194349) (lf 16175194349))) (node (node (lf 12886196380) (lf 7526983236581629083676) (lf 12886196380) (lf 12886196380)) (node (lf 4094074925) (lf 8265096218100487585864) (lf 4094074925) (lf 4094074925)) (node (lf 761939) (lf 5534662808028219293704) (lf 761939) (lf 761939)) (node (lf 14020088513050138345532) (lf 8707908134668730171440) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 7379562407478526738462) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 1130484879725854732) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 7969876222341210996748) (lf 7047258149) (lf 7047258149))) (node (node (lf 2080497671) (lf 1134996726765027356) (lf 2080497671) (lf 2080497671)) (node (lf 132503030849709) (lf 7822338316140471222316) (lf 132503030849709) (lf 132503030849709)) (node (lf 990904631520952460) (lf 972862741730230294) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016824881924623630630988) (lf 6493992585651732906004) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118209782145159) (lf 918844288233209928) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 131953475846196) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834291348) (lf 138005085356148) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329415221) (lf 8560172045895129923620) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274414894044026257412) (lf 7822203199355556839452) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808193998979228) (lf 123158993305676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1728667) (lf 7231916385199915925512) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 1071965575314260038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 4764917767) (lf 4764917767)) (node (lf 97318390243469) (lf 1008893184392675358) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745223) (lf 1044920335097200652) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 6493929531958414721038) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288457225) (lf 10603749406) (lf 3288457225) (lf 3288457225)) (node (lf 16308920467) (lf 98967723868206) (lf 16308920467) (lf 16308920467)) (node (lf 630857) (lf 1130531060825522212) (lf 630857) (lf 630857)) (node (lf 139104127393965) (lf 9002983966861419020308) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286299) (lf 13691543628) (lf 1286299) (lf 1286299)) (node (lf 12953526455) (lf 8855446061760190873654) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 1044943975603830854) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298262528114529304756) (lf 828759099599880230) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282355879) (lf 7527172387765978988572) (lf 12282355879) (lf 12282355879)) (node (lf 1441187619047702576) (lf 117661971955796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980386013) (lf 8707836055084459556872) (lf 16980386013) (lf 16980386013)) (node (lf 3440925) (lf 8560262135479863541828) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13490004103) (lf 3285391) (lf 13490004103) (lf 13490004103)) (node (lf 61026049777679) (lf 7084333445201925619756) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 1130500273023090702) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 9076536752677232869390) (lf 16577847527) (lf 16577847527))) (node (node (lf 1946329107) (lf 918829992434565166) (lf 1946329107) (lf 1946329107)) (node (lf 103916265447573) (lf 954858784151945262) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 1062940781927301158) (lf 1744981) (lf 1744981)) (node (lf 131957436268718) (lf 972878684648833046) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1302559) (lf 14228414548) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 117660629778496) (lf 1564851) (lf 1564851)) (node (lf 729175) (lf 1130534363923857512) (lf 729175) (lf 729175)) (node (lf 7986913369) (lf 1098979475960266800) (lf 7986913369) (lf 7986913369))) (node (node (lf 12416508041) (lf 9298167905236374257692) (lf 12416508041) (lf 12416508041)) (node (lf 614467) (lf 1130480481410842632) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 7969660049559096819724) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 8781713156148537688168) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p35428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46563088598a32741fc4205191800a004429683070245463e43187fea31b16d425e518b8cfe414c31586faa313098c25c80b2a30f18ac3815185a21221c28c1c27b03b546063158756a2ff0fec3238505082515ae0ba87608ad315a42d9856aa13f01d484f517d89e2159a8bdc72f0cb618d28bcc5070825444632d852922211c062018700a2ef00fc0b99136a2eb0c9c8b2517387e6067a8b8c6710a9210ea1abc68500d2112a1aac35506fe0d5a8b7c037228145b63ab82d90dd545960d59164a2d7154c2255169801200140a05167800a050a8b2c66b00ba0772222c4050889458e03784488637071c08d831786360ddc18b4149873a0e5c1cc8a98828b052400881448ec303bc08e475b9c4a1c3471446eb8ec218743ad46e78dd6186c37351618bba131a8afc78f0baa027487686bd04a2227644e88079106201a8aec7430e8a2dea8adc65f03a545661a6833f0435148629085c4a2af021c05751558e5e1d628a9c72f0cb61d620f8c3d707b207c28a8c3d5069d453e0778142a29b38cc71a87831c753a7674d8e9d0f063a825d9c4dd09d2138c5d9514b85f604720ddc1a9005a09240dd51498e5e414a8a3c0ef0245451608c8314a287021c0665141810e02ca3bcc7910f6d1dd63ba86250ef144fe0d7913d8d0e07c240bc88d102d44ee201861d09f610bc2f381110a7144e63b98771069a159289bc087016144d60b2815f016144ce279873aa263021c06750e5a1ca3de2897c1b1045e0082896c2770df944ae0098634a25319d4893c3fd08713f567ea87831f9544961fe80610875448e16a8392a2431dfc7e1511f808e047a88ec1af0d0618d288dc68f03b6446637f8870a1bb004486e511788ea116c6105115845a0a625cbc4db172d444e287889b10a7223442951118806121c01e842ca21f18d43c987350b89225e1e283e08f8b225c3e288670c11222e44d87870f8f1f1c445510d873a1e6a885c3fb082137f601680351bf910d61fe8434a213224441f5107835206ea3cdc78f0f3544160328082a207086c11181e10105440614c86fca1ff1e3c1d1879aa1fb19dc34f50f98f2643e287dc3fb0c7a119c20850f98e62171287bc22d011a033205cc0ef023d02d605a8007017143ae8758608a1eb178c20b84bea1e705741e5812b030943c60ae83cd018e061a868c3c521a143be3a787490c6943b61d386bd0f3d43ae1f290e990d221ac41650798bf205740968183024b152c83c87ea8243048400481248f7f005c0088601019d1ef600187bf0f79439e35584a2889b01cc22647d7911a1f5a226c4050ac21a1422650e59eee1e047c04eb98cca199c75c50e38c7e06ea297c51f0a5e1712870c08d0516033286fc18b0286437600b80cea1b706942f0819ea1b30b741c950d78bc6130a86ac2d506a1433e0c590cf0199434e0238122a1a30e741f250cf802e050a83dc15f20f543360778146a1973a8c74d87811d39432620181ad00920082863c4f10b8921f6448887c9933326c64c85c4a18b1fcc43950c38cbe0124215483b90c620ea860c18b0282005c06647f391261fca85fc18b01a542f63978776a1770b8c1b150b98cf642c285bc0f1072542d607790a7808a0c3c09147f78316429a3e1c7c30fed024e0b28092a167023c067507b8b8a0df40be47e7a0f61f9a223c405088d42c62028448a15f1e8c3dd50ad8d021a2414d509f880a427a855d06d18f542a60e18020a12b42543f347c98f921fb23ccc78f0f31429e06790a5802e0502851c6a50df142861fb8ef4a13f1a24224509d835e07c284dc0f5028142660778140a12f059c0d3509591462192849c11702220082848c22d053d423e2f18536a11b1a14845c4050899422620286890899421e0d7868903e1421636f8abca10713c429e487b910a21ea840c72f0ead204e2ee84be8f9b1f34409507f912620d242bc8a310ad212e3ee88668f931f2442548059132201283ed01310cd41ee4518894a0f31f1c42c50779076218c3fa50758bd21312839c3ad209541c6408888d0fbd41be41a889310e541b60b08165019d41ae3a183a30f3941a6408888d1135419e33f86f8a0cb08b414d50638cf21a7a830c22d0dba0714136505f8c9e1d64312869ea0bb18643b9505b8c4a18ac37c50598c32186c37c50578f96227a82ac0950d66412a829c67f0ee5414608d84250a7d40ae1d2902aa08b0e84822504f86b20e1c151504d836206cc1c9504b845a09c2824c49f0b89411e3c883bb0dbe1ea280ec78f203941163c785d90e861e72821c3c3203d410681083e2a07f209c3eec8990fb940f681083e0a077070481cc3b304d540de1769035904e203e44c880ea067101c20485c4a06315cc2778512a05f0adc1f2502d81fa1cf429c502b8bb21ae43cf502985aa409a807c0c30bf6403a813c22d07660e4a812c15b0bb205b2811c78f0e860f843cd9021a026209a3e7c7cf10ae152a80fc2d1065540762ec879c8e03196c21646ff91221fe206ac6ff0c461c02069c0d3001e035280dc3e1105f1f34417480b9106202a80cc3d10f6920264518808a02f03bc010501589e214e2809c899112d404603180cea01f057415b83c707ca061c806c8252017228c3f347ef90d61fba3f1c09504e11f461d9826c8f971f2c3f143e98fba22643e843e787d20d941f35009893a12f2803c3c307cd) (ReplayFast.packedGroup 6 0x385673980e31e3d383e90e8203220a01940048147063a48e487680371c2a48947078e6a9c2b3854739523980ca48748769105007a465489e523781c60374708521da20a00dc01e8023001201940a3831d243a48dc91c8e771ce637a47388669243e20cc83f86ff10e6469c9148e6b0e3207f47365239a46e0194882803d006e00240a3831d243a385426592251c1f038c06e8e1103fa383a70ac0dd1c2948de0328446a46b41bc9145119a23248a290ec447243a3d242338f3a9e7f11c42328f3e8a33165c2ed8c7518e21464919860b8c161712919c08b0962439a7a5d2290c7a00cc439907f23f13c4e7a48e731e263c7c89d866b245a1bfc438868f245218e479d82ff1e9548c618e90cca45f19a4893522d80b209e4915c66b03b548a631e868ea44f1a042254f5b8e321c447ad5225a252488e8c791a6a4431cbc281521f895243ea90ec45b08a23cfa904d2151cea3c8478a91fd8cea09e48a5d14b2251472632b842a9eb31c6438b8f589e9b457c73984cd1e9945ee90c867522f309e48a55171a0b6140a8afc4cb099239ea89cd1391e8e116c7a9514b908a20040ed513da27a3d1c2288f3ca27b119422c8f3aa2773c7c38c8f48a27311c422c8f48a2431a2422550ed8cf6112a42cc06110b1438e81991fca19f1a1c89c50c1807e482221cc66b087141ae336913ca0c30e9c8af5051801244ea815c06b2181228e03590ce8fef01ac3fb4899880645ea446c06123910ff61fe9170910f03c48a548858efa4482441c1a921c521fe3c790ec90d7178c828416d82b605b20c0c15d0301061e0ae81868f431e3c3d041b9835206e20dfc1a9037d06de0d481b6837b06a40de416f82b605ba0b8c15b02e105a60ad816882d7056c0b5440d87f61032207c3fb081d10561fd8414831305740c4418582ba06120c1c15d030510ee1fe843a83b706ac0ed41d983560762434c2bb20c1218e3c7902a90c31e3c835479d8f1e1e7221bc3fd086d10f61fe843c8f3f1e3c3cf483188d645e23f2c8310fc91f6641887d890bf21ac434400390c6000a421c86310851f4e44187d290232234408481f9132207a3e0c8990f8120864518820902b228c40a485d90fe221a427c885109d169e43085a690b7217c2d3482190b6169a40fc85d0b4d0dce40f8372903b20841b947c1903a0dca001c7c10005486e31586e2a43319d403084cb224d485e3408444a3af016c8eb51a780c2469a437c46110dd458e202916283e306bc0f8515b835a456a899c793226506ee32281baa25301848944dfd806237f2873c40721cd43c62fd90f0a1c301b487040fb82c603ea39dc7930e7508e60d882388947101c251417d82be05f20e9c1ad03a510a62018428885f100c21746b18f2a1ac2225c40508950b860d982e089fb102427e419582c206523d4c7910f5140761d4901c8857100c21544278806109a8f5c68523d5421e03a9086a187100c86150478bd2411a90ac05b00c239aa909c38707020d42908c1df01a515ae2788562861b0c342b5520f8ac209d6342833f217909be137837904e9483623e90b0a41701a48585179806645e2904c173023a005c05752078d0242c21abc481080a15441ab511b8d4a1b821a5c34b205306340a042ff8cae0bfa411c3d5205120064118800912700e48824891893e130a42cc1ab0cd20ff413d81db1002208c422843b0a821dd241fc3f7034920d603180828a17001c06845038cfe1dc221cc1ab04f61c3c88d4413a2321a3a208c03307fa21cc4388893112220d441f8411082610ec21c850b0a0617dc24d85a710b2152a86fc06521bd48168c2868ea407219c428c89910a148063d18758a2f30fec31e9178a3ff40fc1ef51fda1f2171407b84fc8a630fe40d345218a6214828fdc1ab04fe076a8fcc3fb082547de8b291a1863a1dd20eec1ab03b944f60d591d704fe46821a6c071035e0d3489e51ad8caa46b28fac72f0ee547ce0b9811ca30706ac8c1485990b2223442f51f1811617128f7c06f211547b631e86650e1e1a3a3fcc8910ff245928dec72f0cb646f28e1c6a70b8942be1fb90aea11301d4844455d8aba470a8b5c07322d5147628e85c4a3d710140398561089547a62f18538a3cf0f740cf51e58e421a7a8f1c44f0105469632891a4a3c308cc14c51df8316050a8eec03d0105469629591a49037228c40d8372a36f19ec8db51db87660c628ecc72f0ee1475e33684cf224d475601c80828893101433d8483089114fe296859a8a7714ec2d5853ea3a70eb4135442d880610b28e8c5bb0b6a158a8e7c3790531471601b808285ff100c02191c485e70bfc1798392a39b05cc0cf516b8cf6101423f916aa397189c3148020a3930ff41939171234e463e8c78842a38f062c89851c5897210aa25bc4b7096217128dbc651236d470e2ab85c4a38309dc06851bf82e600fc058519d83be1dd2437c05523390d261a183490725185e449886f0c2d46f629983070eb946ee04380d084af00fc0b9808904ae02ba8dcc7a30dd546de23d869ea36b0fec0158412a36719dc37e51b1863a051a8d7c23b0dc9469620191a4a35b1cbc3d18756a35708d41c951a9805645fa8d2c0472349469e0d5867503b94696242842ca34709dc06b51a19086463c0ed519f82e600fc05c519d87fa19c42a1843aa3370b243dd51998c221eda8cbc6110b29)) (q (ReplayFast.packedGroup 6 0x3d3a8bdc64b220e41dc8fc513ba30a10ea88cc44f1d823eac8468f711fa2082c10b8f5d200243b601682410c7e19ac44187f310e61c6434750db9d82036c7d550bd9ee242360ff8fd09ea3085c7e84f4f810600e40a68ee09e930e04138444980d2112279bc47d1e6d3d1603490b89e87005c0914f41806a18fc347887320fe1fcc8859107094a08ec8b74f3f80c61c3438c90031e7b3eac79dc28923753cde7f38eb7098e3eac760c2111fa1131e3358ec0898313042d684c69e6b1bfc79791a7002e46c2799c67500c209ec264914a9e5f19d403086ff1e5b47040ed4f198dae1caa78bc2951de31a0c84e4eef9dde15147784f15804204cc0664f13a46a165a774c3d706a539e627d873701f5149e334887310e241fc88490fb09aa449a28ec5270a3920e642e883884af39e479f82569cf3095c0ff8ee91cf13c4612e8eed8d5239ca775c7190e1a3c9a774c1fd04ad3b9616a83109d8705cc18b4e7f85ba44ca73ec2350c6939ee299842e9cef188c3704e758d5a39ce04482389cdf43b47764e6b8c0a069272ec5350245394e0cf90db02f9333e25390fa98e718140d04c6f80ca453a28cc681211509d6183853484af146422782570906085410b8f111cde3c6c3fc8f2e84af095c13a8e7701c63c8a42cc5db0a6d1fe602c917a861b176c2e2427584ae086c28c844f04ea0c347358e6d00ba19ac38c87f91ce6223473f88591cea121c738922910e21bfc8fb48598ade1e0c2468e7d237a053472947f9889e120423e8e751ce21e043c1863d1cfe39f421c92211cf50c3628c8257043609d43fc8f130a32113c335830d10b248b438c87ff0dfe210c438921924523d1c2438f3a90b3113c42c430d889e15bc3c08783091a0c34772922d0ffe210c90c8f4f237a053476147f9889e120423e87f91e2a1e043c18f191e2e1a148ec47f98cd63ba433587810f06333c3fc922d0dfe21c4914868f1e8a3d0c31b86390d0a42f43978f4106ba48023fcc66b1e3a3cac79492290d0a42f4438831d0ff1216678f84cb111a48948d0830c88230fdc0d3427584ae086c28c807f089e09d47758c7318de39747358e6d1ce619ac38c921510b239d42438e710c7a48a443886ff2212469c21d831d0ed243342088e5290b31e043c18e7f1cfa0cfc91088591cf53bae28c8257043609d422792531dd63c4e0718f0e9dd7113c3358eeb1e26132c89d8f1f1e8e48b424386ff1e7621c49144f13889e3bac02c807f1e260c7486680e31e3e3c8475f9219090e210478e907f0c7a00cc8fc84ff232d3c4e335844f03ba489437f913b1e8e21c424392291e753bae3c08783061a038c772c0591e3e3ca483592211e4d0c3602c8f5122f63caa13ac07f089e120423e8ee5061a397473a87810f0639fc13a8e7c9dcb3b9478a87810f063c6413a8f16861b19ac1868ee99e423cf4760d22d0e324462186c66b00b21e043c1830d0c7a333c347887310e241fc37f8831245a077475f92311dcd333e38687191e4e3cac9108f28861b3bac7a282751e85098e0b9812084af084473782570a32098c1088f1084c7084422782631e5e132c446922523423ce2131c07f09023cc4846923c84af084473782111dd2084428c807f0102113c7898257061a3ccc7888f491e5e3cb426592190c7a48944209109063a41fc43881472452005c07787131d823cd4019826322161294059430d84ae3c4c10885191e66084403f8081089e3cbc78884cb0cd248649129109063a21c40a3801723123cd431c87130d1d095e78982110a3201fc040848108fa3c447998ccf19a23cc402c920901de453c0a383d7247a1e0c1a28f37061a095c1c952099e6619ac7988f2d1d824944418868510661e0c37f8f3703ba1cbc18e8776a3fb177425e4f138422037470945198a323c4c79fc1ff1cdd3c4e28c81ff03fa39e60718f1a9bd3044c07d4597805e487a28cc5190b2e085c73745978a323cfc2cb8de89c1f191c8fc4de9842e37a42658f1100b647f478d4de9842e48ec7974597842a14667898e0f1cba39ac79f8e77241239b438c923f1ce619ac10d8e7922be03a426a8de9006e020c00885971cea14642cc4597829a394c0b9811d060e497a28cc5190b2e39c427f863d245241bc206525f8f0639f273cc719247e39cc335912901d244246f4887124521a3c738863905fe39e292ec12f0875482678982111cdd3c4e91f8f3f1c1e497490484cb1e2648da904d25300ae038c7918f1f1e1e41ac912888d1e4e0c74795867f217a3ca43c191952411494e77684cb24a5497691f8e0f0422497492f84cb1e5d497e1088f3f172604bc79792251e2149761088ee8a4b709e40ed523986ea0d6289cc03d0ca210aa79fd1951e7d3d2633586751e913cfe79f923f042e44e279fcf3f24714966421812d08793cfe79f9257807a495603480829de315247ab4eef9dde150c77852539dca016477691fd1dcd494691e8f30a49f0b5c07d524d8a0e3d2a925c67923b1492616d80faa48f464c21d52458bc644f629b85bb097d43b62a285471ea13d4e42788369e7f44f403490ed1e7e3cf42338f52a48710ac214865b0a7149062998700a47f01a4223523d9e721e04799523b80d243b291ccf2f08b23cc290ec49f0125335e66b8cd90b89413e1ea904e9c2b0e1c1ac4e0f80ca48748768215042e383c70a84cb1cdd) (ReplayFast.packedGroup 6 0x10fc24652ab8cb6489421692a9815205f284ac5bb0b6a159a1b4c18704ab4254304424f84aa0da412752a385864a8a953c3a5013205ba952c45108d2371a951c1df05394a860f28354a53f1a9c251529da1ce171294cc399054e4a6294dc06f0ad90a8632e81d2853b0a841c0829ca533089c1285297a526086294ac1df06a94a4e32981d2a5231d0c3a28ba0a51f172c430528d844e0aa4830527989f203ea44dd27911354a2e7bd87a31efd41a607e906882e30e940b887470fca228493f52898baa1e7a3ddc7370f754a1e0ef829aa50b0b4417552838cba19643d445818b02144a940c2270556094293fc6bd0baa1e8243fc5d510fd08f61b8823d05d549f61b682eca4f713bc2b9854aa4f3214c289527783d6454293ac6d10d8a18d2939c8a11e7549c61d187470f3949be0e082d7062149b60e08310a4d719f434f526985aa0c52933c5b50985499632b842ca07b40f43ce526183ca0d3a786c5d10f0e3c343ce525187c240843cf4fab8b76130a0c4c3a31f561e72098c3cb0bf204c43b481890656205c3f5523b8fca215291ac82f111d48c61d485d90d661e7a8efc1c12322464e3d1826ca3230704189517989e2159285ec7450f0d41a639e8314a02f01b40105001860e1baa7fec07321313fce082816c9f5741a41764f71a02621827aec38704d93cf62e887410f393cee3a0901c9e6b0f4414f451b8a36171278bc12f065505c61cf85cf013e04340b84f0d8f8e226a770c68524153b0625185c49d6f1f743ea4e4f8a5a1baa6f2c1df0531362632591789b0f120c91d481d80d6405a405c67503b5013e85e804e8f7703c41704247a326074a027c04f048e3d721f9c06d1e2d0a0e03591de848f3b046f292352461013e75b8ec1036a091c036821f043a013c75b828900d63c347608de50296053c7708ffd07e646443918611059a069c3dd83b902ee1ea2123cec11bca400479e8ff308c619a402a8eb70506393c072880b1ee2091c3f886ff2212469c21d8541025e3cd4786480b9d823794072925085073b040da8eb7009e021c79d821d052a0342123d0011d8237940148883047e091c11d863f037a013c75b8fab051206d405d86ed1b0e36240ea866b043e0a0c37f88710d1e1c141f982cc850719ac029922b03ba0b441e482831016207279eceb700de013c7608de501ce03ac79e8e4ea40f01bc9034e0f8a1a383a75bceb71d8203846f2525f9036200c1285193815a048285dd0bb037944a68c991288a9f197c2a752538726490639982e08853010c214523d8c7e45e28e3c65f009210ba873c08b21cd40163568238a00703cc27e4fd18c56186c3ae454f809210b2027cec11bca013c0738e4e8a9b153c2a685c4809f42f48008ec11bca11d47e88ec11bca0134028804f1e1a471c75b4fd19d82379491890bd200248f47ae863f24c249047f990030cca3b046f2870d01c21a3c75b887310e201bc3f986ff110606f411d82e321823b848028fd124a6450a91ecec11bca497c75b80df2479497e92f8ee124823fcc0379131200b3b046f2814b2009497e020925ea4c709fc91552619d8237940118029004e3d74770925f9d82379407080eb1d6e3eac0b9825f22ad494e0fd827724563dc2928cfab03f63f42920cec11bca015480190bd200246c431f80eb1eba48f67d59235840a3f428d8c6650e1a13248d850bd9d82379485e923181d63eaa912c0472481460e3379182a43f05cc8ab52158c9e1a7a904c07321714816325910aa403127435851e585aa0d4a85ec2131fa140160c58f0c9fcf062c796c06b22613b0679691e51d823fcc034848123893b067e88ec10cd23f9a760cfd11d823f9e10b90009d833b047d590051fce019c0318f711d6e48b437f887123ed3f9e8f28037010640148f28f2d1d823eac22784871fce47dc85e88711ee21bfc03087f903b63adc13b91ba8a17142c04151f78e32116c34751e59c9e3b040748faaa38311443fc51b1a40a449a8bdd10b20de1a3a86dc063010e3cba85ec4671d823eac38c8f131c9e48a4438910921b642f48935179805a090488350059e5a18f431d8fe72222401285ec05b2179436e7608fab0e3219a426590bd9d6e3d040fb8f5c90b7214c42d4f518766412a7a7c7f310e61a3a79bc83d0f8606f2796cffd1e5a3cdc7f990db1e9e3d44800508d80c219d48c14f4f9eba3f4431f845f0cd201947608fab03fe3dc403087190ff21a3c75b887122123cd42a0843a9e6f3cb40328ffd1d823eac79b8023007a00ec01c80371fce3d747708e4f0a0e09047a78241211a42e4800508d88d645ea7a7c44f22f53cde7968ffd1e6e3adc20280651d823eac8468f71220a113c23e84831fce400431e866b0e321a3c78988731c9e41fc0438f4110623d7477081ad202d3cde79680bb220a120c8008f3721793cb67a78e4f006e45e47f980691e5a40042418082a34305cc0d04f2da2f23fcc0348f2d1e9e393c01b908d1ee2020c79bc44f1e6d45e67868f2d1d6e3ff485e80571d823eac33a917923113cfe1dc826c9e5b3d3c7278f0d1ffa468485e844f21b63d747968ff308fa120c7f390011e7e19ac7a04f2d80ba021c03185450cea10ec42288011e5946867a78e4f232f018c8e251898a8a116421d51198cee479286dc20b1fa13d3e7868ffd21b63adc88c8f4ea30b00ec0414f4f80c6))) (q (q (ReplayFast.packedGroup 6 0x1f0c8834c6382c605940d78075004130ae61592e718c60e341bd8d3925d545ce01b80b09a73057c0b091731a714bae1368d218b86057c2d88165016a02bc64ac043097930ae9738c630b86058c2d8816500824bac9738c631856325497680e31a414bb6020815f02ca4bb2615d2e718c601040af816518563484976c25f015d30ae03180eb18554bae86484bd22694b9e97380e718554b9e06e92e719293c4e337870d08ce3c4a063c06f018d4ba631c868ea5cf018c83652e58bb20ea43cf52e3a01a0f8a960cc9108b6322a92dc4cd0996359a8e5c5d90f3d43f6403882a9b13057c0b0819e988f1f94450879e98770c9c5704bfd899e2c02464cc3b1192311c0758bfc988f03a44644c3b919200bc03180e301d230ea464c02f188e232406e8c7a9193018c4644d6f8386020a6adc0350c9643f46c44d4b9a9635bc22a846b1ab5352e6a18d4b08be351a6b7cd5f08a635ba8d7c3f7033d43f683b910a9af711f4903402f805e41b46bd80e3187534661c683831a31428e38e90a29af703a40174d638c9a1c7487e4d4f84d61b9a694c8e30d3d346614d80c699c3057c0b081a0994f080460b4c5f808a4b02626cc1f08aa306a620c47508ce306a549c4a5235d23b631586e88dcb1c7c33f90a284eb015421d404b8d4a4472017cd0b005e012c68e816302c209d40a0833f0f0234b213ac02f19661b94549856f11da058c0af85b10b7e047c13a811c952732cc0258d1d005e1e04696814d194e46f43c18d288dcb00bc65986e5007223b60a68ca68dcb32cc0a78c12805f012c68e802f0dca23b423a8c1291db00f42338d108dcb012c68e802f0346008c62385c302be16c4372803d007600e46888ccb194e12fc2cb84a9107a1f0c0de81050102277a372c8c9188d068e31e863f1a220124665402f9a32012c0b28163005e00840d681af02be058410d861107ee068a017c04b1a3a311c01785c3071a0dec2d88403080a187c3168d11097e345423384a9127e124447687050dca09ac1058d0a91db165c83f88730cd2119c91448e382c605948e548a78c461ba2025cc471192085c685402f805e229c623804b1a2200f4464c0e71825012e4538c471a4200bc32184ad00960924665803b008a304c65388c902a23462464c03b1826008c464910b10661bfc0228ca70076304c0b18161029632cc6859169028607d418e855319da469c68a48c9889e11bc22b8c5f1a39012e2d885c3081613144538c471a4212b4017837b071a09c402580451a162324653830511c62a4a464cca7081616c42df8d290a7a2322025c5b10b86102c26288a7188e34842568643005e008c1bd838d04e2332c620804b1a16313408d8307157e1ea44768d2898bf42e468a4c4d895a190c0af812109fe105441e87c303753106665815f1362008c01c8ca7020a057c0df87f51076310420a48a7914e318c06d906d1929310608389b0914f00bc67080e900462ff401e803b18a6229c6208d4f18be085c6264d4f91061fd441d8cce99c3039483680df1875315e256846f221523b63a08ac291c7057c08289b09193143455f43698bea0da245ac0532305229e45392e718c5229e120824519c1035e13d8c98818f05940b080d6805f0dec1c682710b86058c2d8816502c200bc6908c47114e332c12488b5098a100c01081af0c52231c6768d4f037634543f8867500c21bfc0ed827701ae23bc0638c7a916b332c12484ab1af5229e6238d2106f60e3413885c302c6057c2d88165035a432401084c51a2212b44768099116900be01785c302c616c40b288a70486091462081ad21920084262840518ae238c4ab84cb25c5229e1bd838d04e2229c0178d630b62170c262906d1191468e1e383e29af7058c0b288eb11da0082471c4ab094e314a464c38d02c60e0c0b281610532238c464802111de231c6bd88ea9193058447888ed119235ee0638c87095a30ea6b1c37b071a09c42e181630b620594201802111de130c26a88ea805f058c0b28c63005e00840d68ce10482318c1bd838d04e2170c2d88d63098623aa6b1c15f013622926a7d0b119ff11f423d821c805f0dec1c68271114e33fc631816502c2100c2028d4f1ac600bc33a80611af63384120864b220e468c3f84d7ba5ca35ec10780e51855468e37f925b23454b9667f84051ac6100c6a792e51076165a972c0610cea05940b087ff245a468e0ed91a31929229e2e181630b6205940d78021080613149728c63114e33840fa8d38914f057c12088a6a5cb16c42e18403098a101497282430c8a23b42558c5318ae00d49748c5f0e2a19a422a8f4f9e9e220a974c5b10b86100c262824311da12ac1008c4ca5cb057c9728245114f23b404d88a6a5cb4b9462048e382c6059447188e100414b9e1218c40a5cb07d462652e3a0da30ea970c12d03054b7e04f816ea5bb1b0c3678634a5b710242028564a5b3195c32a8534a5af41043cf52d587860ca41f192d3902e20a2968c7950d561712967c1b1035e0a62966c5cd1fe54b2e20d8496a59304d409d8020a58f1b4c2f484f10b1e105c9578535201243ba962c5690ada13c42cd52c389e2163c29b52c1861e0a8295fc233053d4af6201840709794aee3a587510c694ae631286190eb94ade24b848f0cf6422a95ac5cd254d4ace2e692a710961822958c17d244a1302957c691255b) (ReplayFast.packedGroup 6 0x46244468c2f108a30dc400867f198e202a0d1c4cf005e058489884cf005e334c61590a30706113c89a84b9034605940af80af0476129465f85b118e1133e1c1844f19a6031c61585b90b7e01a4033806300ca15944649135214612e426782568707232466980c71856057c2dc85bf02ca02bc85182ff04760e0c471804d00d2019c03180650aca095c2678d4b0cee19e4676925b17f9133e0b2815f015e08ec89a84a51856428c0d185b1190d0e0e6158cd305fe0e0c26780828b63192c97344cf99a644d4615816502be02bc365823b21464bc4063804d00d2019c0318d4b220233b40d1438399a630ac0b2815f015e08ec17f8203042e482c50d804d1ac6018c6768d0a818f031c26780690902286a063c4cf080a009c615815f1192304c1c1844f08fe11e46138c1b0e3218f40638c63004600fc0208c0518162a4c61986550b6221cc8f6868f185e199c352911d0e5e30da2d8d07f0fe643ec65084a5047602d2063c479183611fc6138c130e32113c607866b098e48a4600887100de1bfc2d88681018e422c13b855303b6017460345b180de34621c1c383004e232461582ff099e16c46208c268b632324326867b19b64bc434f4383804e23242678c2b0b62309c8958cdb1802304c202838d0706318c607829904f2358c61784cd15e916c60138c2b11920bfc60d8c13099e1a3438c85b10c7a0014636887323da1a3c6178667244e154461b45b1919210146158c63182d133e2d880270dfa1fe461588c905fe313460d863d183e19a460984cf23ee21cc4389109128231b63f9907f0c7a008c01f804123f230149798c0a9283009c4648c2b1282013489384cb180201b460bd0a3043925064a084cb195a30022d8c6fd0b62286a4a0c16302ca25044a180208b631fe437e8063182e16c40718c8a8b631bf43fc8c170706019c1c68063053216e42e18065185616c42df8c7b18ee31b422d8f33111a327c64c4c7b8dfa1fe40718c178706019c1c680630532058468a8c7b08b6132c57a80c1148d1fe62678d5f004e309c68e86fd1436018c3fc80e32581286e8e2802e8dfb133c2278a1b182e121c66986fd1a3a357c3fc906d01c632423fcc06700c633ec3fc8c9099a7001401b802e8dfb1bf4615815f02ca4bd446446fd9192113c615838d02be16e41c185bf02ca02bc058823b094a1b2c0d18cd3009a019c031806519da0a6437e856d04ae18fc9738c879a8633cc3fc8c8699a7057c0b280b1094a02bc11d8cd30c7a4b9c8368c7099a741b465f4cb380c242aa0d1cccb1a2200d40d14ca780c241aa60bc4cf1856232466984909527383c1738f369437286c26788c91856124402192f094372324615803725e1133e6158725004e133c24584851836307c609844f1856193450d8c0f25ee1a9433b8c17041a302c01a8ca70fe220cc6508a932409329e33a80610dfe44b40ed4c17804e122c60b4a1b804e133c2458ca6899f30ac32692f924d630ac6b188c9143600140af8165099e08ec05744cf9856286c00280270c9a4be4267804d19660bfc0318ced9a0630ac0af8165015e09a46764d038b8616e42d885bf1a06354c6b391c1193133b66388cbf19421fc437f918301c631da65fc0e3190d31c60718c709967009c61588c905fe4bda650c0350c96441a50dc0271856193497c84cf005e0bfc50d803725ed286e61592f90c9a34a2267c38d07060a6c6098d1519da3284267802f006e34a2267cd1500c234940b0806300ca31ec65f8cb3099e09fc3ff925914354be63928c2aa5ef307c6178c1b181e114479952f182be0594057925d8dae02c2895c06f195944061c683832201428e0af816525e934e60369130804f03ac0134d2d802a44aa650c66d0cea340a0d1cc2b02be059405880af094a08ec1348ccb0c9634e2013cca124ba345422e8027034619e469688e28347009c1c6838302c2068c0708c7b00da428c9784d2d9a5a038463d806d00d633b44468cb2a5e30a6c069525d834601bc0708c7aa29732b401750a3a14630aa855c6752295336e00290b8804f01e461588c9004e113c17f8c4119b5339e0d680410041009e0138cdb81d63472669c043097244d2656c1612261009e0138ca1800a03ac0d1c0e12155009e01388c9034630ac0af816501d602bc92e907725e1068e89a88c8804f068c20288c900f230ac0af8165004600ac014802718c632b432b84b905fe10bc05b847904d2336c65085330f06339a656ccd3195a196413481d3060608820d1c8c901d6068a97ac269015d4bce08581bc8347068c68a52f1894a12e487d8d10a4bb30ac11d82691106332a0d1c0551856057c0b2925d1856057c0b281a3016202bc25284b9047609a468890fb199620f43e18882834719a40af80430082068c6888ccb25e202d411d88830fe21fd4884883b224e135488552f1808634440d18669094a442c4198527221248a426e9126a4bb008c01580291a22332c25c8269016d330e37f910924ba469a64fcc9f0cfe330a977c63d2215331e13b8cc38d4a1c7c37d4cbf8cde460c0ed827f18f532f63d18cb187ea1ed25fec5b9071a0e0c15185bf0aca32fc6368cb1197a330c663854304fe2ff2976c1ed06b1496e2dc81270b7e15b41c1838d053231ec68a8ced1a4a34b492d827f0a922c0237ec67f0df94bae01c811ea5cf00d469cd205107a)) (q (ReplayFast.packedGroup 6 0x193c0b98119021e40ec1378757036208bc39286250c624e8a9d2d36f03660e1c16b8c272076193439280ad01421b8431686232747008403f869ea73f01940a0539da336070410c936f04360ecc0b08197273e340c18893390c9e4e7400a80110026047c3a687b327431a4c31a539f984e1c943d9539d81061a743d9539ba1ee450c1385399825639829cbc38704d54dbe0e083b3007200dc9b750178bce405a9cac6010ee9073e0e7864f06254e4e1c985c101254e4633c8772a4e70ea481287e524e54e3e00380cc87d3305c1f480eca71b1bc45e9538b85ee0e4a9c4c7cb182d4e1e1d981cd022a0c429bec0a726f94e160328146a3370b1c8cd5383806e09aa685cd0b1d0e43841c95381839e307a9bfc1ed05354df61d9817301424bf418851a18622468481d537b9c46370c06c8e8ca6f33e647ca87071f2d4dde3d98d530d8a31029bac2230436019c89f4ef180ce3bc2930c13924c14dce1ec90269aa71b446a95371814e09aa9b7d03b070e0c429b6c07d0b1605629b5c0ad26b5456e2f3915aa6d311f42b253678baa12ac3cf536587aa08b41d981c106ba077c13690650e3a086a9b1c3c307c54d861ce879ca6bf20941f3535d83c60a6a993d32704954d6e0e082c904dd4cde36b826ea5334a641cc8805266d46c65d991b109aa2f429acc7e921554d5e8ff8c0aa6ab071c1885353836a0c4a9a8c7a304e54d3e3d18316a69b0e6c605534b878e46229a4c4410ad130de1bf8387186d4d1e2d585bb09894d163ee82b1266d4d0e0da8316a68306cc97e533f812a4cf63cf933ba0ae305a933c5a924cd4ce63ca823107254bde05692f6a66f209c1f2533580c60862999c09521ad4cc61e68186a65f404c3cf532d82c60b5c813532b8bb20ea4991816ca5ff032c97f4f0d8e82161c7865329822a4aa2993c1b5062142ae06083cd21554c9603680d0a647415c80e5321900e1f8298fc4172585389e35e809d1c4d359e1d982591acd4c76139872704d54a760bd80ad25394c6e3ab8314a633043c08a8020a62f17ec8795315a01a0602989c3c725c6173a988c417098145161da9144a61f40340c3530d87660e1c17b826aa61704640d35309825e0552983c6ff03b14c1620c91c0a6070e1c1bc838d1cf94c061c3837906254bfe064802094732d6c0968a38a5fb0b5c01052fb8766409c82682d90c694be62f18417204614d2623c3a70bb2311c7ae52f78bd605f297ac73d06314bce1198020a5e30784065829ca5d3127424f8238854708cc15152e78086125a73ed04d1cfa0e4a970c09109854b7e15682b115114b060209156a563209c8098c1aa5570f0c8208c1aa51340fc1f3501b8562406a93fc7811d2d49c60e0821ca4d701b410e526385b20e4a6f2cde50631496e2f3817ca4b30e4c82682310c6949369268b0301862882926c0c1018a297a915d2e321e5489e80683dea40b010c21751f7802e051a39ac7350c69470624b848d00d2422a8d8cbbd015a27f28d4c417097946460468238a313030c2fd818685e30bc41c9515b823205f28a8c2ad21a1452e2bf8156a27313cc29a512d84624802895c3c32081448641783e2a203407407e873d0a75433634e82c30e5542ae2fc8186a1471f746055061877202b4138501b873a21fc83088a106de406a836c3d7072541ae0938156a0d3228441783e6a04716ec25e501787660464056817c9fe71adc9444fd58392088a7aec5d9254d3cde15282ad05622c4456b81c1045a1f42774c4190cc139ee43185d920ae4a9a707c1c90c6937961c382729acf05cc1884d6385aa3ba26afc1c10445354e1d982bf039e352e116826c9a871bd437b86349a5317ac9584247807e091a197c455065d0e0e22d8382997b1c9c65e4d258cd64ba22c0c5c90b0108f61cf823c9a3b116c8d84d198cd247da263c467098d316e32d8c5a98670afc6194d158bf24b82688c3a11fe5340e1d9919099f7017c8c44cf380a6498a645c3a51915305e1d48c1699db00d4902480b80c2202a673c5d124e1336e23691a899a700cc7074cc7874e49fa1fec05f07f932fe1ce9022995b3f543be87811f912ff632c8bfc81e30bec0784a1b8cb6286a631c40518c5327e244913880eb01d48904c918092456a645c5d725bd212e2e683a10b12182442592cc990f0794031821c98f7045c0be4c77875217643ee901302da41a480e4c718ba2041c1d4816c98db077c8a84c5d87320ac41ef4c5b884e17ac9554c4d8ba64a9a605c5d71815310661986350f260b648134c3785ae308a619c1e30dee4192617c5f10b9a1822615cc5d18b61712092c1250309173e2fc812d0309169e1ea8de48937126c2e785a6984f0e1c1bb81c104d9308e14d829f010e405a60fc3b31eba0c4a60dc39d1e79305e2ec816e9827150c7324c0f80da44fa605c09b02dd301e188810f225d30160e082c9044530061e183de97fb010413481d2974b12bc25a85c495eb1954025432f8cd200ac31e85870afe491c8fc432d865e0db419640f181e24902549c0532455286e0238e7a9283019486648e38b1616242bf8ba48ff3058c0b28ce68dfb15443ba44cf8d4a104e34086f8870701848d841a3882e125a026c41303b5009e01381a3182601340718c00818f11ac926404d804e068c8a5806f183e031c611806b180e01b46078675009a304c61584591e66) (q (ReplayFast.packedGroup 6 0x1c1411385ed15560edc171873d0ea60c1c0be80952532092c3228029037a1fcc439807d16c62f942c3878b0f0e1d9c3474809a7562c449d78cb7107e10442f681cf15560edc3dc8b8118ba20a43eb8cb90f5227fc3599299012a02748ad817d10122ee265cd3ab16224ebc140883f196e073c55584111702317441587d30bda0edc183817d012a4ef40764cb787ee0a02641c5eb076a4ca241fc41125be20fc14048098b0e2022208c41105012de6500810717c92dbe397905d0ead200e3b48f1685034ee43dc81cf1556493440193ad0bda1e441da815f16224eac14082d507ae4f241c98c830f5227fc35987270d823bb411c808d276e16545b783c507324f2c87e8ec296df2de45b78587013a388a641c80302be0ed49d68791249a0a041eb904d05aa0e4c58885ed2772073c55593ab044e1e8c5c083c507324f2c4138805264e05f408a810f24c22f4c4c584d500424b845df4c8189f21712625c3b5022a4d52140cb1110060ed49d685ed2772073c55593ab044e1ee49d78b8107324f2c41388290fae0a043d48c4b0e4e1c9404a8f7f1ef205f40738783101303f40ac4281839e4ee45558b11275e4eb492693ab17024f2c41487c7104a20244138399044e1cf43a98b6317ca161c3c38cb717a603146408c8305020c843e04cb78176062c1408321064e32dc65c87c09d870b5476153b9a77249329e5c39907c94f263a99144a78f1fac627c7d702a9312e402824b036a312c18b8173189d4ee60cb8802a75b493440192df832e1eda926c1a525be493406983f91d0d4e9e8098f3ca5bf073c56b82a91621438e188865d06292e5626a84df1729063e0c790e29d870f5c9cc4c4b900a0ed496f824b189606d47615327876a02540b99326a4c30f5c930506d85aa41b29a9d2c903294b7e40293530f812aae96f8aab15d94e661898393036a08941264e0f8232451418b82d91c1d4d0e10d822300ce4272974d2e907253a4674882491cd9200e4018a0093ff17a44ff4aab855a0aa455548039006069a4ffc6d30f51200e0ad89ff076e4eb40e7934316224e9c9d583a50132089c4019399059e0b549d7881b0b422fc495387e1100e4a0435986bb0f5217a45df53438f5a27fa990d32104a127fe50089ff034d34361fc8ec693ff2c441d5815b275a073c9e38ad513fe0e94154822727320b3c40193b915aa089c15483c910360fe46864803874a1f6c40181692686092a9ccc3a506260c540da80fd27314f1e58883ab02b64eb43c783a92756026415482271eba1f6c3f08807049606d418982cf05aa4ebc40d5353859e4d4c1255399a73205a29a1c0fd26854f160219156a78718040ca53bfa04240729d6ca01276a1d4c39e81cf05c62c449de8ad7275a02641d2822705521f843ef87d3100e214c0768251049600a403e8645037a1fd441d93c117ca174c9df53c1894e33b29dfc1070b0e145a9dec0c517a54eee2f184bca7730b545b05273820e49ca9dad3b514014ede300813d03294ed69d5873d27674c8c5f953b18d0a1dca9d7c3c916c54eb66268be4a757073c56b53a98d0e1dca9d3c2af05522b4a991d3231eb94e66990824a8f431f943d043e981320fa29c4c3cd14ed27fe56a809913fd0f4e500809915ad073e0e7938907a64e6436f80ad273b4d6c3dc5399977e13545e9538987a6069a9c3d03f07c504962fc8124a70708b415d826ca6fb19dc10d4eb79d6e05628d0c5d323414dde36a87b8a6df0354345533f8d221caa8efc5d307364686083816c9acf018c0338298983f0e1c17c826c97c303646de43d3839e0ecc163836103820f4c1e8822d23be40ec13682d90db61b7c3d1831722ee46fc14f82990036012a1e9c1cf0f5a0f4c36f89fd97e2138c5df43d3839e1e441d983d3058e0d84670904d03821eb4613826d183e09bc18893390ea61d2c3a880951ace03f401f811f003e004431a91a1233619f4111807913fa2c441578f7d1ef61c1c7bc49fd97c227f42c385d302b23adc0b551a18436086434a808287a707041b082c707660dfc1c083d323414cf60839030839b0ecc0e69370a4bb189c31686f8a3630ecc0e69382a3371a0c37d50258752302a6f5c3a92049073e3db83ed0f6e0fdc6f581af039e0af4116919b038240ec0f081a113164df28cdc3b3039e0af46f581af045a2fcc0b0819703824cfc13688bb26ed37ae0e782bd20ca0d840e0821b1a171c843d94c0785aa0d3a5afc3f70f6d073e3db83f7039d29ce04a9388920f0ea42ec933c8fcf4c8c60b47a191421e823ccd25d04d5073e3db919b17e60ecc9ce81c1267e37ac0e782d503ca340c188873d0342057c9c38173023205dc087903b04de0e3c89786b3235a241c46c903312f60d4c06085ef0ba2049c0c187e70f31073e0e081af0766301c111867d213a005403680710342057c8d88311039e4ce40b9863504de1e4c392924d14e62b8c9cc8a2094e7342c1578b5f273229ca8d8c1c1180e088c0d08387184e40ec39280ad2361301e0e081af0766019c9b7909d0c4e06849be903b070e301a6f5cbf323364cfc0cb8a009b47368c0738dea839f0ecc0e753a59b4603746cb53a38eae0c4a9ced19b0382086410d93a3273a068299fc1c107660ea499f8d0306221cf407e901d20ae409299fc5d907520e1c613903b0d664cfa9d1d36f03820ecc9d28d030622) (ReplayFast.packedGroup 6 0x2de414686f90d023d7c7ba84dd19652de67be87071ef207e434a829d1a5a44c24fec59b173e3dda1e9c3f902ee338493b824b07a206845bc83d3070e0b6416b8cb70f4a27f41db8791209a1b6436392f30326343481981c70c6a0c5c0f1803904314bce14c829f24ba4472686c19320664bfa65bc3b70f5217a44fe43d382ee092c1e883b70f220f4a5bcc17704960f440e78753196e0bec5f88ad7056a2de46864cb782ee0edc3c8824b07a7073c1c98cb717e22b5c15a83d31c3d4b863be8f8084a705f462f8252a5bf003c00280b2a59f0edc3a985e50f5149de3d68176a11f109408d908ea4c7113c6764b9f8b16161c5cf524d86a2062c09e8133249a18cc3148770a49b46ac3b8863125e6368a8d5c6270cfe0a8c010417782ee1eda8b6c43f0929440e11980a3243905de1fc8176a1fb195437441778f6e0fdc0bb50c785360a74119901094db04bc0958a6ca00b03f40be4f538fae1faa78bc58f09e23ba620b908e9d8715fc7bb4d3980424bfc1199392986f04e493b47e78caa1b8a0e8c1d1062d05de0bb87b6863f382408a810f25fe4afc14e81ef004105de18f81770fce1ecc1da82d5062606b418a824b07a2065c4c58c370e42077c63681c906a208846a1876d18dd30de16a8b4f186d1f9e3d9824b063e057c1da83d102ee34e43f382d511761c844c58ec31a8644740d6821a9d87092c32e81df04351f9e16a872f0fce368a69ccd390f6538260d881af053534e618f824b02ee0b545a783d1032e30de0ef92a3053608cc0674b4f83d649dc035829c82ef2fcc0bb87b284a73dec78d82491c3d05de125831f032e073c56b898b02ee094c5a78bbf190630dc0d982d91d8530de0cb83b504960f440e78ad704a62d3c5df8c830bd61c8438f898b02be451418a8313021e05cc0d681c909861304761842d093e368c010828d00fe0882129c1971316073c56b824b07a2094c0d9838705b20a7c14d806d03c644c48598b4f177e17ac96e84c2969f21fc26a8895169e3ba452f4253876a262c12583d102be451445d8315062604540878173035a072465c82330042078414e806304421c9434e842d09822e545df4177863e065c1da898b039e2b5c1d3824b07a21cf40bb86f70dea2d8c129915b0eaa1d346a18d2d22624b3a129ca771dd23c5a0bbc31f032e0ed40e78ad704960f440bb838705f63824129889d22b645b432a8e36913b0a7c69c829a84a70e1c14f829b00da0b5c0d9898b0d661af45df85eb1906480461b8f5282ef0c7c0cb83b51316073c56b824b07a2057c45d8c4b04a60464087817702e6317c44e9005218e18cc3108756a18f0ed40af88bb004208cc1c98cb90caa348c632824119c540164c586b30d7a2efc7a980191f9b033c9674f53804208cc24f8cb916b7196c262489d83c24cd414e4253863e0ed40e78ad71c120c440da81ad21c6092c1e8815f11761cf41d38cb916b608943cd889d04a5382604a809d02fa17ac5df4b5b84960c7c1e883b502be22ec8718311035a32e4119873d039e065c56b83a70d661af45df85eb02fa382431a874d16b63c5e44a879d0ba22f925adc72f16b6033c14e8eed83f21caa5adc1e1053a02ec3fb806300de088434e859b0ad229dc8058ee91a2a2d6a774d00b262e2f4a704c69303c60a741108d2180c644c265cc3b502be368c14d81e30c6926ce32c86e2924b078c14e431f863e069a45dc79523551f9e1468350863f1ecc3f387b317e60eac12583d1034205849d581cf063e1c844d989251972280404c88bb264532e61d58cb71972348218fd3ab03420c7c9da8a010496073c7748e091972455a774c1611dd926ce39e89b29c2713c42c785e3082e14d2690c3d107561c7c05a9157015e3484967801b1b463b0a704c0991c3d311e9d4829c96af04e40998020863f069c3d9831f0fcf0eac12583d105aa33840d08c47062a0c4c0228b570dee49840ef8c6d06a2062c09e80b90b4e1dc41c786310fcd2d5e16a8b56988f077c6368b5706a204f49104b5798da062c951431f863e1eca3f3c3d10756413418a839302264bca191ccad1f990c7e3f388c90756092c1e893b506460c7c39081a11c7622ec492c77520a6180431882d91b460c541898233008a18cc1479352917738f43be8e348647073c1e9431fa7564ed412587e71192068471d8eed03162fcc12588c91dda0eac6238225070e06c4980828b062a071c3a08925063e22ec70989f2863f0e9c3c7815b1eba1f6c70e8e09063e0c8c40d4925924a2d5c709c11325fd311e12583d105363ba4500877d188e38d412181f91c253bb61e883ab259e0a7c14e92bf070e0e3c9808315008a4bc40f181c91316008473e80ef01e606549ca873a9dd323241d5824b07a2368c14d81e30ee638f23f3c1cf016a0eac12583d10fce32e48ab80af259e006c0b28233257e368c7618ad7056a2fc2761c7210e3e350c0e48ee92205368e3c99262997300fc02083168fcf02540e7873d13661f9a65bc387046602bc56ac03f26a926ce9d98a008fcf2b543f389b297b7178c863483f811a4012140cf5309d5092e140835d049520269d280e11b4510462c38bda849732dc3dc880916224eac65b93af107e10442f681cf15560edc5c0824b0f521acc073929884974eac58893af0502073c41f8cb7082220245c08c5d10521f1c41388050732))))) (q (q (q (ReplayFast.packedGroup 6 0x4d7aa1fc605034d50f6035806d180d50ee1da815f25fb413497e8392941328241548a169edb09f413c8f6ca87309fc7cc54378c4a18643ab53a3835a06cc9d1526b80c649aa81ec39d20794e8e3198621274550d660d839d208150ce15882ad140d50c671182491e4150be1e68368a85b3a6c06f8dc8a8570c54397931ba1c64c6aa12cef71b86052c764541f9eee36f40a88ec681b33a6c6e480d91c652bc653f83a715e147de00791f6a82b322c81f93caa7c30584a128194a3970ea43ee9013182e472c04a93e08d9b1d143664f438e7a3d0a536c1e7044128e65368a3897c719743ac4b3ba82a2f8c59d54158e865052870d0e106914fae9f5941f0c694e3e031938f010550a632c81d2a84f15147455425a83a0e4a9b8c1c326e150761a2941c986f0f0c61b5423806e44da978c00725e1508600b801101991cd681987350b89507e696801b0199507607a941b8e6e0b8297bc3b925ed3d4e0a98f53030131ee2f383b9014e31eaa0cc071213527ce08289f2a82f18048be54158e822ccaa09c39705d950461ee81a4a81f0114135540d872e0e6454b540b873a1e7aa04c4f70b89443e342910ea80f00ec88253a58c324e92a02c3cb16c5500e113839f0f81500636b9060a7ff18948c34f4381fa0bb2172c0071e85093640287c105ca09329fec5a30f3d4fee82c911aa7f34a2468853db83864f6a7e6c01900263f329fbc3bb07254fd604790d6a7e7071413753f18cb61d729f7c1c504354e8634c93a0a7db09ac35286590dc11b361d086cd17c14fae00c801301994fa604784a2a7cf005c00880d0a7cb186c3ac53e38bc61714258853c97c71d145f153e18d6609ba984c57f26114f7e3998758913b0e4c0da82cf0742041444e8d1093fb0ea44fe53dd807e04729edc0ab04d54f6639c84f905c14f5e16e8350a7ab0aec0ef83d520c94f4e27d873aa5ab0b4496a53d186c6086a9e7c79305be0e4a9e6c6290c5e1be29e4c017001202c29dec01701614ee60e1821ca76f1d1c2e8810b03114ed616487b8a7670ab49abc39b26ad0bae16882ea93e7042c4f953af97c2415c67353ada70e344239fc73f0c2d4eae0d681af04354e9630d8702a64f4c9c5884f7d87ee3df2366c10d0d994e560e180ab04dd4e4e0688194a71b0b6c1a9535587862d8a93bd00b24ed4d4e81f8168a04b086c8128220a66b030c68a53298cf618d2993d38d17e14bce0208218a5e3001406852e187ae4eda969c72f25721dca1b9c81106e54a2e03c80eca4ef209462e524d8b4e0e1c6364c4f989e1f7a909c2b107cd0a2614482cca0e30f0c62e483f851e20fa82ac2c11fe5409601d82a09a7334e46594ff383be484c94a818b0b4d3dee3ec888f0f113cde329826e9cfb1acc2604d398fca22848224d0d9c3e43047634cb98846198261bcc37208532de0da826e996717646884c37a5a60f7a5f0c3a10ba604340b64b79904e4d8a46cc3a90bb21f7480988d8969f00e408e49fda04a415c7f9496d8c321d6246ccc1720aa1e7a44ec7df10220ba2175c3df206a0baa440c64f0eb11e8604a84c08d9b41c417643d385a217640c4431f8bb20ea43d08c1685eb006400580b0849710242018534839f2d8c3b48bea82ef387c5f08e86812f05dc04b87b882ef0f4c0af8177076e1e441258097034a0f6482685ed039e0b0c17a89ff0f521b34360871f25e2220418f817d022a043c4c58d38863f057c0b9831e91030f640af838705ae0a7c65c800d1a190c7e1c983190466071c05942f5812e05dc12582c307a6057c1db8791034a0f6482685ed0e961d443d18b811e6e262c6a182f502fa0bec18f8e7c85eb0f4c0af8177076e1e441258097034a0f6482687510e96350c3d187530586073c44092bb260639f4900829f05ea0be48b789fd0d3a088a440c2c30e371a4c39546498d061be21e9c1a7012f0fdc04b42f7a26201bc0318490849f001408f409784960f440bb83b70f2233848269277012e0b541c98233049e17b40cb82c118da077c625835113160bdc0be810f00422d3c09f917085ef092c0ef898b05aa0d446258ce102ee0edc3c88393046622ec8268173062a4aec17b867f002244c414e42f785aa008495d867f169d093e1fc82d5034230dc1db83d119c222ec3c8904d049e0bdc63681df24990bde1db800d2576094e18a80450625093e16a81ed180e0d440c5867f0539025e12583d102ee0edc3c88ce1209a49dc0e782e307f20f4c2f68ad704a61ea435988d9070e0b64127817d22b60bdc5f882b52516387c4fe8f1b013a025c2278649037a2efc3fa86d90d8e20ec8858f73080618d465c81e326f9093e46c82d9070e05dc1db83d30bda094c3d486b3039e065c56b83f904960f4493b809502e60c5c0da8bf1056a4a2c127880511022274376905325c21c6a46cc177076e0f4c12981cf032e2b5c1fc824b07a21e44670904d24ee4f241c98315189608cc0b9810f17e20ad44fe8e1f16f2033c0108e8711b2030c4b64b7980fe039c6de4253839e05dc1e9819715ae17b41fc824b07a20edc3c88ce1209a49dc3a987a304a60e1c16b82fb05f205f45f882b51ef627f435d8bbf0146320c44e925d0042078403f821884a705dc3d187510e961d4c0e783d3032e2b5c2f683f904960f441db879119c249dc13b88bb07262fc415a8f7b04a605cc18889fd089e) (ReplayFast.packedGroup 6 0x33c465d8d331a7a0c9c2a48ae0906306b41c58385069e12b411086530c821e543c994d90c6a0884418840507160e141a78ee112aa42d44958c391ada115c6ac492b92564e461938cbaa16b304467b845719e93b8634e8caf8f2218443d949d399e232ec699888d1a8120c660c8cbb029e34d2320c793272112b60fb820b095a113c320883113a63b846574f3388e2119c6a44caf995e0e2c1c2834f0b6e16f472ec5650ee932be1ab845b1a65323e6788d3d29de460a58cc52d0ead274e4188641095a113c10581f7191e32bc4e98d3308aa34c24e9c5b70b7a15b401d837d0716197c2a7842b222214ac18a81d325ee35041be838b062a0e141a78cf1197634cc65583270a922c6408289d2995f32bca6d8d5c95c309ec5704d0788b6119c6a24caf88be34d2647c4ad00d2113c8c249418f2a53aa418c4ad089e501a256c4ad0c83083c1058d36895b538c37f820b040e1e5468784ad106219ac65d805d22ea076c8c18d3d1a8209dca7044ad83ee081c1058d0f1e6621cc83f84ad0cc619ac32094de895b081c10594e31a1e1bfc2568831245a076c0ee8277063a082c451d02b190920c60fb820b19e119061c5838503ee082c3208351080a00ec3ca87930b5e16f40d694d90c6a33d432e81c91a0e334c652894101de154c72e4641880a1e542e083910b6e16bc0d6868506ae443ca6c8cf90cb2197467a8d010c82341a256c1f7040e082ca718d0f1e6621cc83f86ff0f2a17043c983910b6e16bc0d6800129da12b4202868506ae158488794d90ef6197418e883119f233d48bf8d06906348b40ec82771146323c644917f193912b6a76800103ee081c10594e31a1e3ccc439907f0dfe1e54256806129e220c4657827b29c235a2657c1d9063a40aa418c38f0f260e1413b829b03b219fc18e94d90ef635142aa863d23f2357427f883122fe32bc85a8d6a895b07dc10594ed0002081c6878f3310e641fc1c7838529e60a6c33f94d919ea4bbc33f94d919ea33dc02d8c7900ca1e543c981ad031644c406786f9188a006c6a184ad0cb23402a79ccf700b642fc63c54f1a45a018464654ef9a66018467854eda9da0e2c1c281f704160d443fb54ed83ee081c10594e31a1e1bfc678922d190953ae3408702a9d31e0469a54e38416081ca718d0ea9cf1c3469354e58e1a345c3408d26a9c721c410581f7041e3ccc69b54e18cfe1c0aa6cc7950f2606b4201865f0c6919063208505094e1032799c7950b820e442db85af035a3ccc20294e10cbe443ca6c54e18f2a33c4698866b23da48a469e8705082553766c191ed1aa13cce79994dd1a6634c431e8d18a9bf19a43358cf6a9bb1e543c981ad0806197c31a867f29b35364a6dc7811a81536669a8d412222535e3be8d3e9e6734cc69e8f3319e1535631e863b1aad0a069e084a70501534e030804ca9a3016413c804c9c2f090c70b54cf8cee1a0c10e404d8cd60132a66c107189e4682892c675224906fe01a81bea997176c29a54c99b7e114c6e054c78b7616b429a54c58bfa45e2a61c4e509c22e2aa60c5e30a69093e008824ea97f04ac1e58254a97b17840be50158bb6163480a54bb876607046f24e7d90ce1f748098c1725ca025473e51c38f2a470aa5cd12110d9222e4459360a96f0f74a1f54b58d8e4802a59c6d90e9e1ea2a58c39707c552be2f885770c11226e6738747113541561af9054972b13845ca5365857e4d92197c055065d2abe1cd8aaea59b0e8496653d385be4f4aa56c38d004e1acc1bd8270984738246114f1580d63c52a55c3b526324d0418c549f8736527a9e7c163279d52a69398a6aa703193c9c05439878a0f0c5724f6d9baa119c6ee4e839eda3a0c756827b1d193db67b694391ec5529e1d3879ca94b005c08f54a3874a05baa50c37506a52abe1d28aaea65f0e74997549fa70e05baa4ec65b085d50be060942ea937415c43f5499878e173aa4bc071229d1f8e63b8c17070e1f8a998c0c12661525607188089b2303ac0748d90a927003c00280aea9171a2431a537ba6f6522c6d380e51be1481625c9204a923038c0758da6a91f371422a8dc6a91b3edc22b8fbca8e351bc6ea94711bb9522e06d80df1b3552262dd85ad0a71521e1db87a8a90b0aa45585483855a0ac45475481802e0024059547f81e6047aa39c1ad28e551f62f687a8a8f7471c2484aaf87522abaa3cd0870441456e1da915a9bd313d46f4547780fa055a899c2d9226541b60b0906ca8eb0e6c0b7546fa8de3f7c22b8fe8a8e706c4136547188aa3762a37c46308de3f5aa36c6b3004d51ae1568a82a8d31a4c84e51818caa460437454678c9e194c189546581d2366aa31c3610f6d51863b48f0aa8bf0f3c1e89086a8bb36640748dbc983f0ecc60f545b876e4aec3d454598bd212f2476c61d11d9515e2f584bca89706b4a25499b8136266aa2ac2b1055a238205bcad5016d37a616b8de8a8a7188431786e8914f1864453430fa1860c3aa28c755062544ce3a69132861f14dc18785348a4b4b64374451b8a4a146aa27c6570e5549661d99258a89b172c2e685c913e9512e0d78218a40b195c902544986fe0dd418c544785ae0c62987c039063109562fa82550309267e04e8099133d0bf61e3930e85e30bf41785445831603eaa21c63d070550ce32d8756941350cc5045441870e0de418c535fa016)) (q (ReplayFast.packedGroup 6 0x101432c804b1afd140628087170e26347a280c5c10b5e1acc25e86630f2a1e4c69884a70a023f5431a8405092224fa280c5c10b5e1acc25e86130c2a00ac253910b106e21ec35f8d3f0e862caa24dc02503ea12b460c4275804a07d42568c19004a07e413a81f51a6d0cbe38c94e684eb009413a94d90d0e07d44188d4084eb118c01281f503e609d46878d311a7e18f419781c703823464015887320fe4bbc25280e501be31448a08c8487fb1554487432f8f261e445f14275804a07d4698802503ea20cc231802b065e33149778cd30a02228c43884630cd20154884912704ea17dc2a0890f0f1a2fe46a0849b07fa1f640aa490f8f2610e2451c66924521c14451483388c619a43c98833221209d43be85411a8210e63438770840b1e4c4874025895a10e46088025040a03ac67744cf8f264ec221cc4cf10e21bfc2568025040a10e460a8c8f24ba30d43be8783187230944a0831d067e459460449418f261bf48298c21211a30c2267c4ad004a081421c8c15191e19ac3ca85c1072216dc2d781ad099e3074201865f0e32497461a863b0efa1a3c61c910f222d1fee2388c24899f12b4012820508723054647866b099e30d43c18c250f261df461c87fb08aa3084487c6850aa21dc23fdc7930f2248a48f6870518621ed41af9052899f49740124439804a497464789410dfe21c42678463004a081465487fb194a039433587950f225354347870508721df463489b31b0910e664789410dfe21c426784630cd61a3c3828053004a081465487fb087232943ff80e5108644942a0890f15261dd433f835d29ba2ff46334a938f2a1e440278c6b136709a44d9490f8f2a1be44878d8c8ff7118c029925d1a561df4911890f1a5d133e4a086ff10e21fec83f8c8f0cd6009410287930f222a4c2678cf329b2197c20187950b820e442db85af035a330c31d8d6b1aee443c3c08d8e899f49742678d131a36336c69544cfa9aa19ac6ab802b08de47e491491ed194a161c3828d751aba133c6b94d579aae1e0c6a44cc58c7a11bc8da4a9392821bfc4388c8f0cd60094102925d1526536466186390c7634ac6b58d8501ca11e417f8c68998711d4347871929c92a4e012925d12821bfc43887fb20fe323c10294d508ea19ac3478a930e32344a549c66b0d1e00ac27192ee9283323c23a80250f261e446798053004a08146478ca92652460c916866b03ba0c74549827729ae35646c58c9d128235ac8158cc3198935660128205191e32a4994805329ae21cc83f94d51526460c33581dd063a1e443be8d59236a1d143a082ad280d535ea6a866b0d1e0abc5494d598f2635648298d54a80f2e141b08b40a65319ac02981dd063a1e4c92e8d2b0efa1e0c6978d1b0ee61bf49118d16a4bb1e4c3c88cf29953323c01282050f2a17043c983910b6e16bc3c881ad0806197c0758ca9221e34bc3be8cf31a5532a6a6c80531a2e488c6548d2aa44718ec3be8d2f0cfe34746934ca98cbe1e4c3c883050ebe14cc2948ca902a2346a85ac06f01a133ce1828be2994b1c546924c8f804a08342568c29040a315e0758d1e95c30fdc3bc492b8d023582487c7930ee21dcc2a0831d0e0d1dee86e82828e0f488c89245278aaa1dc2130c7950f261014994425f880a443a104ccf902a23292012c025095a0e141c58c1919e2097c69894d9041234cc130867b0d020d446a082211a6e34f438394d90d0234f433d8d370cc6014c3bd852690631e443be94e91a7e14a4a1b4527a9b219ec69b90b50a4d082612f8d3129b212b460c8431106234dc10486930cf219dc6878d41191e1ffc421886f114732bc69a483184be34c4a6c8663095a30646788053004a1a3423182211146149c43886ff2212076c90c8277190a01ac8dd80e718a1149e6928d3b0e4e24aa12fccf1095a097c6998831044234dc31e84ad1832115c33a802b00a6228c293868e91471c1449587131a7520c62568c1904be34cc22b8cf1071e0e140d682090ca6343c41886950cee0a6c69e827b15f120c66878cf10f2a0e3c3c983850c6a20c414d8d3d04f6243a418c72124b9097e3ca8793035a101412f8d370ca64ca212fccf1004a12b460c82611a8219cc1c5838506a21014346846f0442097c3408d3d106248a4383c7050e0e24ac69d483180a61dee43886ff03b633cc13b88a284bf1e543c981ad0c6a072412f42618f2615843428770804b12b43c9838507160d3c4188209183233c469b8cbb0cd600946a0826115c234c462b8cc31a661a140a7877b0aa234d262bc79324521c14495905318ae34ea661c66b00a6330c4384ae1a9b219fc69e85b7035a100c2d787950b820e4432f910f1a6612b460c82091a6e1e4c3c894071a7e2b840e08be2a80f18ec1c14ae199220df43c8838b18be053c69a85292855098623784631a6234cc34294d8804b12b460c8cbb1062082469b80250efa34fc62f814b1955097e3c987910efa2f8c69f40259062082469b8cf1197645d43fd907f095a3064164826104be34ec62880251a622b8485ac44f08ee153c69a852929ad2b8631c8cf1197645d437f88710ec619ac4e9868f15c2315e3838d3c804b009431c8c569dc314a43ab492b8f2a1e444954ae18f2a104a495c261136520c61c58385069e12b42db85bd0442190441886770cf615b46a0838f070a0a6c1c5834f1a1e) (q (ReplayFast.packedGroup 6 0x46840838eb6925f15e4096825492073dc443348f18d3a020a318c12f299918b639387a88c4f2f8491d85128c3f05643eb882907c5118e231948d1b950dcea4c812d278d06263a1839d10c20624450836d22410ba61b982e88c0f1b546a544d3877a05f2237c39d2625054e1d5815288c7523c231846f1f6510263a0903c880f179429b4405984e340a201d03f02d9054e16a835b0629007e1ce936280370b541ad83cf069d00364bd84d30c0e1014201800d091e255200ac3992625003620181530bbe101c30f84bf0036003449f86df015e0674629820308121e440af85c50bfa18c43138771042e007c00a819902860d5431686f9019e085414e8993012a1acc26e892f11e2240c15894392531187e31381530f22314c30f840508061a7c2478215128a00540069135005d333e26484cb1d0926667dd85471df9231615e907282a7181c4cc81530f6a06744624c5388061014246897a930717f42b1497b8c0e25524b7cccf1f1925ae2fe856492cf3e4478f82491c4125761e8911492b33e3c2358f82922b090c65046078c0e245222ac4551f09255e1208e4488af3e1422b8f8c9297065c0a04477a8de118423b846d1fb1250e229845f1bad245648a8942929311ac6ed4943880a100c4a18dd508a237624a1c405080611742348fd6927f177495e491588e61014201891492370c743b9491588ca11646e948899aba37aa429c2d5076649b2303c44f0c0d1f2ea4d8c8a8f0b0adc1f34607802a003404145ef857e3d42269c40508061a74246424b823a14ea0a9c93f02a6092c93987848497134c0a992730c0d054e269927302a6092c4bd415382a6134c1d485930bde227c3e58c0a8bdf1764430891a8a231f7c429851089a7054c2b785d91112134c4a488670bde163c93989669113054c2ec891510ce49cc4444915a0264b9420187dd182e025435984c109b6255a444c56f0c1217bc2f9858f12cd1e160a985931ab22562303c97b12ba178c69845ef929618220a9c153080a100c24689151a66092c31887970c3e1d5c1d484030e823cf444f87cb182e03a42f78cf30e523e6a2f7c7291f15092e006816700363564058840312b2026c6b58c530c1a181a0a9c403080a12342f7894311121f54346848f00f249cc4bd878501fa37ac0a981590fca049c2bf88a11306407496d873d0b52092a3c2c4050806102429d85370e7a16a43c2878b0ec615fc2b18982922b17bc2018405091a123c0b387970c3e007c0068631042e083c48a809712361d6408e93af0a7625ea48ac1670f2e187c00f800d0c6234cc08f8757062e35644b58959275e24524b5c9fd09aa25ba48dc0971235181e2018c550c0d250e20187dd2026250c4a48deb182e407497280950d6613044ac895d1ab614246a48d47128b1834303c60f206517be20185ef128a219c3ee90131286252460b92e5012a1acc2608c7112b117be2018405091a1a3424784090bde181c4a592db0ac6049c3b180791ef6055a4a5c5f30be225aa4a4c3a90fba404c9b38c16928b17642c4860892871f7480991011bd524fe69d894b129217646b98867128617cc2698609127e336c2c189449ae70ea420187dd2026305c972809526ce1acc260893e9ad712a425389069abb415c9724d5b8fba404c6f5850d203934ce20184090bb634cc6ab85369a7734ec49f8d598bba34c26abc73d01fa4caa69dc9490752302c3f288a1203a1cf46998f3d128934ce2018409299525261d4856f1a6624fc4a48c0b0fba219c6178611129525262b78d33127e34ec1d485d91292355c4a586092146219a69dcd591292355c69d4d598bee250a6abc58d24e62512699cd331a62177469dc94b0be6250a699c5d9080634c42ee894b1cfa1822698c40708064af425f86b31a1302544834cf38a0a141c9954cdb880e100c20485e30a6a4eec25f873d0d66025418f4c6b899231aa669c03725cd333e7ce85491ded330e35286a9053d32a631f868e994b19543d19154991f12a46ad4c6b88a244a49e04c57806a47e2628c6851131309621f8562983353a4a6d8d7897fb0ea482092e497f335a46c685431ae92f8e68b8d2f0a86346a570c0e718c12a4e3088ae0936718143d9494f8996132464d48318f2220c24a0c4cd1919228e61a877d0f0630e41028c2490f71e541c783850df20354341829890b71a0c381483798d21df4635483380b6132c91747d9999e41bc3ec483187f21ed23ecc6690e2648a230ac4ef10b640c2309c5431a1115563c98687067a1dca143c795050e466a280cb9b0de22eb224dc45d08b230921c8cd6108a2353213ac27508ca11446ae42759a8a11646a44025804a09d4227909f0c2909d613a802503ea06b41c8865d0a010e4624d802503ea07cc0fc81ad0722155430a8689095a536431b8c570e261a3c439907f0c2634c230ac275004a07d469946138056333a2aac02503ea155432c8d3a8aab09d401281f5035a140669984ad8f2a1e4c202948a8723126c13a802503ea07cc0fc84ad0f2a1e4c0d6866329b214041c88d611afa101432c8634872300940fc81f303ea09d424d866329b212b40d6850107221e543c986651a76196431a8405092235a438f894e872309d401281f30f2a17041c885b70b5e06b42aa87190cce345c6978d23080a1964887455584ea00940f981f90f26347c6b08d7d0e22) (ReplayFast.packedGroup 6 0x16f42e080250b6e16bc66f864919ae338c31c8f59054a0e3c1c281ff1992534463a92070c261cac67b829b04f62bda324c02508b6338c31c8d1910e244244198c7500c6184c322808703fe3cbc664461380c6009467185c10b5e47142618c4309562aca120c2a5098e141413087470482192488b8abc848300943e182ff048230340738c428483090430947c381d61f0a41ec7950d071a0c14a87028f870094606824318591d1e13082a5004a427c10e4645804a1d1c3228ce28e8f090c1208c648c2703ac5ff4505804a0e3c1be826b05fe314a263c261098e353428286130c9303ac6144613871e0a941be802504d608ec66f864b006a07fc67e91070fe2184c7bd8d608c274424228921921b6324a282c261098e35345fc8261098e35340128cdf0c9600d447087950f2616bc3c885bd152635c430986e9094a33b441e87c3037a0b8c3ac8d810a6a141417187930f221d7c5d087431b01184e1308d71004a337c32580350b5e1e442de865525b236048bf883d0f864a440de44c791c20a94012838f0b820df42d787910c261924263871f0e8e12fc6a74747a38a018c43d44c788ce1d1c495803703fe020c6828063098e326a3a3c7470cca119c38c8025127a33a4549878319b924f601287930f2219543ab875909fe0c1c7a58ca28e8f1994233863d0e321e543c88c8f19e632a425288730fe6328411d86e90caa24f47a0874701c632723a3c7910e8e2eba49ec63d006a1fcc0de907f18ae1d14634492b804a33946478c668c930984470861308ce1c643ca892b01d624f4618871f0c9124f60128c0d006a18f43ca87910cca47b46798873094a41fc3f98c57194206f411d86e90caa1d1461a492b854a009410e46138e32009466a892b0482315449e861319ea009466a863f006e2a04a68883519112a0601b92551a0d24f607581ff183924ae309838f054a0df4012892b04d6335431f8719006e24f46aa81ff19ea0e0c92a8d44927b1c7c06a81ff19ea009466a863f054a0e3c1c282770532481c6a28d0729a524ae38c893d183a24ac152838f070a2ae438f81ff1aaa33d414d827b150124f60128cd508ea00a455c88830e3e1fcc6aa88730cca32a2470c2a504c200941c7837d04da238466a8d5104862af46a6892b95263cca470c5af0b8212f4130802511c22e443308c6b001a24ac38a82a5004a1e543c984a708ce2e2c55b893d0e5633a431a867f0efa33aa495c00d004a0e3c152837d04da1e543c98cdf0486129c38b8ab3158223ac228872b125618d2635c00d0b5e170425e8025071e0a941be826d0f2a1e4c331863518d6337c12184a711d531ae23384a712792e4613088e10b5e170425e8025071e0a941be826d18d62e44333866b08ce129c559824319d615546644c6b804a0e3c152837d04da098466f8243094e2acc5fcc465152635c25c8c4670e2a190c55b84a7004a1e44347917b10e600cc83f8ca3081a0c1c27f86ea956f1c54321803504863d3a470c0250f22338c6be8719006a192c23388e1156e48a4439907f0fe6315c0de84ff05c61baa55bc6670cd6013c2aa8d0091c300346be80250f2a1e4c3308d8511c2198c3358635035e3402470c02519c6192c01a922910e641fc3f98c570e8a06f2130c20104c119161228c42893709d42de85af0a6a00942e085b719ae35248af8b9084c31e541c783850f22126c130867b240e1c8437d87b505820a62130ca93004a0e3c1be83850f22085c1099033053609b413088e1186235d46c18cf708e61c5c474864515712386012871101d630446068c2d04f6090c54588e10c89098610982171a3630542398ab723d634bc3bf8d2b12a2193c1304ab79a36053c65a46458d320982309c0eb1839126e549849a8a0333bc6918d2718d6344a24dc79109361c84818449b9faa191410b82130f2216dc1c79033156e0e1414d85bd0ac6126c280861319f12ade012838f06fa09b42de85b70ac6349c6188d7517f233dc2308ab699f32f3c58786f117d9184e5f18433161209ec3098cf88a03140457c449b801a1e543c986930d32126c4a8863499ef009467282431b0519167ea8cf71ada19cc0128cd90f2a1e4410b82131842345c0148053206635943228243220e1fc437f81db230609dc6b48721236540ce392903187ee1ed27eac5b70b7a19047c8833f152615927c8c7930cf21dc23a3c03520fe1fcc62b874703793dee03491c48a4f1e4c1c2838b06a20d3c33c8526963300943c9837d0f220e2c3278b1911013dc6278858d0a693d460be85370a72010c32d84b1085505ae083816a9d6f0034138826d010e42a2742c38706f20c4273ec6e70cae12fa722cdc708b6372a71fd20527e21ea2025c00d0cb2012a3fcc00d0ff200ba6c7c00922cd362e39793d69af335e425584a71c7d35e672284a91fc135de1cd93629ae718143db4d6b8c0a1ee26acc3cf1ab135761ad90d49ab70f4415e90649ab30d6c8f2498b82321d624bcc3f907ee088a006c00d1316136c4bc4d4b874e4e9a6a4c02519ba33542828ce89a8f00941114c53871e314a69dc45b08ea374a4a0c9411ad134ce1be838f004a09aa006c611001934c6091817c96332c641884cf38c7a00d48bd4cdb81820aa472f4c53804a09b25f0c025071e0df415e826c93270af44ae497ba01a468a4aac6052821251627494c2927f)))) (q (q (ReplayFast.packedGroup 6 0x9ac3ca85c10f260e142d78791071616f4104835123d608ac114872122321ed4310865128ce06ec0ce8275175e278c9398ba2845306ac026820504120e2c1c283511f2204dc8f5867900ca0e3c1be8025035209ac3ca85c10b5e1e4414d90bf045218840eb84c3193e09d44a84229801a0e3c2e0809306fa0094135804d0f2a1e4c2db85af0f220e2c2de80210c6a00e401e864f0c9a519c83d8275093608a43228a91157634e44d7422b801a06ac026820504120e2c1c2835123d619e40d487950b821e4c2d787910f661c942618c9f04ea254434c86348453140468b420980ca16dc2de86412412158c0a380090105081603281a9004a17041be85af0f220e2c2de8611195e2c643db859b0e4a0c4c2618c9f0a7a00e410180ef0ec2149c4a541ab809a16dc1c2838b0b7a06ac8ca8203069e19047a2856c835701342db8385071616f40d586411f220d3c84f85648357080c2de85b70ace361c02681ab00c6020c01e827513a505c658b89d1153a2d145a38171169506ae2db85bd0ace01340d541d98986075e39286e28377003444085350ca2327c31a86930dc6130a0d4c5b7070a0e2c2de80370406020c034806500c60d3c0d485650c8206ae1c2838b069e32ec1c78385053235046428d351a1e33c42a38279187506a62db91950c22190496240d79a6e013601280d70482013431f8639098e333465e8ce2809b013406b81a904c2140c10282410376075c18e80250356076443988710fe644241fb8229041233aa114c025099e1dd42a0912519b2082601490ba83b319ac3c8868f0e0a1ed41fa94e68357090406b81a904c2140c102804d03ae19ac13d80250f2206ac439868f0e0a1ed41fa821c835708a4104824101ae06a41308503040a01340eb866b0356076430b4229840a254a104c7650375076606b81a904c2140c1028241009a06ec0eb8321064a09ec012878d0f222ebc10e83f516da0e741f08825104e404c0ec8abd05760b2457c8bad04561bbc5fd881a83b308a435a93fd1035075e1048d0483770134120820504c2035c0d48503004a1e440dd8d2719ca34141fa866b00a6077437f87b510e21c1465441bb809a090410280d7004a1e4433281bb00a607740eb86ff199a21c41fa870d1a4a1ed43938ce283770904332804d040a06a406b80250f2a17042d78791199233bc31f80290e1a32a443987f3037a220c171823b03b231140dd832f1a0107660d481d9009908260128cc9005219943868ca910e61fcc441823b0c7e06f417180e7188a076654990c10411075e33281dd0dfe21c43868ca8809b003413d8241040a098406b81a90a0600943c68c15182230c46068bf707ea19ac386863f19520e0c4398871184241fc3f986ff10fa0a1c601806f07220254043804d000201740de8883181208ec8f58c3903ae07645a6827722860b3409e8727089630b431493c11e2a010c60e41d7873e075c19282d10de61a8c350925e809b0094606866b195221cc3f9839100de21c437f863f009a077413b831d099e450c61c9175031630221c8c025181a1e542e085af0f222ffc01681bb110630b411d832f8e4e39f4371427b8482081413080d70352140c13d8211004a33bc6668d2718fe0cbc31f828784fe0164026427b8422018c0128cef199a19ac1978ca9010621cc01e803720fe344c2cb8c488483035c1308d1f050e09845498d7101c2324c13d806b048109ee13080d71a3e0fd43c887b504c2035c68f80e119260fd4393877905920b0c57085c10b5e450c0cc9157192a02d2120c14f1981081613080d7040a347c5498390840b035c130820504f611c468d4205840a0844120850508ea119c60e4241a22e11d445142058482119c1028d131a5e14143be8d2a8a0b1e4c3c8865b1dc1140e2828d1f0a0611c432445038a0a347c67787930aaa345c39f87070a82140c5498be28e7f141468f8793063a414c69787810c932a4c68d4555804a3334677866b0f2a0e3c3c98385240e1a0414c8c7f0df601643828a931952346c43887810dfe34bc48d81dc8a0b1e441fa87230f69131e012863f0c7633a21c8c27b1ae211cc143c211185109ee10884750ff506a606b8261035209ec391828684f7347c5498d1b0f02155469741a981ae09840d4827b29ce347a13dc1a90e0a1e4465841a984c2035c0fd8d1f1a4e06a468b8025199a18fc0ff8d1d00aa30520d4c025199a06a46938d1f0cca18fc13d81af0f2212b40ff8ca9182a21cc3f98391005206f4689865b0cae34ac691872b0d422eac4a6873e872300946668ca910e61fcc83f863f0f2200d48bd84a71a4633140de865509fe4a44695427d9a0e0e4213dc27b213e084488b8c2908ba358213dd09f0483347c22d8d1681af0984263824104f60bfc06b85c10b6e16bc2de80e918c209f42388c2b040a444441b427d98c2116c62c40d784f61e5415284c70a0a1e4432b86e30e3e0bfc1208261071e0e140ff829b0c921d1c0318af904fa035c63c4649804a35fc6728c6721da341213dc4c7048247743248261098e090413d82a50a0a018c0718c9704862af2324c26104821d1c034806301c619246494747898e4774120464988b63232309c5af0b7a490a06bc5c10b6e16bc2de827901ad09ee1528505004a17042db85af0b7a337c3248cd704f611c466e8205222233ac3be8ce884f7) (ReplayFast.packedGroup 6 0x357c90a8757012e066c3078611258614dc276831f1352275409889fa89db13b453e8b6917de15fc3b49078953b1ec404b4a91845a40ea4dac6df0f6526c627484db14c10fa611680b707560f441f4930d295a0e4a1f4c22d07d207043e847e79286374a1f4c3e907a208b401f80b7265a0ff438f905887d30f4405b86b3004e08b41d58da3007e4cb41fe82690d4a126c13d937c816f0eac1c587910f26009418980b718a619543ab83ab0716009418883d1071e02dc135817315aa0c4c629865501fa1cf401187950f261e44296853302260ff41f488c1265626521f4c2610dde19dc24640b787560e2c012831101fa0c4c39e8795071e17043c9879107a20fa40ce87b10fce02dc3ab811b0a66044c9dd8a9103562a4c4da84e313612a4e9958ada816f1e541c583ab004a0c4c3c883e90f621f9c0ce83110b8216bc32d8755097a02dc0d589de87d30eac1c5802506220c4c3ca838f0b821e4c2d783d1152605cc13c80b5053e0a6413d83e90cb612f2549c7910f660eac1c5802506220c4c3c98791152600e408d875728ce088a549c3d107560e2c012831106261e4c2db87911526043c08980ef03421d5c0ca94670caa086c14a872a95270f441d5838b004a0c4c1c787930f222a743ab915b03422a4c559c29f1c12131a54ec3d107560e2c012831106260e3c2e0862128ce1d5408f81971a8e359c010809304360a541c5802506220c4c3c98791034204643ab94670caa1caa54cc589012d2a4e01287950f2609ec390821a952309e41fe827b05312a06012838f18a609ac38f83fc93bf2b6c5679273136d02de05b8ad52949274e0078005016127466278dea935f4b8c0c249ad8bb6105c40985930b7614da4a8c5d70136527a4a6c6df20c1252e3c785d1103d24f61e382ad244e4cc2495c2352969246e80690f091c30a9c44b48a38c9e420244dc5f10d45222e27c81350acd220e2bc8c2e90fb43a4304487ba70a002488248378bea4cc2418c39d24a120761cd8099268a528a08bc3bd0bda045c954481ba406144a025c22d0532412c025826a8ff7161ca6647c3a78e06123c6c7dd202637ac816879c8ecb0e6c9c391a08c4f1d0c445410d8ba60434313425b84b6099c1c9475f8cf21cdc1304747893e0342006c087007e003239fc2b125124a9a383c105251205a2379c06f088d1bbe352868104c11ad687c852f0ebd1a8e2e486088c930e74955456b8bfa15aa322c043240a10bc32d87a88c831a9c04584a2801b003440e4635801a52aa30bc00d24b1184e006945a8aab00349a04531801a4bf2293c00d2875141600693188a0700345ab4501801a383a263c00d25fd126e00692fa8897003498143fd801a308a1fac00d18810fa60068af487c3003493a4391801a350a1c1c00d25910cbe00692c6864b003496e4321801a4aea173c00d212509f6006912e84f7003488e4275801a43ba130c00d0c6900860068020845742c431184a281af128c297404d80d24832011c22b0046035c346804d004a0df42db83850b5e09d410f821b0c220fe40d2819500ca224c1304275809a035c115868d004a09d410f4279807e487a13ac04d01ae08ac34680250436018c011837d0b5e4754130c261238a05f2115c27501ae1a3402680250446019c13a827904f6013406b80230b8216dc1c285af0b7a08ac8e2861123aa41ec04181a1000e4e4a115c2e707fa019c84f822b03164e3a115c22b1a1e34f4012870f064221cc13e87f319b248f48e28c58864300946548cd084fb009443988710fe644248eb8c75247a471461e427584ea008a13cc0d7213e09e40fe911684f3035c13c827c85cf1e5442d427d809a035c3468d4684f7013406b80230d1a009413a822301ae008c13a827900ce18448e2859b001a0e3c1be802504d6019c0d787950f2616bc2de91d50106078c01e86350a7a19540d58abc84f3019c84f868d23ba09f213ac61107f21de2130c6110a6109062e8889a8457199c3328d8c82e303bc8f940238046035c02681710f2616dc2de90cf183105c684f802381ae1a340268025043e035c02680250b8216dc2d787910b7a01e4120822b054a1c9c164826104ea02ec03191d5232e41ec26180231886338c2558b8d15660fa44ef4023848208ac13a804d01ae098403191d5232e33c433587050c7e32a443987f30b5e170439384c3004a0e2c1be8311059205c401181bd041208120b8c5af0b7a16dc2e0907b004a0e2c1be8311070a1e4430991050a6e37f41a78171037a4e4410281a91a8109d602680d7048208ac13087230e4e1c14678802504ea33946718c750c720a1a13acc850c7e0a1c69e42619e6600f4882838507160982115c04d004a08ac06b424181ae0134418824084c30d3c60c85b70b7a133c72e4241804a08ae346821a84131e4c2d787910b7a1d64375865b0a6d06a637591530a6d035e06b81a90e5220c20d4c0d7009a1e543c981a9041232bc114c00d28964e82104c7910f2601341148881004a0e3c2e0837d0b5e16f410486510c9a14d413686990f6a1ecc0ce84bd024202d410281ab15322a5493989ac8413003401287950f260822114c00d004a1e543c9837d0716519c104d44b0c6a19f410c4205804a334469f82e7195506ee32681d6835700943228ccd1892092469141a981ae080c02681ab040a0e3c1be80250352)) (q (ReplayFast.packedGroup 6 0x2640b4402f805e075c0d381a502e604a404b81b107ce20a43eb80fd0b12056403c80e707d231240c882f28493160c35141bb819a249c01782490f2221741db904d036606b418c873d037622ac06681d7035e1b8c34687630f1206441ec818d17c6243406289748f13004c00e81a50282237409586111ded1b8ea2a88f707b21eac0d2468d8f0e48d41f34249932a033449388ab019a217412488ab073a4d8c41487c7104e404c412900b0376217406681af0016004c0d981ad0dc60ed418c873d26c21e1c3c5859d0b961da434690f3012e08740cc808311ae164c46346e391560e749b188290fae209c80987dd078606ec0eb81af0016004c0d68019034e02bc37182b110fe3d7445989ad010622c410e807d28ee1a343c48db88dc7002c00c80af114a254447589ad11d2135c47742498c4218cc0d981ad0eae0c641da824911ca23e432488f284930ac494486e2837722ac42e80cd0c4218cc0d981ad03762a64446824905620f9c41387dd0f561d5c18c83b50dc722dc62688ad0c9222fa124c85d037622340eb802f019a22ac54c862f0c5206bc00981b3035a006447b83e7104e1f741248791076e0c6482687a30df21b8c0cc80cf053a0f6a371c62f0c521be40eb88f717f2002c0d68019015e067c0c883e9131e085c3ad80dd1d2109260eb88f70c5e18840058633036606b400c87570dc60c641da80af0ffa092428488b7916e3d744be488d8b0e23ca3bbc48f042e123228fc6290c4206bc0058013035a020c34f821c86030ed4a5e41bb90ba06ec54c41d98b9640f20ddc56f1156217400581b3035a00642ed81bb0632522429d9015076a0edc4658301015e0ac40ec841728a6389c2bf895a83b318bc31081af0016004c0d680830856076410e41bb8bb615bc066802f0c5218840058013003a18cc0dd80830a3e17f427885370856008c3b984b7156e0fa40c581408a3f15fc2c58946860315fc4c241bb90ba1d4c5fc83010e7a176c2b788ab019a00bc31786290016006446388cb05621ddc2dd85bd0a3e41341e08c5d104e404c44680af0166515c0dd91c0911b456c4d6895f282a331c45f477791560ac4066801d10ba004c0a386290c661ddc2278753035e002c0d680190a6e3ba467f80b328a6259c4af809d1c36381c4468e2c919715fc47a48c78bb618a40d78633035a4b0c67f87730ad522ae0eb893890bb03345fc81d706c503360eb80cd12711ff65d58fa884933afc6fc82491d9919ce4558b4b123103365fc835d019a04a447d891f12ea19cc460819909b6261a339c39901321c1a094c2b111f503360668b4528a903360eb819f005e188431980cd157205243ac8129078e0f7c412867315211cb60608e948ce7075c0cf8ab9029200bc31086330eb204a41e383df104a402c0d2800b003219cc0b980b302f241342de8d2b0c2247a448e4673878e462448b83c7231206b44b88743175632fa094cab9036206cc0d688c7119a236c3a183e71a56209c1c9901302f22eac87f40cd802600641e0833706720f5447d8c5d019a2094413900b02523a5c0eec8dd01822432094c3d5078204a44659189120104a6009801907aa03341e0831d035e247c46e815d293203045fb8c7d1d0204a4a01867303ba1cb43fe885d0ed51e26193878897f32fe4a2593ab03ae06bc0058013035a020c34e848b0912120c47b8f731eea3c6c7af8f770c9619d403085870afe491c62b4bf9a896002c00991e289a717b4269478987c648d43c448f791ee24d415a88e697ef24340098019019a336a5f1ce811d2e0c9c72f41d787da075a5d0c7431225075e5f181d717421d0c48f4ba191f6075c310863317421e443ac862f035a33a4695824307ee36140dd93aa97c72e843c8899483af2fdc5d0837d0f2218bc31081b3035a0d8418983112746075c39e80fd02322f8c0d588f9265622925fbc36127552e861f88ba097572eac12482451e512f8e0058019015d2eae70c82431c552e860d881b3005e0e4a48ecb91123a1d144be4b918e861d0448c4b8d88ce45ea017c00b002600640af80af005d2e2e0d881b3075a51cca36839296af1b7c1dd94728f330eb400581b1035a0064165879928e52d2e08288b695ab2b5446e4b478dc251ca47bc2b1056e23da5a2c3d51f992c660bf819e962f0f1c46e4af781060872318c5750c612aee55d8ce69157041c08588aa95eb49dc8c44ae19dde39bc7a34ad5a31225d2491d18912452b061d093ac9577228441794b08c0f0afc3034ab982be1e441de904c956f18a400990b10ad121f643e83e69013057c4044a9d8bea17ec5e942fd85fa0f9a548c3c7201646244774809879e0ebc826404b87aa08b414f815f07720e4c16d82dd00960284053802089db19ec8f7449b83be43521f4c809292a36421c4c4e909b62b2218fc09d013626da05bc0b707560e241f4926c826316e42df85630c22338205bc0b707a2409c6138a9107a202dc1d5904d07d209a418b865502621b141fa413187d22a4413483170f4626cc54883e902620c7c134934e863f0f4405b8c27204d04c61e880b7204e309c54883d1045a0eac05b83e9265a09a418b86550262029405586cb0a620ff424d8d67299d04c61f48a9104d20c5c32a873d0d662a7404a83d1016e409c1678823045a0eac6d1932d0dc2188c3528cc307fa02ec05391b10086) (q (ReplayFast.packedGroup 6 0x776472802f0c5218840d781b1035a086c34f848b091207740ebc1d7207609ac1dc890d033d0776314862111ca06bc0d6821b0d3e113c017862f0362077412582f50dc23cfa125c6210c661d64472802f0476002c00e84a5015a092c33941dd8c52188447281af035a086c34f844f002600bc11d862f036218cc3e888b30dc205cc25286e3003e066c05b93eb03ba39b42d88e88915f1d0c488401f917e22bc4698935117e24dc45788e5036206b447389fd20761f4449686b3003d234e46989368ce7188431987590016007408e81ad0ce6247476285b11db9075e47281b1035a474c0eb491b923643424d6d0f3201a401a472c8e505860fe445f87b4931f030c2fd82fc91cf1b8c45788e7126a39ec49b4987a00e04ac98a490d931e066449b89111a7222ba475c15f07724132139c0ad0dae09ca472c3f911d622fc486899512722c5c472915091d723ac1fc893891d723ac45f8987131f0664371498d8bf624f23e0c2d10f8126161ce92b107c909ce0d881ad077209ca4bfc4f10b1a159a4bec3d9118d25d60e2938292e32f0c6058a0492cf17a43d4495f844200ec10d4347868e0d041c9495d85b649e24adc2bf209525561de947c828f00240028146915722ac96649479daa052c6e4494382fe2552175c39705d5237615388dc924f178c8d4425b804a096a491c397262505ae2e9816a923f05849b9491988c2250a489c0bb29291d7e0d9875e8ad716342b5488b8c02222a485c3cf1ab924262ed8f7082e300fc0b8483388b620ca325c5e9296506fe32581be920f193c8aa444b8702112a320c4b30c8124161be8c52895b06bc25648ff8d9644b247bc025199909361cf824c87eb354c1fa48f58d0e46aa479c15f25390bae1e182ea91bb0f1494c48db872e30da467c39725a922f6326938085e30094178444b871e112a454c2dd0e7520261e38c5c8c0f08b4a004205a9721822009c8f3036206cc15280130c0e0eb4a3986b3004e08141f688c6840b0eb41529473036206b413588a9015a22f44678809003246fc31086330eb2247c1af8204919f06740cb88cf124e265446e86b302560f244c385cb0bea06143f4901309c2244c1d1879e919f23fc2708904917b22a415281b1035a0eb413580ad003246fc1fb88b2915322a44858799055e2632454c2a5036206b41d6826b012a51cc359890711521e6415788bc8c0f004c47981b1035a0a94303947304de1f441dd83b9012a247c46d8937119e22ba46dc91f012a0ab4460890b119f176460b87e511422182303c01311e624e430382ad11ea2422463c79127ed181e35986d50dae181c15688fe916f026c4834607918e0ab4485839d0baa4b5a00fc095015a241c4574013803e23cc0d881ad054a004c0b38607116e24dc46787e511424b9435987d111a734e448848cf8bb206c40d68c171a22025481c8910916f06bc6ad87992799181e3c888f70c0d004e45f88f30c5e18a40d781b1002606b415288b71ab60eb44ae826b0df244c40cb8798916f007c479862f0c4206bc0d88013035a006415288af077251cc13580ad0dc21c7c14e829b07b2033a00fc01f11e5181e0d68606803f0f740d6801f02ce233c303c3bb0c0e22da467c01f02ce0f7437181a6803f18bc31081af036206b415288bf11820ee4a39826b015a1b8400f871f0535007e15288bf11820ee4a3981b1035a09ac05686b307aa0f6400f8919073a265200fc8db11a6233c00f85d5265e209a48cd1a3104e257c4ca9013122f1754a0549019716075a47dc2d1282523e61dd860691ef0f4415e8b8a91eb0adc15788fc91e70a9401748bf917e23be4c388eb89b625d2316c3bd0bda18b2474c2ad05f92396412900b15a9235e1838362919b0edc83648c7878a243245bc00b00320a9445b88f716ae02c245fc7ab131e13744ba470787361c1a45bc1b1035a0a9445b88f7077609aa45bc1b1035a0ec413581d682db0e6c2eb816c916706cc0d683b3062122ae3ee886711051b8e30888c1132a1b8c45888fa8dc7265445588c10c42002c00e8633117e265437188b311811b8e4ca88ab11821884005801d0c6622fc46088ab132a1b8c46385fd116e13c42b383c3162e04f449348b791821884005801d0c66047c3ab88b71162277a371c39b07c61ff4413873d0fba37ac07e901507360f8c41387dd0dc50dce39e8372917f1d6408e9015117d232e1ee87b4918f18a4319877306ba22ac4608621001600743198759023a405445f899491670ecc45948bf972219cc99548b7836606b48ed449b86ba126a459c1b3035a22b61898d57062122ae46088ad0c6618a43b889950bb206c40d688b111f622cc3ee9013182e4b9443080950d6622ac48f48b3873606bc0d9882707c60f041a88d3906ba247a458c5d90e7d22b6460839b036606b44ca8927078635dc3fe88270e7a1d0c3ee891f1bd603f418c83b31eba23ea455c3b304e522961ce912b0f39223683e94ae90bb2aec1b693b68ffb4efc1f147898afe1da43c346e3a3be25fa351c5f50b12172c304437381fa40520ddc57f06e503362e68ac0805f2fe4066885d115606ec47d81d7005e067c08c80fd0d4641c441487d712fe23742c3812b02a91a8e46783c718ba20948058922805f00bc07e819911f60e6415886a3115a0f9c04c93528d470e640cc80fd20e2209c3ee88c10253) (ReplayFast.packedGroup 6 0x169c86f822091b325844fd899117da066c54883ad057a23643f48a7114e634e44968b38952339ec5684a678bb234446388b3093232a444fd89610336034c06a8cf9156e265c4c88a66956f33e406a8ab7132326441fb8e9e956f29bc2738a4894cf49cc5334a99961e43c45e74a9192c21ec45114a7396ba4c5c5e74a6189aa2972511c9fb17da27f45dd49df844e0aa412849af87b206522f7c3d902c21b5c1d9822d057e354c2f78da3120a02ac125932d1565265e2c98620932b25840ce8b7e932303040618b0092c325845f549898dae02b4988424da0261e3ca05910d0b460932303c2bf0c0d260616d827492ff0f2480f41cd857e08b41dc83d902c2354c6d181cd04960a7c559810f265a0b5c2de944492ef02b499b496996022cb41e28ac092cb105c2cc948892c3136c5e748b391661e721b4c0c1079a16241b449038b96240c35149538b12172c3e2494b9ab2525c485493b84c219ca456c3b303820b5445647c58f8a218249ccf3d20fa092249bc73304960a7a49ac22d05762532499c1111dd124c620d92b6925b0d6c05b492984a60c82490c3c52765247e1e39434923b022c00f4911878e2bd23e4c7c909a1243630081dd03292406118822f1d8123ae81a88fa91cf0ef44738c5b11d6134a47ec0a30152007a47ac64f0c9a255225fd4c7097d23962f384f111c923be3d681a491cf011c912926512a90bfe27885e711ce1d4c967811922b60bfc29e48eba40a2552473c5ed09e21d4c08c88e58b1e14e246fc4f9026a043c92748dba85a507a1fdc8db07f522362e5888d10c1236e26d897691ab1cf48234645877a17b432284d3008e286c217865712a90fee1fd89888a2b042c28a48d3893a008228ac7450a290dce80987dd1bd60dcc80e43fb91a60fec4a948d389ae25da468c5fd12fd230e3a9904691731a148b148af873647fc688482d856e4d5a410c12f11b51e8620b931f1c2603f43d187a102d11f361098211092d0fee1fd89970f56264426e8976821b1d1408643ff905e1f3493e83de87f720b42b7859307f6208445783ff11710fee2c9856f07f62602460cc27123d20b6460882d0332230a460c8c124e62602460c62112c213544bb4621882e188439e92f9298e1acc68490f4912f0ab444b48b99172066446a48b38e7a1e7c35992f8880348ec8d043fb8bb20fec2008f3b0e82444a416c3ff11bd20861ff893b0336237a1ffc97707fe13743d589908fb705fc3cdc167033d0ffe4cb88b307fd18be08c901487ff1f6c4108b1912760f1c1ce89af02ba1e3c416862f0baa0ffc200894b20260f1c096881f104a402c8c48965073a25843cd8968905b209c40f479b882e242439e81730f361acc8b04821927605fc410882d033d20863c7815d08020ffc41088bf904a207a416c5d1130217542f083c7105a1fbc2e78961263e46244b4482d905a207a44ac3c7135d1f6e3ed819d1185207e1ce91a28fb71e3c0ae840107fe17641d48821103e1f6c41288950fd237ac8d08d110f3a43cc07e873d117e230409691a31262405449948c1830a0f1c49d48bf81fa24840a98928916717ec4bb48af87f610043a085d12226306a44fc60122f1145e1d591228a2b14542cf85169133226406280c114c1226658280c31445217e342804c8f3305cca0781228e6b0b240e2869904451cb639e94a68ddf09d40ca46e3a2b6046416a83b506ba312c188802520da022437183211bd11b8e16a835d1896498400f46e186ba49a2339c22d06ee0b6c136895b0082007a31ac33b067a4252319c2c903824dd2317c3ff0802207a314d38702d118862f1932b203a03f444f8a732279184e36380208483160c6738241113e169442f82488b63177c3d4451f8576169a282c295010e4c92281c4790ad90ff616d83fc8a03151c2a18efc864f0c9c2a48f6a898f08cc049448b9dfa3c0c2a18efe801b195435380208017002c00643f580161bba025c00b00950fae0058eb687c3002c6284391801618d21c1c00b0c250cbe0058734864b002c282425f8016097a190c00b0a050bd600588f485cf002c28042758016131a139c00b07e9098600583e08497002c1c841dd80160e0a0ebc00b065d06ce00583248363002c19041af80160b9a0d6c00b113100be00582748043002c130401f8016008200ec9270b763ba200cc14d1de9004e0a681511b59002e47788bf11ca00bc00f800b033a1e62005c6210c6600643ac801311ca00bc3178629035a24dc48888af1a563dfc1b1800b033223ac46883d511fa4fac396400b91ca002c00e88c1023a041476841ad8032007c472802f0dc60ee413994730d6626540099069281644342ea8ba08033007c00988e5005e06c40d981ad0fa20ecc35986d7035e006418c873d03ae0f9c4139013221a26520ebc36112710066472802f003e06b40d887d10dae40ec00c91be835f06c4472802f207600648df88b2803f2394017823b0c5218840d7800b003a18cc0d681d707d6077410c821d0d3e113c00f87590495007e0d781ad11ca077410c802f03ae0fac371801e83bb239401781d707d61b8c0ee82f5003f0d8400f43eb91ca18bc31083b9015a2d1a17ac6210c661d6447281d70a3e113c0ee802f0476002c00e824b803202c4371811d094a177400f83ad07d651cc48084b90b7a14f433941d791ca00bc0d881ad03ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a458083fd11be045405386911ae6028400f81730382294c3a581a50c0206541c083b9168e110c4c893b50fa12d1e0d28601032a0dfc188874b07024b842b493a900ee08448d687d08d2307a430281a507fa237c08a80a1014e007c3008b010a06057c0c8806f00c615a42b285bd09ee35cc3228a530ea21a445a387728d230b543b7861683d318140d283fd11be045405080a7003e180458081730a060ee42cd84410d2206541bf83811ae6294c3a581c1062201fc03b81e903f626443e846919ae60ff43028a530a0619140d288df022a0284053801f00c606442cd844102be1a425a5c76f0d151a463a8874b0f22124427484db09c22ed436a86910e52307c30b4115822a134c6b94b458be62f6208ac5030c0a2d2c2cd81a507fa237c5a281151ae52e1e3a08512822b06940c8815f0f221914529811505f61d2c3a8861700c601bc24886910f712d7627484db09c22ed25a5c605034a2c041fe88df0a062d140c88b4b1ae52d5e13e806f0ad12d2e0af86050f221914529811505f61d2c3a8806f00c6185c2b48b478cf2124c5874b459ae618140d28601160206541c083fd11be140c1dc8a53214e4d4259cc43f0d2a1232598c02527152c0630281a507fa237c09d818d160235cc08ac15f09a60454529827d05f6231a580c0a11601140e30283fd05fe1eda1fec6050a060ff2586c4e509b62e6a56ac5ab09f234c21fec60507fa1eda54cc4db09c22eda377c3d90ddd0906085824094e713a426d8bd687fb2a641fe8a678b1e2c3a1fec5ed0c0a06941dc8a6702fa294c3dc8a730142029c0ee85ed0f2218041dc815f09e2505c44f874f0e922c34479868500421dcc1ec822d057e0ff499c4a678bda18140d283b902be05cc56a8a530f72299c5398b0d8f2218042789417113e1d242e286850ee600bc97084a121692b560b98605034a04f409a813b03162c3455c8ad506c6162406c4b0d8c0a06940c6813b026a04f40af8c7b04fa2c3446345038a061eda58bd2d111fd1dae21194c08e8f09f490e4503a5ee02b42f581a50c021b7c8238b1713822cc43dc876b0e8e2ce42cd84c30b76140c2604747a5723f4496981ad25c21d1c83a4b398c02222c2b390d3268d2cc697b81a5162e1b7c0568135165b434c2604b17a08e1e4497b85eb0c02057c2788c7b0a5a171424f849d03ba06bc0178443113d2c3e27284db09c22e1a586d24114a52c0605381dc94df08b415d8a6e95eb427c9039064950f18040648a8704e92b560538ac18072134a55dc44303d21a2a55cc123003e02842694ab785b60d3a54cc605034a29ce5298fd10bda1e44300815f14e62a4600b8a8789f23b02539ca530f7217b4300815f0daa0b245398381046208bc25190f90eba2a1c00f88f50cba49ac4864a87814e070c1374a738772057c1368271038a02843ae862b094643e2537c3b926e11456050851494cf1b544ad4a6185b6231a52ec4a30c56188c3b94a53a6ee2552524c22d057e09aa511c06f003d287e0e08e8523260c5a4fcc1c1207609bc3d1930093d718ac31187709383004400281228823162420849a387f625843d58bed09ba2f3a4cbd28923bd265620b8593091d20e61de9047015a1b7c69446cd86da1b323b5d04711f21974116816107b2231c6198733049623fc0104515814e007a169c587130e1d1408590bd0a2a0b4c16882ef0f164db43338ced10721daa499c4f5126516063a2810b0b01264636d86c90041261e3a2810b282525a61ea9286927b03f40c448d98c3a486a3f1c7dd0fc5232e16493ee91670f1c4c343fb97de0fec46c88b3127a2b441588969279522ce4b083fb11b22b440cc9213104e1f747ae89fa90631744a0543fb92c223641fd88b310620f74465819f106227ec4c882b717da17bc69c8b38932305842ec93f924e62f7c4cb802310462ce2465c96111b20fec459883107ba067c4b083fb116623644c88831119617bc4fd85d915822ce24c8c3c316b9232e46588d890630e743038199127a20c41f28969904a402c4b48a7092f71e4c86c48b391b222cc49e8a71117e402c4b4d189179d24f61e38a7091670fec46c8961116606644fd893d07862d7469c9365167124f64a88bba916725840cc8a2290630adc5f643fb91b225841fd8831150e25ec0cc88b1138120c649e9151104e1f745688f5d13290fee1fd88d912c220c4459897b116624f65e782ad123629c2459cb0f03321b5c8a888270fba27ec2ec947523be02545ef89971166135c5d348b3a6b625a2418c3fb11b20e744b0883111662c34580900f143d22ce41883dd0f360ab44c889a325ee03f44f588b31236137453748b3a2a2209c809839d14ba50d449e8bc50b3a164c45949eba2a220a43eb82ad13d6246c9b68a4893d74db45c94831961e06644f585d9055a0f148a88831207a209c359873d0fba51d46f5809501fa27e44cb94bb14cd27e60cc89eb22a2209c3ee8deb01fa1764a3a809523be0ab41e2903d0e7a20c435985dd098627e4308948893f32f742738b9c93d727ac26e89f887f72364529896080070fec00147bd87f61ef2529ca531776248426a8b0094a726544bd82ad14c2294c48d8bb092f726441ce8a1f160225ec8c44a61a2a220948058a9914c1268e4d1891b13d526560cc89fa93230f1c1e28a1e91b325844ca8b7f0f622362496c1df18da) (ReplayFast.packedGroup 6 0x232e2f1811103d216de97b852b172e1eca0f4c4f117ee16e40414111936a499a06bc34d0a9e029c1f68c31058e0eb430280d725c216dc0f4807f01021a7467081a118ca179c0be81af02222e4c1178c1d0e3e1b444bd931d004207dc319c43f169507a63d692e109e20fb416383ad04b206842f38c7b01060794603834f11960d541c3842b03d24f7c362853d02e609c22dbc0d725c20d342a784f1014e0fb416383ad0c0a25142c7807f010233840d08c650bce05f40d78111172608bc60e92d912f609ac01081f7041e10fc3b7936e8b5f068463d808303ca16e41aa834f0b6a1db43b783870f66035464d4259a5c231f4449925b0341035e2a78605014e30c41a68b5d14ce035a098c68523e9035e3d683ed058e0eb46708c1f00fe1a7406b85a90b6a16dc30081a102623084465821b038209640b98c5684b305f4472851527be49e2098c08100fe4e7c84c909b24de05f49618393083a0964098821a81af307c27880d7185e159c8bc85e71851035e16384f1183e1a74319808119c20fb41d680d70342309c09a822f0ec2319c2d74633838218cc10d90870ac5319e10492528b5f1a7427885390a7616bc23e8c670c66158a06bc07f075a179c0cb939f2132426c00b926f11ca4b0c99c820901ad307e3d684f107da0b1c60f8083001e019403380690b72309c46585690b5210ac29b85350232455260fc4f118f6070c01b81a104de1c9460f4c57835e310e117809298531a1423e91f50a692fde01e80390a6d16e6032806922f10d360538605069a0b1c614434d8a9e029c1f68c31058e0eb4302834d18861eb42dc869d044207943028c568b730fa463e85b918ca07941aa855100ed16e60118735190a079c84f91790ad216e43b68bf70691321639a8c0706aa088410c8c53069e455439290c304b21d7ca6386b098870b1c1d68c85058e0fa463e8c4318c932860f3868a993717944c887a90d6200ba642c02307d21ecc63e8c85226a32541aa81e518c932562f2876d0ede26445dd87a9069208c40174c85800a319263ec13f18c90d362a784f1014e0fb461882c7075a1814587858f192e31f43d687350d3a25e41108d5f004a421c09891790ad230842d49155001e14e48df8c948263421c278834d00e204c42b1909d190a16a431290990eb214e263ecc9707da0b1c1d683e9226a1ecc3c885e501aa326c0b991bf13a631f400b822f038209a41c992410f51326e2f2858f09e214e429b87a31936125434a802f23ea08c48e886b09937421c8db8220992f0b1c00281c318f932562c4937a99270e1c1188353191f1db401048a989ee22a2642c601190932261a68564990b04d413e8c6698fb25e410c86952139153e05386050a9e31f454c4c81858e1ecc82385e90dbe1c0425e90090b7616d463a856d0eda1dbc0109215038a25e262ad08718a931f6163859b18d60fa424384c10dae0b1c1f48487136a13025c5c47f171531e61aa83530cfa07e41c382dd132209b263ad09f18a92ed61aa835303ee2ed262bcc6507d12e2e240947895ab51ec4bc454f814e30c43028b8b15320b1c36b939507da0eb462b83e904de09c42a781f7070e2fe41a7454f858e1b5c9ca890507da0eb41f4935b04de09c42609267041e0e1c117854f1e322434613807f0d224bdc56a867f2132159a5c5c0a70c0a2d745c58c6b8156315a621c44103ca01da5c5cb5d1716029c1f68c31058e0fa403f80810886310c2c484e911323a6a633d3e11832158a632d2e10342318628a8c5b82e6316609b895c98af02940568c2698530fa40568c2898ab2eec33d822091531db44544bbb84422eec10c4c5384420864329911898a309f41f541a9835214e2624c695005d31068b489d3188131162b484f720a5304662280c11821311653280c5144d310e00b800927ce2432620d3bd028114362868f9a98771e4c2818904987301b40318220956721a4116822104460a540f181c3156623fc9e78020986f186473b4c3583160682618c3f7014d30be0d083ed278530b60b190b698530fa405580a5184f06841f6890c984706840c594169843421c89f8568983f18040ca813b183e08846b7821a983f18041a6909f0ac5142e031850a94b7031452d4c1d8462007c2508c14983725ec2814c198b7a4f641c94c15803e14540494c1181862c22606c4f727b2302e99c802091971a6446542ed85a204141764c098e7a504a601d2af04c12ba66018ae91485300e06180c5142d2ffe246803d09292fee2d5902297f304fc09b844297ef08c40104bef82263ba23b5c7550ed52fae278856300e645f25f1c3c516112f7e1568b0897bb17a41c14bcf9c26355c78b4ae981822ba25e2c42501561302286cec90a1a3e125ddc6530d3d25f6116897c976b0e1c98e4bb1873a0e6c5024bab883e124a5d0c16319012e763ae87310ac5029e053943e8887110c052801e972f02b436f84c0972709c4137804504f92e46035909895ff03040618afe971713a42728b96968f0b7c93c4b218d923f444aa4b078d564fa2580c13f026e007a529c1c105921f42512cb07018628923a3c26f04e207d470a46cba2ba2c843a08b1c8d230ee40af8393267208b438145038dba1b2c01044438e8e007a1fec60701a507a63b7876d1a59045611682bb04d5029e30283fd014e02b46b986df2739029e30281a50a06)) (q (ReplayFast.packedGroup 6 0x8cc6054c57962e52c262ac57904092a6e1cc839715352c3e0ef85a7053a249411a8b0e92b70e1c1bc831481af070408a40a1814225ec368826104964dfa050c2bf045a0f5c1dc815f12b609b448280a101ae0e4c14c80cb0ce530c64018b6893f30b1c4fc4c2f8e561b543db4c298ed228f2613c12f025a28f2611c3cd125d307e1e38a58983b0f1c9154c0da3861ba2159c6bb0566303260cc3dd1ad52fde5838bf7094530562f98b76981b0e64a0a836f013d249616186f71249284650886bd14f1302e1ea912297ef08d414d4bbb804a035a5dac39915b52cc635e8bf494ff17cc565409f9916027c990499b874e24e204ec09d1335284e2f98a648d5f1abc25141d18eaa046c0e846b78d6e1aec50949ab9912158a04dc09b013a26aa357c6af0725299e13e8c14864f151c19345ad8b7616b21d0ca6714fd0bb61d082ec86130c245984b93876649ba44dc5711135145e1e7851686830d04a0c4b8d814e268a5aec47d24ad147e116851e89370f5424d40b7857a02da5abc3610dd51ad632d86b495030e145404b4b8c7a2e323fec39b0ff916b62d68f5084e70b0c13947d988a21f6258ec3bb0daa1ea258bc3c5078e289a2c1c5830b922c5a57ec3c515f92c5e1cb8204961f00bc57ac71f12a908c6117823109452bbe1d987e295ab041c58e48e187322382556cad90d6e2b6a53fcaad15de0ad453f4aad855e0aa45564ac1a90652145794ab395624a345b84a8ba0362a6a533c2b7055a0ac45454a1f92f249524dac1d3008a01042694979806e2b020e5c1cb0cc200f410e495d8436461411040d7845a035a4a2c58f22f91f8e80987e2927700f421747e3a4621f8a472d1470ad9232e28a817324f1224e3b693d690d323d434f47a5a31e202a3afce8d01c2370a072cded01ca369230ed153258517a613089048b531db43b785a8887b224c2b441eb8cea10f205ed0530cfe461a001c0bf017a000a06bc1eb0c3a1fe41c940a7814e035c15e822d0c0a2a6436e88c517c241842f480ab07a208b41d68ce118d606844c083928bd32a6405380d70c0a1b7446282bd045a41841d6826d07a20fdc63581a10bd207dc0fc8ab28bd32a6405380d7057a08b430286dd20c20f441d6826d118a02ac1fb8ce118d602dc0d080cb0316180460c8be104ea30b49e785e91ab621a412545e98f66411c2f4865d0eba2c5c78b802115ea020c962906303c60882025c2bd132607ac0254735987244c2364c7a50d923b0236ec6d71369187616e81ed127516de0f589928b5f1d1453445a9866a302a203c4f1080d142e3268f3688f710fc33c8568869316a48c6427189ee2e9212dc08f253d096630e905c822309c4395823129c1035e06b80d30c0a338406b811100c6029c1f68c31058e0eb40c5825b04b2142c04093e701a209f4628808712f609843b78bb484b7035c0c580a70c0a3384088806307da30c416383ad04b2096c9f380d104fa3144043826b12f61ecc0fb89910ede0d5212dc1c3006e09ac1378387069e1ecc0f386db1925096606b818b0c021814670811100c6029c1f68c31058e0eb4285808127ce034413e8c51010e09ac81d8c1904b6506c2b38b8b0ad9044606b80d30c0a029c61880d704b2044467082c7075a065c0c58b0d0b1e1a746118c3912f208849f392f104fa00941a48c20822311ec0698ce109e20b1c1d68601032e062c088858f1c26308c2b2872f0d0a4f9c978806f0a063142088c1110b6e31d4962447b81a6338427883ed058e0eb4300819703161b742c78565184601bc9f392f118a209f489b826b2076096c08e8ca5283614ec23d85ae8dbb062c3008ce107da0b1c1d681110b5e16dc63c87b28b6f008c64a87b28b5f062c0cb83ed058e0eb44bc8221038607140f391370b6d044662a81112589096606b80a71862181436e82c7075a338412c86d7120a4e5446585af0ebe065c39a869d1872357c628812112b91d7e1fe81a08e6b0eb416382590dae241467088cb0b5e4e5439a93e718a201b461c926118a60d5447f875e9197096416388cb0b361a7478c83f30441232e81582c704b21b5c9ca83ad01a618049f38c5100de30e42b485650d26224e27b8772869b048473c425981a60d3412c82c7075a04f49f392f10f66035436f88ff18a201b461c926106aa1a6c3af434d84b2224c1a681a091270b1c09e87b30dbe4e54640425981a60b1c12c8c97205633841f683ad0c02065c9f3811f11262e2c3d99047143e490495c91f5118e15b413e8c0d0d3630e2449c7b3208e287c9698b5718cd09662cd82588dbb2c3c06b80a707da30c416383ad0c0a33845ae87350d3a30e44bc8221004a1b742d781e7192625ec1c9826105b60faa36ec0a7161e2d7434e8c31058e08848438ad48b6f324c4bd827113221eca2d7c06b031643dc9cd83470e4a08822a7c1c11d0a40ea1a6c19701a5096662a902b0ad2044660782210cf22eea06bc0a70c0a153c1a680d70222163c03f80810886005c4998c268223029c16380d702221b5c9ca854f069a18146358083001e309c97b82590a56130212cd2670b71044606b834d0a9e029c1f68c31075a181408892e104b206842db85ae8223035c1a6854f1862029c30280230bc613c416383ad19c231ac08885c5093e232c6178c271126070c5e293db084a14f436f86dd1d0a417c3ac86252685) (q (ReplayFast.packedGroup 6 0x172c2a0814503621eb45948b688363308c2e58a990a8218140d88de904a60b9c61185cd16522752129cb2909d22d920d8cc230b922ca45ac4153953218140d888d504a60d6c16a8a9902a61eb40d883ab0a8207944d394af14fa219c63b89a883cb0d6c16a83ab02be456c08c81e5228a028c77280250a2e39d478882390c464764776890a84a72a640d8860511aa15040a28a3d134228520a9c1b11532181446a82ab03622a642a0860502a61eca0f2c35b05aa0eac0af915b023245140518ee5004a07cc28b890b0472188c8ec415386b60b542f183ab0f224b3c3a9864b0d661b1c0a982530626044c4a581e50036453c00782390a2e0fe401341e583ca079c0f9801f0ff2127c301832e8557181453d87b3036215040a28a99118628f450a82ab13650b9e8ad88fd0232456c967875307f20fdc36384b905ce14ec2cc8b8b179526ce0978c94934304bc1548c9491ab405c0d041b1953215e40d887ad14d252bc433885114fa17c46788a6b12722e1c1d380fd25ee28520d8c60503621e5c3d941b1953206c44d094af135229f443387dd10a229ac626933d11aa28520d8c9b30a8218142ca8a9914d629f44fc815f07561e4428b889b10ca215c1ad85790be2150453d8a1505562ad4093927b0ec6242c4a581b11dca07dca0f4ab582be1e4428b83ab0036356487081b118223a324d9ca6b0af217c444d84ef10ca215c2a58a3c936305f498d862b1ce506c61ae82d5076e07cc0f281e706260c440d883248f8703f41e685f1025a1f0a396c7ad07f50bfe4d182ff13610da65e689f1189a2b2a17fc96d0e72042417f81090e720da454c87ad014e17d499887e90fba1cb42e584e5175e33ac08c8f168e5b17d499887e920262a643d680a70c0a50bc26d84e50ade2c2c2788f1723d22e643968ab486d31ce43d68ae506d10bfe4d9860503420bfc26cc3690b922f9c26c8bcc85f73c5c17d8e12948f480401049b192da042452389b099e352a44d44a4782122a643d68a7d014e28541d385cb1426162430488672026529c49c873d14d6384c67884e5148d33c626b8a4e961704640d049aba10e26aa572c5cb0b922fa24d3c5cb0b9a269a4d0c5cd0b922682534c5cb0b9229a20d8c23703611ce656f810912da18140d08739144e33c4351886520162b945c68c111a292b9667886a310ce404c2fa8ae505aa0d6c2e58a8f074e529c49c873d228a2c2a572ccf10b12172ca5f8ae499e31eb458a4b29825a16245944bcb8d2a01fc2484ad18ede079c48549f986c202b44fc496d821239aa39cc4e916251896312896c85c31ce41704109821207624b2c21b12be50a234bc69726090b2e2dd82ca862b0d8418a454b825e1da42a5453d83925142165c5e312ca14f2084c2cb02122b42378c6f116ed2b465688b5389b62dda568c4db032e27c24b0c5c125d1220e3b48b688597136c54c810915a22ddc3d68bd90fc615e416547e38f5a2f64302896109ca2e6c5e7927317990b2e1d585f111064acc4338acb05960d843f14ad189d22f5a53fd273159d144e1db851291bb1e0c7d2487d95a21da455147cf8be627c22bbc22f2439144e3a989ff0f710426084850f89b62c22084c10903b3136c5974109821207641ee86050f7252dc54c86d526d50e2601b915682132a6460c81d9296e0e2425283b70e0a27fc39e81090b92102626d8bcc82130ab40848a7f10f9042615683c507322384413882910a21f1c26d858921d62f342d285130a1e1a343c581090cce2d2a1c4c3b70ea64b3c8ad89ff0d66025446e838883b352dc15683c50c0a07644b085f10812172c1ce857721d510260b382ad0be221f420484db0b922f2a204c7cf09b62d4a0ecc2ad078a0f740b086051532180467785cb03b21cf426d8cf108122f32678c4f12616456c78b802327c533be26d8bd899db136c4f84ceb940a4ad456d4bb5873a2ed2674c6d726d52f2e5e586e313dd2e4e0878b92915f17644574ce78366234a672c80f25090ba616883c905d1338e359933291a7130486b842311a50936126882699bf336c7b64cdd86ee48e21dfc3bf0725336e232847108e6375a66cc0730285335e077911e802750940098ebb029e36a266ac67f004129b6002811c882315fc20846db8db61d3c4aa4229804208a45364cd18d5609ea666c02f13fd1a0634090b0999312442cc4cc781aa3df2662c49d005d330e11a9066998314bc2624cbd8982130c212849f003d32ee36c8bdc996b40dc1ef4cb18c82387a4dac3bd0bda4a0c4da4caf859e4bd2086c4ef0ae604325c3c4ef170d32ae8e38cfe9947176c29c478d87521e32379c6f30889311e2b2856909ee414c6234c9b87761b6c32787a8992f0eec36d89748de71bcc3404a61845a0f5453047e7a8e211dc3f346818d02427c14e4c93892e19ec24747c187461f0206bc3b301ad313e6278d108f9f1da409785790be2401c43e88250b3e1f3a594cc930b3e52fa4e4cb291392042c4f24b29820a041c594487d8b1221f264ac3f92141324e1e5876902491f162c487c4991708cc00f43df872e0f7a627c105189d027e35e83a7013d3226192817c946f04bc0968a3681430afc1eb83b902c208b40504c8586421bba603c35d180d3206436882f242531f61e294b092ff04bc3b4897e98f30d6c7724c6b87ee02da633ca9b07ce4d8c1588aa298cb) (ReplayFast.packedGroup 6 0x2d4a169c24108110b2e1e28758819b180c0f7810905a635ac16585390d4613841e280cd140914e616581ef021222ac67642cb9ad60b4c1658cef09c32a644d183ff83ae2c32165cd6b05a633bc54c81ef02120ef43698b53078a31f429c8825104e16842d1881509b62c344c4892712fe2b2c1658b5485a718140d381ef021229cc1698b450b050b4e2708a9903de04241de89ff0e7a10240858571171a2b045a9839718fa0ffc4138829111e215440787d705a515c608585708d4707bc08489dd182a212a165d40307ae0b2a2c1cb8517d20f142c14539872e14e20f7c1ef09b629920f7c1ef0d461ce44818b148d4707bc41b900b10ca1a8c67741ef83de29ca2e4c3b90a2a412a2d2c991270515de2bb808727e915c62e4889b09de15c440d458187fe169442a858085970b3c16542058b920e5c124820510ce0db4407941291bf23f498848d585b6321215ec22d057a0eb446294ad183522ee51280c50182298a449c1b309851fe698b934b16851f9e3af89fa8fc7296c50e414380ca050a3e1c2bf20c91e861bb94a08f3f1e6456a479d8ed22d0a3ccc105021627623bcc12f189d1d7e3b489d487932bcc1e48b428a730f1429c4759a96240849474751a1f24f4a2a5c57f0a951d362f18cbc8e9717445c34609857e1822396c5d326791c562c48b9e879b0f1c1e6470f82c62982385c16112f91b8e39c8adc85c303e41704577814a15da2f3c3b925ee05f42f391c704d5044682581108d9317943d046c78f221b22358c161150d16a63cc812086730ce42d4467382c62a42311c2bf0ce518261be8a808beb51a411142458bea50c41228e168beb3d544ab8f968be319543ac45cd91d6300229cc5f118a9144e35c8bc2879b0f3457944f3a1ea13043d194c689d31a148f7449b878a2712211c44b0d610d9627493988597170c4b0427b955a2b1212ac8fd02f908a616a8c6c813b02744cf8a0c824b17d450940a782ca3192051c0a70c0a069405182e318d60492051c0a3153107be30288ee814717342c485130c06172c53982e3024a028c2fa860910ce404c0f782d506b608a48a28c6d0e7a049c3ce836504a908a62e585f50c1221944339013201608a44d1892f06ca3cf499a8bcc8453126c26d8aca83df180c2e580a30bea1824433901310ca402c28985eb14e60b8c09282c5014e1814114915b02321b1c4d18145125e34546f48365017623f43cf879d0d661cf416589270b3214e429d84f30846092c0f742298b9652fc2fa8b5913362a8a051c5131906057c53982e3024a0b141e883ab0dc60b541ad88bb0c46456c08c91450146438c3a68c6d045209ec58090de8dc7188c28980a7147a1b8c3ba89a3028a04bc3b483611e051b8e08c86c79e2e2c32311c603014e28541d38a6b142624e2301ca730a4f1eb4677449b86b60b1416a8c8302be1eb41e883ab15a2077c24d8c6d112650ac09b8b01233e06cc88181ab0a4d173630280a7034914f627a8bee8a63186430d8cba8a4f0f441d5835b287a322c6054513814e31ca0f7cf35053a07bc22544e9804a0c4a23bd4710fce11dc48c894884e708b452986c504e513661c3837900750da622e8fe88583378c6d885491bb10aaea48875e846b16ac7d5403b80764c3a053c0a71531074611a829e823707dc18940a78c0a0aac53982e3024a029c16281d0814f0aac08d86e305aa029c2a082e3024a18140d383f718da062c16041d18a261eda08dc2ab14e60b8c09280a70a82181408d81a71906456c26c82751fce37a208dc3d907ee1dd4899827b031637a413a811b03a2071c1258e850536078c0d98a4684f70eac4928369036613a414c829f0dea09ec3aa81c9197113a61c3853d08950da61d587211e6a0a741c382350cfa519c01042ab94e60b8c09283d90c0a13a406480cb05560b1414287790636069a155c2e3024a13a41ec80cb01920aac6418605032e29cc0b083b50aaa22ec1b485eb0f6e1b4c38d838289d30aac171812514e60b0c17181250c0a29cc26cc3b507b2065c3db89ff0ea21d2c21ec24b053e249422543698dee1c7c5ee87b6855729cc17181250bde029c2f88605034e1eb42c4944d0c12136c155431b9906149a17fc6950d3600820c7c161031d0bd69bc82f50e161c3c7fa42f59ff61c547fb42c185820d841d582d520aa077c2d3829d0466488449441e583c61a5411040a783ca29cc39680a7153218040f282e3024a29cc16283d902c20bd406480cb05f6008c5ed849d06c2062c6f482750236071c18d8e850eaa1d34125935d00410bd654c80a70bc6079453982e3024a0eac30083d902c20bd40118bdb093e1274486811b084a420c3aa874d124a0082053c1e514e62a64053819709b616243d6944d055618243f187ce85f7163c78b81b105fd0bd627883d9278604d409d860102c2163c17d8e1303621dac45d874d00420bd4612432fa13e257217fc113003d0b9e21e85648557219c3ee836884a708cc90e41e585c6049430289a31532054c0d341b189e2423a0a9c3d911be320c13a91031219049617f896d0e72042454c8579075615043028153079a04b4611859f0b961734092876303620f3c16a835b0f86356448592690622363c03880250286005c0b1853104a61d4c3d98a05202e0792129c35b05aa0eac12987ad09b1094e2e3944d25ee26c20d8c1531846)))) (q (q (ReplayFast.packedGroup 6 0x3f742338ff0945f3eec77e814f1b8d28b67188e1d1c5e38e4a218e34944b16342b5941d22f1288629383c50c0525b6166801292730ab41cb94b112da3394413492f89ee18040ee801f1cf215b2371c6e3055a24ba36cc1071271184e36c861291c323847da84711f6d238623284671f85100e2018896883f0d8c9a1424d883e2eac624853a844f0f14113824d11c1214e1ae88528d472fa43518a04943b284c22d8ddc94270da423884591bb50da623a847306d11bc63788b8294233dac7b785491de514062808fc093a7177c64d49019202119c69d4319a38e0c6432b89d2941f3c242288f0689533ee42548e36941b196c2d84901920211a42288dda9203375c22e8fd88de31bc45794125824a00821c6c38d120128061cd931288db13c427c812288c30c849c6801e88af115ca648dc288af115c23684611f051e763ce8b7e93f7156c52e85c493f30e6c3fd49eb878640ba114c35d045126f63a187411529026e04d80991379231638d85c48d773c0476b814b1b991ae66d78eff02a23af2289c31f013227a213dc8c513d61ebc13d86b90d76144a35ccb3117811ade35b8a0d0d72295a4f9ca1114a927ae40d87cf0d761d624f0c12d025e28ea4ecc38b004a0c42475c2af055223aa446c7cf09aa092211cc39306b227ac11c48559766223426a885493a7011c21749cb8e2e1c4438c8ffe93670ddc9cb49b18bf606124d4d13b1951028e05189f2934f028c99349a181462cea4cfc0a31471266e05194049323028c9aa498181464e224bfc0a3151125f60518a2092db028c571496181462d224abc0a316c1254e0518bb89297028c5f24949814628c24a1c0a316d524f60518a969273028c599492f81462c7a494c0a3167924660518aa09207028c50748eb81462b4a455c0a31401226e05189e0911f028c4e544eb814613aa446c0a317a122160518bc690db028c5b9486781462c0a432c0a315d921560518bbc9097028c52f4837814629d240dc0a317e11f3e0518bbe8eb3028c56b474b81462ea228ec0a31711142e0518b2484cf164c29d4265a3821104246410983be4f5415d810904ca099c28e874b07720eb41be94ad045a40ec28f8b070a16032413a832119ba1a4409080f3061b064c18681a685bb125416e84908a3b070c04087588a1704249ea82bb04ca1d2c1dc83ad033d099e08493d50576099413386770a161a7a133c10904ca4f5415d874b0f9e147c0ef851d04ce321c57b451d8576042413790c3038a09949ea874b0f9e0ee41d694ad045a40ec28f837d160e077c0cf81a70326032413a832119ba4554348812101e61474a6547cfa7aa042415d826503864fec13747c58aea24fa3acc75904dd1a4633f8e7918b21dc2132d3d50e3e099216ec593238d099615d810904de070c1ea94ad045a4f54132824b12f60eb4619871b05ba1a4428f8b070f6e067c13a85ff09f61e1e30785c484cb1b449f941098576147c043826502be0ee43c387c512ea04223c3c2650f6a06743d942658f0e0eb43da93d50f0e099428f80870576077c8b9872104391e1e28f8087057608b43c387c504da010405847c58d661b4401381088f0f0aec9ea851f03be08b404389d3279244dc8b983eb03861d6688d864d04391d2e11693ed2095060e3e481828897092c225829e8e73193488d471b8f261e5401046a3873647fc8ef464b86ea3d22302c2c90dae4e52301c0a3162116be2d78a2f0e8228ca2d7c7430b5d0c8e191873d110a32b47e745f38a5e022c05945cb99be336c23a84691fbd16de6de80e71c3d168e0708e868b43028c555428181463cc47da8fc51f8e3a6c26682808b133f9c14e4583814650322c0c0e301d636922bcc3b904fa1454135457381462fca2b8cf790f063dda293c0a31701143e1cb85cc89cb028c53b44db95162caa204ca2d09aa28aa1ffca4109aa290a04bc0a3012d0d260518b6285a728549468a5885970aa455241cf8146073a12ac5730e9509260518bd283b3028c3d58b80819b17b458e80a101e21c2a051c0a3019a07620f7cbe103dd08160a082e6824b00bc73f40cd824a033469c8cee819b033450280cd0f9e254a0f7c16107aa08b41d688c5072602ac05282db04ea16dc00f4125824a1eb45394125a87e033606680a303b1033606681ef024a22344d185cb1532139426d8b9b127a3c5a092c12519dd03362938a99019a07bc303812505a62f642f98be915b6320412441ed87b20c840f6904f13020d62092ca990a4e0d241ff80cd1532149c1de89ff0e7a181c16581ef072e1624092820509b62b2c5e682b10216160412442059532149c1a483bd13fe1cf4066860703de0e5c2f5886710da203c41783e30a1e0db49709413019603f412a412594d60494085820486930ef454c852713fe1cf406686d303de0f7430289a30af2102408b864b0e92092c49584e1034a0f6429c857107ce20a43e384db161a105c3c3878906921d8c5aa88d506424bb22b8c2a50e3510262b884088a7303248814527983207ba287c0a318cd13861de8ccc8597250c0f7425598b20952120cf171e86384a0f7c1ef16a6065c2e581250f8907be539852716a5042611683d512f6092c15f822d07aa25ec3e181ed1776098413640cd8a1e07bc0848a99019a1e5c12082cb111a0fec2048ced179e2c32165c1ef032e07bc08480cd0596) (ReplayFast.packedGroup 6 0x7542b5819b0be507560c2850b03aa049c3b185ad065a205c414819b1aee2db22d6c33b16990616285833b00e215bc0ea81270b5a1d8c5a6832d1032205c3f788290bea0f2c0c286c18bf62e6a2fac3f71aee28fa285c33b00e218b40fa856f0a1645a40a085ad002e1d2c4f1819d06c647d41c8450b8676075409385f50d1a025c285468d8332278a2fac1970be918b60ff856f04020cec038916d0d121a1c1b485ad0c02158c27883f70be517d60cd889a8be71d2c0cc85cd96da278c2dc8765174516e61e18b4c8b5b050407b85630bfa1d2a2c1d09f06d1142e4b08943119e142a2b7d08904020cec2c181ff092a15bc3ba85ad040207fc24a85830afe2e9a2d6c1ff1bc607ec0758f9c8b0708040ff83688adf2e9c3b48b4c88bf1c0432d81ad0a5e1274215445388621154229845f1f0d10f61ec843c8a3b178c38d8021036614bc804450f9156118e1408d3900ae0bae26e8248826318042c789451c2604c444f42d18f1232bc401422b875631e210fc04925c10766037851881b3297c4be80c51095033648182a912f9015e2b98a5d1036015c066821f0bda08ac58e873d034a07641f3809710560d8c3e9828101b203f4269809501da052c16482879d0e062c77a422b8a4e0a040d280970b06206c4c883df104e203c1b1834905a20a1c115898705d6254c26a888485d7180416883df10561f4c413880f0bda057c3c884f105d61714231873d11f603f4269809501da01f45ca851c85d717b40af87910c0213c42c785c505d6025426980fd196a1cf4231c9550c5a1b049f48e8685d70f7c41587d301da0bac65a873d12aa18b465842eb80f203f40a8814b09a63a6c7f386b8850f0b444c883df10561f4c413880f104a20541de89ff0e7a143c07e810b09a60254076807d0296410c0e7894b04821d2a10fca5d034d03362b98a5d1036069c06681cd8a4e0ac43ac40cd834a033410f81cd1251087e04b86e2819b0b8c2f68b1d054a1e4406684d3043e23e41ec870b050e0b840c988f320ca07e4617421f85d60762066c5ed163a1cf436a82a5019a05cc510826f036a24e40ec40578ae6297440d8057034e087c0d282a50daa255405d82870bea0bae1568602850f23e411683d90e16197449b421f843e0a0604b8928843f069c36a89550e7a07641a482eb036a23e410f422b9346073c410421f8492031430140f187b2243206cc50f0691015e2b98a5d034e015c0d2881b0e46025c4da872906c603640e787751e723f3c31f80e11ba207f47b480591fa60a1c68e844f143e3f0206cc81b0c5a025c1b1872902be02ec3c8860101b2134c078856f043e166c28d852901160a040028979015208ac231874a8503134c391808b0c5a1cf439482a5017602cc48681dd093a0dfc1ec927909c223f455d87630d1a17d210fc62d0b1e0a9404b873d0692252c49485271536042c2e640f189a6180440d89b50c5a1ca41de85ed02be03c42278cd3043e101c3d187230502161c4a5421f8f22087ca4e8e3f09ee12da10fc79103ae17ca078c3bd02be1e4407888e70b5a14ba078c8e10e95036604b83630c5a1ca41de85ed0f22430407880d90ade087c38a92250e92219482991f527521a1406e8a2c843f03c430083bd0bda1e4410f897908da16e495791f510ca451c2b345b988da14cc5ae91470ac9087e8b6849723ea14cc44590d281b318b40788097218218041b189b50e520ef42f680bb0f2216e43b1886513823f4495c80d90a7e21b44728047043e4f0c2a98490843f07c410f48e58f2211b48a381230ada19cc23c86d3098121b64bc848108da239206cc0d9111625e409148658c02057c278852d17d617142b381af031a024604883928b7302ec43287490a5a3f2c06c905323ea4ea434285b923aa3f1c7b38fbb089e329a432d2d301ba38f22fac86d018a219202bc1a500ae038c04b81cf0eea0d8c7c04057834e206c05d8a610c02025c4da8a6900ae00145314057812e26d41de85a11036015c1b18ef50bea4b7c86089ff1d8e052c6de806700fe01a410d92c50d2647d22fac0dd1c3d015e2a0881b06c623c478d85f51dea421c84e80830406015c7ba8663089e26a47bc4a69936a16842a0881b027629a41b188f11e3617d4843909d0106080c7ba8663089e3de402d89a894d326d4531c97906c617d62fa88f094c318040b0879107b224949e1813b026a069c04b85ed077a26d41b18a61121a25e411188f50d3a112c31584f70b8a128c36989ff11fa34a2530c3bd0f2208cc95f839324822bd2478c219043625e44784a5f8182030c4334a5d90361eb42b946bb81be395a13dc321156e007a024c3f907aa0d7c0ef8a5d06ee0e1c16d829b034230d47f9867f019609d4372895f07d6342c39090590df2418c355808104320124960804520ea09ec35d4a5d986a0d7c6364a1d857e4242509c233257e024c14c905920b633421b4ca1306d228746ec4a5ba15a42c2507ca0f08ce116c7824a559dd63c8a523c62523b1290e14c8cc3053929067d1870d1f591c267cf87091f4128ee2b987b117e9028605081a68a2708ec289496d92da05440a68d9492db37dc0a78d928cdf19bc8fd43a1874225b200ccf7700323b1a4e3ce231bf2053470347998f3e1e644e34a3986c20c42519c21d04460cf460744559f2a11547c64a319462116c2288fe49463)) (q (ReplayFast.packedGroup 6 0xef44ff874903ae1dc4342924b2442045c36987970e0a015c1eb81610f2206542da8927016e238c2cc807701060da203bc599016e1a1434389a3001e01dc49281ed1d363f1c7b38fbb04fe10cc43341ed866a08441058977047104960eb89a3022e1b4c25287970e0a015c1eb831d012e04940ca85b5124e02dc471859900fa07b41e5923f088a422490b867b1b4e377c6ee86631b76378435086390d7e09fc983887887971e5c38280570582019c1aa835904220e1c587894d0b4225ba0f6c44701060b02092c3bd13fe1d3c08b87490da60f5c2f681610f220f2c0c9812503da023c0438cc083db034412581ec87bb249c28d852f016e111c0418476824b1d3c3a48125093a14721e5c3bd13fe1d3c369806d06b20e1c1e58125296a12743908723277625346488c86879701b403786930d161c8c4a689b5190d075e1de89ff0f2e1c1402b81610f224b8409e860109e22f6c0eb8181093a14fc27084d318b21dbc94d88fc8767023c511430f876a3222159c3ed07e20e4a0d8c47508ba3ef20b7ca2f08b211746e4416d8bc617641d487dd20261e340b792e50b76338a05bc16d016e2db20c0c13d25c2227c45c9416816f1d2c0cd874b0f5e0ecc15989e3016e32cc5d740b7964e1d2c3d780b70566278c1d98baf18e22e8a05bc18106b60f3c3a585db07660acc4f18023079637ac60b80fd012a02dc1158c590bfa1634278830f03620fe40f488c91eba0fa428b8abd287a09f21e5c4530e9506061d9874b0566278c0c080fd1bd6114a0c0c0b707ba2d341e5874b0bb60ecc15989e3202a16342788753175e176460b878d012a1fa409581810e9616342ed85fd03d20fe448943dd8e960f743d88a4a87bb0f7452682b313c60ecc60b80951bd603f46598a291cf6282c1b082c70a9d0ece3a587af07661f94450874b0566278c3d88baf203a4b9439e86b3164e2eb44318abd07ee0fe420243dd8f5e1d2a1d9c7e511421d2c15989e30f5e41145d742ed8e860bb2196d3c927b90ace159819d0e950b3e6a587e885672db40b6c16d09ba2e6a0b6c74b175a05b44f187ab07dd05b63a58bad02da2be415687ab175e2e6c0cc891b149d05b6159816d12222e6a159c74b149e1a341598baf116205b2159c74b05661eac5d642b382da1d2c527819913c6026415881610f221d2c05b85fd05661c1c5c78b27132e2e8c3a992cf121212bc5ed416d957a05b4527832d164e0f1c16794b0865b05b4527822d00460ecc1ee89e302be302c5a6832d175e0e743608c1c865b1d2c41c87ab06590b3e412900b059d0f760b3816d23cd0b3e9a58b9a82db05b455e89e302c211545d682b708c62ebc38582cf07ba2c9c9fc81050bae0f9c5c78827208e203c60443dd93c6118c5d7802307ba208c2e685b9118620b45c74463856e02dc011839b0e9617649fc8b2710462d342dc89eb0eca209c1b98ba288ab1d2c4f187ab175e11542f78d39164d11565c7934d0fba209c6bb81091699100e80588be877f0d74456416d83321d2a05bc3bf13c602dc5b6816d07df2ebc69c8b270bb21cfc55e81c107660fbc07e8853169a16e44528bfd293e1cf435980951bc90fbe2ec839b1112100c359938315f105b63a58ba7077e278c05b8b6d0afe0fbc0b68b270f562eb415b83e70e0e20a43eb80e702b105b61f7839b0e961eac5d682b7132e0f9c5d18827259e1f740b68169171e026484243ef8f222804527839b0e9604140838b2717460edc96787ab0d662eb415b83e7104a209c42b87dd100a4d345c786df157a026495382510b3a167c112854b20da2d3205bc3bf13c62e9c2bf874b016e2c9c08283ef149e04b44e884538f5e2eba1f7c19b0e9502de3a580b70336293a05bc3bf13c62e9c1b0874b0f621ebc5d68baf1cf62af416380b715de4d6457c43bf8e960efc0ce8b6c877f2e9c1df8baf0e9611bc0cc8a4e877f2e9c3a58199149e0f1c0dd949901fa402c4128c5d157a1eac97b832d975a138c5c741fb863e279404c8abe83e325b46ff41d59bde379c2a28df08147028c36c888e83a3114c4ac8454830b0b841df417b856226da038c1ff0ade080419d80710c5a42740fd8185092e05ec2e0838f0e36195c20c8421120a07440a090dd03a9074609a81dd04ea024c05a8199111905ee19d807103e24264196820103fe061424a83ef0ade15642af849702f612dc1fb819f06020d8a0bdc20103fe061424a856f03e20cec038814121ba4264196855f0c5a07d40fd909d02f646bc00b85e1297a2e841ba81d082f731040bd948102f22e84320938283e30cb419d820103fe061424a83ef0ade15642af84970332118c0f88cd30162022c3c341f18ade06140ff8201092e12542af855906760fbc196846300e218b484e81f103f6142c003818b03a21e1a285c33b00e218b40fd856f03fe427409a827507d1118e20d85dd096e2e9444881dc865b0cec10081ff030a12541f7856f0ab2157c24b80710c5a4274196841b096e118c09a81dd04ea094a231c33b03f601c40a090dd07d10fbe0b0916918c50cb6196833b0a1d0cb610081ff030a12542b7833b00e218b40fd909d065a12542ac855f03160fbc1f441d189461aac0e843ef99a605ec8f881dc865b0cec038909b028243740d283ef28be0e4c11681d5a9020fa20c2c1ff0402160c84f833b0a16118c2b781850676) (q (ReplayFast.packedGroup 6 0x42248f78298831f1eb438282811a7228ea0b7c905113a09b20a9d05503be012452140cb87b20afc0ef93d50a3e042406580c903161b5c9ca862306b21a443774147820a041c54a413b878e187a099c7410e862cda027c625238100a638281d7005217fc19a40298266013c25c86d7005202dc1ec813b02de0664a498147256e0e240ca413b83ae013c36991988267075c02784b9096612ec3698029016e05843008131255e16443db41318d9e063c0d9404f805202dc0278131211204ec0cb82c5026601bc4c994928277013c0989089005202dc1ec83cb0bfe04ec0a98195019607643e191570c220e24498415387b2051c03987f70a32287209dc199079504c601480b707b20b0c34e872b03ae04c430385eb0a7202a40a9890d06c605e414a8199204a1ea43db4131809e00a405b869d03ae10fc22081a70bba1644669813b16ba12f424f801f015e077444585ef02620d343b9413b805202dc2c885dd02c204ec24b84cf096215720b7c139079504ee21f860102c217742c8888b19a6125c37784190962156446241338a324cfc845404f805202dc161869d0e561bdc027813b0266064c1fb816e832718042c8818b05cd04ee3008029016e1a7416183d902c2065409d813511fa143c2ee8591091a1064258843d031f1c6ca0441338c02032414a895f03ba09d409882e709f216442b6809720a6098c73c404f858600a405b869d0e5604cc0c7804f0bfe1bdc34e82c307b205840ca81990c22064c8e08697024a30ec25b843d09f64e12027c029016e04cc0c7870505861a7439589a30eea09dc14a804f0362150c2a4861103163bfa0d8c18b0c222662027c04f1f9e3da431c94d31f81063e38280b705861a74395877504ee073c7c08fc11f9e013c07186391d46534c14a8f68826704cc1618029016e1a7439586f70dea063c1b185ef17ba518c2ff819903270f640a38195052a0e24960821c828f47dc0a380ae831f1dd40cd81970f5a0d845ab81cf024226840518ee2826700a405b869d0e0a105c246859300ae1e5c5af403b84e206ca014c1930c22064c099819b07b20d8c3d585ff0586063c065844f031600a40d890b9213e458c52d8685070e0de4468888b286e09d40e3803b043906c61ec856905ce45e42b286f70cf2078ca1b84f905360da426c82748053063c0c9818b033204cc0cd83d906c61eac171816104e60b0c065844f04ee111c1fd87750362085c100820d0e4a1c84570857d058228440e8896f00524f1412281b70fe21bfc45a880b1fd907463ba845701d60b020d8c77507f6113c1b480790712020c8ea81ff007a49140e88a31141e1f9c3ce83270a8e2abc49f82b1153d064e099813902df025c1b1413382660b0c0c780cb089e020c8e2803d0982064c0b7872501d238d422d8e3082df3dd42288f7282670b0c0c7818b026606c4308816e8363032c2278193a1720cba099c2c3089e063c04b870500ae1e5c06581ed047204cc0c98775039e03ac6e84193831e032c161819303da113c04b870500ae1e5c11c81b10ca2062c064816107ba19f438d82e7234a166c2788425096e2e9449788d287bb194404b83d90d2608641738c91219246948328b47049508e606583d902c2481c85c86f322c6296c39586850c4a0e3c25784b50a9a0c8a0f6c44f047242e484f8220836306c4722418f831e113c0f6819b0f5a0b141fd86f3039e1dd4124844f0b3210cc4718fee83db063c22782c307b205840f6836304e6025c2ff8199032a47dc0a380af220a0fa20f6c18f089e0b0c37983d9079617fc0ca887b03d90f2e382833580ae1e5c3db418f8586063a11cd2a51b8a11747d9418f87b24f0c093818f0276113c340844f03da471411c828781c603a46f642399c3e037414341ed8b0204ca0c7c18f06c6075e0cd8138831f0f649e1813b089e1a0404b818f03ae0804390829c83af18441b4418f87b24f0c09d844f010647140ff803d053a1c7c2604139832e143a099cdbd08ba3dd2092c49506d202da08bc4a9094e38ba079c57f12dd01de44687970e0a015c1eb83bd0bda058404b89ff00ee4ae47e880f3138204e426992f7022e049471f81ad0e6625ec1ac81e11ce504963699458822f04e400280111fa20f5c1de81610b6a12c43778195232201bc031897b0eba23d407cc491120202da079c097077a27fc03b92b90f2e1c1402b83d70f2203cc2dd85b5093e045c8ec812509a603e461680ef05b606541ac828b01a1049605488fd0642049208bc07701e6127c3cb870500ae0f5c04b92e1027a034408b8c5b11f9045e1de89ff1fa24ae436987970e0a015c3c884d301f20b6c616828b06b206b426040f989a61b4c59640f38da60ef44ff85ed02c2025c3c880f30c022e8487c88fd16b61d72079c097077a27fc7e892b90f2e1c1402b91d9077a27fc1eb85ed02c21e440c78117032a171487c84fd01e603e426992f707260d641458e72822f16cc08b88fd024b05cc92441178da6499a03bc6d30f2e1c1402b85ed022e01dc09c8133064223f4448407783ae045c1de89ff0e921b4c3cb870500ae05843c881250ee2492c342807703da018c11c8927016e166423b81930a5d08e60eb86d3077a27fc11c81730a6614b4988827f88ee02da11cc5bb0bda134c2588cc90a6d07b60b0819307ba16ec04780d1035e007c46a80fa80ef) (ReplayFast.packedGroup 6 0xac0008f21006636d40a78ee71e360804787867508762114400833f02a23afc34e81db04ee462c79380e700b238440058e6c80a700cc6da8ccb11ee000479081511d7e053c7738f1b00e605c42074051806636d40008f2100a2014c02a8ee71e1e3c7c78d82011e461e0402e417181de00fc0b8801f01120bcc28b902880bb1134795403384ae3c6c019805d09123c8c0008f2104ba0cfc3c08f2a84bb00cc02e8257063a3c6c23e8f1f09123c8c33480011e423b9c67d8845100207fc8d38f0e84af00cc02e847d1e3e0004790825d1d7e053477384891e4619a412b884510023c6c0388f0f00c21e0c3c08f291e56452479381db00b209dc8158e6c84bb3c6c019805d09123c8c0008f210f061e0479491bd1e5502de8de8f2880bb00cc0008f211e3a02dc2418f230c7a1e0c3c08f1b1e523cac90781ff1dce3c3c335805d029a3afc01c8307194a3c942538713089e21cc438887520fe1bfc427840d22ca076c23584ff063a09dc062812102460d8c73681972841095e0158033086a10ec26584c900c239b47938f0f052a42fa05bc00100661ddc78d403380023c8401984591e3d017e2fe8bda8067482c03480011e4219ec79180b723ba3c72015c0010afe3c82000c6111e3600cc19d8f1d0686000478f84811b6a00ac1598f230c7a017c439907f0b2e43ec26f8e11094a13fc1a184811b6a146c77385530b29017e01980011e3e0acc791833b1e3a18f41a1805f1e5615440ec8eeb1e4e1994227405f85663c8c19d8f1d0c7a0d0c333844f0efa1c143898f29215e3c92019c34300023c7c240848480030cec78e82b3086203e4019825700c60acc79186690c7a0d0c040826306ae21cc438907f0dfe165c7088087003e000468e8f2727ce141413b81db1e1d00062cb8e1111ee332c000805f00c21f6487d8ee71e1e3c9425280f5284645bc1dc825d068e0e4c0c8814486af0acc79186690c7a0d0c22784dd09ae018478781ff1e35098e334863d1082210c83f8877089e138c2ca84ff081900ce19d82b3086203e478e83431e4615042c7807f0102098c1ab884120fe165c7088087003e1efc01943578cd210ec21a800109aa13745a5403389f20d0c1598f230cd210c431e8841108641fc43b844f092a1c4c2718f2521f600cc75f80ef0dca15b2131c2b31e4619a431e83431cda20cc91b80971082210c131907f10ee3afc227803309c643ea19dcf1b0686121c6da847905660d5c2c7847f090a087414a83f314660cec1ae8ee702963afc02390d308da1efc2b644859b6a0384736447f8686121c6da82b31e46163c775881b0e564814207c0e71c210d5e1a184871b6a11e478f82b31e46165429585291d7e3ca40a5863b1dce36d402a8f23043a038468e833b1cda0fcc793434386860acc79184751b690d0e1598f2308ce116c78e8f1f22220d5c794877d1e550ace78d82b3042e36d2159c61108fe3c7c22e86950a3a121478e802b00aa206c07084e309ba025c73682b309ae210483f84d9081e190c32384ff1e4a46e479442b391ee332c338866d0cea3cac7938f0f052a0fcc3dc86fb06861ab4159451d88fe3c7c34e845c8a3745dc28e447fa2d63b9c23f84490a3514760a58ebe8a3736d4234814b1e3a469475f4517866e0bca280c373136d122e24585011f7615247e545018a8a1402289c39b0c51142e2fb861489fb0ea41d389b6835b21640d68ca289d71cbc66a41ad8cfe06b2273cf3d16f913867118e070a8a3882002c5fd000a45e2227c44f0d1d1036227840c89bf113c8fc440f889e103a26cc44f221510ee227843a89af113c8934435889e10d221bc44f086d11ae22784ea816f11ac05b44d389be02da25ec4d7016d12ee2c580b6896b139c05b446988d202da233c467016d11ce23980b6892f15ec05b445d88ba02da22dc45b016d116622c80b688a3114405b447588ea02da238c471016d0c260af8308865f0c7c1974193a15a064a24acf5b14a909ee1eb827a871b0e3c1c6446187ae118215ec3d1057912460b3879e88ef17f45124465875628e20ebc5e503ad016602c866e87931c7439c4383a8720f220dbc1b70705118e1be89d888bf06dca4344578c961d1a22ac5d90f19114e36f86c6888f023c5fb443d8e36185a008c01114d900162ed85fd11a213c480a86850a6e42c4002845e88673a34a138e5e8857119405b44278b0a02da212c12501f216442c6842687970f2c3dc44058d5e171203ec07d016d0fbe35b89f28137026c18f8a8287bb49c41b1435991521db487c9095093e2c02123c9cb048e1c221a6c23524ce130c2b3849d191d0c261da830902f9091e38687131f4d07ce2c085a31b79013684f847903ea1a2402681f303f20d341238fe70b020d64a0f4247869a025484f847903ea1a2402681f307ba091c6de43dd81d63ddc0a78ef486d3038c6cf435982e6467c0b884171abe02d21a6c1f50d1201340f9827984f216da19ad41f04f303aca2e4247a13e11e40fa865f0d1201342c08d99066a105c7f381ed048e09e219ad1771fce07b2123c1c1048d0cbe2898ac4864f0ac4a3542c59b52038c6ce42c19cae053473042718b7e16ec2ae855906b108e623d92ac83db1ae44a3814d029e36aa0ebc749227107462e58497016d073e3d18908838f4724506842a836f177c04b41b18b7613e4621801e8327))))) (q (q (q (ReplayFast.packedGroup 6 0x4e401781a103de0bac1fe80a8842b0a1c1f94139827222320dacdb301c603a47348d211c1904e6175870500ae069404b813912520e8c0d0878f07f24bdc4bb8607280203f40da8603044a0d24174815d09c904e609c81a5834a00bc1e5417d82fa20da022cc2d023a011401f89b283cb0684017850e82fb00bc4ab4151805e04e2036c19d00da07bc1fd819702a204b4272415182a20fe40be835f00da01e40cb877b03e505f60758197033a01b40a2899f192905de0f9873504f105460758c9480db01b40a8858f00f905460ce809703de1bac4d083f707f203ac7bf40df80de42ca036c19d012e0fe403e80df02a201e40cb835f00da05f40bb921104320884022929282ef0d7c1fc807902ee04fc19a91432282077c979417d80f2054406f807d033a0fe404b806d03de065c054c10901a501b61af819700da02b406981e5057901b62f583af032e0d7c10a8c5902fa23f4054806d252e30e210ac35f048a01146489293285230e410a424586be484410c415187f205420bbc07907ee07b20a8c2450fee05440b9802b81ce03ac0158e2282a301e4075801281cb03840758e5481bf0fe403c83f701be4dec0b988da81bf0fdc1fc80df02e6054206fc07902ee037c072415180f2054435d941e848b01e41f482ab02e60912151c0790556091607080eb02a2395211dc3691b59087e53781e1003d07be3d78197076507360478087102506e632b893a834f13e44b5418f82ca058c00f4153848a35e4562414b88e611642158dd282533f0c22d8fba8147130c11a84c1212a12741f0896a80ef052c70540518c7e06e2024c0c9054500be03b82ef10aa01dc3d983b100a20b1c05185e500921ea440d835f03de4e542bb80d50642069c47f802f0cf2091a028c0770f66065c094815300a2269c663412987f201da024c0490eb201dc0cb88ab031e206c36e8bb2809301dc0cb88ab074a1acc04c81290fc2201c4ef83f906f6025c11d835f0142073403b81970c060d7c0248286839b0d7c86086030092038c72b40a1813208ec686407780ee07343ac8527012e24a41cb83e7104e1f74050812991560dec09440a189121ee203bc527012e24a43dc80a11442180c15683df104e203c80980770ae6087c4308cbf0772175435982c9056602b43e740778f72425c03b88aa843f22ac4578280834f4a8423040a38146069c3dc40a3834e025c0cb81210146087c208859507ee3b5210fc197043e269c06a83f71db1069e0d387ad034e025c0cb835f06ad069e0d381a5091301dc3db4445993e513c49d44278a46400a202c09108090fce70f80dd1d0d0dee1f988aa85970c9c16542f186f60de41ba821d05e2088220ac5dd11210f4e6c79104848722ec574943515fe29aa10ad131216613120f5c06103d500d656d810916d1002e24486990d36002c2698bc080171a64244881b0ca2193c34d8619097a002c01a920b088a24245e4842700fa0f4a01ac00b0ca21a64244881b0d3600d41218213042a129c6e242439f06116412143d38c223752121c6111f0900d6005869b09121a6425e864d0ca2206c260865301c603ac01a83d31592090c6db91971ce10f4e2448699054a1934328881b0d3612f426080950ca6193c056904713da2f541d48c1723961f943ea88a11e7a41145e48b3f121222f41ae83fb16a204bc1e940359fb611643088fe08017193432886990912206c34d84bd0982194c32786190c6e10ac23484510016038c20a8035092e482c3088fea882b12a490591631b4100d604a84a5006a090c48a8ac90fea02b4823883b13da2f5420a933b1e7512a63088f4680171a6c22884690c9a194434c84890c9e18642548469097a206c905844512122f2425582130c22002a255c4ab167e1d146e744ab88be2f543a08dce895312a410982151b8d12a66e082171ee9129e22e84730c223f5a24bc42b08d218446ef44898d3612d2243c58713ed1216809887f0a0111d623a846908ce372a23acdc508ea3eda240c61103a111fe9af949888f318845b8446b8d52024a048c0910b8900ce0198bec822f12a42558116889b0e6c1cc89b6886b041c085899c881f27d4082840d966a041c4e64147828e26da005c00b1f0a11a46e143f3820a0a021e9c49700fa055a0a9c7ad079e054a1d9c8ef05d70bac40d43578dd6028c09089a11db5094e2c98417126612340e88069010223f400f90f5011e094a1a3c7a317f50d0e1ba91ce867713242658e9e860f178c25f40b7816e015a06cc0d901a60fdc74342ef832e063c45541878c06036427289810ae62a740c387e9202624a443085d50f9d0ace65b87430746218417785c72009098e278838c84bb03dc9cf40a181421ee212bc5db0c3a4052100c0e30402095c2a385491d4d095e6098e6284033aac75885451cd105c604380d10052033a0a7ca4906ea287205bc0970c060aa44db893d12321d0c1e9405d92521d0c2b94059846608b4057405580aa0ac41568a8480ab2aa41548aea80a7176c278917907661712028c81b11d60ad44bf40338ed22d9a015c14f1c0d002e239842b1b7d00060008f21006636d423980331b6a000479081511d7e3c6c0298f1f00163cac3c0877f10de3c8c794884504020fdc4008f0f11ae0c748d3400b80a600cc6da80011e423c6c0a88ebf00163c8c2498783016d002e02880531e3e) (ReplayFast.packedGroup 6 0xbc1dc94bd0a2a17f42f0862b0f2619ca035c02f0bfa426409c4063805e014c01987ab001e078453783b90b1a01ac37593d30a2a048ca5e4053805e00cc00782bb077206640298a4903f207d40fb817680a700bc0078033233a06640ef814503c2025c1dc851500c601b41b1805280db077c0a281e303ee4e0c13084fb05be473407d4063805e1eac031806b83c60aec130938303f225d4125872a80c713ec16f873b1c9e03ea029d1cd03d900ce017800f03c20aec0ef8a6f012e0ee4116819902be0d8c02980630b7616f41c9829114ce13e40194063805e066404b82bb001e077c0f181e114de018c3ba825900da1bf42c68591085a020c035406d805e003c0ef8199012e29bc15d81e103c6018c9d487930eea17f431585e100da159484c814125ee19ca036c00f03be1dd404b82bb00a60d8c0f083b90ac203b43da88cb019a04540fc81d080c700bc1b183b900c6051484c81410bfa52f497b806d0ac603b405487b481db01345ae91b7044502a6017879125ee17f42f08407164219ca036c02f0b1a16448828553085201ae03680f880c700bc01985fd0ace15b42c8808318e9014e017800f03be025c1b181e303c20aec1dc822d033217840af837f07160b841a08053185a1eec10f85150b52284c468808f2112182c0a84053805e0aec53783b9033252f497b851505be1dcc01985fd0ace23442c8806b010601b423a40338066268a007c053012e0d8c03180a901da1a7404b800f0f6903b60178053012e0d8c03180a90576003c1dc822d03320574629829b20321c94076415d805e014c06c8063012e0d8c0f682bb077252f4629858881bf00bc2fe85e102be25ac06f85c4827311b42b340eda39a412a031c0d900c501ae90291c72705018e15d802f01da014c1dc819900c601ac9c1820b02a201a428c406b80c6014c0078097077201ac08a80ad07924f42035c06314de03b44d1805300d604e441a923f0dca03ce10080f2827300bc105806301da014c0cc807f0a320542031c02f14de03b41dc822d03320a7414d8d21070a52f4135820b041e18340178063019e0b9441a90b30bc2057c29085c50a461234274832281db00bc029806b077208b40cc85e102be17f4076803908da15942b380690f76232c15d826b2096009437285c521660a72076c2bb005e0ee4a5e81990bc2348497b85fd00a601ac116815f053a0a64873837f070a232c2e28069188901ae01783b9045a06640a2825d273e0aec2fe80ef21ba52f414e8299070a23ca007c02f00a60ee40cc85e102be1e4449a800f00d617f415d80d9019a09749cf80650b8a03bca5e913121ce0a72066c02f126a01ac15d85fd12f2033450f8835188d0336017897900fe0334a62847d087e03b2066c02f0bfa1e442f0813880d700bc04b83630f5606644d182bb00671dd40a280331e063e0451b82b713c100ce0a2879d0066309c15b8ef4801f0364017806b00a6025c1b18935077206642f0815f02a217f40668c9b14de0aec10c815d02fa15ac27886790ee647d40eb90510b620504007845282fb00bc2fe83b9228e52f4134895525a62e720aec02f0bfa069c0f69179024505464d181450eea122a066c02f0bfa1e442f0815f019a19142b594c513f6003c852406b805e014c04b83630f5601ac8db80a880d7014c04b836300d619ec054406b80d6014c04b893501b2041453782bb06c603b427681f281db00bc3c885e10bfa11040768139964219cc55c4105890200ba076c02f0bfa1e442f0815f0db613c40eb92c30b8a008425081ae81530aec110406b805e014c04b8363126a1eac03580a910d211d2054c06b06c619ec23a406b805e0ee43228c7b038d014e01780a90e1e0f540af822d118e24d41dc897b27aa29bc28f82bb192e01ac0298b210c8a2ae4308802100c601bc33b80cc80a700bc3878a6f0a3e4f5449a82bb07721eac3c8815f045a0f544bd8053032645c41aa8139020a0ee40764139841a19dc2d240ed80c603b46434105877215e4106820b01db00bc07c82dd038d01ae01783b900d60a0c1f58ab907ea11da06cc611005d0336249827e816f0a6c0ec82988153025c08486070f6902864ca802e80a700bc2fe858d00a5025e0ce802e80db002c34f405d8b0e143202bc12118b1012e10e9087024900be0f28097014201744a480a90e8606940368057076600bc1e8804b07f2077c1af80cd1efe038c05b405d83ca069403680a100ae0ecc124802f07a2012c04b83f9018601740ef835f019a02dc7bf40cd9b16220481240b79d42373c0748d211c7502a605083b30ae5015e05084e513360924061815d05d61c1402b87970f1e012c04b81a5069201743ac8929262e143c1cf87e90fda01b440787c10fa64a1411e823f01d902860a881a4805f012c04b81a507f202a405b80cd01b200bc0cb88ab0bb20a040828d110fbe204409c83f7014104e6176891881b302dc0d283f901b10336175870500ae0c7401783b302f902de054804b034a0bac38280cd005e065c1bd80b6815305fc0698a5f034a0fe41fb860301520aa474340a98eb2012e0d28139005e068417583cf07f202a41af804b015a09141f4404b82720bac0d283f9005e068467080a9009607bc04b8186848b181497b8977280207dc1c3834f17f231ba025c3cf075a4f54116804b0dee25ec2f440a9834a)) (q (ReplayFast.packedGroup 6 0xcae5c2847916f90ca652c898f16e10bee0cf911f0dde0e820e6cf991d9e053477c403d807a0732128c5c10b8616ec25b948100862472112cb43025629120edd3c306fe0e0493c921d0343020403f801e82ab2ac45678997136d040605a94930332068401f90c109e2028417d876b087e0e4a05fc4dd179901ee26e89f08007064c1de8a650b0e0e640018095035e03f4073813a80071e440af83bd032a0ac41f388290f8e161c5eb80030d66259c39e87130f15000e2118a6505620f9c41487d7104e203c4028825102a161c4b9839925020944584822506e2261c5978c0b16aa04ac459832b0652055c0aa80bf0ece076c03d81010005117653589111799116e23e804c8347066c0d143d184820db4a58434d81da22442618b01069a1dbc84a40a982c6098436886c501510bbe177824883d71e940f5433b89e2064c00b80ef026e3c5c0d4846313f5009e0138130866700cc19d83d11f7d02461998090837b18fc0de445980662dd222ace230f0638aa0dcd1c7037209ba229c4cd006500fe01f94a5015d114656c82b1170510f60e8804d02491006200872c886713d412241cd81b20732216cf991f5a1dfc7d7442b9f1e132c7474429805e4042176c3e7204220c2175c2ed05d510960768021093a224a20ac0dd1c51104e2bf89a2858f048c0b240418982010416340238e36106401142bd82fa0af460f94b1104a402c52c934b00650af60bb8b708297123c0a540c5857a0312162c01301d201da072c0e5058910461b0807486f712f4019407380e604920c0c62b27c905b661b843d0dcd00ce0bb8b77030205dc0c9837b02fa05845ec89f11a721764597873f159605b45db8951116e0f0c5f186b316aa00cc411416d832603640bb818106f605f44f88bd90bb21cfc5658d39165e49cc5e6816d0bde209c1f583e686f7268c5bb8bd908de29920c0c0d9032605dc208841303020dec0cf815f097601f42118415073a2f62211c3c714c9105601183e30c3e20a407e87d720d600121bdc37b08210606208837b01b205f409c841309e210440c9818117b22ec44f88b5508aa2de2209c193082605f45ec8bcd24e627c2209c19317b210445e6891f14c910460bb8b7686f7064c5ec812301b205dc1ce841114ca0f1c40f9435104e2f3480984f1040227c41bd859d0baa225460e8bb7024e2d54774917d0eda1dbc0b98ce686f721849b0837b165d10460be89f124e634e42ec8bcd165e1cfc1008bcf1596209c5db83e7116e0a941f586b3120a2302207cb47004110361568b12863f103418f809913cd103618f8ac285c313dc1704407822a41ea14fca1d053e4afc1bc83f3816606ba1f5cbdf16ed07a60ce81e887c3296435e8a14840b068410243df80fe04921e8c4cd1d310f2e237943514d50f26557893e87672e9421743b1816a07ec02a89c6875f270c4dc89bb0c9226fa1d6ca7d0bf62f621d1c5d90baa27a20f8c2f3024107561f481f108fa03a407181d483e30fa423e84e101ba10ca079c3e908fa03ca03bc96d03e201dc6cd40c594a2031450c439f81da130a1cbcb17286909fe669827f01610e4e38d8164837b06f4862844e86f71cf410c4195832a2f5c2718195176d0dce0b3817f056705740cf419589aa0aca0c3c187032905ae277810702d6174c2884369886a29aa03ac097024101a60348d8700ea2572085c40d05c6042c2074357833a07420dfd26320ee06fa1a4c6a70dd10d0620c84c08007000c3ff431da49a5384926885b06a90c069898a1485df13c4a3f42ed8e1a1c647c442eb9f0e1c447f142bf82ee418a0f4c1a1032e07a20e6c2bf0399052e0a582eb1baa11446ec42eb88ba11a47eb42e9988a0922170c0210496108a16fc1a10b761aac209856485bb1c6438b8ff482a709bc0a942c7815e02d4045823c857f11c422c842b1fb10af606180c115f50aee164804c856713745e0416581da059482442878caa4202141c4f10489088e12b885f03f10136110804d04450a0623d916c84ff02d404487d0839b07347eb845b1fbd073622884671fd100be0e6802e834f069c01740a3814600ba134c415005d099e4e9802e84bf121401741ad835a00ba12bd4c5005d094e129802e849325ac017424590b200ba02fc05f005d08fe12b802e839f073c0174005800a00ba11ed1fd005d087e212802e843318bc017420d84ce00ba100c373005d07e6468802e83cb0c0401741e38ad600ba0ecc909005d071e80a802e835f52f401741a5902600ba0d0c5fd005d06762c6802e8337164c01741998b2200ba0cbc5db005d064e3d5802e830f17fc017417d833200ba0bbc7b1005d05763d7802e82a3066c01741398c1e00ba091c60d005d04562f0802e81f3177c01740ed8bba00ba066c02f1602069a054c25f0ea101b62648fa080c7260c01740538f2a1e4487e4033857e2412007c02f001e178453781df03c200cc30380530bfa018c9d4862b0f2601b4054858d0ce6048a054c02f001e07840ef81990066014c03193a900da426427b81e323ea0aec537896b015215e4091804d121102a6017800f03be00cc029806327521e4c31585fd0c0e1784339406d805e1e4c31585fd0c0e0ee42f094bd0ce61452031c02f00a617f40198607001e07840ef8a6f07720664031806b297a145427c856300da078c15d8261120a23cc866909e80db) (q (ReplayFast.packedGroup 6 0x50484c83632902079205ec12306f6015403f8081005205f40bb8d8902720ee403880bd091615e407b80f5026e0e341ed826d080a1c7c078894f08fa35a205ec05500e200a41bd817d01b21a7410580b1091a158460890ca8163048c09c802906f6020403f8025015216ec0e0820b00e20ee40bb8d8901b211f48e8941d0162471c202833b069502c6091802902ee36240568bf9174a0692038c12306f601fc040802901b204e40c98071004a07040e280a90b7642548aa93690b76036415380b1015a11d2058c12302720dec34e82310162005c339929f0d561caa058c3b90a2a16a40d740a982462e84533407182460ee41bd807f0102036409c848b0af2005c27c81a7071a10fc136929f01510156091802901b204e41bd869d098a04940e88441009a01541dc80710122122c10e804b067a0cc431a8c6122fa115c0548319035d02460918029077201c41bd869d01b204940e8804d088205dc6c481c303ea197c1ee8c61067206c42b3407182460dec34e80d9024a074402681771b1204e42ac8071043a4ee41ee8025066e0244580405582460dec34e80d9024a0744026802902fa05dc6c4813900aa1564038821d004a324411b85c50962088202ac0d902ee0c1400991cd07d100a609181771b1203641bd869d033e4b8402a8cd3005204940e8804d06c6067402580250606070411b84b70ab205dc56080128053048c1bd8177033e036434e805519a6362409c819304fa00a405a80b12792022c05e83d905e2067430482730b8a1ad42ad8322817b048c02a80d906f61a7466980290162022c13e847d02ee067c01992e11b1204e404484f103c6171405e894f1281022621793a5088900a61bd807f04fa11f40bb819f01b21a7402a8cd300664b840c98029082e12e439582e9017a4ffc778818d026a07748cf80632866110c044818505c60c8c105830506f61a74000832d006210ac1bd8705037a19a43358f60865b03641bd869d1da63b243c08eca860b05dc560427d86f605dc0cf869d00aa4b8409c84ab04fa00a401384b3093a1c0c395427d82460dec34e80d900aa334c0bb8d89027202d4058822f011603c42e284f70896294c1bd869d01b2123402a8cd30162022c0bb8d89027202d4078855d033e4b840c9832d06c60a0c0dcc6eb064503c61bd87930896241202ac12302ee067c970813906f603c4040807f00aa06c40dc8475071a40ec1b182148373048c1bd8177033e03c403f808100aa06c406c819308fa158c2b28135088609f40dc903b023a06a2078d2e101b205dc1bd869d024a0744026836301e208dc10e807105e2012a11bc3050606071c8e3419d81b20f64178890d00e24782078c12306f61a7406c81d1098a05dc6c484a906ee008c20c803b00421cac13480f127fd01560918177033e4b846c480d90272064c1bd808109c201540ce847d082e069438f84af026250dc1998363041608dc05c82ee846f5124a2080931219069606c837b0d3a1cac1cf80bd23a10676091805506ee0dec0bb819f25c213841c1808100fe036425584c1034a1c0c84e86b30b76127c48681dd003e0dfc2b380fb23ea03f4709819d1d06121c44482370553064c0bb8b84846f064c289809901d2265c566419d832606744448b14833b064c0bb83ae80ab13841bd8177033e00cc04d92e101b2064c34e84e50e56229c47687731116068411b80930b764254250800d033a049c02a409b832605dc55784fd089a276a02ac32701b20dec34e805505520cbc1d0405586f61a740bb80d90326026c1d083af0ff6015211bc12302ee362406c813906f61a741c3838106f20e3c11b8187080a00842ac865709191396091837b01024b840bb8d8901b204e405e888b03421394049838706f208dc1c0838f080a1c0c2788619085e12aa272c0d906f612848e8843f0e0513861bd808102ee067c1ec890d04660a640ff821489bf1e4446644d99cf24f4a18cca1b0632434a178c123135d08861bd869d04420bc418183611ca5135ea328dc28087048c02184b70161134e164832e804f048c11e86b3004d0dde24e86c3073d01161bb804482a713040a941858b7a0612088c2c9022106a60cb81a8814703b4051419d832e1492002c19d00090936040824c8897066460140a787aa029a111c19d044505ae2ba816a84e316f413843098586112a0e5c0ed1125002e00581ca8503066414040cd802e033208ac115061108e60cc8238898b06648b644c383322ce200ec19b003912fe34e8f188957066495744a98d3a4b2a15fc00b057d01261ec8048894f057451d4497833614f2249c98906f5123e0cd893289170b244bb448983363ba2242c19725b11206076900888f700cc564447980662c1223bc03313d9109e3988426850706741414257833a095a23ac6d709810a9e0cb8534830b16fc0c2424d83360932138c5ab04e1089e153822688e750d452b40a783be0ed4603835d05aa029c6258b0088e321744918a6a88df399c756814d1cb10b061608e9a88d307f400d446780662f5a22ac6df124d108e1e394992016209462e878515b10ef680081e50dd50c9e26a8ac485970b2c1938ae68743115471243938a6a083427a8b4e863f1c9c026431587560c520dac9a3184e0fe43ba81451df603ac0da41fb863e13f478681fa86e3133486542e18b760b82187c115061d) (ReplayFast.packedGroup 6 0xa412991030c0e16ec24c80550e3e1bb4019817d01b2064c0bb805d068601840e8848d098201e404081a10862473403582e30aaa03ec093856100e2511c39e8031011602442ce83ad147a22945224091811629ac26888490fae161c0ab408b8bf6060a018c033018629ac071837b0d3a0004018808b0122141c7c340318b0e03641bd87051d923d8c018866b037901c61bd869d01b207441058070812303641bd869d01c63e52045c37b0d3a038c765407181b20dec34e90cb01b20dec34e80e321c901ae1bd869d01b20744040819302ee0d8c375821b03a60964191406182ee0dec34e92330836106418781d327a101761bd869d04a6440c2e0819302ee0a4c146831b06c61bac02e92330429017614682930e3e03641bd869d03a213040fb81a102f219849e7824a80ab003401480d906f61a74395829d00aa07440ff805d0c82085202ec00d053a0dec34e80d900521cac02a81d103ee07fc040848d03c224940be81771b1204e40c9802700ba47340bc8283053e0dfc1c283110aba06e202ec12306f61a7406c805503a20204951892502fa064c263814f03420c3c47684f90ee601ac2034055824624940bb8d890272195c38d803b00aa171427884f7085e4814184804706ea06ba02ac1930c820d2406b800e801b00cc038837b0d3a018425580550dda1cac014817d0272064c0458283001a009c476918100ba024c04883b50dc21dcc059409386f61a7406c848d02ee362409c8705193a3abc7528eb51cb6157475c80c68123064c0bb86cb0b5e24440a48090801b0184045828300e20dec34e80d903a2020425580550dda1cac014817d032605dc32081af03ca0e54375942901b6003405886cb0b5e2444048c98d137a2a32045c07106f61a7406c806103a20204255826500aa1bb4395802902fa04e40bb91cd0116009c06d849f061e50a2045c12302ee00a40be91cd00e20dec34e80d900c2074404080550dda1cac6c481390116076404882e508da4a7c2e284cd187a03a463f409180c200a41bd869d00aa1bb43958071011607640bb817d239a036424684ab04ca362409c8193021e0c9404886590152024c1c793010aba0d741c18243016705dc56080d906f61a74746927f1d1d02c674a80e91be902a6038837b0d3a036403084ab04ca0154376872b005205f400680f506ba3a72048c6e9069211aa045c19311da460432a898a80e3048c1bd869d01b201840e88081091a12ac13280550dda1cac0148139097e1b1403880f10ce615842bc820b06e1018609180550dda0dec34e872b0cae00a40be86b3011602f403081771b1204e40c980a90076024423e80b10b8a13c490283e88163195c320929f069208bc2f3409182460154376837b0d3a1cac32b802902fa1acc04580bd02ee362401d8061043e24ec0e3809104ae078c8fa80b122b102a609180550dda0dec34e872b0cae00a40be86b3011602f403081771b1203640c9843f17fe02a42dd91d10c820ecc0f281a881530dec34e84c500fe036421f8bff00aa1bb43958657005205f4359808b017a04e405480b2817b0dec38d894f087e3232045c19302ee0dec45d8ae9162e0e741f188270486404c20b891701890186091837b0d3a0154376872b0cae00a40be81771b1204e48e6804702ea01840458091085e12bc098843f08a602ce0bb8ac109923a2a048c1230cae05dc6c4813903260dec20b84f11819022e091837b0d3a1cac32b8139097e09ac131842e80c30dec34e80550dda1cac014806101620242030c04701b20dec34e8c5f28520c0c0594055805203641bd869d00aa01fc05e80610416022c64880dd03ca317c059c0b31d390376091802502ee362409c82511742171447e84f1238d02ce1bd817d01b205dc34e80dc81170154030820b017a0dec03f8081005205f406c81770d3a022c05980dda39a317c06e914c816703640c9817706f61a7414180c300ba282437582f9061650ac872408b86f612ac014817d02ee02cc8e6808a816703dc381861b0d561ab40e98093061d022e091837b0d3a036424684ab02ee362409c8e9f05821c0c2ac92d080c3048c05e837b00aa0204014817d01b204e40c981770d3a018421f847d01b606148e680b30506022c0c6872b2302017464c855908dd06360918185017a00a402a837b00c210fc23e817702fa47341418d890272064c9ff87030c364b443ab855900ba2b0406c8e5f1d1a053472a405d81b205dc06187e3141201720c2c123005201541bd8061087e02f40be8139030a1c0c3ca86ab0d5a2e8404981a0830b05dc07b841501862822006c193117623b406c81770b760d24006848501861f8c50485870e823e6a07bcdf301d23a4a07ac0d90282096484a40db82460dec03f808102ee362406c81390d3a009c24f849d0e061cac0d9864106b20c3c20f4061824602f41bd805500fe0204014854101b21a74382848d01ea159412b8569034e16ec27b808911fa072c331867f0d0e3d3406d8ccf00c210ec421887709963acc31f844e81b73aa47c980db1c8103d6091837b0d3a0364246807f010205dc6c4813901ea105c20c80f7026e2c048ac835911fa09a4212871f194103de091837b00fe02040be80d9032605dc34e814104ba26ac00b856304362dbc1c8836281eb0dec34e80d9091a01fc040817d02ee02240f1915926ea)))) (q (q (ReplayFast.packedGroup 6 0x74402684a9004610641b1803b084a1cac134823527fe0b6414b883f003e0bcc07d400d8012002c02e800702e20ddc3fb80d902ee0dec34e84bf08ea1a0c1748d7b07ba0aea004c00700161fdc019805d02ee362406c813903260dec34e8009001a00a49f380d325e23084043808d02fa0224048811f004a03c481d855d06c606e2012c17701b20cbc4e384d505950036091800b0012001c3fb803300ba036409c817706f61a74006871f0dee1bd414a82e900c2024412c81d10ace02042de84f90d62067c17b85c900aa0724150820b00610036003800b0fee05dc6c480d906f61a74395808f087e00340e8831f0122195c902836305160a4438d82f3058900361bd808f087e1a74395800b0012001c0c9808108fa00348a088ed23021dcc012806b00e203641bd869d01163d9421683a11f163c4c7d1408b86f61a7404580e91c95022e06c878101d2391a038cfb101d23942035c0d906f61a74035807111ba3e72038c0d906f61a743bf877d1f2901ae06c837b0d3a01ac3bf877d01d2390a035c0e900a703641bd869d1c9a1e0c724403181b20dec34e8322804b0dec06c869d03fe0c8a006c12302ee362409c826101e25022004c37b0d3a2c1c12d872a800f00c40058009001a00a4003808700d6079c045801700ba42fc069808902fa009427b855700a60cbc1308c5104de07d43d040538012002c014800700620034043806b03ce022c04480250aae13dc00b80d302fa047c85f80d900ee07fc6b180711bf50096091800b001200a400b8031000e034c0be811f217e0034043806b03ce022c0bb8d8901b204e42e2856707160df43c980251a660cf41888071065e37ea018c123001600240068029000e021c03581e7011605dc6c4813906f61a7427880310b8a03c40ec883d00a61caa045c12302ee362406c813906b2072a035c00b0012034c0058009005202340438017000e00340bb8d8901b204e40c9837b0d3a05f40c58191180e047403585bd09e213dc375808b00e202242ae835519ba02440e8820b04d60cbc7028e010efa380a048ccab06f5022606c837b0d3a12340448124811f03641bd869d091a1114092408b86f61a7413481cb0e3e18ca038c1770f32002c0148017000e047404380d903260dec4e4810b058a406c0448147089609bc105811680d7048c0be800b001200a400b80070322062c603811d010e00340bb8d8901b204e40c9837b0b8a15942b38793041234cc21f8763047e072c0fd83b1185630fc2848c6880530174068400d80ba023c0684009801601740ef8029011e0024006801e8013048c01485c10b7612640ef83d5001602ec02e80d9032605dc1bd869d0012033462c8137086210fc07e8567180e00cc85984470eda05f425281b3093a0084090872b068213fc376828f012a30b41ca807109a21674045862102d20cac5a087df0a262044035408b832605dc4ee8a050312273a038c17706f6211c42687dd101e20bc0b489dd07a2273a035c36d048100a609181df07aa002c02e80d90272064c1bd869d0052005c00480cd18b22e8421f80fd071e009438d80cf053633fc10e817d0e3e009c078866128461cf40d58a93136d00a609181df07aa002c02e81771b12036409c837b0d3a003400f8275010e08cc019819f05361c7c37b80610b9209a401481d1091a0154012820b0b8a15742ac929480ab048c0bb8d890272064c1bd869d0cc2086c1de84f10b8a06ac19340298016021c134803306f61a7401891c704360d7426a8177033e00cc56282bd01221022006c0d906f61a74003808103a2432410e400b824601740bb8d8901b204e41bd869d001a002c01483d503be169c1c3838f046617145d0827117fe007a014c123001a249402a871f00160184014817d00ba036409c817706f61a7412c806b03a2009c04080710282299c00f8233098e47344a2837b0d3a03640e88033032605dc04581ff05320f0426a8ac5012229ac23983fe812305dc4888b708117036416080e3003101c6091837b0d3a036403581d1010204e4005800d124a009c02a871f00c20964014817d00ba005c27c8ba10ace0df4482909907e501ae006892500aa1c7c005806106f61064091800d124a015438f800b00c2196c1bd842100620964014805d01b205dc34e91c700d6005c27c83910ac60d8c22d406b801a249400580550e3e01841bd8421005205f402e80d902ee08140a0801f08fa131c8e682a3055608ec0a680e480c3048c0bb8d8902720b844624031824605dc6c4813906f6107427888c48017048c00680550dea00a40be805d01b204e40bb837b0d3a16ec2e08061001600c42518673000e050407a856700d611f4217804d035a04641b1406b824603642dd800b00ba00a40be800d00aa1bd42e08139006219cc0a0856701ea13ac38f90e700c210c424c80330dda05dc0ec806b02a601c42fd80c30f921fe2038c58714d501ae1bd869d01b2074410582148017048c2e085bb001a015437a871f005205dc6c480d90272064c1bd869d014e0f540ef85a706860e1c119840504a61bac454824b0832198400581d104162c0418e4061824617042dd800d005203641bd869d091a47442b28061014e147c648915880c3048c2e0800d00aa1bd4492802902fa017406c8139006219cc102405d81b20dec34e844107bd00c61bd869d001a) (ReplayFast.packedGroup 6 0xdec34e843c804f0dec34e82c903823014040807f172615e2012c00700120e7400089a3262600940be8a3508e2009c15e85d52036218450a88a1001e20bc62b402782fa002400380d906f61a742498253091e105c50a8a2703a2089c03f86b311fa1d32012c009000e00a4012802d078a50d40138009000e04cc3fe89f6804b00044d180290afe002400380d9032605dc161802702661bac0908f9b1f923b7c1588363004a051a013c00101b204e40c9802706f500a600089a3005e00b42bf8028805f00241d18007073a0f141f18827202621840038b2b1242273a016c009138a34e456f40298052002400381931656273c4a884db0786042458d4029824600241d18177033e001c00089a3032634e40c4862713d203f43af901b019626da004c0070002268c0c98009168215fc4918a7d02fa28140148bc30bae248439f8779006a2c52014c19306f600044d180091682001c4918a7d02fa28140868be901b204e4013c69d082e074402783928013001c00089a301b2064c0bb802702ce00240cf857f005a0d740148adb0562265c7bb800b17d100b600089a306f6064c2bf800702ee009c0b3819f00120e6c06c877516d2220c09786311e162fa40c591f7092e002c0d082aa8053048c16a835d24c200041bd82c91a06214c25f86d70c0a109c910890502ca1182013c0070002268c0c98a0502fa29f40dd83c70b9e4c4c07e87eb06ce2ed44298817186100260038193073600243ee882726c6225c58a8bc316d2175c084873f15b50026003839b02ce064c4b84007832605dc5c28009059200044d180d906f61a7401386d70c0a001c0be8493077202b497b8ce907fa044423a914701e5001e00482c906f6009c252800704ee00044d180d9032605dc34e8029038200b41d483bf009601e43e2832a805b05dc4ee402982ee277401380d9032605dc1bd86210d9612449954027804e002416480d902ee0dec34e89dd16e234e445b8b230d66070413f935a804f002400382770002268c0bb817d077229145b883cd215617543f487eb10a2404c40b87c710c22c8c01380fd023209545be40278012070400089a302ee214c1688b42801305dc5588001134615fc00380d9032605dc1bd869d001205f45c28a45074e4a3485580c1025a2dc43f490131e7a2df420b848f03a2123466c81a1005e3992003c17715e6001c00089a302ee15fc55882c3000203640bb837b0d3a1c1401287750f3a3e747fc82b9101a1fcc01382e3038201447ab402780021dd406c817706c63f2a012c123045a0b0c00080d9032605dc1bd869d07aa077c0849365016e181c246819f082e048406540078066001c0be800981b2064c0bb837b13ba2e1493987cb0655001e0bb8007148a05dc0cf80011346064c0bb837b0d3a2e1499a83a709aa1fa45b8901304a6139a003c17715e500060c9817700020b24161800700660024013817d0052285c57883cd231213543f48ae72026009479e8aea805300040038177004e05f400480330592291455880290bf60b3c9984029804e00240038001059205dc559802516f9009e004800700020b2406c819302ee0dec01389dd15624a34939832a804f0024019800700020b0c0bb89bb09aa49cc573800b15d5002615480078002001c164800902fa026c16182a503260f9c41387dd162a0f144b8800b0d4500260038001054a064c019898f14f9001e00082c9054a05dc1f38827202600cc003819f00120094194898f07c2245a012c0010e4e01741bd848f11bd002601982a50586263c004400780021c9c161805d02fa001c005802525c246ec1348028800f05f40008007054a0f9c41587d305860b2405a8027004a4b8405d93e725e2047c19780d9251601da013c001054a0f9c41382c90402097c4f4400780020a941f388270592049c003817d03164b84012820104be002c4f4402582ee0b0c1c182c9054a0034a1a8155103a00b45ac400d8bb217444fb400b8e4e0b2406c837b0d3a249c988849f19a602ba003c001054a0f9c412900b0e4e0b0c0bb837b0d3a067c58b80331362001c004800b124e123c20b8357093e0682005c2c907c100261cb8a6a800f05dc0cf8001054a0f9c413901306f6443417689170e7a29ac10c8e13057a28aa000c00b000e1fdc091800902fa00042788007001603641bd8257128a133c06f4009824600042788007001605dc6c4837b033e062c12b8945087e133c8fa8773061a384c31593e88003001c005805d01b204e40bb837b0fee00240b8800d004a01e4000843f08fa009c01784c1085242540d086b3036605f439b927901fa00c401d888913b900ee0c9817713b62dec2c383c88063064c0188a0515b62fa41588996806322244ea802d8c9227da000c12306f600940408079001a002c02e8007001205c43fb8033017603640c981770d3a0ba40d382e70ad21cac00f8663286e1a1c046800112ca086c018819f022a07941e0802c806305f4064811f01b205dc560801880030dec04087f7006602ec06c817706c6082c171803101a605f408f8ac10002271a018c20b02ee0d8c03c80330092431c1e09449005b03f40c98177005a29ac53e9435148900b60bb8f53025608944888aa280030dec34e8705000200b40de806d1f1d0096091800d00160174003800902e21fdc0bb8d8901b20dec34e84c5024a)) (q (ReplayFast.packedGroup 6 0x1426e802b09ae161c00f8ac70132365a011c029001600340078d8902ce0acc0cc879100620f640118187050a009c0f68121008e0edc6d140278052002c0188167001a0acc1ec8023030e021c49582850502003c6c481990f221f340f8841b0832103c05840238016003400284dd0052003c0b382b30332062c09a8023042600946e480e11d3500962c38bcc803f0adc15a8aa8801f009401d400d896a0012005c005096a00a436f90470f22059c0cc82b31b120024006800f09822fec240823d014a02ac0ee9095049208e43978441036e1dcc02b800a801f36240cc841b003e029403b84f9034100361dd80090566066436f90470f22003c20d801f00ee51fc006401f814609a40ee400d8832106c0cc80a500ee077427c84f7050207b400683390ee5003e15981990dbe411c3c884c10902052c64981d1014a02ac22080b3036e099c00f8121168e1d72002c06b000a009c025800f00b9009e002805d132e27e43b281270786009c1148050802b02a44cb400f8d9a1d92002c029002a012c002806b001e011401685d70e7e135423d40458076025405487068077105c0cd84f2801f00540b3819f001e0f5c002819b007600b420b86df178a11545fd849f048a0c8408e81870e1e4f9a01dc3bb02ce067c3c880150096003c1eb8d89000a01ac2eb892127f2017c152822d0e161c3c4b4851f192e25ec0b780450d4a09d41fa824c802b003c0b3819f000a01ac01484df002a00b42eb89210e7e017c116803a802b1d4c22f86a90336105c461886b060e0164739400f80a201ac00780730059003e002806b0736105c0289363104e20a43ee87d70f8e003c4d186c90051003e984878901fa1cf41064005897a119a000c17f000a059c000819e800f09e489881f28003003c00084d5005a001c25e8000800f003c00284a7000e49cc02e400f89ba0002002c0050002137401a4005812e000426e809b001e000406185fb00d6001417e8935004d003e00084dd00d6244401d40058002018403584032695000e06c8ede8003032c04b80010f2e00a2000c0c500060574000800513462ddc15b847e8003000400289a30bf205fc00a400188ce000405d8005134617e43c889f116ee003c15b89ad16a9000600289a300022a9a002cb19000a2b2c49a809a802b116404488e908f1001658c8467159605fc5bb8c1107d622cc5aa80d901362e5c05684b50dbe106420d834c800703040628015018e02ec00184b508ed000e00a80c700fa12ec3c8817f02be03341cc8809105204ec3eb80fd02ae049c0028002819b005406384b508b100564d1801516ed031e0638b76819702ec4f840c7818e05fc159817f0007000c22e40c782fe026c20b8f17039e473426040c58052030605d815d012e27ba054c0a9056e0ad455840bb86e602ec5ec846713fa2eda05ec2ff0a06120205dc7db08ce057425a8bd924e62f640038bcc816f070423240b593ae0264553404781da048429880470c26008424e8481011e447a023c199087e011c26140b38ab20b1c0ee404799ae011c177404989420122039c3c312a1008e03981d1024a131420d855900460b1c00f407380ca01ca000c001084502c6000812305f502a60008450814f00040b6409f80020b7a04dc0010329024e00083ee81230004378408f82462e82046c00111b1022e09186ee8113000444c408780020a2203bc123096d01c6091856680db000482c406b80022e0a030c00117e9017e0008b1280bb00045f3405580021be2029c0010dcd01460008b66809f000453c404d800229ea025c001167d012609185c48077000456c40358002280a019c001134900c600082cc805f000406a402d80022f02014c0010f69003e0af800e804f000415b840c801f208c00740259e2e05cc080401d8c32193c8e0400d8156029400f81dd2691002e00f8443010e09a2004c4170f22384c2618cc500bd001e0cd86208003001c012800d0012009c00e82b1001600044d180d91d850026006817d004a001c004839d0002268c06c835d26261dd40a28a3d025e15fca30401d801a05f40038009073a000418089a2801b0074014800d02f6001a006c029003a0034003800901b20dec31082b114fe0022014c37b000200a43ba802d003a00340058009000e268c06c81771f3a1d7c2ec86210e7e0552014c02d003a05dc0cf800b004a03641ae82d500522b047bb402d8002104a014c37b0052020493080010d3a077c13d82331259007600580250012001c00089a301b215fc00e83bf06ba4d947bb82ad1389007600089a30afe001c01281c1001600241ce80d90eea00741f188271052472c3eb87e713aa3e7409780eb229500760bb8d89078209cc1c1400d816a0cbc01280090002268c06c837b0d3a15fc7198e4306ba1dd4724875f10fa1df4991400b804a03641bd869d0592007400584d3016a00bc39e914d06ba00b2005c01d05860b241528009000e05dc005800d0062055439f849a8063001c004839d054a0f9441387dd003a002c00682c902ee26140aa92a713ed007639382c305920a94012800700120e7400089a306f605f458b83e5104a402c2e78a2707960b4c08c801c805f0b0c16482a50012001c1d1903d06de126c57e83c5013e2a3a016c17705860e0c000877505920a9400480070746134c05a903d293e1f9c029402981b2) (q (ReplayFast.packedGroup 6 0xc009800703e62e440378256800f00141fc83f70016001a001c00507f20fdc005815d001e000c2bf83fb000e04fc2208256800700141f683f907ee0364006800b00020aaca1e91310006135a007c00507da0fe41fb80d9001a002c00084bb00fa0aac26b943d226100360058005012e0fdc1fc8011000f0004003400380020aac89880e701d6388a000c0030002005c03a80048007001404b800506c20eac000800f0006066400b8081002a057497580b928fe0b5c0d3801b00e2340c189843f16ba026c3b9808d00810006000800f00060664005801714d601fc002801502ba025c00e800d07560c543708361062e256c1bf82d921360704103820f03ee006419182b5055e414c14d8a0680070004005801714d6161c002801502ba007c01085af00060004002800b002a007c0108097002e0da2010c3ab0dc2004a00fc0050016025c00b801518de007c09083ab0036004a00fc0170822001200bc015001e005c10684170135005e007807f002a002c00b8c6f01de42640ec88a9083a11f401081e2802f003c0cd819700fe02040c78005002a002c04b83ed07f20fdc1f8801f003604741c9801705b6105c8df8353069e088c4d181d5121e438200fc0130446076200dc2d50236006a00ec001000a025c0058a6b0b0e00540ae85af086a3b7a00ac001003e003c011801d0e5e002c0028361002a009c3aa80970042005c08982d7092e45cc05b805300490086278819700fe02040c781a10052008438d8048805310fc3b7814104ad009e00280970002007400a90810cba001400f800b001e008c14388a304b208ac30d943700aa29ac2c380810332003405c846905e9007e002815d000a025c0008023001e0664002801d003e189439784f10102009c122877306be0f3c483818100aa17c40058761110e0d3c0fe82470066013c69c804a804700740118015148d009e0ae91528047000400780230336001400e8775079e1cbc005815d05aa1d541ad84390036050c637801702c613d42198497012e02dc23180a70086009604e80931c6d008e002801d0eea1cbc00f80230872006a011c005003a007c1d587750e5e002c1a28c6f067e057498d401d801600140118013079e0074012814318de0b6c1af835103ee08ac00f4025803a001400580230026356400f401d800a002c0118013004a3564007819b079e0fdc0ae835327be107400e4025801e002c0a18c6f09ea122404d4023801e002c002802309e2078c0fc808116ba0a0c04b83f707da3ff40778b4f110e0d445808755095a0b1c04d40238016001401181ef0565008e0008023001629ac2c3800f0332001437580250ad201c424187310eae025c1fc806d0caa0bd40064025800200141d5800b14d6161c007819900ca097484d909900c6025c1b08465016e120c006931b040e439404682dc8047001400a86eb1ab2242c09b809725d607dc115401f82ba1baa007c00507f2003a00ac15d0009003e0058005001e07a4009800b001e07a41e984bb000a0d7c034801506aa036415f8128802b019c101803d0105004e0da8001185229c2007c005012e00140ae8001001629ac25a800d8002002c0199273009d002e0a880058012001403d8034801300040be804d09ba2992002c0050026002c014800d013600244d1857f001e01e43c288290fae056407e80bf0336105c24483470a75003e04d8005002a003c006800b034602fa00ac015001e003400489a30052007c011904703461cf42008b7c804700142718b70803f026c00a879b02c200244d18029003e041c08691a108021f843ef873d100e1f5c9848ab101522c8c5a183b708be0d741eb82d50d660d9200fc00d001e068c5be40158736003c04d8015003e0254082800d0012268c205841702d62df200fc029208e1cf436f800d07360dac00489a302b600ec1cf8b7d0932174c083850b16ed00561d2839b1561003e00680090052059c04d800f0336028401d84170cf6422c0eb80bd2925003e002800f0027001426e8b76801f02fc005c2b7132d002604d854100521e440028167001600340cc82b31b12003c0048013006208440fe808104ee005405984dd004a3d9c0f58fba802b0f64040807f03fa08440cc82f101160e2414280c9034e222c13d843f08fa1dcc26087a7279d004e014800d1b12003c004819900160014009801f004600546c4800902ce0acc0cc84a50f2203e4040808b011e069c04f843f08fa112426087a30c26136409082e301521d6c520809905d615c40df820b092900560028167158200bc9f392eb138e073404c809109ba0052011c01f002600a40068d89001e00240b382b30332002c00282f1158200bc0ed803905de11243ad84dd013202d400ac015158d007e0098029001a3624007800902ce0acc0cc800b0f22001401f8037071202bc17882c7158200bc27b8019003e085c1234013805200346c48009000a1374009401f8c26481426140138052059c00682b3027a04d40c5800f25d6004c10a83630342082c90e82690f465102009c02902ce00341598135001e4bac002800b004e062c0cc85410f2200dc01281dd01663a347c68ec9010a016c21b8107020603fc42089630f79003e006802902ce0acc0cc800b000a003c26e80230026062c01282aa8027001426e802702ce007c01f8012804f0adc15a8aa6803f) (ReplayFast.packedGroup 1 0x283f70006000400283f901b207b419a81f302a23cb2001c0090006093c0034003800a0fe41fb800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35428 : (runProg 6 (evenMask 217) (s35428,get4 s35428 0) p35428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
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
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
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
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z7835,(R u1 Z3 1)⟩,⟨(R u84 Z1024 84),(R (R Z5186 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),Z6911,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3827,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1169,Z5421,Z1169,Z1169⟩,⟨Z1853,(R Z6125 u28 28),Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z7095,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4390 u103 103),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1346,(R Z5560 u103 103),Z1346,Z1346⟩,⟨Z2144,Z6432,Z2144,Z2144⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7348 u28 28),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4671 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2254 60),Z6664,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3060 60),(R Z7641 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1040 84),Z5230,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1754,Z5996,Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6973,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z3879,Z281,Z281⟩,⟨Z1199,Z5449,Z1199,Z1199⟩,⟨(R u109 Z1917 109),Z6178,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),(R Z7125 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4467 u63 63) u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1375,Z5606,Z1375,Z1375⟩,⟨Z2171,Z6474,Z2171,Z2171⟩,⟨(R u128 Z2871 128),Z7505,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5066,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),Z5772,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2300 45),Z6734,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3183,Z7674,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z5259,Z1107,Z1107⟩,⟨Z1800,Z6046,Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z7005,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4186 u63 63) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u84 Z1232 84),Z5477,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1973 u104 104),Z6272,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2762,(R Z7204 u28 28),Z2762,Z2762⟩⟩,⟨⟨(R Z559 u76 76),(R Z4558 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1400,(R (R Z5652 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2189,(R Z6528 u28 28),Z2189,Z2189⟩,⟨(R u60 Z2958 60),Z7526,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u84 Z920 84),Z5109,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1553,(R (R Z5813 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z6820,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,(R Z7703 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1134,(R Z5288 u103 103),Z1134,Z1134⟩,⟨Z1827,Z6080,Z1827,Z1827⟩,⟨Z2574,(R Z7057 u28 28),Z2574,Z2574⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4314,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1304,Z5526,Z1304,Z1304⟩,⟨(R u40 (R u8 Z2045 8) 40),Z6382,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2781,Z7285,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4619 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1450 84),Z5700,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2235,Z6580,Z2235,Z2235⟩,⟨(R Z2998 u124 124),Z7569,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u84 Z968 84),Z5152,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5843,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2359 109),Z6865,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,Z7749,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1028 84),Z5211,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5968,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6921 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1184,Z5426,Z1184,Z1184⟩,⟨Z1860,Z6132,Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z7108,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z474 12),Z4406,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1350,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1350,Z1350⟩,⟨Z2152,Z6444,Z2152,Z2152⟩,⟨(R u40 Z2843 40),Z7364,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z750,(R (R Z4707 u63 63) u127 127),Z750,Z750⟩,⟨(R u93 Z1494 93),Z5756,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6683,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7648,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1051 29),Z5237,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1760,Z6008,Z1760,Z1760⟩,⟨(R u113 Z2514 113),Z6978,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z291,Z4134,Z291,Z291⟩,⟨(R u8 Z1204 8),Z5457,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u40 Z1937 40),Z6188,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2714 113),Z7141,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4511 u63 63) u127 127),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1381 u28 28),Z5618,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2176,Z6482,Z2176,Z2176⟩,⟨(R u128 Z2884 128),Z7509,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5072 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z5782 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2313 109),Z6752,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,Z7679,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨(R Z1814 u103 103),Z6056,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),Z7020,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z340,Z4196,Z340,Z340⟩,⟨(R u84 Z1240 84),(R Z5484 u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 Z1983 40),Z6352,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2769,Z7231,Z2769,Z2769⟩⟩,⟨⟨(R Z563 u76 76),Z4568,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1404,Z5667,Z1404,Z1404⟩,⟨Z2209,Z6544,Z2209,Z2209⟩,⟨Z2978,Z7533,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z924 84),Z5118,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1564 29),(R Z5819 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),(R Z6832 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R Z7715 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z5296,Z1140,Z1140⟩,⟨(R u40 Z1831 40),Z6092,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2578 49),Z7066,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4330,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R Z1328 u28 28),(R Z5534 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u40 (R u8 Z2050 8) 40),Z6392,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2785,(R Z7309 u28 28),Z2785,Z2785⟩⟩,⟨⟨(R Z692 u16 16),(R Z4627 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2239,Z6588,Z2239,Z2239⟩,⟨(R u60 Z3009 60),(R Z7586 u28 28),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z5164 u63 63) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5852 u63 63) u127 127),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2363 109),Z6887,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3462,Z7776,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1032 84),Z5218,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1735,Z5980,Z1735,Z1735⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6947,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1191,Z5433,Z1191,Z1191⟩,⟨(R Z1867 u104 104),Z6146,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2660,Z7113,Z2660,Z2660⟩⟩,⟨⟨Z492,Z4426,Z492,Z492⟩,⟨Z1354,(R (R Z5580 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2158,Z6454,Z2158,Z2158⟩,⟨(R u40 Z2850 40),(R Z7490 u28 28),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4719 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1498 93),(R Z5761 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2273,Z6713,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7655,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z5242,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z6016,Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z6983 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4150,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u8 Z1215 8),(R (R Z5463 u63 63) u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1957,Z6242,Z1957,Z1957⟩,⟨Z2731,Z7156,Z2731,Z2731⟩⟩,⟨⟨Z531,Z4527,Z531,Z531⟩,⟨Z1388,Z5632,Z1388,Z1388⟩,⟨Z2180,(R Z6496 u28 28),Z2180,Z2180⟩,⟨(R u113 Z2927 113),(R Z7515 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5093,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5790 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2317 109),Z6772,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3310 128),Z7685,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1119,(R Z5277 u103 103),Z1119,Z1119⟩,⟨(R u40 Z1819 40),(R Z6060 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2551 113),Z7034,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4210,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2003,(R Z6360 u28 28),Z2003,Z2003⟩,⟨Z2773,Z7235,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4586 u63 63) u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1408,(R Z5683 u103 103),Z1408,Z1408⟩,⟨Z2223,Z6552,Z2223,Z2223⟩,⟨Z2990,Z7537,Z2990,Z2990⟩⟩,⟨⟨Z929,Z5128,Z929,Z929⟩,⟨(R u93 Z1581 93),(R Z5828 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),(R Z6837 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3393,(R Z7725 u28 28),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1145,(R (R Z5302 u63 63) u127 127),Z1145,Z1145⟩,⟨(R u40 Z1835 40),Z6114,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2589 49),Z7085,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4340 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5540,Z1335,Z1335⟩,⟨(R u109 Z2110 109),(R Z6408 u28 28),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,Z7318,Z2797,Z2797⟩⟩,⟨⟨Z696,(R Z4642 u103 103),Z696,Z696⟩,⟨(R u29 Z1477 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,Z6632,Z2243,Z2243⟩,⟨(R (R Z3046 u124 124) u127 127),Z7625,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z988,(R (R (R Z5171 u63 63) u103 103) u127 127),Z988,Z988⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5865 u63 63) u127 127),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2383 45),Z6894,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,Z7785,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1036 84),Z5226,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1750,(R Z5988 u28 28),Z1750,Z1750⟩,⟨(R u113 Z2506 113),Z6956,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3875,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1195,Z5441,Z1195,Z1195⟩,⟨Z1871,Z6154,Z1871,Z1871⟩,⟨(R u84 Z2667 84),(R Z7119 u28 28),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z504,Z4442,Z504,Z504⟩,⟨Z1358,Z5592,Z1358,Z1358⟩,⟨Z2164,Z6466,Z2164,Z2164⟩,⟨(R u40 Z2859 40),Z7499,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4732 u63 63) u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1502 29),(R Z5766 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6720 u28 28),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3179 u64 64),Z7669,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,Z5253,Z1091,Z1091⟩,⟨Z1788,Z6024,Z1788,Z1788⟩,⟨(R u49 Z2523 49),(R Z6988 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z299 u72 72),Z4163,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1223 u20 20),Z5469,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1969,(R Z6251 u28 28),Z1969,Z1969⟩,⟨Z2749,Z7168,Z2749,Z2749⟩⟩,⟨⟨Z555,(R (R Z4550 u63 63) u127 127),Z555,Z555⟩,⟨Z1393,(R (R Z5642 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2185,(R Z6514 u28 28),Z2185,Z2185⟩,⟨(R u113 Z2939 113),(R Z7520 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z905 u20 20),Z5103,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1534 93),Z5797,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2321 109),Z6806,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),(R Z7692 u28 28),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R (R Z5284 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u40 Z1823 40),Z6068,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2555 113),Z7049,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4236,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1287 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2038 40),Z6368,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2777,(R Z7244 u28 28),Z2777,Z2777⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4596,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1412,(R (R Z5692 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2230,Z6564,Z2230,Z2230⟩,⟨(R Z2994 u124 124),Z7552,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z958 u20 20),Z5141,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1593 93),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2339 45),Z6849,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3439,Z7735,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨Z1154,Z5308,Z1154,Z1154⟩,⟨Z1846,Z6120,Z1846,Z1846⟩,⟨(R u113 Z2603 113),Z7090,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4362,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1342,(R (R Z5550 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z6424,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7339,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z711 80),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1486 93),Z5733,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2249 12),Z6648,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7637 u28 28),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1019 84),Z5179,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5910 u28 28),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2395 45),Z6905,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,Z7821,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3527,Z7844,(R u1 Z18 1)⟩,⟨(R u84 Z1025 84),(R (R Z5189 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5960,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6914,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3830,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1172,Z5422,Z1172,Z1172⟩,⟨Z1854,(R Z6127 u28 28),Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z7100,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4392 u103 103),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1347,(R Z5561 u103 103),Z1347,Z1347⟩,⟨Z2145,Z6434,Z2145,Z2145⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7351 u28 28),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4676,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u12 Z2255 12),Z6676,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z3066 60),Z7643,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u84 Z1041 84),Z5231,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1755,Z6002,Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6975,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z282,Z3881,Z282,Z282⟩,⟨Z1200,(R (R Z5453 u63 63) u127 127),Z1200,Z1200⟩,⟨(R Z1920 u103 103),Z6180,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2694 49),(R Z7126 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4482 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1377,(R (R Z5607 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2172,Z6476,Z2172,Z2172⟩,⟨(R u128 Z2875 128),Z7506,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5067,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5773 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2301 45),Z6736,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3195 128),Z7675,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z5260 u103 103),Z1108,Z1108⟩,⟨Z1811,Z6048,Z1811,Z1811⟩,⟨(R u49 Z2528 49),Z7016,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4187 u63 63) u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u84 Z1234 84),Z5479,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z1974 u104 104),Z6278,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2763,Z7206,Z2763,Z2763⟩⟩,⟨⟨(R Z560 u76 76),(R Z4560 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1401,(R (R Z5662 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2197,Z6534,Z2197,Z2197⟩,⟨(R u60 Z2959 60),Z7528,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u84 Z921 84),Z5113,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1554 29),(R (R Z5816 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z6822,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,(R Z7712 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,(R Z5290 u103 103),Z1137,Z1137⟩,⟨Z1828,Z6082,Z1828,Z1828⟩,⟨Z2575,Z7059,Z2575,Z2575⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4316,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1307,Z5527,Z1307,Z1307⟩,⟨(R u40 (R u8 Z2046 8) 40),Z6384,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2782,Z7290,Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4621 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5701 u63 63) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2236,Z6582,Z2236,Z2236⟩,⟨Z2999,Z7571,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z5156 u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5845,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2360 109),Z6867,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,Z7755,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1029 84),Z5212,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R u128 Z2467 128),Z6925,(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,Z5427,Z1186,Z1186⟩,⟨Z1864,Z6134,Z1864,Z1864⟩,⟨Z2626,Z7109,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z475 12),Z4414,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1351,(R (R Z5571 u63 63) u127 127),Z1351,Z1351⟩,⟨Z2154,(R Z6450 u28 28),Z2154,Z2154⟩,⟨Z2844,Z7381,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4708 u63 63) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1495 93),Z5757,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6692,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7649,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),Z5238,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1761,Z6010,Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z6979,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z4138,Z292,Z292⟩,⟨Z1205,Z5459,Z1205,Z1205⟩,⟨(R u40 Z1940 40),(R Z6192 u28 28),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2719 113),Z7143,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4512 u63 63) u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1383 u28 28),(R (R Z5624 u63 63) u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2177,Z6484,Z2177,Z2177⟩,⟨(R Z2889 u104 104),Z7510,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5088,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5784,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2314 109),(R Z6753 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3304 128),Z7680,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨Z87,Z3684,Z87,Z87⟩,⟨Z1116,Z5273,Z1116,Z1116⟩,⟨Z1815,(R Z6057 u28 28),Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z7024,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z343,Z4198,Z343,Z343⟩,⟨Z1242,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1242,Z1242⟩,⟨(R u40 Z1984 40),Z6354,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2770,Z7232,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z567 12),Z4572,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1405,Z5670,Z1405,Z1405⟩,⟨Z2212,Z6546,Z2212,Z2212⟩,⟨Z2979,Z7534,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z925 84),Z5122,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1565 29),(R Z5821 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2332 45),(R Z6833 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3337,(R Z7716 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1142,(R (R Z5297 u63 63) u127 127),Z1142,Z1142⟩,⟨Z1832,Z6096,Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z7082,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4334,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R Z1329 u28 28),Z5535,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u40 Z2051 40),Z6396,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2786,Z7310,Z2786,Z2786⟩⟩,⟨⟨(R Z693 u16 16),(R Z4628 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1472 29),Z5712,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2240,Z6592,Z2240,Z2240⟩,⟨(R Z3025 u63 63),Z7598,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z979,(R Z5166 u103 103),Z979,Z979⟩,⟨(R u80 Z1638 80),(R (R Z5856 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2364 109),Z6889,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3463,Z7777,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1033 84),Z5220,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1736,Z5982,Z1736,Z1736⟩,⟨(R u49 Z2490 49),(R Z6948 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1192,Z5434,Z1192,Z1192⟩,⟨Z1868,Z6148,Z1868,Z1868⟩,⟨(R u84 Z2661 84),Z7114,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z495,Z4434,Z495,Z495⟩,⟨Z1355,(R (R Z5583 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2159,Z6456,Z2159,Z2159⟩,⟨(R u40 Z2852 40),Z7492,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4720 u63 63) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1499 93),(R Z5762 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2279,Z6714,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7656,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z5245,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,Z6018,Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R Z6985 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4154,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1216,Z5464,Z1216,Z1216⟩,⟨Z1960,Z6246,Z1960,Z1960⟩,⟨Z2734,Z7159,Z2734,Z2734⟩⟩,⟨⟨Z550,Z4531,Z550,Z550⟩,⟨Z1389,Z5633,Z1389,Z1389⟩,⟨Z2182,(R Z6500 u28 28),Z2182,Z2182⟩,⟨(R u113 Z2928 113),(R Z7516 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5097,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5791 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2318 109),Z6777,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7688 u28 28),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1120,Z5279,Z1120,Z1120⟩,⟨Z1820,Z6062,Z1820,Z1820⟩,⟨(R u113 Z2552 113),Z7039,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4218,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1261 29),Z5499,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u40 Z2032 40),Z6362,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2774,Z7236,Z2774,Z2774⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4587 u63 63) u127 127),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1409,(R Z5685 u103 103),Z1409,Z1409⟩,⟨Z2224,Z6554,Z2224,Z2224⟩,⟨Z2991,Z7546,Z2991,Z2991⟩⟩,⟨⟨Z934,Z5132,Z934,Z934⟩,⟨(R u93 Z1582 93),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2336 45),Z6839,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3395,(R Z7728 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,Z5303,Z1146,Z1146⟩,⟨(R u40 Z1836 40),Z6115,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2590 49),Z7086,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4342,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,(R (R Z5541 u63 63) u127 127),Z1336,Z1336⟩,⟨(R u109 Z2115 109),Z6410,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2809 u63 63),Z7325,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4645 u63 63) u103 103) u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1483 29),(R Z5727 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2245 60),Z6636,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7633 u28 28),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1016 84),Z5173,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u80 Z1649 80),(R (R Z5868 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2384 45),Z6897,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3489,Z7789,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1037 84),(R Z5227 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1751,Z5990,Z1751,Z1751⟩,⟨(R u113 Z2507 113),Z6959,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3876,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1196,(R (R Z5442 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u45 Z1873 45),Z6156,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2670 84),(R Z7121 u28 28),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z505,Z4452,Z505,Z505⟩,⟨Z1359,(R (R Z5597 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2165,Z6468,Z2165,Z2165⟩,⟨(R Z2862 u64 64),(R Z7501 u28 28),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u80 Z813 80),Z5058,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6724,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3180 u64 64),Z7670,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5254,Z1095,Z1095⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨(R u49 Z2524 49),(R Z6989 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,Z4172,Z300,Z300⟩,⟨(R u84 Z1228 84),Z5471,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1970,(R Z6252 u28 28),Z1970,Z1970⟩,⟨Z2750,Z7176,Z2750,Z2750⟩⟩,⟨⟨Z556,(R (R Z4551 u63 63) u127 127),Z556,Z556⟩,⟨Z1394,Z5645,Z1394,Z1394⟩,⟨Z2186,(R Z6516 u28 28),Z2186,Z2186⟩,⟨Z2942,Z7522,Z2942,Z2942⟩⟩,⟨⟨(R Z906 u20 20),Z5104,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1535 93),(R (R Z5806 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2322 109),Z6811,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R Z3316 u124 124) 128),(R Z7698 u28 28),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1128,(R Z5285 u103 103),Z1128,Z1128⟩,⟨(R u40 Z1824 40),Z6074,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2556 113),Z7050,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4246,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1292 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 (R u8 Z2039 8) 40),Z6374,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2778,(R Z7245 u28 28),Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4598,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,Z5693,Z1440,Z1440⟩,⟨Z2231,Z6574,Z2231,Z2231⟩,⟨(R Z2995 u124 124),Z7553,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z959 u20 20),Z5146,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1604 u127 127),Z5838,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2356 109),Z6850,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,Z7736,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3813,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1155,(R (R Z5309 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1847,Z6122,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7091,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,(R (R Z4366 u63 63) u127 127),Z455,Z455⟩,⟨Z1343,(R Z5551 u103 103),Z1343,Z1343⟩,⟨(R u109 Z2128 109),Z6426,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2835 u127 127),Z7341,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u80 Z712 80),Z4656,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1487 93),Z5736,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2250 60),Z6654,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3051 u127 127),(R Z7638 u28 28),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z5182 u63 63) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5938,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2397 45),(R Z6906 u28 28),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3500,Z7823,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3528,Z7846,(R u65 Z19 65)⟩,⟨(R u84 Z1026 84),(R (R Z5192 u63 63) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5962,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6915,Z2435,Z2435⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1177,Z5424,Z1177,Z1177⟩,⟨Z1858,(R Z6128 u28 28),Z1858,Z1858⟩,⟨(R u113 Z2615 113),Z7103,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4402,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1348,(R Z5562 u103 103),Z1348,Z1348⟩,⟨Z2150,Z6436,Z2150,Z2150⟩,⟨Z2840,Z7353,Z2840,Z2840⟩⟩,⟨⟨(R Z747 u16 16),Z4686,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2257 12),Z6680,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7645,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,Z5233,Z1042,Z1042⟩,⟨Z1756,Z6004,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6976,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z283,Z4130,Z283,Z283⟩,⟨Z1201,Z5455,Z1201,Z1201⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z7134,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z511 u76 76),Z4496,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1378,Z5612,Z1378,Z1378⟩,⟨Z2174,Z6478,Z2174,Z2174⟩,⟨(R u128 Z2877 128),Z7507,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5069,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),Z5774,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2302 45),(R Z6737 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u128 Z3198 128),Z7676,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R (R Z5267 u63 63) u127 127),Z1111,Z1111⟩,⟨(R Z1812 u103 103),Z6052,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),Z7017,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4188 u63 63) u127 127),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1236,(R (R Z5480 u63 63) u127 127),Z1236,Z1236⟩,⟨Z1975,Z6284,Z1975,Z1975⟩,⟨Z2764,Z7212,Z2764,Z2764⟩⟩,⟨⟨(R Z561 u76 76),Z4564,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1402,Z5663,Z1402,Z1402⟩,⟨Z2198,Z6536,Z2198,Z2198⟩,⟨(R u60 Z2962 60),Z7529,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z5114 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1555 29),(R Z5817 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),(R Z6829 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,(R Z7713 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1138,Z1138⟩,⟨(R u40 Z1829 40),Z6084,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2576 49),Z7061,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z365 8),Z4322,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1316,(R (R Z5531 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u40 (R u8 Z2048 8) 40),Z6388,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2783,Z7307,Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4623 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),Z5703,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2237,Z6584,Z2237,Z2237⟩,⟨(R u60 Z3003 60),Z7575,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u84 Z970 84),Z5158,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5846 u63 63) u127 127),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),Z6876,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3458,Z7757,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1030 84),Z5213,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1733,Z5976,Z1733,Z1733⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6930,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,Z5429,Z1187,Z1187⟩,⟨(R Z1865 u104 104),Z6136,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2628,Z7111,Z2628,Z2628⟩⟩,⟨⟨Z478,(R (R Z4418 u63 63) u127 127),Z478,Z478⟩,⟨Z1352,Z5573,Z1352,Z1352⟩,⟨Z2156,(R Z6451 u28 28),Z2156,Z2156⟩,⟨(R u40 Z2846 40),Z7390,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u80 Z756 80),Z4714,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1496 93),Z5759,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2269,Z6696,Z2269,Z2269⟩,⟨Z3105,Z7653,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z5239 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z6012,Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z6980,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z293,Z4142,Z293,Z293⟩,⟨(R u8 Z1209 8),Z5460,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1943,Z6194,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z7154,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4518,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1384 u28 28),(R Z5626 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2178,Z6486,Z2178,Z2178⟩,⟨(R u49 Z2908 49),(R Z7512 u28 28),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5089,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5785 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),Z6767,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3305 128),Z7682,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z88,Z88⟩,⟨Z1117,Z5275,Z1117,Z1117⟩,⟨(R Z1817 u103 103),(R Z6058 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),Z7025,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4202,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1251 u72 72),Z5492,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u40 Z1987 40),Z6356,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2771,Z7233,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z569 12),Z4575,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1406,(R (R Z5671 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2217,Z6548,Z2217,Z2217⟩,⟨Z2982,Z7535,Z2982,Z2982⟩⟩,⟨⟨Z926,Z5125,Z926,Z926⟩,⟨(R u29 Z1567 29),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2333 45),(R Z6834 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,(R Z7720 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1143,Z5298,Z1143,Z1143⟩,⟨Z1833,Z6106,Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z7083,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4336,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1330 u28 28),Z5537,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨Z2787,Z7311,Z2787,Z2787⟩⟩,⟨⟨(R Z694 u16 16),(R Z4632 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5716 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z6596,Z2241,Z2241⟩,⟨Z3041,Z7614,Z3041,Z3041⟩⟩,⟨⟨Z980,(R Z5168 u103 103),Z980,Z980⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5859 u63 63) u127 127),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2365 109),(R Z6890 u28 28),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3464,Z7778,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1034 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1737,Z5984,Z1737,Z1737⟩,⟨(R u49 Z2495 49),Z6950,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1193,Z5436,Z1193,Z1193⟩,⟨(R Z1869 u104 104),Z6150,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2664 84),Z7115,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z502,Z4436,Z502,Z502⟩,⟨Z1356,(R (R Z5586 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2160,Z6458,Z2160,Z2160⟩,⟨Z2853,Z7494,Z2853,Z2853⟩⟩,⟨⟨Z776,(R (R Z4730 u63 63) u127 127),Z776,Z776⟩,⟨Z1500,(R Z5763 u103 103),Z1500,Z1500⟩,⟨(R (R Z2291 u76 76) u124 124),Z6715,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7667,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1786,Z6020,Z1786,Z1786⟩,⟨(R u113 Z2521 113),(R Z6986 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4156,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u8 Z1217 8),(R Z5465 u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1967,Z6248,Z1967,Z1967⟩,⟨Z2743,Z7160,Z2743,Z2743⟩⟩,⟨⟨Z551,Z4538,Z551,Z551⟩,⟨Z1390,Z5636,Z1390,Z1390⟩,⟨Z2183,(R Z6508 u28 28),Z2183,Z2183⟩,⟨(R u113 Z2933 113),(R Z7517 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z883,Z5098,Z883,Z883⟩,⟨(R u93 Z1532 93),(R Z5792 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2319 109),Z6794,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),(R Z7690 u28 28),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1121,Z5281,Z1121,Z1121⟩,⟨Z1821,Z6064,Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z7041,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4227,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),Z5501,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 (R u8 Z2034 8) 40),Z6364,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2775,(R Z7241 u28 28),Z2775,Z2775⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4588 u63 63) u127 127),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1410,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1410,Z1410⟩,⟨Z2225,Z6556,Z2225,Z2225⟩,⟨Z2992,Z7547,Z2992,Z2992⟩⟩,⟨⟨Z936,(R (R Z5137 u63 63) u127 127),Z936,Z936⟩,⟨(R u93 Z1590 93),(R Z5833 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),Z6841,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3433,(R Z7730 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,Z5305,Z1147,Z1147⟩,⟨(R u40 Z1837 40),Z6116,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2591 49),Z7088,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4346,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1337,(R Z5543 u103 103),Z1337,Z1337⟩,⟨(R u109 Z2116 109),Z6412,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,(R Z7332 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1484 93),(R Z5728 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2246 12),Z6640,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7634 u28 28),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1017 84),Z5176,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u128 Z1650 128),(R (R Z5871 u63 63) u127 127),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2386 45),Z6898,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,Z7818,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1038 84),Z5228,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1752,Z5992,Z1752,Z1752⟩,⟨(R u113 Z2508 113),(R Z6960 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3877,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1197,Z5444,Z1197,Z1197⟩,⟨(R u109 Z1905 109),Z6160,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2673 84),(R Z7122 u28 28),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z506 u76 76),Z4462,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1360,Z5601,Z1360,Z1360⟩,⟨Z2166,Z6470,Z2166,Z2166⟩,⟨Z2867,Z7502,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z819 80),Z5060,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1504 29),Z5768,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2297 45),Z6731,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3181 u64 64),Z7671,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R (R Z5257 u63 63) u127 127),Z1096,Z1096⟩,⟨Z1791,Z6032,Z1791,Z1791⟩,⟨(R u49 Z2525 49),(R Z6990 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z302 8),Z4174,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1229,(R (R Z5472 u63 63) u127 127),Z1229,Z1229⟩,⟨(R Z1971 u104 104),Z6258,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2754,(R Z7177 u28 28),Z2754,Z2754⟩⟩,⟨⟨Z557,Z4554,Z557,Z557⟩,⟨Z1395,(R (R Z5646 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2187,(R Z6520 u28 28),Z2187,Z2187⟩,⟨Z2946,Z7524,Z2946,Z2946⟩⟩,⟨⟨(R Z907 u20 20),Z5106,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1536 93),Z5807,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2323 109),(R Z6818 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R Z7699 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1131,(R Z5286 u103 103),Z1131,Z1131⟩,⟨(R u40 Z1825 40),Z6076,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2557 113),Z7054,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (R Z4250 u63 63) u127 127),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u93 Z1293 93),Z5516,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 (R u8 Z2040 8) 40),Z6376,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2779,Z7254,Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4604,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1441 84),(R (R Z5697 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2232,Z6576,Z2232,Z2232⟩,⟨(R Z2996 u124 124),Z7559,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5147 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1606,Z5839,Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z6863,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,Z7739,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3818,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1158,(R (R Z5312 u63 63) u127 127),Z1158,Z1158⟩,⟨Z1848,Z6123,Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z7092,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z4378,Z459,Z459⟩,⟨Z1344,(R (R Z5558 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2133,Z6428,Z2133,Z2133⟩,⟨(R Z2836 u103 103),(R Z7344 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z722,Z4666,Z722,Z722⟩,⟨(R u93 Z1488 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2251 12),Z6656,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3054 60),(R Z7639 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u84 Z1021 84),Z5183,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5954,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),Z6907,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3503,Z7825,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1027 84),Z5208,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5966,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u40 Z2440 40),Z6920,(R u40 Z2440 40),(R u40 Z2440 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,Z5425,Z1181,Z1181⟩,⟨Z1859,Z6130,Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R Z7107 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4404,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1349,(R Z5564 u103 103),Z1349,Z1349⟩,⟨Z2151,Z6440,Z2151,Z2151⟩,⟨Z2841,Z7356,Z2841,Z2841⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4706 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5753 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6681,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7646,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1759,Z6006,Z1759,Z1759⟩,⟨(R u113 Z2513 113),Z6977,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z290,Z4132,Z290,Z290⟩,⟨Z1203,(R Z5456 u103 103),Z1203,Z1203⟩,⟨(R u40 Z1936 40),Z6186,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2713 113),Z7138,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,(R (R Z4510 u63 63) u127 127),Z512,Z512⟩,⟨Z1380,(R (R Z5616 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2175,Z6480,Z2175,Z2175⟩,⟨(R u128 Z2881 128),Z7508,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5071,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5778 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),Z6741,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3199 128),Z7678,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R Z5269 u103 103),Z1112,Z1112⟩,⟨(R Z1813 u103 103),Z6054,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z7019,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z320,Z4194,Z320,Z320⟩,⟨(R u84 Z1238 84),(R Z5481 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z1976 u104 104),Z6286,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2768,(R Z7227 u28 28),Z2768,Z2768⟩⟩,⟨⟨(R Z562 u76 76),Z4566,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1403,Z5665,Z1403,Z1403⟩,⟨Z2199,Z6542,Z2199,Z2199⟩,⟨Z2965,Z7532,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z923 84),Z5116,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1556 29),(R Z5818 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,(R Z6830 u28 28),Z2329,Z2329⟩,⟨Z3333,(R Z7714 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,Z5292,Z1139,Z1139⟩,⟨(R u40 Z1830 40),Z6088,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2577 49),Z7064,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4326,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1327,Z5533,Z1327,Z1327⟩,⟨(R u40 (R u8 Z2049 8) 40),Z6390,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2784,Z7308,Z2784,Z2784⟩⟩,⟨⟨Z671,(R Z4624 u103 103),Z671,Z671⟩,⟨(R u29 Z1469 29),(R (R Z5704 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2238,Z6586,Z2238,Z2238⟩,⟨(R u60 Z3008 60),(R Z7581 u28 28),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u84 Z971 84),Z5163,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5849 u63 63) u127 127),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2362 109),Z6885,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3460,Z7761,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1031 84),Z5217,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1734,Z5978,Z1734,Z1734⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6946,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3864,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,(R (R Z5430 u63 63) u127 127),Z1190,Z1190⟩,⟨(R Z1866 u104 104),Z6144,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2651 u20 20),Z7112,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z491,(R (R Z4420 u63 63) u127 127),Z491,Z491⟩,⟨Z1353,(R (R Z5576 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2157,(R Z6452 u28 28),Z2157,Z2157⟩,⟨Z2847,Z7489,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4718 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1497 93),(R (R Z5760 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2270,Z6704,Z2270,Z2270⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7654,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z5240,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z6014,Z1763,Z1763⟩,⟨(R u113 Z2517 113),(R Z6982 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4146,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1211 8),Z5462,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1956,Z6200,Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z7155,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4524 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1385 u28 28),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2179,Z6488,Z2179,Z2179⟩,⟨(R u113 Z2921 113),(R Z7513 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5092,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5788 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2316 109),(R Z6768 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3306 128),Z7683,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1118,(R (R Z5276 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1818,(R Z6059 u28 28),Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z7029,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4206,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1254,(R (R Z5493 u63 63) u127 127),Z1254,Z1254⟩,⟨Z1996,(R Z6358 u28 28),Z1996,Z1996⟩,⟨Z2772,Z7234,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z574 12),Z4576,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1407,(R Z5682 u103 103),Z1407,Z1407⟩,⟨Z2220,Z6550,Z2220,Z2220⟩,⟨Z2989,Z7536,Z2989,Z2989⟩⟩,⟨⟨Z927,(R (R Z5126 u63 63) u127 127),Z927,Z927⟩,⟨(R u93 Z1580 93),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),(R Z6836 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3341,(R Z7721 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1144,Z5299,Z1144,Z1144⟩,⟨Z1834,Z6113,Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R Z7084 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4338 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1333 u28 28),Z5538,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2084 45),Z6404,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2791,Z7313,Z2791,Z2791⟩⟩,⟨⟨(R Z695 u16 16),(R Z4636 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),Z5720,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,Z6630,Z2242,Z2242⟩,⟨Z3045,Z7616,Z3045,Z3045⟩⟩,⟨⟨Z981,(R Z5170 u103 103),Z981,Z981⟩,⟨(R u80 Z1644 80),(R (R Z5862 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2382,Z6892,Z2382,Z2382⟩,⟨Z3465,Z7780,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1035 84),Z5224,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1749,(R Z5986 u28 28),Z1749,Z1749⟩,⟨(R u49 Z2505 49),Z6952,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3874,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1194,Z5438,Z1194,Z1194⟩,⟨(R Z1870 u104 104),Z6152,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2666,Z7116,Z2666,Z2666⟩⟩,⟨⟨Z503,(R Z4438 u103 103),Z503,Z503⟩,⟨Z1357,Z5588,Z1357,Z1357⟩,⟨Z2162,Z6460,Z2162,Z2162⟩,⟨(R u40 Z2856 40),Z7498,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4731 u63 63) u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1501 29),(R Z5764 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6719,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3158,Z7668,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),Z5247,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1787,Z6022,Z1787,Z1787⟩,⟨Z2522,(R Z6987 u28 28),Z2522,Z2522⟩⟩,⟨⟨Z298,Z4162,Z298,Z298⟩,⟨(R u8 Z1221 8),Z5467,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1968,(R Z6249 u28 28),Z1968,Z1968⟩,⟨Z2748,Z7165,Z2748,Z2748⟩⟩,⟨⟨Z554,Z4546,Z554,Z554⟩,⟨Z1392,(R (R Z5637 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2184,(R Z6512 u28 28),Z2184,Z2184⟩,⟨(R u113 Z2934 113),(R Z7519 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z5101 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1533 93),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2320 109),Z6796,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R Z7691 u28 28),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1124,Z5283,Z1124,Z1124⟩,⟨Z1822,Z6066,Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R Z7042 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4230,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 (R u8 Z2037 8) 40),Z6366,(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2776,(R Z7243 u28 28),Z2776,Z2776⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4592 u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1411,Z5688,Z1411,Z1411⟩,⟨Z2229,Z6560,Z2229,Z2229⟩,⟨(R Z2993 u124 124),Z7550,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z953,(R Z5140 u103 103),Z953,Z953⟩,⟨(R u93 Z1591 93),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),Z6842,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3434,Z7734,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨Z1148,(R (R Z5306 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1838,Z6118,Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z7089,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4354,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z5547,Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z6416,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,Z7336,Z2820,Z2820⟩⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2248 60),Z6644,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3049 u124 124),(R Z7636 u28 28),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z5177 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5874,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2393 45),Z6901,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3496,Z7819,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1039 84),Z5229,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1753,Z5994,Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R Z6971 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3878,Z267,Z267⟩,⟨Z1198,Z5447,Z1198,Z1198⟩,⟨(R u109 Z1906 109),Z6162,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2675 u124 124),(R Z7124 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4466 u63 63) u127 127),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1374,Z5603,Z1374,Z1374⟩,⟨Z2170,Z6472,Z2170,Z2170⟩,⟨(R u128 Z2868 128),Z7503,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5064,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1505 29),Z5769,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2298 45),Z6732,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3182 u64 64),Z7673,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,Z5258,Z1101,Z1101⟩,⟨Z1799,Z6036,Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z6994,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z305 8),Z4182,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1231,Z5474,Z1231,Z1231⟩,⟨(R Z1972 u104 104),Z6266,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2755,Z7203,Z2755,Z2755⟩⟩,⟨⟨Z558,Z4556,Z558,Z558⟩,⟨Z1396,(R (R Z5649 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2188,(R Z6524 u28 28),Z2188,Z2188⟩,⟨Z2953,Z7525,Z2953,Z2953⟩⟩,⟨⟨Z908,Z5108,Z908,Z908⟩,⟨Z1552,(R (R Z5810 u63 63) u127 127),Z1552,Z1552⟩,⟨(R u109 Z2324 109),Z6819,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,(R Z7701 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1133,(R Z5287 u103 103),Z1133,Z1133⟩,⟨Z1826,Z6078,Z1826,Z1826⟩,⟨(R u113 Z2558 113),Z7056,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4251 u63 63) u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1299 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 (R u8 Z2043 8) 40),Z6380,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2780,Z7275,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4618 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1444 84),Z5698,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2233,Z6578,Z2233,Z2233⟩,⟨Z2997,(R Z7567 u28 28),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z967 84),Z5148,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5842 u63 63) u127 127),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2358 109),Z6864,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3454,Z7748,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3823,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1167,Z5420,Z1167,Z1167⟩,⟨Z1852,Z6124,Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z7093,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4386,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1345,(R Z5559 u103 103),Z1345,Z1345⟩,⟨Z2136,Z6430,Z2136,Z2136⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7346 u28 28),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z724,(R (R Z4670 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1489 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6660,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3055 60),(R Z7640 u28 28),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u84 Z1023 84),Z5185,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5956,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),Z6910,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,Z7833,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35428 ok35428)
