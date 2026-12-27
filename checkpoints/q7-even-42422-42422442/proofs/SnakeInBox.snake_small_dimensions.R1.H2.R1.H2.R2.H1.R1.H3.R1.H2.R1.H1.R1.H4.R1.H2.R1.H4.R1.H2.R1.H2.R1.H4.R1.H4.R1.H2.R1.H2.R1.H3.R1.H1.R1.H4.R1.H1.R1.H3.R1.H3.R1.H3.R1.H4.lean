import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s38525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 1153052357497307172) (lf 57349)) (node (lf 3020251173) (lf 6420241643651337650206) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323533) (lf 9298167925027583557696) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 1130533264412213352) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13490004103) (lf 819744752982736926) (lf 140751447654468) (lf 13490004103)) (node (lf 103915996881045) (lf 9298167906335885885470) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288983) (lf 85221278515208) (lf 6510288983) (lf 6510288983)) (node (lf 113039213253971786519461942) (lf 972878683709308936) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 434197) (lf 1135002774548742190) (lf 1153056760509939822) (lf 434197)) (node (lf 2056347) (lf 7527082325669036064814) (lf 2056347) (lf 2056347)) (node (lf 53332690018385) (lf 1044920335634071572) (lf 53332690018385) (lf 53332690018385)) (node (lf 14020088513050675347548) (lf 9076861010750892507148) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 13423108168) (lf 1400995) (lf 1400995)) (node (lf 12027664485213765386246) (lf 9150503893848021368884) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 127555698122856) (lf 7047274535) (lf 7047274535)) (node (lf 3211535) (lf 8707610882799672016918) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3514795) (lf 7969930279830390702118) (lf 1597579)) (node (lf 1433647) (lf 95668115193886) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 9372081006510169096264) (lf 15101206729) (lf 15101206729)) (node (lf 860241) (lf 1130537662861443182) (lf 860241) (lf 860241))) (node (node (lf 5167489035) (lf 1134996726899245086) (lf 9076734941847163109446) (lf 5167489035)) (node (lf 11437512784544503480342) (lf 7527082324569524437036) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1117015867454570696) (lf 1130538755527983112) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204310323383) (lf 9002902895471056437256) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615985488007) (lf 963869287243235380) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 7896071250339426730030) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441489) (lf 140747891458070) (lf 141302345441489) (lf 141302345441489)) (node (lf 14093884496544365527102) (lf 972855590743736334) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692565637) (lf 963882476215304259) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 9372080995515052818484) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 118757658394692) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 1153030366324899862) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3277173) (lf 1044943977549987910) (lf 10000343173)) (node (lf 4362461229) (lf 7527091324072197799966) (lf 4362461229) (lf 4362461229)) (node (lf 134155184308434) (lf 123159664394326) (lf 134155184308434) (lf 134155184308434)) (node (lf 13724918087124272316468) (lf 828743704423596040) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1215988393071165446) (lf 918841537910636588) (lf 8560262142076933308496) (lf 1215988393071165446)) (node (lf 106115288719541) (lf 7896071249239915102252) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 1693419988130267224) (lf 9003074032256896827400) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 153937533632520) (lf 963877534855512118) (lf 153937533632520) (lf 153937533632520)) (node (lf 12953575599) (lf 136351119769646) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1098968479434702884) (lf 1876163) (lf 1876163)) (node (lf 141304224751841) (lf 1153051256509267982) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15503515783) (lf 16644333688) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877828) (lf 117659958689846) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 972886381565771846) (lf 15906726091) (lf 15906726091)) (node (lf 3375413) (lf 8707610890496253411364) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 140753461772398) (lf 4765048839)) (node (lf 64324987412501) (lf 112160789856286) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748119) (lf 9298276029010826690656) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461493) (lf 7674584199774221926408) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1712271) (lf 878300895061114926) (lf 1153049062452035672) (lf 1712271)) (node (lf 417835) (lf 117659287601196) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 972862741193359374) (lf 2072797) (lf 2072797)) (node (lf 141303956185305) (lf 972854491232108556) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14966579351) (lf 12885450816) (lf 14966579351) (lf 14966579351)) (node (lf 17248559293) (lf 8264961099116549947444) (lf 17248559293) (lf 17248559293)) (node (lf 7852630117) (lf 1062940781927301158) (lf 7852630117) (lf 7852630117)) (node (lf 3416479) (lf 936830091722784788) (lf 3416479) (lf 3416479))) (node (node (lf 127555698213028) (lf 1144031964036055126) (lf 127555698213028) (lf 127555698213028)) (node (lf 8560262142083443769480) (lf 7896107289032050409536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127639757) (lf 1130533262801600592) (lf 139104127639757) (lf 139104127639757)) (node (lf 3547567) (lf 8781541981979301953572) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 936839987327434790) (lf 77978150488493595035746308)) (node (lf 7315234829) (lf 7527046288075924013086) (lf 7315234829) (lf 7315234829)) (node (lf 8707854109071898132620) (lf 112163608428616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 1130537662458789992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13490004101) (lf 900827138461597726) (lf 1098997064119550020) (lf 13490004101)) (node (lf 9002857885867424759972) (lf 9372080983420424912926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 936833943771676680) (lf 6510288969) (lf 6510288969)) (node (lf 140204444672243) (lf 891787497708224520) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 98966046916740) (lf 819754099167117364) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575917) (lf 9297969756748374245422) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 1107970730417373204) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719037) (lf 1153003977508569102) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10773348927599370608674) (lf 963880284506996808) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023060679) (lf 123157382692916) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 138004682702958) (lf 7986798663) (lf 7986798663)) (node (lf 3490073) (lf 972878684648833046) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3260771) (lf 8560262118987189125158) (lf 1089541)) (node (lf 7449468943) (lf 9297942726354516951070) (lf 7449468943) (lf 7449468943)) (node (lf 1761491) (lf 138552156323916) (lf 1761491) (lf 1761491)) (node (lf 16443662547) (lf 140753864188020) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797121270128132100) (lf 1144001175226966046) (lf 8781623065464292442182) (lf 9887797121270128132100)) (node (lf 100617327796375) (lf 9297969755648862617644) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007711) (lf 698139315498287116) (lf 1007711) (lf 1007711)) (node (lf 9372063017957968363702) (lf 8707800026287440527368) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 819742003734659206) (lf 1008913530995081268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 109962840309806) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191888) (lf 138001058660388) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358887615) (lf 7969885230639977381902) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 30239724199943) (lf 1117004870861127756) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964745) (lf 8265006136212335362102) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757368004680) (lf 129752774836292) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309861) (lf 9002947939163911618582) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3342711) (lf 1044949475108126800) (lf 11074183301)) (node (lf 167130062766124) (lf 9150404802561591132190) (lf 167130062766124) (lf 167130062766124)) (node (lf 134155184259220) (lf 136354475212896) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712114419) (lf 8707529810309797806088) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671480971) (lf 13087637548) (lf 9076770976141740277840) (lf 10671480971)) (node (lf 136902151184567) (lf 7527172396562072010796) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956932425629850) (lf 1107970729880502284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300009) (lf 1153052355618258952) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 156134677839884) (lf 1135007172595253302) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819292319) (lf 9150548926545760272430) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 101166211096614) (lf 1892547) (lf 1892547)) (node (lf 1157564759124410560) (lf 7674521155976508391444) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8486322024707295297670) (lf 16912449603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 139650191573046) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 1062958374113345606) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 936849888569327652) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 972886377069330500) (lf 13355786375)) (node (lf 11363716799950764785700) (lf 9298077834343338311710) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 119311441649815) (lf 85221278965768) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 9002749773083725561864) (lf 2023543) (lf 2023543))) (node (node (lf 1712265) (lf 878307492130979886) (lf 9003083083436616695896) (lf 1712265)) (node (lf 1548459) (lf 139649520484396) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 1071941932995690510) (lf 8523620447) (lf 8523620447)) (node (lf 9445854497302812360920) (lf 7969885229540465754124) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8191210140077751713934) (lf 963877535526600768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 7527136372163099492404) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1107976778201088038) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 8707800032884510294036) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 1135030262339436640) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 8265060184905422045248) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 1130537660848177232) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293509) (lf 8560226089090658467876) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1071947978161815590) (lf 1335429)) (node (lf 130304812884133) (lf 9150359766565317345310) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 138551887888456) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976937) (lf 140754334580840) (lf 7449976937) (lf 7449976937))) (node (node (lf 2885787659) (lf 10940039198) (lf 1108015258624950340) (lf 2885787659)) (node (lf 9002857885867424645268) (lf 95669054717996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 1044920334828765192) (lf 14564384969) (lf 14564384969)) (node (lf 140204444672215) (lf 1062924286098440200) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3691241495) (lf 900818892459933748) (lf 3691241495) (lf 3691241495)) (node (lf 499765) (lf 100067235512366) (lf 499765) (lf 499765)) (node (lf 141302345490641) (lf 85222218039318) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345131196) (lf 7674593210272011567118) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12148121765) (lf 1135017065582231619) (lf 12148121765) (lf 12148121765)) (node (lf 1035937878814244998) (lf 8265105214304626065460) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 138005219573878) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 1107986673470193686) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 108863999754308) (lf 4630585349)) (node (lf 61026049777679) (lf 7379508364282998194206) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 9298122895628379537484) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 7674476113383164837896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11610988677) (lf 810742501865848876) (lf 8781695123058330501190) (lf 11610988677)) (node (lf 135802505322663) (lf 100067101294636) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 101165472776204) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 1153035862943596552) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870386419851398) (lf 1144013272338382900) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523358271) (lf 112161863598126) (lf 8523358271) (lf 8523358271)) (node (lf 827427) (lf 936838892849070116) (lf 827427) (lf 827427)) (node (lf 9445881521099197104318) (lf 8781587005880947834894) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10847144907794593103878) (lf 1144026463994478659) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 9298059833138968330294) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016101) (lf 138005084799044) (lf 16712016101) (lf 16712016101)) (node (lf 3227943) (lf 1153040261929697302) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1062968271664152664) (lf 1543577607)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106488855) (lf 139654620758136) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 675614715459846152) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745353871) (lf 1008913530458210348) (lf 9076843033735778336848) (lf 11745353871)) (node (lf 16711622837) (lf 9298059827641410191404) (lf 16711622837) (lf 16711622837)) (node (lf 794717) (lf 698140415144149006) (lf 794717) (lf 794717)) (node (lf 136905775456441) (lf 7674584201973245181964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1279072875734794252) (lf 1144014369366499382) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 17114325151) (lf 9298167915131978907694) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 891803996086911014) (lf 1925283) (lf 1925283)) (node (lf 1157563659344150720) (lf 828753600833699860) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 12416508041) (lf 17047249022) (lf 12416508041) (lf 12416508041)) (node (lf 128107668971721) (lf 9371909859828724056118) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742797) (lf 1107994370387132486) (lf 7315742797) (lf 7315742797)) (node (lf 3522875) (lf 140749837729828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 774706001822973982) (lf 1107994367903711300) (lf 11208417415)) (node (lf 99517816152213) (lf 136350046027806) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 1130484879457419272) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511255) (lf 7674593206973476683784) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10134659219) (lf 900827139535339566) (lf 9076861061328427384936) (lf 10134659219)) (node (lf 1564843) (lf 9150593961442522431532) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 747682760227078164) (lf 8523603999) (lf 8523603999)) (node (lf 9445854496202495295672) (lf 8707800028486463782924) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 15033958558) (lf 1116998268757762112) (lf 15033958558) (lf 15033958558)) (node (lf 1663171) (lf 9298023803242437673012) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 12349300804) (lf 15638241445) (lf 15638241445)) (node (lf 3227913) (lf 9076861015148939018260) (lf 3227913) (lf 3227913))) (node (node (lf 11745468587) (lf 1135043453861691459) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 117660629778496) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 140754334384208) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3227975) (lf 9076734923155465437220) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 8560181054193896308774) (lf 1335431)) (node (lf 1062944631225090188) (lf 6715398556030482104350) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513262256791060552) (lf 9298122893429356281928) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 909417) (lf 1130537662727225452) (lf 909417) (lf 909417))) (node (node (lf 13624270987) (lf 1008895937332641822) (lf 8560226107782356140102) (lf 13624270987)) (node (lf 11437260579116744491030) (lf 9371729710346070769708) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136903762043081) (lf 1130534357481406472) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204310421719) (lf 7674737322161552801800) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832447049751) (lf 12080021539) (lf 47832447049751) (lf 47832447049751)) (node (lf 1024061) (lf 9297978763947629002798) (lf 1024061) (lf 1024061)) (node (lf 141302345474265) (lf 1044920335768289302) (lf 141302345474265) (lf 141302345474265)) (node (lf 2089087) (lf 1062950676659535886) (lf 2089087) (lf 2089087))) (node (node (lf 15369412773) (lf 1144024269602144328) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453701) (lf 9150593965840568942644) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 138001997414468) (lf 16577847527) (lf 16577847527)) (node (lf 3408159) (lf 1044917583901917206) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 130854232637508) (lf 2483200005)) (node (lf 1071961176664260774) (lf 8264952079822667284510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443400341) (lf 9371954907919625748556) (lf 16443400341) (lf 16443400341)) (node (lf 68727597867109) (lf 8707502788712033533960) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 918828891447050372) (lf 864785697394393132) (lf 9076861042636729712710) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 9297978762848117375020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 936833944040112140) (lf 1827019) (lf 1827019)) (node (lf 66528440295513) (lf 9076770936559321677832) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5972860937) (lf 878307492667850806) (lf 5972860937) (lf 5972860937)) (node (lf 4228243487) (lf 9298077843139431333934) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1130531060825522212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002305) (lf 9076770939857856561166) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11745419399) (lf 14362001475) (lf 11745419399) (lf 11745419399)) (node (lf 57730333810761) (lf 8265060179407863906358) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 17180876868) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 1153051257046138902) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 1071986466035187820) (lf 2617368583)) (node (lf 12282388627) (lf 7896107270340352737310) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 9371954913417183887446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 1153003977105915912) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171597) (lf 1144008874291871788) (lf 1153051260938453072) (lf 1171597)) (node (lf 499763) (lf 8265060173910305767468) (lf 499763) (lf 499763)) (node (lf 1843421) (lf 85221681168398) (lf 1843421) (lf 1843421)) (node (lf 141303956283577) (lf 1062950676525318156) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1288081174635470870) (lf 918839888039215168) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 141300197744825) (lf 7084369478396991160372) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 972868789379727398) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1062950677062189076) (lf 3219847) (lf 3219847))) (node (node (lf 15637880997) (lf 1117010368419266646) (lf 15637880997) (lf 15637880997)) (node (lf 1044953874766045382) (lf 9298276005921082507318) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8389500973) (lf 1130522267685158992) (lf 8389500973) (lf 8389500973)) (node (lf 3440961) (lf 140748494766116) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 878297595452440606) (lf 1062963868517138500) (lf 1122313)) (node (lf 134702859493557) (lf 9150548917749667250206) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798001593970114710) (lf 747682759421771784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260727) (lf 9002758780282980319240) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 1153052362329145452) (lf 7748434236364146507923)) (node (lf 1466523) (lf 9372062976718496792620) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 85222083821588) (lf 14967038111) (lf 14967038111)) (node (lf 2089211) (lf 8560262104693537964044) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 1144019869408149568) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9371846808334429126708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 114361558589520) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 1153011674626949142) (lf 3178765) (lf 3178765))) (node (node (lf 15772016811) (lf 1144050657881211000) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 139650862661696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413527748780) (lf 1071975468972752984) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3457353) (lf 1153040262869221412) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 972878685722574886) (lf 90119)) (node (lf 24741897609229) (lf 6641602572536254922782) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298815690) (lf 9298276011418640646208) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203773452463) (lf 1071984265065775208) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13490004103) (lf 878301993499017246) (lf 1044953867785797700) (lf 13490004103)) (node (lf 134702859460757) (lf 9371954882630858309662) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401673) (lf 137997836648456) (lf 5973401673) (lf 5973401673)) (node (lf 113038991888536552793096246) (lf 1062950676256882696) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3556941829) (lf 1135014320159031342) (lf 3556941829) (lf 3556941829)) (node (lf 9224227824150015983770) (lf 98967723868206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 1130531059751780372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675216444) (lf 1153051256375050252) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1466531) (lf 13422362691) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 9298077846437966217268) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 138004280049768) (lf 7986864231) (lf 7986864231)) (node (lf 3244303) (lf 1153012774138593302) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3539297) (lf 8560226090190170095654) (lf 1335443)) (node (lf 3154468903) (lf 7895990176750040891422) (lf 3154468903) (lf 3154468903)) (node (lf 123159329734856) (lf 117661435084876) (lf 123159329734856) (lf 123159329734856)) (node (lf 1657385143260479568) (lf 1108016360619688046) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3020005381) (lf 1134993975838007326) (lf 1153035867104346182) (lf 3020005381)) (node (lf 101717107859607) (lf 98967589650476) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 140747891343368) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 1153030365385375752) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171532423) (lf 963869282075697204) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 8265006131814288850990) (lf 16980091061) (lf 16980091061)) (node (lf 15101272273) (lf 140754333909014) (lf 15101272273) (lf 15101272273)) (node (lf 141304358953199) (lf 1044913185855406094) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229436549) (lf 963882483530252364) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 7527136373262611120182) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 138003205521476) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 7969930271034297679894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3162487) (lf 1062958376059502662) (lf 11074084997)) (node (lf 385069) (lf 100066161770526) (lf 385069) (lf 385069)) (node (lf 120960776290452) (lf 136353804124246) (lf 120960776290452) (lf 120960776290452)) (node (lf 13724936101522781798452) (lf 666607516205088776) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1215997189164187654) (lf 11543085091) (lf 8707836094666878156880) (lf 1215997189164187654)) (node (lf 12416639157) (lf 8265006130714777223212) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 1071941932861472780) (lf 1728667) (lf 1728667)) (node (lf 141303956300021) (lf 9076861008551869251592) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1302683) (lf 1008906383028650038) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 138550143057966) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 1107975678689460260) (lf 1876131) (lf 1876131)) (node (lf 141304224751809) (lf 1153052356020912142) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 100617059360903) (lf 16643981379) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485861384) (lf 123157516910646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 1130522267014070342) (lf 15906726059) (lf 15906726059)) (node (lf 3391797) (lf 1153012775078117412) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 140753864425588) (lf 9597689991)) (node (lf 64325524299813) (lf 7896125284738862252062) (lf 64325524299813) (lf 64325524299813)) (node (lf 122610110881991) (lf 9372063005305799114848) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 7969732104954111623176) (lf 16980549813) (lf 16980549813))) (node (node (lf 1155209) (lf 819750793317302307) (lf 9003074076237361938520) (lf 1155209)) (node (lf 11585104751533025017898) (lf 123156845821996) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353229) (lf 1044920335231418382) (lf 16980353229) (lf 16980353229)) (node (lf 141303956185273) (lf 1044912086343778316) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12819095695) (lf 13087801408) (lf 12819095695) (lf 12819095695)) (node (lf 17248559289) (lf 9150404814656219037748) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 1130533259983028262) (lf 7315693637) (lf 7315693637)) (node (lf 3449251) (lf 7674737328758622568468) (lf 3449251) (lf 3449251))) (node (node (lf 127554490237064) (lf 1144031961552699459) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044953874766045320) (lf 9371846814931498893376) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 139104127639725) (lf 1071971070926241872) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178821) (lf 9002902910864219226148) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 972868784883269670) (lf 1106053)) (node (lf 59926403915789) (lf 94568603549726) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 9371864833728054919240) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139654017663150) (lf 1108013062084804712) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1646729) (lf 918821190502735902) (lf 140751984590916) (lf 1646729)) (node (lf 9002857885867424759956) (lf 6641611587432091074604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967257) (lf 1130517864806744072) (lf 8120967257) (lf 8120967257)) (node (lf 136905775538391) (lf 936823494653018120) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1237015) (lf 864790095440904244) (lf 1237015) (lf 1237015)) (node (lf 532541) (lf 9371756733043346669614) (lf 532541) (lf 532541)) (node (lf 1585320401457315920) (lf 747682760361295894) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224653533) (lf 6125057700878335901710) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10773348923200854310916) (lf 1117002669690388552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497927) (lf 136351522422836) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 134152767889524) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 1062950677196406806) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3309923) (lf 9076861025044543668262) (lf 872488965)) (node (lf 25841409253391) (lf 9371729702649489375262) (lf 25841409253391) (lf 25841409253391)) (node (lf 1990867) (lf 139651667968076) (lf 1990867) (lf 1990867)) (node (lf 16577880275) (lf 140754334679156) (lf 16577880275) (lf 16577880275))) (node (node (lf 11610988683) (lf 1144021518340046878) (lf 9076770970644182138950) (lf 11610988683)) (node (lf 135801968418983) (lf 9371756731943835041836) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844770111562) (lf 738675560435449868) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372063017957968232630) (lf 8781587002582412951560) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 963857191810515078) (lf 1116991674574110772) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592311) (lf 7896107279136445759534) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 90170355908644) (lf 843877) (lf 843877)) (node (lf 9445881521099734106334) (lf 8560181040999756775438) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 56628540203047) (lf 1135019267223158860) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 109963377180726) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 130852286480452) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326245) (lf 1153035863883120662) (lf 3326245) (lf 3326245)))) (node (node (node (lf 738671712145571973) (lf 3424633) (lf 1062963873617641552) (lf 738671712145571973)) (node (lf 1466419) (lf 9297978755151535980574) (lf 1466419) (lf 1466419)) (node (lf 134155184308372) (lf 138553498501216) (lf 134155184308372) (lf 134155184308372)) (node (lf 136905641320629) (lf 8781316786604770230280) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222795) (lf 963864889196724268) (lf 1153040265822011472) (lf 11745222795)) (node (lf 16711622839) (lf 109962706092076) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 1130538755796418572) (lf 1810525) (lf 1810525)) (node (lf 141303956299993) (lf 828744804203675660) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 156136825323532) (lf 1135007169977540662) (lf 156136825323532) (lf 156136825323532)) (node (lf 17114325175) (lf 9298122879135705120814) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 138001058676774) (lf 1892515) (lf 1892515)) (node (lf 9482770506747171569856) (lf 7969669061156398088212) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 12416508069) (lf 16913031292) (lf 12416508069) (lf 12416508069)) (node (lf 128107668906183) (lf 8265105215404137693238) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 1130533262130511942) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 972878685588357156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3539327) (lf 1044943972181000260) (lf 10134610055)) (node (lf 11363716799950764785684) (lf 9371864810638310735902) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804250415255) (lf 698134917183275016) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440377431) (lf 1153011673687425032) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 114358739894408) (lf 900815587817930787) (lf 9076870059731589120088) (lf 114358739894408)) (node (lf 1548443) (lf 9150548925446248644652) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 1130534357884059662) (lf 6510338079) (lf 6510338079)) (node (lf 9445854497302812360888) (lf 8560181039900245147660) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1581215) (lf 1008911880586788928) (lf 1581215) (lf 1581215)) (node (lf 614467) (lf 105565196386356) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1130538757541249062) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 1153035863748902932) (lf 3383707) (lf 3383707))) (node (node (lf 3154485291) (lf 1135030264486920288) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 9150503900445091135552) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 1107999867945271376) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342661) (lf 8707800041680603316260) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 140748628983846) (lf 1597573)) (node (lf 130303739076749) (lf 9297933719155262193694) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 139651399532616) (lf 5436448841) (lf 5436448841)) (node (lf 7449976913) (lf 1071986464089030764) (lf 7449976913) (lf 7449976913))) (node (node (lf 9597722763) (lf 10603749406) (lf 140753326932036) (lf 9597722763)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 1130531058946473992) (lf 16711885015) (lf 16711885015)) (node (lf 140204444672183) (lf 1098953083654275080) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5838725143) (lf 900827139937992756) (lf 5838725143) (lf 5838725143)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 15101321425) (lf 137998776172566) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513900345000124) (lf 1153012773601722382) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11611185285) (lf 1135017070347386952) (lf 11611185285) (lf 11611185285)) (node (lf 8486466154191170060422) (lf 9150548929844295155764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 17181376667) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 140749837615126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 114361557975108) (lf 1409392645)) (node (lf 131403384971431) (lf 7527082316872943042590) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 9371909871923351961676) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 1152998479547695112) (lf 2007157) (lf 2007157))) (node (node (lf 13758472325) (lf 878300894926897196) (lf 9076843028238220197958) (lf 13758472325)) (node (lf 135801968320663) (lf 7896026213243641315372) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 85221546950668) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 8560262102494514708488) (lf 2039929) (lf 2039929))) (node (node (lf 1543675913) (lf 1144013269854871604) (lf 1543675913) (lf 1543675913)) (node (lf 4228309039) (lf 7896125293534955274286) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 1130517866685792292) (lf 942183) (lf 942183)) (node (lf 9408965512754617893054) (lf 9076734911060837531662) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144912192639614982) (lf 1144026468625399884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745221) (lf 9371846809433940754486) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241481) (lf 135250333057092) (lf 15638241481) (lf 15638241481)) (node (lf 3260711) (lf 1153049058022850582) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 1071975470918910040) (lf 2617319431)) (node (lf 12282405043) (lf 7896071241543333707806) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 139654889193596) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028069) (lf 7305586267904576503816) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 96217938911367) (lf 1116987276527599660) (lf 1153049061915164752) (lf 96217938911367)) (node (lf 16711688377) (lf 9371846803936382615596) (lf 16711688377) (lf 16711688377)) (node (lf 8389369933) (lf 738675560569667598) (lf 8389369933) (lf 8389369933)) (node (lf 136905775325369) (lf 1153011673955860492) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302559) (lf 1144021519950659638) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 9371954891426951331886) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1130512369261789222) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 8707610881700160389140) (lf 3162371) (lf 3162371))) (node (node (lf 15637880999) (lf 1008923977362178134) (lf 15637880999) (lf 15637880999)) (node (lf 119311039013001) (lf 9150593966940080570422) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792478765) (lf 140750777180230) (lf 68726792478765) (lf 68726792478765)) (node (lf 3350935) (lf 891802890871013412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 878296495940796446) (lf 140750776483908) (lf 13355901063)) (node (lf 134702322573461) (lf 138549069316126) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 698140414741495816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827109511223) (lf 7969741112153366380552) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12013707411) (lf 918829992434565166) (lf 1153051262549065832) (lf 12013707411)) (node (lf 1564827) (lf 9298167914032467279916) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 101165472841748) (lf 15101321431) (lf 15101321431)) (node (lf 1024123) (lf 8781587004781436207116) (lf 1024123) (lf 1024123))) (node (node (lf 1335331) (lf 1135012670153392192) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 9371810779537410097204) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 16845832260) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 6125057705276382412822) (lf 3260681) (lf 3260681))) (node (node (lf 11611234443) (lf 1135043458626453624) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 123158187999296) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 1044953871208480856) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3293511) (lf 1153035864822644772) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 8707755006783841157158) (lf 1597575)) (node (lf 1062952877763674252) (lf 7084333437505344225310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085556937) (lf 9371909869724328706120) (lf 123709085556937) (lf 123709085556937)) (node (lf 909393) (lf 1108015261108060268) (lf 909393) (lf 909393))) (node (node (lf 13624500363) (lf 1116982328389730334) (lf 8707800060372300988486) (lf 13624500363)) (node (lf 11437512784544503578662) (lf 6715425585324827770924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272265) (lf 1098963530357309448) (lf 15101272265) (lf 15101272265)) (node (lf 140204310421687) (lf 7969885227341442498568) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615985488019) (lf 12080930868) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 9371765740242601426990) (lf 12953559221) (lf 12953559221)) (node (lf 15101305049) (lf 1130531059885998102) (lf 15101305049) (lf 15101305049)) (node (lf 14093884496544902529118) (lf 140749837549582) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15369281669) (lf 13691543628) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964805) (lf 9298167918430513791028) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 114359611818052) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 140747555242006) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 17181376580) (lf 4630683653)) (node (lf 1071952929991475342) (lf 9150395795362336374814) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443482329) (lf 9298276018015710412876) (lf 16443482329) (lf 16443482329)) (node (lf 68727597867061) (lf 9076437670186895654920) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171471) (lf 878307491996762156) (lf 1153051260267364422) (lf 1171471)) (node (lf 9076626847213796245654) (lf 9371765739143089799212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 972862741059141644) (lf 2056415) (lf 2056415)) (node (lf 66528306077785) (lf 1153040260990173192) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 153933104447496) (lf 918834384642531382) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523341871) (lf 9371864819434403758126) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1062939682415673380) (lf 1892581) (lf 1892581)) (node (lf 141304358969569) (lf 1153040261392826382) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15503581351) (lf 14362894422) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 9150503894947532996662) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 17181925444) (lf 7449976939) (lf 7449976939)) (node (lf 3260715) (lf 1153052356557783062) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 1099008063799459948) (lf 4764852231)) (node (lf 16308953267) (lf 9150485867354883948574) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215052822) (lf 9298276023513268551766) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641205941) (lf 6125057697579801018376) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14026924173) (lf 1144008871808360492) (lf 1153052360450097232) (lf 14026924173)) (node (lf 1007677) (lf 9150503889449974857772) (lf 1007677) (lf 1007677)) (node (lf 15101305037) (lf 137998239301646) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238745) (lf 140749837533196) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1288081174635470862) (lf 918839882200670272) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 17248559295) (lf 7527091336166825705524) (lf 17248559295) (lf 17248559295)) (node (lf 7852597349) (lf 1130522264866586662) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 1071957876316946452) (lf 3227907) (lf 3227907))) (node (node (lf 15637717129) (lf 1135024764781297750) (lf 15637717129) (lf 15637717129)) (node (lf 972891882211819656) (lf 9372062982216054931510) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7315497005) (lf 1044949473161969744) (lf 7315497005) (lf 7315497005)) (node (lf 3473729) (lf 7674737337554715590692) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4899020807) (lf 810737553727979550) (lf 1071971067906097220) (lf 4899020807)) (node (lf 101716973625493) (lf 9298122870339612098590) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1130494775062216712) (lf 1777753) (lf 1777753)) (node (lf 69826975162455) (lf 101164197117960) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1220629) (lf 963865988708352046) (lf 9076897092324469669996) (lf 1220629)) (node (lf 2056371) (lf 9372080991117006307372) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 137998641954836) (lf 17114587295) (lf 17114587295)) (node (lf 2056435) (lf 1153040261258608652) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 1144019866924638272) (lf 417827) (lf 417827)) (node (lf 11953940559313576148996) (lf 112162266251316) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 138002669437008) (lf 7449944167) (lf 7449944167)) (node (lf 3195149) (lf 828753600967917590) (lf 3195149) (lf 3195149))) (node (node (lf 15771984011) (lf 1144052854756982908) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947084) (lf 9150548936441364922432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 140751985139800) (lf 1957999) (lf 1957999)) (node (lf 3391821) (lf 9003074047650059616292) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548871) (lf 3244369) (lf 140749837746214) (lf 548871)) (node (lf 3020201997) (lf 6715389548831227346974) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769868) (lf 9372062987713613070400) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654017663206) (lf 1130534363923857512) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1122437) (lf 864780749256523806) (lf 1062968266563715140) (lf 1122437)) (node (lf 134702322458773) (lf 9298275992726942973982) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901719) (lf 891797947497889800) (lf 8120901719) (lf 8120901719)) (node (lf 113039213253971785714155574) (lf 1071957875511640072) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 12147925139) (lf 1144009973803499566) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 7896017207143898185774) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 1062934734143586324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050138345532) (lf 828743704826249230) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351717) (lf 13423370312) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9371864822732938641460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 129754721378412) (lf 7449927751) (lf 7449927751)) (node (lf 3408153) (lf 891813891356016662) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3162467) (lf 8781587019075087368230) (lf 1597587)) (node (lf 3154436111) (lf 8264925058224903012382) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 123158993305676) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 1130538762373087342) (lf 7986913395) (lf 7986913395))) (node (node (lf 5167489029) (lf 1135014319085289502) (lf 8560262136579375169606) (lf 5167489029)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 140754333794312) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 7969930263337716285448) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782210711) (lf 1008905279020367907) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 9298023799943902789678) (lf 16980091053) (lf 16980091053)) (node (lf 17248821465) (lf 747687708499165220) (lf 17248821465) (lf 17248821465)) (node (lf 141304358953183) (lf 140747018371086) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8412526040113556504708) (lf 1008918477656555596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 105565330604086) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 127553751547972) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 8560226081394077073430) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 140750777417798) (lf 10000375941)) (node (lf 532527) (lf 7896026205547059920926) (lf 532527) (lf 532527)) (node (lf 1098999269854691476) (lf 138552827412566) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13724936103172250566708) (lf 7305577260705321746440) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1215997190170861578) (lf 11544059948) (lf 8781623070961850581072) (lf 1215997190170861578)) (node (lf 136901614297269) (lf 9150449846254446313516) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056395) (lf 1130534357749841932) (lf 2056395) (lf 2056395)) (node (lf 136905775554793) (lf 1153051256106614792) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269907) (lf 1116992774085738550) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 139649654702126) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 140748495478820) (lf 1925351) (lf 1925351)) (node (lf 141304224555201) (lf 1153056754067488782) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 127005875364007) (lf 16644595832) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013063) (lf 136351656640566) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943819) (lf 1044943975603830854) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 101166076166180) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 140753998643318) (lf 10134560903)) (node (lf 64324987297813) (lf 8265060166213724373022) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881943) (lf 9372081019704308629600) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 8707601867903835865096) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026907785) (lf 819750800632234030) (lf 9076861052532334362712) (lf 14026907785)) (node (lf 1564861) (lf 136350985551916) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1130531059349127182) (lf 1826911) (lf 1826911)) (node (lf 141303956054201) (lf 140746884153356) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14966579343) (lf 963875884313002048) (lf 14966579343) (lf 14966579343)) (node (lf 1153027620231151800) (lf 9297978767246163886132) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 1071947981182058534) (lf 7315693605) (lf 7315693605)) (node (lf 3482023) (lf 7969930269934786052116) (lf 3482023) (lf 3482023))) (node (node (lf 127555698213000) (lf 1144031966183538774) (lf 127555698213000) (lf 127555698213000)) (node (lf 15772262603) (lf 112163071557696) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1130534362313244752) (lf 130307900154029) (lf 130307900154029)) (node (lf 3195205) (lf 1153030367264423972) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1044926379994939430) (lf 1138821)) (node (lf 130303739125925) (lf 7895981169550786134046) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815628) (lf 123158724870216) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139654017630382) (lf 1130538761970434152) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1138699) (lf 918821190502998046) (lf 1071984262045827140) (lf 1138699)) (node (lf 9002839869819446395028) (lf 6715398563727063498796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901705) (lf 972862740790706184) (lf 8120901705) (lf 8120901705)) (node (lf 136905775538359) (lf 972852292208853000) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 2080563219) (lf 864790088998453300) (lf 2080563219) (lf 2080563219)) (node (lf 8389140541) (lf 7379517380278345973806) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401323098192) (lf 101165472858134) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224522429) (lf 7674584203072756809742) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10773348927598900822020) (lf 1117002671837872200) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575462789314) (lf 138550545711156) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 138005085356148) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 1071957876451164182) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1153052357631524902) (lf 1409359877)) (node (lf 61026049810471) (lf 6715425577628246376478) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728659) (lf 8265105227498765598796) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 140754334695542) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472331) (lf 783720904101576748) (lf 1153040265150922822) (lf 13758472331)) (node (lf 135801968418967) (lf 7084369473998944649260) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 1130493675819008012) (lf 1827037) (lf 1827037)) (node (lf 9150697582724241866934) (lf 9002947931467330224136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 963870386419851410) (lf 1135006073083625524) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592303) (lf 9150485876150976970798) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 891802896575283236) (lf 942181) (lf 942181)) (node (lf 9445881521099734106302) (lf 7969930266636251168782) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10846928735012479320070) (lf 1135019269370642508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 7896107283534492270646) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712016103) (lf 138004682096708) (lf 16712016103) (lf 16712016103)) (node (lf 3162407) (lf 8707836062781040951318) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1071971072872398928) (lf 1105927)) (node (lf 3691421747) (lf 9371765731446508404766) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 139653010145376) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 6124994647185017716744) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671480967) (lf 1008900880973791267) (lf 8707908152260916215888) (lf 10671480967)) (node (lf 12953526453) (lf 7896107278036934131756) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 140754333827084) (lf 6510321741) (lf 6510321741)) (node (lf 141303956299961) (lf 1153003977374351372) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 156136825651220) (lf 1135014320695902262) (lf 156136825651220) (lf 156136825651220)) (node (lf 12819226783) (lf 9371909855430677545006) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 91269867536422) (lf 1990891) (lf 1990891)) (node (lf 1157564759124213952) (lf 828752501322055700) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 11208532105) (lf 17046986878) (lf 11208532105) (lf 11208532105)) (node (lf 119310502125705) (lf 9150548930943806783542) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 1071965573368102982) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 1062950678135930916) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 136350381572163) (lf 1062958370958917700) (lf 11208351879)) (node (lf 101716973740197) (lf 117658348077086) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 698136016694919176) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440377399) (lf 747672309497905160) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1543675923) (lf 900815593925050414) (lf 1153056759033544792) (lf 1543675923)) (node (lf 2056381) (lf 9298122878036193493036) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 1107970730014720014) (lf 8523604055) (lf 8523604055)) (node (lf 9445854497302812229816) (lf 7969930265536739541004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1843359) (lf 1008913531800387648) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 8265006135112823734324) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 140748629696550) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 8707836061681529323540) (lf 3178761) (lf 3178761))) (node (node (lf 3154468875) (lf 1144037461594194016) (lf 3154468875) (lf 3154468875)) (node (lf 1679437) (lf 9298077853035035983936) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 1130538760359821392) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162439) (lf 8781587017975575740452) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 7674737338654227218470) (lf 1138823)) (node (lf 846771849111306380) (lf 9371720695450234617886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 8265105225299742343240) (lf 6510223437) (lf 6510223437)) (node (lf 909421) (lf 1130534364192292972) (lf 909421) (lf 909421))) (node (node (lf 11476770955) (lf 13087522846) (lf 140753461166148) (lf 11476770955)) (node (lf 65424633258007) (lf 9150368781461153497132) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509769) (lf 1062934733338279944) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775440055) (lf 1107960283043233800) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5838921751) (lf 918833285130903604) (lf 5838921751) (lf 5838921751)) (node (lf 499757) (lf 8264961095818015064110) (lf 499757) (lf 499757)) (node (lf 17248821471) (lf 891797948437413910) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513899808129212) (lf 936849887092932622) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15369347237) (lf 1144024267454660680) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575395639430) (lf 9298122882434240004148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 17181925560) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 891795194289618966) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 118759604551748) (lf 2483134469)) (node (lf 131403384938639) (lf 98966650126366) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449555) (lf 9150593979034708475980) (lf 16443449555) (lf 16443449555)) (node (lf 68727597867123) (lf 6051171642093026263048) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13758734477) (lf 819749701120606252) (lf 1153049061244076102) (lf 13758734477)) (node (lf 7010591510958326464662) (lf 8264961094718503436332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 891797947766325260) (lf 1810587) (lf 1810587)) (node (lf 66528440393833) (lf 8707836055084459556872) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5972877333) (lf 1144021519816441908) (lf 5972877333) (lf 5972877333)) (node (lf 4228309023) (lf 8265060175009817395246) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 972867689868099620) (lf 843843) (lf 843843)) (node (lf 141304359002361) (lf 1153035863346249742) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88859811120685952352403462) (lf 14362001443) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 112162400469046) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016073) (lf 138005219033156) (lf 16712016073) (lf 16712016073)) (node (lf 3309863) (lf 9003074039953478221846) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 140751985377368) (lf 4764803079)) (node (lf 12148170899) (lf 9298023791147809767454) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 9150593984532266614870) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980582645) (lf 7674521149379438624776) (lf 16980582645) (lf 16980582645))) (node (node (lf 783713206178758790) (lf 1135001675037114412) (lf 8781713142954398154832) (lf 783713206178758790)) (node (lf 1116998273120780468) (lf 112161729380396) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761933) (lf 747682759824424974) (lf 761933) (lf 761933)) (node (lf 141303956283625) (lf 101164465553420) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1288063580368977934) (lf 900827140743299136) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 175926223028284) (lf 9372062977818008420398) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 936839992360697894) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 936849887495585812) (lf 3187075) (lf 3187075))) (node (node (lf 15637733513) (lf 1117010366271782998) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035209) (lf 9298167919530025418806) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389501029) (lf 140754334302278) (lf 8389501029) (lf 8389501029)) (node (lf 3375425) (lf 936838887815807012) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 783715955963707422) (lf 972891874627551300) (lf 13356032135)) (node (lf 103916265447589) (lf 139648580960286) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 1130485978969063432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440148023) (lf 8707610875103090622472) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14161191059) (lf 918841538044854318) (lf 1153052362060709992) (lf 14161191059)) (node (lf 2056383) (lf 9371954890327439704108) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 101165002874900) (lf 17114603743) (lf 17114603743)) (node (lf 1040507) (lf 9076734909961325903884) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 1135012667535679552) (lf 303139) (lf 303139)) (node (lf 11953940561512800755778) (lf 109963242962996) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676901) (lf 108864000450630) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 828752501456273430) (lf 3293449) (lf 3293449))) (node (node (lf 15772000427) (lf 1144050655733727352) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 136352327729216) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 1130531064315183192) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3342663) (lf 8707836070477622345764) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 8781541983078813581350) (lf 1204363)) (node (lf 8707709974640019669132) (lf 7379481342685233922078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 9150593976835685220424) (lf 14027432137) (lf 14027432137)) (node (lf 893033) (lf 1130538762238869612) (lf 893033) (lf 893033))) (node (node (lf 7453250302387237781643) (lf 1116979577060089886) (lf 8781587036667273412678) (lf 7453250302387237781643)) (node (lf 11437512784544503578646) (lf 7084360466799689891884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 1130537656016338952) (lf 16711950553) (lf 16711950553)) (node (lf 135805995245751) (lf 8560181037701221892104) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532435) (lf 12080144436) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559213) (lf 7527136368864564609070) (lf 12953559213) (lf 12953559213)) (node (lf 15101305041) (lf 1062934734277804054) (lf 15101305041) (lf 15101305041)) (node (lf 14093884496544902529086) (lf 891790796243107854) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413499013) (lf 13690830915) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 9371954894725486215220) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 114357464334404) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 7674737329858134196246) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 936857586492899398) (lf 4630814725)) (node (lf 1071961176664260750) (lf 9297969747952281223198) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832836757) (lf 9372062994310682837068) (lf 14832836757) (lf 14832836757)) (node (lf 13724936103172250681444) (lf 6051198663690790535176) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 25840603750411) (lf 900827139401121836) (lf 9003083073541012045894) (lf 25840603750411)) (node (lf 9076653869361651826838) (lf 7527136367765052981292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 1044920335097200652) (lf 1826971) (lf 1826971)) (node (lf 1693419988264583256) (lf 1153049057083326472) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 153937533648916) (lf 12214255651) (lf 153937533648916) (lf 153937533648916)) (node (lf 8523341855) (lf 117659421818926) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 1130533259848810532) (lf 1925349) (lf 1925349)) (node (lf 141304358969537) (lf 1153049057485979662) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 12282290311) (lf 15033172035) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 9298077847537477845046) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 936857584546742342) (lf 7449960491) (lf 7449960491)) (node (lf 3244337) (lf 1153056754604359702) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 1108015263054217324) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 9298059819944828796958) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 9372062999808240975958) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114357) (lf 828752500516749320) (lf 16712114357) (lf 16712114357))) (node (node (lf 1171593) (lf 1144021519279570988) (lf 1153055658985029712) (lf 1171593)) (node (lf 516147) (lf 9298077842039919706156) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 891797947900542990) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238713) (lf 891789696731480076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671546511) (lf 918841539252813888) (lf 10671546511) (lf 10671546511)) (node (lf 12953559225) (lf 100067638165556) (lf 12953559225) (lf 12953559225)) (node (lf 7047258181) (lf 1044926383417786406) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 140749837598740) (lf 3293443) (lf 3293443))) (node (node (lf 15637880969) (lf 1135024762163740739) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476249747592) (lf 9372080996614564446262) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792429613) (lf 1130531063778312272) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506497) (lf 7969885242734605287460) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188989884648439812) (lf 810734798842003486) (lf 1098992666072973380) (lf 1188989884648439812)) (node (lf 134702591025317) (lf 9371909846634584522782) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 101165472743432) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 891813890416492552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 172051) (lf 1008901984982138926) (lf 1153056760375722092) (lf 172051)) (node (lf 1400987) (lf 6715425586424339398702) (lf 1400987) (lf 1400987)) (node (lf 1144037465621446814) (lf 936833944576983060) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2056427) (lf 1153049057351761932) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 1144021520621748288) (lf 1351843) (lf 1351843)) (node (lf 11953940561512599404548) (lf 7896125296833490157620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 118759605100632) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301))) (node (node (lf 8633859947400709554314) (lf 1144052852273938499) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323595) (lf 9298122889031309770816) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735087) (lf 140754334449752) (lf 8523735087) (lf 8523735087)) (node (lf 3457357) (lf 9076861023945032040484) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548875) (lf 3359063) (lf 891803990382641190) (lf 548875)) (node (lf 7315234853) (lf 7379472335485979164702) (lf 7315234853) (lf 7315234853)) (node (lf 1062963875027697804) (lf 9372081002112122585152) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1144045712696983726) (lf 1099005862830047336) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13490004101) (lf 900806791725080606) (lf 1071975465952673860) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 9372062969021915398174) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769417) (lf 1130512367248523272) (lf 66526963769417) (lf 66526963769417)) (node (lf 113039213249465437307715638) (lf 140749837500424) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 12147925125) (lf 1144021519413788718) (lf 12147925125) (lf 12147925125)) (node (lf 4362575925) (lf 8264952088618760306734) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348696) (lf 1071941933398343700) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224719085) (lf 828744804337893390) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10773132750418740527108) (lf 963880277192015939) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736550504384708614) (lf 117659824472116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 130854233006190) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 936849887629803542) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 1153035864956862502) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 9150368773764572102686) (lf 7449468967) (lf 7449468967)) (node (lf 7718232147) (lf 136353133035596) (lf 7718232147) (lf 7718232147)) (node (lf 16577896691) (lf 140754334629998) (lf 16577896691) (lf 16577896691))) (node (node (lf 5167751181) (lf 1144003926154002462) (lf 8707836089169320017990) (lf 5167751181)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 698136016963354636) (lf 778315) (lf 778315)) (node (lf 9372063017957968363734) (lf 8560226073697495678984) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118209782145159) (lf 1008905283517022260) (lf 118209782145159) (lf 118209782145159)) (node (lf 1135012671898681516) (lf 7527172397661583638574) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17248821457) (lf 101166076878884) (lf 17248821457) (lf 17248821457)) (node (lf 141304358887647) (lf 7674737325460087685134) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1368103) (lf 1008918479804039244) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 7896071254737473241142) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 138004279394372) (lf 8121032777) (lf 8121032777)) (node (lf 3260709) (lf 8707800033984021921814) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3277175) (lf 972891881070067792) (lf 11074117765)) (node (lf 532525) (lf 8264961087021922041886) (lf 532525) (lf 532525)) (node (lf 134154915823764) (lf 139652339056726) (lf 134154915823764) (lf 134154915823764)) (node (lf 139104933028083) (lf 7674512142180183867400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1215997190170861574) (lf 11543273516) (lf 9002983999846767853648) (lf 1215997190170861574)) (node (lf 12953526455) (lf 9371810775139363586092) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 1130537656284774412) (lf 1663131) (lf 1663131)) (node (lf 136905775554745) (lf 9003083039456151584776) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269899) (lf 1116999922186387510) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 8265105211006091182126) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 140754334023716) (lf 1990887) (lf 1990887)) (node (lf 1157564759124410592) (lf 828744804740546580) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 127005875298439) (lf 16912769148) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035271) (lf 138550679928886) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 1130531063107223622) (lf 16040943787) (lf 16040943787)) (node (lf 3506485) (lf 891813892295540772) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 936857579513495620) (lf 11208302727)) (node (lf 11363464594523139899412) (lf 9150503881753393463326) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415303) (lf 9372081032898448162936) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513076) (lf 8781388844198808289288) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1712269) (lf 864786796906020910) (lf 1153051261475323992) (lf 1712269)) (node (lf 1548467) (lf 138550008840236) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1062934733740933134) (lf 6510338135) (lf 6510338135)) (node (lf 136904835801273) (lf 7674737324360576057356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966841503) (lf 963875879145463872) (lf 14966841503) (lf 14966841503)) (node (lf 565315) (lf 9371765743541136310324) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1130537658029604902) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 8560226080294565445652) (lf 3514795) (lf 3514795))) (node (node (lf 127555698196616) (lf 1117015865977405536) (lf 127555698196616) (lf 127555698196616)) (node (lf 13758980235) (lf 7896125303430559924288) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 1098992668690514000) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227973) (lf 7969930278730879074340) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1062940778772856870) (lf 1204357)) (node (lf 130303739125901) (lf 8264916051025648255006) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 136352864600136) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 140753058881640) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1006739467) (lf 918841536971112478) (lf 140753058463812) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 7527055302971760164908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 1130522262853320712) (lf 15101272279) (lf 15101272279)) (node (lf 140204444672231) (lf 1044909887320522760) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 2080563207) (lf 878307492533633076) (lf 2080563207) (lf 2080563207)) (node (lf 4094074925) (lf 7527091332868290822190) (lf 4094074925) (lf 4094074925)) (node (lf 15101321433) (lf 138001058545686) (lf 15101321433) (lf 15101321433)) (node (lf 9445872513900345131228) (lf 1153011674090078222) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274414894044026257412) (lf 1135017068199903304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963880284776317062) (lf 139650057355316) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118569510) (lf 135252279517302) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440925) (lf 1098979474215436310) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 9076897053841562697766) (lf 2483101701)) (node (lf 61026049810447) (lf 7084360459103108497438) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309215443) (lf 9150548943038434689100) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 630578719186059272) (lf 16309182643) (lf 16309182643))) (node (node (lf 112711552835723) (lf 878297596391964716) (lf 8707908146763358076998) (lf 112711552835723)) (node (lf 105015642742935) (lf 7527091331768779194412) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 747682759690207244) (lf 1810643) (lf 1810643)) (node (lf 9372063017957162926262) (lf 9076734907762302648328) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 963870385950048390) (lf 1135006070465912884) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592287) (lf 9371846805035894243374) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 1130512369127571492) (lf 827459) (lf 827459)) (node (lf 9445881521099733975230) (lf 8560226076996030562318) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10847144912193109418018) (lf 1144026466477916236) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874309) (lf 9150485880549023481910) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 134150821412932) (lf 15638257865) (lf 15638257865)) (node (lf 3211559) (lf 8781623039076013375510) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 140751448506448) (lf 1006706695)) (node (lf 7717969971) (lf 7527136360068471586846) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254343) (lf 138555109113976) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 828744803935240200) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222791) (lf 1008900885470511148) (lf 8781695128555888640080) (lf 11745222791)) (node (lf 136902151184565) (lf 9150485875051465343020) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389402717) (lf 698139315632504846) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456473) (lf 828752500785184780) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 156136825651212) (lf 1144014371850010678) (lf 156136825651212) (lf 156136825651212)) (node (lf 17114325167) (lf 9150593962542034059310) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 137999849914406) (lf 1925315) (lf 1925315)) (node (lf 1157564758855778496) (lf 7674584206371291693076) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15637733541) (lf 17046683715) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147913) (lf 9298122883533751631926) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501035) (lf 1098987171132375110) (lf 8389501035) (lf 8389501035)) (node (lf 3391803) (lf 1107986674409717796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 774708756708950046) (lf 1098987168514752580) (lf 13355835527)) (node (lf 101716973740181) (lf 123155906297886) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164759) (lf 1130481580922486792) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827109511271) (lf 7305658325498614562824) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 3422724115) (lf 900815587818102830) (lf 8781713156148537688168) (lf 3422724115)) (node (lf 1564851) (lf 9371909854331165917228) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 738675560972320788) (lf 6376054815) (lf 6376054815)) (node (lf 9187586568371679461560) (lf 8560226075896518934540) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1843393) (lf 1116998271643877440) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 9150449850652492824628) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 140754334040102) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 1153040261795479572) (lf 3211529) (lf 3211529))) (node (node (lf 90068884478223274941366282) (lf 1135043456478969976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162629) (lf 9371864829330008408128) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 140751448268880) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3211591) (lf 9002947946860493013028) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 7969885243834116915238) (lf 1204359)) (node (lf 1062952877763674276) (lf 6641611579735509680158) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223433) (lf 9150548940839411433544) (lf 6510223433) (lf 6510223433)) (node (lf 7449944145) (lf 1099008061853302892) (lf 7449944145) (lf 7449944145))) (node (node (lf 13624254603) (lf 963877533244899358) (lf 7969930297422576746566) (lf 13624254603)) (node (lf 65424633159703) (lf 9297942734051098345516) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930391) (lf 1071941932593037320) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775308983) (lf 140746615717896) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30238650327059) (lf 918841538447507508) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107757) (lf 9150404811357684154414) (lf 8389107757) (lf 8389107757)) (node (lf 123709890961617) (lf 936833944711200790) (lf 123709890961617) (lf 123709890961617)) (node (lf 9335178535360133824700) (lf 972878684111962126) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12148056197) (lf 1144024264971190339) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 9371909858729212428340) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 108862053597252) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 936831191234412566) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 129754720993348) (lf 4630618117)) (node (lf 855780147877691534) (lf 7896017198347805163550) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564352149) (lf 9298167931624653324364) (lf 14564352149) (lf 14564352149)) (node (lf 68727329415221) (lf 639585918440816648) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112711552835717) (lf 819749694678155308) (lf 8781713137456840015942) (lf 112711552835717)) (node (lf 9076653869361651925158) (lf 9150404810258172526636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1130512367516958732) (lf 1827027) (lf 1827027)) (node (lf 66528440393817) (lf 9002983960264349253640) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 5972877321) (lf 864791194952532022) (lf 5972877321) (lf 5972877321)) (node (lf 8523341879) (lf 9150503890549486485550) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 1044925283906158628) (lf 942147) (lf 942147)) (node (lf 141304359002337) (lf 8560262105793049591822) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12282355879) (lf 14362632278) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 7896125297933001785398) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 17181139012) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326247) (lf 9076861016248450646038) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1071984267011932264) (lf 1543626759)) (node (lf 16308936883) (lf 109961766567966) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 9298167937122211463254) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028021) (lf 8707538817509052563464) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9597722761) (lf 1135014320024813612) (lf 9076861048134287851600) (lf 9597722761)) (node (lf 516157) (lf 7896125292435443646508) (lf 516157) (lf 516157)) (node (lf 1024093) (lf 138001058480142) (lf 1024093) (lf 1024093)) (node (lf 141303956283609) (lf 936849886958714892) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1288081172555022350) (lf 918839882200645667) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953575609) (lf 9372080992216517935150) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 1130517866820010022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 972878684514615316) (lf 3195139) (lf 3195139))) (node (node (lf 12416491657) (lf 1117010363385823299) (lf 12416491657) (lf 12416491657)) (node (lf 128107668906121) (lf 9371954895824997842998) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389501005) (lf 972891879123910736) (lf 8389501005) (lf 8389501005)) (node (lf 3408193) (lf 972867685371641892) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7305658333200028598407) (lf 783713201077731358) (lf 1044949469739221060) (lf 7305658333200028598407)) (node (lf 103916265447573) (lf 8265105202209998159902) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 738675560167014408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 8781397851398063046664) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12013723795) (lf 11678277678) (lf 9076870070726705397868) (lf 12013723795)) (node (lf 1466539) (lf 9298276000423524368428) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 138001058529300) (lf 17114587351) (lf 17114587351)) (node (lf 2072827) (lf 1153035863212032012) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 1135014321366990912) (lf 319523) (lf 319523)) (node (lf 11953832472922519257092) (lf 7896107282434980642868) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547813) (lf 138001998348358) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 7674584207470803320854) (lf 3326217) (lf 3326217))) (node (node (lf 11745452171) (lf 1144050653250650179) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 138551351017536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 1062968269717995608) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3424585) (lf 8781623046772594769956) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 1153030367398641702) (lf 1335435)) (node (lf 1062952877763625100) (lf 7527055295275178770462) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206733) (lf 9372062992111659581512) (lf 15101206733) (lf 15101206733)) (node (lf 893009) (lf 140754334613612) (lf 893009) (lf 893009))) (node (node (lf 1155085) (lf 1116999920575774750) (lf 9002947965552190685254) (lf 1155085)) (node (lf 11437512780695877238806) (lf 7379508371979579588652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 1107970729612066824) (lf 16711885001) (lf 16711885001)) (node (lf 140204310323415) (lf 8707754990291166740488) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782145171) (lf 13087703092) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980123837) (lf 105564793733166) (lf 16980123837) (lf 16980123837)) (node (lf 17248821469) (lf 1071941933532561430) (lf 17248821469) (lf 17248821469)) (node (lf 14093884496544902398014) (lf 936826793187901454) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125906229502117) (lf 13691805772) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 9298276004821570879540) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 138002668585028) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 8560181045397803286550) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3178869) (lf 972886383511928902) (lf 9463472261)) (node (lf 1071961176664227982) (lf 9371756724247253647390) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443449493) (lf 9372081008709192351820) (lf 16443449493) (lf 16443449493)) (node (lf 13724936103172250681396) (lf 6124985639985762959368) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9961448981879698046982) (lf 918828892922937388) (lf 9076870049835984470086) (lf 9961448981879698046982)) (node (lf 9076653868811560468630) (lf 105564659515436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1062934733606715404) (lf 1728715) (lf 1728715)) (node (lf 1693419988264484952) (lf 8781713103371979554824) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 153937533648904) (lf 12214362166) (lf 153937533648904) (lf 153937533648904)) (node (lf 12953575607) (lf 123156980039726) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1071946881670430756) (lf 1990885) (lf 1990885)) (node (lf 141304358772929) (lf 9076861011850404134926) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15503646887) (lf 15033983072) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745161) (lf 9371864823832450269238) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 1130517868967493702) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 7674593222366639472676) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 140753327554668) (lf 4764917767)) (node (lf 1482805) (lf 9371846796239801221150) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 9372081014206750490710) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549861) (lf 7305649318299359805448) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026924169) (lf 810743601377476654) (lf 8781695132953935151192) (lf 14026924169)) (node (lf 1007679) (lf 9371864818334892130348) (lf 1007679) (lf 1007679)) (node (lf 1810637) (lf 936833944174329870) (lf 1810637) (lf 1810637)) (node (lf 136905641107641) (lf 936825693676273676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12819095703) (lf 12886237248) (lf 12819095703) (lf 12819095703)) (node (lf 141300197728441) (lf 7896026217641687826484) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 1130531060959739942) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 891794094777991188) (lf 3350935) (lf 3350935))) (node (node (lf 101166211170440) (lf 1135024766928781398) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044953874296258696) (lf 109964048269376) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792233005) (lf 1062963871671484496) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522881) (lf 8560181053094384680996) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 878300893987373086) (lf 1107999865461932100) (lf 1122439)) (node (lf 134702591025301) (lf 9150593953745941037086) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769431) (lf 138001058430984) (lf 66526963769431) (lf 66526963769431)) (node (lf 113039213253971786519593046) (lf 936849886690279432) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 172037) (lf 1116988376039227438) (lf 9076897093423981297774) (lf 172037)) (node (lf 2056363) (lf 7084360467899201519662) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 972862741596012564) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 9003074034455920082956) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 918844280247222339) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 138003206307928) (lf 7047274567) (lf 7047274567)) (node (lf 3162383) (lf 7674593214670058078230) (lf 3162383) (lf 3162383))) (node (node (lf 1417261) (lf 1144052856904466556) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 9371909865326282195008) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324271) (lf 1062977065811017832) (lf 69826438324271) (lf 69826438324271)) (node (lf 3490125) (lf 1153051257985663012) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p38525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7405c527ba4f61dd440a87b5036208842ca929f844e4a6c7f6529d8b7e17ca94dc5bf0c114a662c69220a52f1134149812ea52b11ac8d752939fd249dc7df805324f61dbc42987e51faa4a461b3803106f548363c687988d0b07e41814681a41a1f92299c6850a661a02947c03124bd4a360bb858b052e06ca945c59506de0f2c1c8528982ee16340d9525da4ba3fb2943c37b1fa94a162c88608a50700b49105281844a06c293fc1b70c1549f611080d4a4f701f493cc0311fa949de0e98fc8a4eb0da42c4844f070949a693484a0a4e704e47a75271a2ca1fba937c8150f6949b63728ff2a4d712e420152698a4a3fca932c5990e46499491552678b321ac4932c54d0c1d118623284610991498e8f98830a4c3089c0d8525f86ce159c1bd525d8e463fca92dc6a90c02155a92cc0752311495e2148476a4ab0a5c9265253872e16a4928c55d1fa9493e017802b1da109be2c4845507090256022801d012a09bc18142bd902a1dd215dc2bb05de0af2926c1772481492e0bb8225036202fc924c7b10f0721143c1524788d20e4a922c00f001604a2921c00b025549062c0805d036548fe31386c70d590e361b7838ca47b01bc1c84291832e041c146c29105ce0a32098c467071904b60988017025948ee34991c28bf303c408445f58bf214f42fa52398afe16a291bc6270ccd48d61a382b48e9703c40954433886613220c5c175006a082c0c546af8df21bdc3a546ab8d56151c357485785c6215c42a523382fe07262d081c8a4630d048be522f90d61f4617187e10fa148b614e88670f9721343e5522b8b321c8c35452298d521a9c1598474a44f10ac318522582121112137c26f0211488e0c081f3004d488602a9208a43f0884304521d8032155a90dc58d07070da41c1521986d201841c2521780a6018475048419072210290ac2530605484e0bf859d0aad4846306876ca40b0e94902520f80fa1e8e3d1920d90a61dba3dec8450f79482e3068830a40b47fc902807c900747cc401520986d20e0c903c07d0fda4816428876ca40707c411b52018aae1bec31584c8a3ff0da40bb87ad0fda06cc33a838490af218c3e6476190ae1d848fec8190a0d47ee1968354a3f30c2c1aa484b90b61af43b1c763109547de1b38378a3eb1e848f9c8510fd947c625a84c7080947be0ba818aa3db08dc30451eb8b2216da8f4c3670aba0ebc1bc51e78efa1e928f2c60903e20c0a8f1c55d076616a28f0c6630e25477e27d83510e61477626f8404a3b71be427b86a30e5d476619a811102b1475e32f864d0aad1c6e37a86710e35177e18b85df0e09475640f88210fb9474e37b84e10caa1c5a8e8c3450e61473e404879a8e2b138c38a47598dee1c4c38a86270ae6155a3abc0090eb21d5a1cac0730729473637c86890e5e12dc31851cb8a121c848e4c861102d1e1e4268786872b0dbc238859f0729471e1a78732a38b157c0c551a386de468a8e1c34b0e5947062338392a2bf0014000915ea37f096c18151bd89be10228ddc65d0ddd46e61b783c70b2a0e4a8dbc253056d46d62348394a367007409551b190a220c28d7c0f1025d1cce37c8732871f0dbc1c751ad885213228d5c1f1042933ae6758ce909911fa640a87e8a353214c3d1438f88d20f141c751a7878e46962ca919ea34711a41e283928f5703cc181475f8ebe1eaa04ec1470139457e2ae85a922aa0dea3cbd15f0f2d46861b7838ea33f0dbc1c8519d8e0e1d428cdc59b2333168c11c518986de46228cbc193004d465626b84d115e5464e2758ae2a30346043cb51918bf608f23b5c76b0f2d463e2ba85f28e031bcc380518d8b7e18128c5c6f9039216742d08732a313168c1c8518782fe07228c2c0f70251460e0788128a303218c40b517f8a9a199a8bec1f1047945ee26f8442a2f30dbc1ca5177a2c214228bac36f0b460e528b9c17f0b4607228b8c4db083610128b7c73b0e7a1cd4600516d885211228b5c7e70efb21143be51698e721cf461d51678dee1c528b2c8530fc9201e4318806a2c71e3440c476b8ed6205c2845161a22a20628afc86310a9202e410880a90131d8c404515d8fd220543d4515b89c6102a8acc31d2279455e3e2884d0f1d1cb637c872ca2ab1f944298832a2a718ec1898702a2a316fc2f8514f8f8a213442d514d83e208e28a5c5930b6d45262a3854d0c09451e29d853d0c0945163b3885ca287027c2e6913c9077166435447658eca20ea892c315224945064308854a26f0c4489b513f8302060c181513d83e2086a89dc3e7099144e637b83250bda1c5a88cc6f3223144de37984d70c761c0a89ad11d06a944ce3eb878d90b21e323dcc32103e206448988401042d1d563aa87b903dd44c60c8912f864208523e1c8590f8544b61b88373099144ae1369120a25303ec3198444a24f01cc1c8512589ae1764382512384a644860f883210605447e26b814ca23b44543eb511b849a0a7288cc4d70e051f7e3d0860d90a21eb2305c60b0a8a18323b4c7690fbd20963aa88250a71445e2148444a22b216442b51138faa44464318796a21f21a43cec8210f3921864318860a21b027c10d510b85ce0ada884c321042d3bce43088630fa91e4e2758a708ecf1d9c3c94ef19de21854779510789a20c2c0a6510589d60cbc0ac450d87ca100a285c50d0946142a881c415184d) (ReplayFast.packedGroup 6 0x4462768c59f25a120de1a591da8fcb1be48ef47b780ea45ca3d6c4e322710f3602d80611e150de617b82f1056d00060008fdb06f2016c7e44391846a182a10fc42908e5000604a821f00021acc41b8fe7079a3dda000c095259a0002158c0bf0efe1f8a000c2b1012a0e447ea83cd1fce0e5c7df858102ee478c419883110a621443f287ad0f6e000401b81b11da2089406b8f0c87230dbc04a821f00ca3fcc1c84fc9a5463c327bbc46924d1211e3a786550e9920de10f82b10d721aec7e48ff11fde11c42cf82a7247d1ede1bd82b0836716040bb920b0365087e3db8fc884330864174821e8f6f02540e88f7705623efc0bb805d1fd63f9c8ba92410f6e1f4c41b82b106f216047ea91e30d723fc47f98846a2eb0ac402e8feb1fce16040bb8293052e3fc49518f0d044a06c43db87d3106e0ac496192789fe7494c1584feb80ba3faa7f6c069233d3fae04a8379056245d41e68f4f80d21a1e2cd919e86f30ac47ed92db23624abc35982b11f920de47f386b90d763fc47f78ff3054e189c9544379a3624abc7e492951e9e49441588fdb0afe0da492e8ff10d6a3fcc7f78fd500764b247df861923fe3fb442887e306f218741f686871fd54b1e2df85eea4bb3f248d892af0d660ac423582a70d56186492e51b19fb60ac496d8f7725923efc7ed927b258e3fc23f6c57f0fda46c491c52af85623f6c96d809524a24b4c0bb82b11fb615fc91c883110a21eb40d88225255d448e1a39122a5b70e747ea52d981ee04ba964d2c91f914b1607892c4a5a702547df92cd83a23f22964c1d10129494692882b0a58f0ac430c8fed0b32211a94bc7d30f6d4a5604a82b100ca10fc7f786b51fe20a9c94a47ed82ee0da43d687ed03664a5c1c252c5856604ba954d2a905614a8e06e809488c31664230526d8a5a19fa905d20b0b5104c62cf8130a49f1c1c333437b86ce15741bd445186d21142730c177046206c2699c36706f534c60bb81b288c31c8c35341c980e205fc15981c8812b3f24730846124da11349518fdb06de0ac41df85a51a6634c40f1817f00ea04dc7bb847105463fc42be86b902723d3c078918302be0574786804f258a01f4014924f004e025413b85f8a58b0ac43bb87d3106e49e2961c2b10d661aec7f78ff30c4e4aa69159174a5470ac41df83690afe01541c287f30fda205442888350eda4a1c9548feea50f156c35d9238a4f3478c7ea526d8562398423085a51f9249b40f1527389b214a2936d273026e3ddc03882a3235d11462288384a4c305dc930446188c23f9a929c59b22e9491e2c09280a36b01bc8bc519d8ab61ad491c51758c323fb2423c2b10c3a18647f58ff31fda1ece2df87230c0911962e084c888c30ac42d281e724da0ac42d281e3108e3ddc038846106de168c8da4461856216940f388471eee078c7308fdb07ba015415883ab0afe0da4151807102fe45d422683850fda21443b6919d1e9e03c423280551a6634c421e8461225a1ecc014924f012e009a8cec05505620eac016807ca2eb12840b6812c908f0ac42d281e703c63984028884700ea168c8cf83971faa212424a84671fe215f489392530d6a18747f98fef1fd60d8c8ce512780623fa641a8775902a1dd403e484980ea45d2423ce6100a20ac42d283dd24d249e41588fdb0afe0da41d5844d240e0e123d9c2b10afe0da41d59269089a4a1c1c246878ae616fc341c7070bdd0ac696182b1072e3fa42ca836f224e3f247f486870dba3fbc3688ff10c4a4b142c586e71fce1acc0bb805d08a60a5c341884710721ecc0d946879fd24b0c2ca836f05620e5c34392cd1cc11a1e7f492c30b2a0dbc1588397224e1a1c962829725463fc2413c073248d1a1e1588fe925a63f541b3856d1fd615bc7f78559258a014c0bb92c30b2a0e5c963806f1e1a08940d687af0f6e214c3e9882710924b247f8858b0c4a14e42dd8fed071a11343438719228d4b5e21b84c8a5933f5415883b525923f9a96ac59525970dbc9655127a24e3dda969c2b1072e3fa496185950b6d4a8e96492a2a5a30dbc039847107254b267f492c30b2a0dbc96482b0a58b3fa4961859506de0ac41cb92c51f7d4b3e26f8444a59b01a41c852cb872e0e42964c39702614b1e96182b1072e46947f452c580ea0e428e5c4e923954b0e7ed92c31f911dfe428877ea5873fa40ee8e6105620e7c7ea52c182ba04aa3e6c8630f9a0b8a940c17725014afe31386a6a50f1fbc42987e5250d4aae2b6929ca50f4aac94352bd8b0a0e0a95dc54d0c114ae61b78595079e0e42953d2490185112e34192a70f6d111e22384af08950ac61588e611fd207747e452b787064ad606187830fe14ace29e8608a56312fc25c8472a55f037478652ad85d208da955c43f2559491e2ca836f0796491a94fc42d09914a4e2a4854b004d49ee1b4829704de4a24937d26f0fe547061b7859307964702158cfe905624a4a93bc6890aad14c602a9274856314c429592ab253e49dc7df805324f50aae15582b106054a7e298852b1fb6015494f85970b223efc7f6927900fa1dd440a87b524c14a7e7ed8055255649e403e92771f7e14c42958775102a1ed40d88221253d4ab67f785671fa94aae7f585631fa94aa603e8137027200a47e48f771e9e09fc2fc52a78fa62122952c853104e14e2421c85110854a8e09b8fe6a543)) (q (ReplayFast.packedGroup 6 0x4a0c7b85303a1ca4bfc09c8ec2a5074bfc761930d25fe3b0c099930321e24bfc76192ed20564c242c09283217243dc2cd8fb700e611a48bc5309a5fe3b0c87b83bd0756435c85c859b1e1a4c1a981d2ff1d8600b4976902b1e7e013c98490b90b1a4a043da82bd260601f2976d34125da43c29a6c56b08194d2e2b792ff1d860e5c1da85b70db64392974c0e725d14d0697f8ec3212200c487b859d268242e403a92cb0aba3cfc9a4c04f26354d0697f8ec326824bfc76183ab268f15fc9105341805e4d029a2c55f25f54d0e2ae931aa38b47143b75341a66a3ff299fc2e3267b1f5c1aa533b80564ce6027807c88bb118c22e84c8a66f0fb48fb50fba5fe01f476150f7a1ee43ec30c90f0a62f4bfc7618133262d4cd60e5905ca4a709ec08450fba1f64bfc761925321724cdc1d29334a66f424487b92532172161497f8ec30062488299ac0e121ad494e97f8ec324a64cbe02992eea4a743ec98590d725fe3b0c9979253266700c4848532fa5fe3b0c1d89090a4a743dc87d930b21ae4bfc761807d0ede1db48b2860d24c240ac99792531e014cbe84891df039e3ff2930c58724c1494e06c90fba1ee4bfc7618f3f009e08a487d877f0186023c78080e70c36435a87dd05d26624bfc761804f21ee1db43d0807d26663c0404790fb1ee24c2485c858503a6494c81550fba6663c0497f8ec321220ed4872843f21f6159c97d932ea667424497f8ec30762039c86b5331a5fe3b0c017932f83b23ff2996c587103d4cae2b786d50b6d4ca603991a4a64f0fb4992c56b23ed4c2e2ca930aa627161c0159312a3bf15ac8ef53238b0a4c860159220a63f0f942e5531d84a60ae298dcd3326331fac3bb807ca62f05747db531580de4692989c231262301f490881b0a61f1614910530d82724392985c3c71fa94c2697f8ec3026604e47db882721c94c1e0998fb6a60b4bfc7619303873e424297fc0e325fd4c063a9877901514bfe780905d03ae07740e88ffd21e240ac2af92fb0f4218348d88f3f01be4ba297ec05924b54bee01a820523dd4be62268386a5ef094c1a382b8a5eb0c8489e52f3816a101a978c0610b1a4982977d02b25db074c82e52eb8ad647bc8ae8d32a57301a495c52e98c42435a206c03d1a65101e20384b108193f5e3918fd690b31634030822710b14b9e01d8376a5cb08d42ce9186a5c70d2415c52d7887a4b5a228c05f08a14b863238556a5bf0cfc1b252dd8a0e1d6c40c52b580b63f9c11492b4a5b7188400052d384a60a1a968c25b1f91031e0fc8556818b031c00180c4a59b15142f74ff38b323fca964c65d088145ae2b1808f006e0824054916b23ed4b1627f8170a5871dfc05f52bf86960c0a95ed1490d614abe26e870ea5531e3488352a780ca1d2a951c59b22f14a5613f8440a5131efc3c5528789b2110a93dc6270d86118293cc4db080549a68b2837ca4bb45941bd40f9820a03e289cc0372271446602d9118836b163411281b480130024061525b811e494e1128862a4a3044c1c3524b967a046458852498b261b1495f52478a5647da004c783001149069388384a47f110c91ec4bf080948a603491a0a44f01a4426521b89f605a2905c3e7013934be6968d2f0991481617b82bea3ff3dd414b8fcea3d31d743da51e1a2ca0dda8efc3f123ed476e3ea8354a3a320cc8e2d1651a6546c602c9246a34716040d8518ba4de3f6a885d10b06c945d629291738dc212828a9c56d0b6d44e61f891e890b321647df51258b621b3c36d86310aad44667df858d044a21627f9d1490d4d3fc68a391ea9faf45242304fd3a22a203a431c0c3249206c242cc7f5252e06c2429c8531fba0e647eb4853875a0e847e941b5a54e06d2428c5a3072521362ca8392908b162c902483d8b32496a41cc5a1245120be02c924a905b05fc8c5482b80e24b12414c3a7250d20860279246903f014c940481580c249ea137c36904dd204e0ba91c48bbf1bcc2ef48118dee478238dc4ed0e3506260ba8188831f05d40c7418782ea061a0c6c17503190dd61b3837486ef0d9c1bb437d86ce0df20dac177036906b60bb81ac870b0da41c241b182ee06c20d7c177035d1c7637a871c8e3f1bd438f480f8de644923f0c6f322a51c0e379870287030da41c0438786d20e1a382c6f30e091c8637a87208f3f1f843cf47958fc21e523ddc8210f751ffe410881e8fa720843ff478990421e223bbc7d30eed1d7640a875c8fe720543f947fd907a1ff23fcc83d0ff11fde42687f68f8b21343e2475b90b21d6a171c85905c51fee42c87fa8f7f218c3df47c990c61f22128c83904a1201642288048ef7214c3bd475390a21d4a2c7c82f0b1d14e64168538901b20ac29c47cf905214e2255c81309551efe40684aa8f772044255475b901e12aa171c7cf05c509463df825083df1eec0f740098eb600223a9c75300111d763ae80089fdf15342f84feb8b360e327f3c05b25793f6e03092888a630ea42984fd586de48f27e4c6fb244d062e2b2818a9f7f018490d47158dee1c527bbc6f923a10e3e039838e9e1b01cc8d140f9828a03e2318c6fb0c6107f60c081fc8e571be4395472f8df21cba398c6f90e610fae1b883ea834b05f40d245cb8dfa172a389c6f70e251c4637b87108e1f1bdc387439386de0e4a12ec18304b905a60a181688e2f1bdc38b4f0b8632) (q (ReplayFast.packedGroup 6 0x34ca9f9c7b52362188467380df1bbd385e6d4836f1b920e742d28d6100c200dc64a81e504fa01f470b876f22ca497a9f6c145028e05fc01393ed197e4fcc69d81cb1b094fce6d48037040a4fc69f98dff1b5215ac01b836f1b92075464a839f27e14fce1b78dc91b520e7440988bd0f52022c15e8c9500aa01f29f6c4b5098e102c9f6820711824fcc9fa93f78c3a32f29fac4b5098e102c10388c127e6074c65853f3840e15941b7859d05d612d401a83f51b2e18746d285d71b6e235c38b932b03aa0e5c64093f180aa3eda9f6d3ed041223041fa8d2b039e4fbe30e8da4a7db32ac0e58cb0915f05140a388af115a009a9f5c20719554fa60898156902313841918810a7cf029c0a753e58ae611029f1c4cf226a1c123ecc32b05320d543e587d8a7c31bf49efc5c509914f760c0817f046d4f6e2689282a7b3197422353d7823a048c01353d589d21bd4268875aa7a710a423c53d18852124422153cf837e078a9d6c28527594f360fb823ca7970dc420153c98c9e19842ab53c789d241749e2d1c90a0d4f0e27384e917fd4f061f183db0b2a45e282ec33720b94efe8b18506a77b458c28453bb82b64ee68c08506a76f0d0c1a8874ea76b41dc753839f21314ece1d883af1d794ec68408e97077a423a9d7c5c107d54d4e17482e503724d4a9d6c57703494eae348823f89ee1cba11dc23f05e208ea9d4c1b705754e9e334872ea74b0d1c9d1c1b727430de411c539f8ae206929cec76909554e6e1a78730a73317ec0d3834104714e5e26787e0a72b0c7c8b353938bfa4e4619e84f10e414e3e1268298a62f03ec98b538d89a61c129c5c27f0ccd4e2637a8673049a48bc38f40f38c5a03ca425c67110963c2a8c8c0bb23214e1e0db823884d30934134505d89d241722efc4d30bbd4e16170820104d14e0e3a093818cae1c4a9bfc4f50e654df60e19234a6f71d74406537986624d062769340a6ef0cc438f480b901611629bac19104aa0a1a9adc4dd064a13d439b834b22ce1cbc39885e326b54dae058936aa6e707c41a7823ca6e30644143536f8b2e16da9b6c5fd0e414dae0558026a6d306440ef536784a60a2a9b2c65526bd4d8e2789090a6c3111425f8408a6bf0c943a084dd0e251f4e3e983f6a29f0c4c8a78702a6bb1f2c3cd535b8b321d629acc8610e414d4e0678236909f1da442753418ce21c7a99ac31909ae1734382533383224cc43838216a6630644144532f885211d298bc63305154c1607d828ca60701b401352ff816a086a95ec59925794bbe887815aa5d3167c1c65283820205328a7d14f04d5026e10d809b0b920faa913c28f24130bdc10b50fd885211021fdc4a707f543ee8a08702a1ef0d0411e4435886a1322878c67d0e3d42e608a829ca1230cdc82ec6730e3d3ff6068823c82771e1409d480b901621a27bec59f1fd91f4e3e9885c9e03216c3b186c09d870fac26447858f1a1e12737c21503ea17ba07ac04901e9394e0858669057139360db82369c3b01cc8d0405f9c3a394c030805f1c99394e70e8e6f00ba394a70ec05100a601547be44638ad64bea1e7c3cf244d0d7e87b846306be3c0497690b91c3a16349774e1da60a3ff487b84631e024bb485c8e1d25fe4824761502b8eda47cc1c14ffd86be4cc482e4f718b1a06c2780d2ff1d8638741cb909100623dc47fe856b1f6e4d047804fb7a41e4bea7b8c35f03b2417270ec35f25fe4cbc761435fa5fe3b0c9748ffd06be014c999435fa62e42e41af8f7121ee166c231806f25fe3b0c8bc928306be4c0c7b8435fa62e42e487b859b08c601bc96592ff1d860d7c70e8f0100563edc15e90fa9f6f43c4848855d262e42e41af90f70b36118c03792cb25d23ff441a93349c3b42449748ffd009205f41b7846300de024c01380f11f6e43dc878859b25964bfc76180310aba4d4c15e883526b10d7e359905d262e42e487b859b08c601bc96592ff1d860d7c15e9091006201f21afd0f125d23ff40e5902b0b0209ec98b90b90f6a468c698822105260b5487b859b1c3a386c305860921fa1ca42a685c706be0c0c079c0f304b94d669748ffd21e243dc2cd846300de4b2c99ac5a90b024cce99a902aa62f4bfc761933325fe3b0c87883ab0afe43ec3b6860d23e64c5c1c2534f80da4b92960c06b25814c5e22692e91ffa4d3c9ac8fb7266a118c8158fdb052604b48d79316a6b3045482e8fdb039640aa9a7c46300da01ac8158fb7022a3f6a07ac0f502114c5e98b8f70a5d343c49a790b925d23c0497f8ec300aa0eac9abc02f241e4d12974d2e921e14d3e231934f01b23c029aad2e5046a049406a5353a5fe3b0c9a8c05100f94d3e87890f70b36118c03792cb25fe3b0c0178185268a079c0f187a925ca0af4151807d00a23eda9a5c05300f94d0606c8462a60f13d4397530588c643dc1cb92ed260a42e2976c06f0d0d4a0e23493068eeb1dd43da521fa43e06c279fc03106f5118e23192ff1d863cfc0279091006201f43b6860d25da40ac940846325fe3b0c79f804f212200c403e876f22ca14ac69950e5811e06b486bc0bf022e1d5a231d09125fe3b0c1cf90b9076a439487b83b721e216441cb83b121ae0e34231934b25064bb482e86e70b6e148c21e853d228e18241a7872f046e0d8c3a882e90e2d4c363b6860d10414aee2a392baa61300b41da8d32a507) (ReplayFast.packedGroup 6 0x15ec35986bb0d7233b425a84c318fa326c6518c9f1e7f15cc31387072716110a676c0030af61ae435d86b308f600c4a1a8f3f0fc647cc30c9439269633b4a1b848526a950dea1b8dce99db33b42cd859f1c4550e6001857b286a186435c86b308f612d426185790afe16042208ced286f12f42618dcd1ba2374c6a887230c4e20e2a1ac0310aba47129aac055070915ee9aa876f057a459441a857b23c54d56a1a855d1e7e4594419861923c650b491c85790b0250dc6768cb51b9a37446a8933b054a4d3c66e4ced88f612f4261814722f250e46b484771c4633249aa933b19d950e61ca94390f6604dc68f5439826e3482a1bcd871b1e1ecc6c9543598d631f4a1a858118f2072c63b93450f521fa42bd5435806e15748e885a88af715f42bd85790aba4a4464b8c9f0f66328aa19c5bf242550c607483d8a85f0dbc1ef5295828a12d42619295021150b62be86b90b5150ae2a285f2a85305140a184690255509e0ce8214a84b14941b181709c271b6c7095293828a051c949542384720352a0ac07d23c21dba9ffc56d07a216da892c5bf224a16da709c6e10e2522fe0a281430255063e0c780df917e1ea2001c0df05d60bf410d80031b52505464a804327d6384c04380e91b92377c1cc8aca9c27000c06f9415192a384c04386869c27000c70993ff0006037ca0a8c95008634ec6d48cbf00524b5423187a90fd2477ca0dc0e91bbd505600180df1b5232fc014941b1bfe0edca1194150c32384aa0ad3ed046a50546b054238006037c6d48029197e506c6ff83b70aba339c8e2933aa8430f14343541b9b52506c69d941f83b23612a0dc4630f520af4a0f8dff2836372402a839f00f9507e23187a9057a0edc99d807d0c32339c0298e1327da08d46b0541b88c61ea43f482bd25aa4cec8ef8ce72616377aa01c1391bed4fe602084428ac7023c054400381be000c04285630fcf187c64445638006037c04293f9041200a4a01856307ea0384636808f01521df43f3837ca807037c001808519014fe6635861d197a077465853f7896a130c22146db8ade1b6c2db400380064fdc00193f9196a469c0019402a7f3000c9fc80df283e329ca0d839f1965506e014861d197a015403e876f0eda46a4306941b039e32bc2c69280a83732ac2b2941aa83f00a40708cb9074a4fbaa0dd3eb23de32aa9f7c055028e050c06a8235195e35062c6931080074fe406f8029000635049f780552836187467193ed046a35742c69311283b0e7c6d2541b8c3a36941cf916aa7df4fbc30e8dc4a7df166c8cf839727de0384a0d53efa2d64fbaa0dc61d19c535066a0800300f24fe406f8029028e050c075861f1bb636f4976839701aa08d46aa941580a616049885407872e0ef49768dc49a83131c25a84090006082403c82eb05fa086c1bf94071a820e941ee8ac8a80f0fcc6a0c61d1bb5000e9fc80df005235042b29415000601547db839f27f70e946cd400380f200a4001839701d64bb4a0340038aca4bec3d2877d04123edc00193fb015150566a0856525f61ea415e93f901be00a40a38143234e506c7db933b00aa014c66e94151aa1506e1cb9407073e0ea46d084b5098e102c6db85210845501e2b292fb0f521fa40149406a81b1b846e95407a80e365a98ccdc1076a365a6a0d3f90412037c17582fd0436131c25a940d1a8201240cb81d908164c645509419820233ca98cc3f51ae13506104807900520bac17e821b096a34940ef805326321c5c6a0941900f2131c25a840b15ba35143718adb0c76012c0838aa0a63315bc36e94190b2216dc69583970ac64c648fb541987ea34aaa0bc1470286505611a80d4a81b073ca06516b87ea45aaa09c0dd047950461cf8daaa81f33e40998d111ae250261519244a7f3037c9fc8615281150360e98d26a81713ac9dd54099a7e1594661818b0f521fa466180291b56501e1fa837ca7f3037c17582fd0436131c25a8049081618546d58cc31a0e0fd4104819702022a8245fc7e906f9037e0a2814701be22fc0be802727f2501c10486151985501e25a84c708160bf41798cbf1c26501c11c8d61044e029c47a5407839e4ffe30c8dfea7e3038411e48bf81be0bac17e821b028a0bcc0a3940927d622fca03823d047205fc01393ff27d632fc69d80a527e1501e9f588af028e050c06a8145028e50140bf88c9004d4faea0393eb197d502626384b50815501e10282091a755016a028229044a3592a02c4c7097a12d42618cd5044e33aa9f6c1470286035270bcd4d044a336206fce1705d60bf410d93ed028a051c9fc8207041232ac0be802701be500e30f8cb881bf08241b78cb5196632bca0180610b1a037c6358031073e4c42a01c54f0a92500617e82f323d94c460a3814301aa088498853f985d60bf410d93f8a7ff03849fd53fd865e0d5245fc145028e22fc4608026a7f74fec1f983ef19654fee65c83f51b354fe60a281471192231401353f585fa0bcc9f9c60901c208da70bc2eb05fa086c0a28147197e385c013817d1a7608144624e1785d60bf410d93ed1ac232fc0a3814306de36a46e480370b1a018470b8d3b040a15ac8f793f30f41385e6b0836f1b9201842c68da9006e15040a38143034a385c6ff81db192a0e7c03e876d27e7183494081b124fa339a70bcd6106de37246d48037073a157470b93f30fd2)))) (q (q (ReplayFast.packedGroup 6 0xc2fa8707028e05142b685f30a9e154401381af05d6050c210805f06ca05c202fc4c3097a11cc01481450286074c0ec940502e204ac1a9805f00fa1dbc3b891a90f7a092464d8cc91976467465a4cc9840a34fc66993131a49326e6648db308c6350a2dcc0030bea15b42f985450caa16da0d7c8bf192e31ac17e82f3035e31e411c858727da4bf463641af917e000c63581af0b72051c0a280030ada17c42a8854f004e15340e7804b19461b54083866698d3479c05445b9849e320464d8567192e0bf41798c7904724fb4636805925ca31e463b92fb0fbe49820d7cc8125ca325c2b68c77240e33841f685f30b7206bc127c1d318f906be63b856b040a05d41b38c9718d20bf4179814318f208e4113858708c628043d087a50142183441287bd04921d540d7824f065e0c2c99f520798ee15e42cb859518f23214113806108c61f7c0d84ce188c615ac10280370f4a1ea43be87e90ac647dc6368397261616dc642929d0736323245fc0030b7e22fc9038ce0a6334c641d4839f1b414a7617584b51c2532ae017802b1955481e2b6929d0be2164417584bd05e612d4302841d0b6e1cd438986c50e5d338600188bf054632f46488da50056338469b84630ad61ea415e92071f6e4cec0298ce3282e3572903c397073e1a1c6e24ce1992215d46708575253a481c9ab804f282e338a9abc575253a0fb46d2807d0ede45948fb85671c0e4d5c9738d00a6af01249d652079aba1074029868700fa37143b680e10b1a383e306881f19c522fe00182a305fa0bac10a9357271632f40ff857519c222fc01592070b321ecc70752079be615d40be85bf097a0bcc17c84c31c1646746e2836f0b361a1c2ab86050c621cbc383841d0bdd467602a92070a6122fe01594211b8a01548ce857925260124680813300fa34643b688bf23e611349aa519da8423714015940d1c16162402a8145028601f43b691f304de4d548ce8d18a81b50846e2940d286e0d4c70787230a421d3aa1bc055005601f494d877104421ef4124540d8da636029fac5910c094e2e00182eb05fa08540e785bf0b224fd29abc2a305d60bf410a92e519214d1e239812b05714b960ec8c7c99c30e5c3438ce1190a3204648839b0b2216dc64691998dc2328a670c39719c20e7c1da8dc51b821644a0685b699c30e5c6cb8da5075216442db8da10dc236da151c2a319c246641cb868724fa0efc1db83ab25b549f6642839d1901466667082a3072e466464483a3268e32128ccc2a319c20e5c1de83ab268e36f26f3cde7076e0ef46cd4de799120ebc6404ce185464e2c1db86838c3236aa2bdc2fd05e6051c0a180d523323f52151c57b0d06379c972802b054633841bdcdcf00aa01f43b791650c320dec6d54ce1854615ec6f38ce105fa0bcc0a38143078a467c2d1823901aa50145944ce18c3237e2668c04f00a233847868cd09b9f18646e642a38af6379c151927d25b61a0c972802b000615d49ab94372842373c2bc859d1aa2014c988807d261a33726e7c55d0b7e00ac30487b31ba215f4a1d876f057a459441a91f70b520fb435a85ef0e0e373aa1dc02b267601f466e8053046a3542a1bc57b054649f42d28dc1286e1a1a9abc5bf0aea05f425e82f326ae37041b7859b0aae45e430286990e5d4d5ea108dd2a5b73684a108d96a4fb000c2df86830af6379c15192e5005615d42bf805500fa1dbc3b68771057a1dec8f987bd106a4d5422692db1b424d5c2ad8daf1b6e051c0a185210dae1c1c2f885ef0ea207fc1f683530ac6092493e8cd8a6af15fc0a281430b521acc6db8fd71b6609bc0958d10a5b71a0c2bd8de725ca00ac96d52e5997632cc30c8cc30062508496d8cb48547379c341857b0c320a8c65d8cab198600bca108cb525b632ca151c6191bce1a0c2bd802b25ca0a8c02a935700fa1dbc8b2943586f634aa972c4c7097a12d426192e5284234fc9ab804f01c233aa972d43b1a69379e6f386211971379e341802b1bce18846de8d9b25b701549a14de7898e12d496d8405000615d4341802b0af64b942df85ef287a50d43b791650c42366c6f7925f0e0e379aa1fc22127d950f63108dd6a5cb188430c8de2a5b71a0c2bd92e505464b6c9a2861928761ea415e8621286a378a9a3d2ed01d54b9601593468547169426384bd096a130c69793570c32014c02780511b9a354466e8d1525ca0a8c0f3543ba6ae1864029804f1bf23564a0b8ce0a87333e4a14d42902663442a1ac02b267601f402980512852342ca0b8cd08d071a0c9c5c619192d4ad60708c88a4f7023c95a46838006328c640857b191a31ac67685bf028e050ca108c850afe49b464f868327160354636805b24f54e2e93d806100b631e411a8c6ca4f705140a1826f070a31cc8cec44d02551a0e01b855d0fde1fcc8b291a9106a47dc9a2919d07da31dc64d85750d0549b62cc87b299db1884644457b8af632040018ced19664e2c30c86211b56366c6db85bf286a1db48f9884324f6365c2cd91790f6618142268db30e3215f4936942ca4f715fc298882926aa36cc6d7844d24f550de0be8145096a130c0a3942f004e01242215435a676038466c538b805620cc41a91a9057a4d1403e8d2b00a635c40e58d4c99db11ec00186b30d761ae46764f3f854e04a2676c4b5098635c46d78db71e7e36ca2bdc47b0006) (q (ReplayFast.packedGroup 6 0xf3602f82fd028a0bcc0a388f5100a08dc1e68caf194e089447b899b810a009a1e6c2f305fa201411b84c711ea0bac45782150546017c25a8cbb080a32e41f8899b079a08140438ac8879b34941e68cd30b1a023c11292b6933705140a3899b004d32ee1cc8cb99a5633646a68205044a2a422dcc2fd05e616e247ac54f05d60bf44578215000615048c448af80be000c17e814505e6051c0be80432526009c402823711f24a6ca02480581ba017a2bdc36f00be32d46cb83f101ba0dbc6a882fd05e608dc66e822511e90a8e02f8145028e0a8c6de836f0af605f402180268af7355465c805f05fa0bac17982150002081406e823719be089404288ae8547355402f82a31972163403081470286035492d8cde85470bf417980dd046d017e17e82f3028e050c02f8cbb25aa017c402857b054646740e98d78997732ec00185bf0546017c2bd919d0b2218244028c891b7a01540d782fd05e6465c11b8d411aa9465e00185bf0546017c2bd919d0b22182411a80ea9977017c2bd88051b7a32241cf8d9a900b32ec0d78cbb0af6201465a83a500be48842c28cc327de03aa402c2a300be15ec8ce880507e20fb4001856d05fa051417581470c3610546d58db70b7e164495586050bde085439b817d137e465a65dc80518d60fc4640480580060a8c02f857b233a131c25a8805240e31dc2028cbb2556051c0a2817d133e465a903c80505fa15ec151805f233a0bcc0a38143240e093c96ad42301d5481e17582fd030a085400182a300be15ec903919ca59715b496548058af620141d283b11b2d4b2e2df85910be232ce94e85b6900b15ec4028cb500aa06bc659924f80fa1dbc8b2924999e247da402c2a300be15ec8ce8003098e0bf417584b5005620140c288bf042a10146cb92ab264636aa908c7a3030d201602f82a30af6467400184c705fa0bac25e84b50986201410a8d2f264634fc903d1f12555201602f82a30af6467440291e183b235d2402c4c700be12d420291e1005615ec90387ef0fe21dec4028563028e05140be81430832134456a8c0914c2267c1ed84eb004e11ec283819d277620645bd82d70f1a4a0a903c05f054615ec8ce81cf03b23efc6a451e180be000c151857b233a0814903876f0eda47cc90881d923c235d2908c4c7097a12d42618d2f1a4e074c7df8d24a3c34c8c0ff802b098e12d420292ab23c236aa903c05f054615ec8ce91e700aa014c6a881d31ae9479e015807ca3bf34fc0ec8d86a33b32f46488ddb1b8a00ac1d28055233a50546d2519d87e23692678c52b244115ee151805f19e232442bd8da5028e05141b7817f004e00a465e8ddb117e34dc0e58d80917f0ec445f4cf18af6017c00182fd05d615b467885bf039e08548c4d1f10be533c62bd81d319e145fe8bf8da10762375a8bfc3b50776366a678c05f1af2186c6c34757842a17d22bdc05f0af60dbc26384b50eae101467847578eae017c6accc891977186c64b475780be15ec001856d06de131c17e814505d612d40a38757195e014c6ac8405035e01f43b6860d24c232ec6614df380fa48449304d598eae017c65c83b119651d5e2bd92d50ead350e6aa83b11a9933c6001856d05fa0514175814719751d5e02f857b000615b41b784c705fa051417584b5028e10143ab8cbb8b7e17cc10a817d232d1d5e015836f028a051c3ab817d004e012465d805300fa1dbc3b691650c1a49846f18dab1a0e0fc49734cbb8eae051c0a2836f02fa009c0248c9b99e204cc09c8d0b104e35623abc02b0eae35546a68d25117f118c8ae91de8eaf00ac029807d0ede1db48d4860d24c234fc2318daa8af7017c1518cbd1922376c6ae8da500a600ac1f883b100fa1dbc3b691650c1a47dc295881f036250fc671405f854622fc02f8cbd1c0632440158cbb0eae326c6ae805324c21ebc3da91a9057a01f41cb857b19c6350c94980491b4a118c69b4c9b86de05140a3817f0b46009c0248da51a6e118c3d482bd1936350e965933a8eaf0a8c02f8c91197622fc6a1857b197a338c7018d011b4a1d5c8c48d5c8eaf0d9c047804f005605dc9899261076a1ebc6f98757071e03b468c4d439a020f1409c8df299770a8c02f8cbb1b8933860a2804924a53326a048d1899770a8c02f8c91117e380c65e8da5073e49ec64dc0e119c5017e45f80e105fa0bcc11e8147028a0bac02f821502fa064c0e78027280a23e2478cd75073e35c22dcc23927d906be01580311965017e45f82fd05e64fc464d85b927da22fc001841d0ada469c0d7940500bd06be0a282eb097a0bcc17c84c30286165c0e991870b6e0d9436486e1268d017e00181af0b7222fc20e841f234e4fb465d805f03be1b9c47893ff00964a4a478c4bd02861b9c16393ff0942460c2c993d280bf000c2b68145028e4c6447888ed004e077c169914b00bd32ee0a284c3028e05f465d931911e2009c024917a99770bac17981d906ca1b849ff9293009215b425a84c30dc24ffc2a38197249e112264dc5b90286107c0b84771a2fe17c22dcc4b50b72130c3b883d108811dc62dc80030ada17cc2fa84b50a8a130c2db929d088116e607085b9078e0f4445f82f3097a000c2fa87070e62051c0a2856d0be6153c2a880270a8a153425a84c30b6a1dc43549249107211d415381df00924f423b8c8bf05e616e41e383d1072e) (ReplayFast.packedGroup 6 0x18346ff8d1900e2357479fc58d103d37fe6718cbd00be338403c810b1bfe01da70dc5bf0e46181a6ffc3d519d249ec7018df78b3a16fc6efc1b90c11372630c8cc29b5333a46e28d85876e365a674c3ab2839334e6698fe71a7d338603c805f00ea078c179805f00de0bf403a823700e60134005807907aa07940da8ce11b0a33a430c8ce29b0b32a43b6860d1a0220849968e029a03357430c8d6499c334041db8d1119c204cc67c4d6180de03aa680cd1919c204cc6804ca980fa4cec6544d3ba2ee1c1268ec59b0c11339e09c8d7c997f1a8c15f4c95a4962882431c2eb096a17d42f985730e2511460a281470a9e154401342a381d2038c15144098b3218221eaccbf0812377c6738c95079237241ea8dff0afe0f4c6fb8da910c634ec2b58397028a050c6b087e322ca47cc4198451285a347470d80651e7e36126b0ccbf1b52218c69d856b007a34161cb8d3299cf36a44318d3b0ad600f465f8397238a339c6e480551b52218c69d803d24de32fa673cda910c634ec01e8cbf072e339c03e88631a7632fc6d4856b007a0e5c8e24ce799ce34141b7804d00a635843a980450005339e2048ddf240e32fa431ccbf0812377c4318043009232546828ce71b92481e1e2940299cf218c0218c95197e0e5c2048ddf19ce37dc1e88dff0afe4adc3b691f326aa113443180491a0a010c64a800b028a050c90352b7997e218c0218c9500aa00a4937c39700f9481e099812b1a39339e4318043192a01246734863a40e218c64a81d71b09218e0be8cbf0812377c0a2814724de37241b783c5004e37dc0398862a4df32fc02a8da900620e5c9a14ce78272341265fcda924de32fc0338c95006201d46e492b7009a002c17e82eb028e01f43b791652352339c295857f23ee37fc1f681cf1a76085c8f780b927d5339e9378cbf00ea372495b8067192a00c4026807d0eda47cc0388d1d0812377c26384b508a237dc291842301ce102a65fd2b724de01346b092d5192a00c465f8dc90b1a4be42048ddf0216038403b4cbf9ac24b5464a8031256e49bc02684091bbe01bc0398ce71a3a089403e876d01ce045c0478cbea5f334740358ce725cf1dd440f52b7a5aa32541db839f006237fc6e4941f1a7615ac937801b00161d4c6b08d3b00e634740378ce7009a089495b8cbf011e4bec08b87a0a5ab1024a0d52b78812039c6ef52858fbe47ba937c4091bbe44e6073805e8ea705140a3817f00ea009a204d1391a7636a42b5803d081e12d426384030ea6339c2048cbf24de32541d89348a4fb050ca12526f85fa0bac0a3803f042e02e292dc56b007a483e90791eea273188490347538812036465f4409813e1024673875324de496c89c9207a83e37fa89cd207192a00ac029807d0ede459489c8da8a4df3584036805ea4b734ec92d8da88ea7481c3a98c94a4b7481c64a88bf805622fa903c40919ce027c9034409a4b6358405d840f098e12d404f840905fa0bac179821b046e089459880a71521496e92d8c95013e019c001525b8176103c04f807901d5218e09b8d1c8ea70ec46d442318462161c431411782ee1dfc30681b1035a02fc29a81170ea5494e067805ea4a313c40ad520780c6000a8cec3a5280d465e6f192611aa9462668f81371bf145ae26b83190e09449688983549a830edc1df8da09977135c3824ca38f2a217c3824c7d89e24d8c88791d88fcf148c0b840c3818631b463e80e10fce325263eccbb00be030c636806f190a01b463c858d00d631cc02682fd05e615b46a08c970472089c30d8c7d1912328c2c986c90b6e4ffc1cb8c8d24c249bc2284d419976017c0618d4118d9385e3d987589a8316446a04d598ada006400d82f9098616448924d418b7e033c3044cbb818631b46488621256931f66398c79190a12f417982f90986327c15f847908aa31ae14b8b128187017c0618c8500ea0bcc05d82fd046e01cc25e84c318d6165465d8c9501d60f1c30a8c9719461824305838d0a7a1c8c63e85b69977030c6428c6b0b2a017c03a82f301760bf411b8cbb078e4a6c6ac4cbb98d615b40618c850b2a017c03985b70b2a12f4261838d19461b2463ec6e108ed31ae02f80c3190a01d417980bb05fa08dc648861d192a186464b81b58b364a6a061c1b5018608a464b859d04420dfc6358c7d039e32441bf8c8124fa32ea63ecc6b18ee081401a8c7d03a6324493e92eb1901030e02f81b50372017c0da807118e631ac047804d0286030c3c187f11a82325c2c29251144135060da859d253631ac17e82eb043632541048a90836b0dfc635808f0176017c026814318f201dc112858d036a030c1498783025a1fc497c4d258d2211ca65dd29b22d63252654c145005a32ac9298ca8915f00f42b588af08c532e6293871291eb153c2a0841d0be5017e15180e900bd22be8ae91f68547131c02f82a3096a05fc20282eb05fa073410a8003010a05140a38027100b15042a785f28547201415143cd898e12f425a84c3196a081469742a385fa22bc151800305e608dc47a83cd280a15ec4cd8cb9268a1ea43f491391c2d32e667182251ab9266e692822519a515ee2df9284879b23d417982fd046e0bac4578215079a22b405391f111e50f3615183cd00be131c0a284b5028e10142bd899a91eb0f3402f88f5196923de39a871291eb0214949808b233d))) (q (ReplayFast.packedGroup 6 0x18141108f711a1609bc6b487231ad9338e2c885bf05fa0bcc67191ec99cf023c86b4ce38b2216fc6ef805e8a57015413d92210a5616146618fb723bd33862c2858d1ac9266e94c899a8d13006400d856d0b7e16442ab85b70c0a12f417982f909861a24397932b0c61337e8fb915d23dd326e03e876f235233c48f747df8a46108a341c6e70426077a2dcc02904f60f5434185b90fbe326c0e98d75261e361a668c76f0eda46a48f983830a5616148f78d3e9993036402f4c9b8b2e002c02f839726321e8c9ff8401253a02c42fa47df84f616e42cb800b00be004c1ea856d0b7e1f7c90945b98b721a0c005805f0022004c1ea827b0ada33246a68d51073e00a44cdd30f1ac916e6341800b04f60f540d3805313364c6464d85b9280a33443b6860d24c206c42c68dcc99a300a403e4ccf897a0bcc39b87309937002c02f8011002615b4664499b834e1a0c005805f0022004c1ea827b0ada266c64d8cc98b7e16442ab87df8fbe16fc008801319530bac25a8605194f385c6744c9b8052014c03e876d0c1a47cc9308fbf1b991ece005805f008e15b43d9499b8016017c023856d00f21e8c3d9c40103be1b9c9ff8545016217ca3d1c7a3073e0ec46de47a3a7f6365a341c00b00be09ec03c83d50f66069c3d1928b00a6165402380450052002c1ea917f0d06266c677807d24b61dbc3b681ff22ca1834992926107da4aac683499ba2fe014c023802907aa01f43b7876d22ca1834930899b261247dc69a8df907da496c0ff92aa9337011c1ea852b0ad606c469f82210022004c2b682eb096a16fc2ab86071b0a1f7e2f780b70be11a0e3418cf88f6709ec3d987df1336074c673499b84f6002c02f87b3008a074c679481f801646923efc00b25151ece13d800b00be011464d47a38b2a002c02f80470ada051425e84c302860f1c8dc85b703be1b4416586e7025211da341c1392852368213dc07907aa329c13d868307560ef41db8de71a8233846cb87a300160114a1c47a386de0f540a387530172353406d81ff0426160466c8d2b103e00bc3ef88128d0709ec6538da50762039c6ed427b84f6369401887b31aba1e8c6e286830b1a014c03e8ca91c1e1db2341c27b0f6635740298ca71b4a00c403c83d50d0601f469b876f0aea084c0d2916503ca09f492f8e068f4709ec3d98d5d00a6329c6d2803107aa051c3d1800b00de1a0c671807d1a6e1dbc3b6821322ca183405c928110c70fb492347a386de09ec6538145028e1e8c69b882182fa011c01347a38f6609ec6ae80530f4636923d9c27b194e050c3d9836f0ea620846c080511991208613d8ca71b4a1ecc1b78753008e34dc3d1c56b0f451ece6d2803107aa051c6e280550f6634dc109804701720fb492747b39b4a15ac02a87a380624c6a341cda506f715ac018814700fa496c3b781ff22ca4cdc05c427b994e01e41ea837b06de1a0c0148031005e00b43a9827a8d0718841bd8ca707aa1ecc410868319a220841b7837f0ea601146cd8cf902724b6a341cca706f61ecc1b787a30ea601143414821809a01d4037807d1a9a4c3466c47b38c420dec65383d505fa0bcc0a387b310c6002c026806f046e208420081b5017207fc109807d24b6266c667482190423552431c7b30c420dec65383d510c6334666f8d5500a6334266fc2fd05e606d406d823699a31604668482199be1dd44104cd187aa0bf417981b5262208da431c7b30f4718846538863280a1e8c027807d199f1db430691a31a01218e05d87a28f67329c1bd836f0ea6011c02285a300ea157431083d523a233446778cfd0c32100468385bf282e50846678cff009e50b492d8d0903fe1ecc4314cd186f6329c2ae8621238a168c03a807d009e04e466894170f4718643d14cd1809e334466f47a3898e12f425a84c319d6036c6f146838286503a13dcd2b19f215d410981a504f607921bdcca706f61a0c0148031005e18841ea814719c202e41098d2a8d07188434183d50f46015403e876f22ca345c1f68dff19c1345e02a807d0ede46a48b283d5028e02e40ff8213102650d23d1c3d5028e36f420080db017233740ff8213009e34b403e87a31025345602780d919b91a0e1ea85bf016202cc023804502861a0c3b7807d00aa014c0288d511a2a50246ba468387aa46a492e8cf91a56157c0c685f304ca15cc6d7437b8d060dea670c4011b351a0e0188682997b084c05c4ca980a6002c0149310994f017c653806d1952340402f8ca700da32a46708da9197a345c0158dc89a2f017c026807d0eda18348d1822700be01342c0807d0eda1834698829323e60bcc03584bd1b9a347c8c48815070a388c2268d870da61aac93e8730997b017c0268cbd1aba380c0158df29953329c07083d50b7e017c653806b00da338465492531a2e37146ae8d19102a10247054d1799c2329c654805f009a345c3da82bd035e01f268bcce1194e32a492983d50b7e017c035806d0812345c6a88d1524aa374268bc05f194e01ac03686211aaa345c40a8dea995346746ed83ab1b79329e6708ca7195237126c2cce91c361d62674c4bd05e60be426186310e0e1cba654ccdd196a0f546c2933b0eda18348d88d5100be37dc6e74ca780be01340058ce9075615fc990857f0756329c8158ca9196137fe2ae91f699d3017c0268cbd19c600ac674807d0eda) (q (ReplayFast.packedGroup 6 0x1b491947df8bda1c523d9c68f24ed1e8e1a8921a8ea7011c10981a48d1315cca1942a18afe00c42ae82a1247212149208d32854300c48e8429f85420b7414f468380a6468a2dcd165269914ae03291ae88c312342458485182911460a2814710410e0623386aa86f7166c302424f8a421d1a0d7c57d0d6a16a2061c2650319025632a8712807f0bf41798095007e0e04646837b18da06bc6448c81075a093c63c8237044a2ca404a838106f631b41278c79044a0bcc17e823708c232141b78451007e051417c81470286030c295817d03b2009c039838b18e60ad464a452b812a00fc1c0824f01864fdc94a81de8187030c25a84c3008a110a127c0950702093c228446188a20e0404a81af19120dec636803f191a0e8488c824f18f111461c08095035e32243108c90835f0e040d7437b812a0e041bd43cd879a37046de83ad1b2d0f361e68da10742366a1e6c39b0732375a13dc56b04f500fe1e6803f00d20a8a200c0b50bdd0f3604a83cd007e0f2c64883c519d90f3604a83cd192210049728c768803025406180d9012a0f5401f83cd1922209c63980c306de0bf417982f918da10049658c97047a08a48d2813100ea327c15f826f18f110064138c7300ae0f54640803d0ad60dbc0ff80b123de1d4c3d08c790c1a4a04930858b192e327c6ac91c0879b025406183cd01ce379a1e6c095018600fc1e68c9101b2207c636836f05fa0bcc3a98c79046e089459443cd812a030c0738cec807f02541c080c301ce0e0404a8ced007e0254648838180fe0a8a13dc03d19bd06be04a80e7018500fe04a803f07ae0f441ea827b035e16fc2c8838128010e1e2c680610c1a487a1c0c09507ae0dee06c80c284f7025401f83d7049d00fe1ea856d012a00fc2cb85b703aa466201fc3d50ada00fc2c88689259616dc02f82130dce038c0ef403f807e002c026807f012a0f540a380c3192e31e49308c81035e1ebc20091a9017207fc1098c77036b00f42b591ee807f02541ea805f036a00fc3d981ae836b0f5402f856d012a11449498cb30bde100402f80e3035f32146448c97190231e41cc8858812b0f542dc8095036a09ec98c81af0b2e0e5c2b6807905d60bcc2db8cb303a61b841b2838100da0e1c1bd80ea870f0e5c3d184010fbd0e0602f84510bde10043d141af87aa09ec04a81b526320e5c2b68079035e164434492cb0b6e1a0c02f41af812a06d498c83870702089c0d743879aa20e7c6a641af812a06d43d18095036a0f5413d85b9070206bc1c3839f1aa2014c93087af0ef60e5c3ef80e101ce0fb466e8cb50ac60f340ec88f0870f365c02a8d4d1ee21ed43f98ce11b2e01541cb8387089a45d46db4381a82237320dac079036a017c03780eb04f602540da805f00e60f542b68595072e16dc25e84c3070211843688477071911866be83b51ae10e0617582f30dc21b9c1b2837b82861f9a0dac0d907aa0dbc2dc875304f60bf4179823708c202541cb827b26520dbc2dc8753280a0bcc17e8237012a0e5c17c80e71a8645fc09882bf036a0ec46888db304df0a5c58841b59af249f46f740958b720f5413d856d05fa0514179814704de06bc04a836f0b2a1d4c1e3930b046e16dc0da940511da009c026807301ce0bcc17e8237280a23ac47782f900fa1dbc3b6860d0efe0dec9308caf19aa342c6b68ce70dc60ad4586437b898e12f425a84c31986359467590e51a3d02561ea827b0b7209bc0d780950ada365c1bd805f00360064026807d0ede1db48b2860d070201b46a892611b9a16fc2c886050aae182429582210bde218c0d84381897a025425a84c709860f5413d85b904de365c1bd8cb5035e017c026807d0ede46a42318d2f0eda18346718dcd24c2073c6a8437b87aa051c20080db01723374109804f06f634b2137c381012a09ec137899b039e34b42dc8d971a2a0dea4cdc095070209ec8f08381012a3544029826f07aa09ec696802f00fa1db430692611b9a16fc2c880d928010e0613780d906de16e43a9838100a6013c66a438185e60dbc2dc875305fa08dc0a381451336009c0be845104de09ec2ca86090701266e137827b07aa0dbc2dc875305fa0bcc0a3804d00de08dc23083810426076405c83ed1ae21dd6018941488c3165494d43818702186c6cd919700621dd21c0c1471a7e36ac017925b00fa07fc3b780b922ca4c9a137c07900be358404a805f23e2013400c801b07aa09ec2b68079196a00ac03e876d0c1a03ac0368d5124c237342df85910701025613d8095005609bc65581d9196109be04a802f006209bc69543818c0a17bc295855684df09ec04a8031039e353488c80d919b106be0178031028e06bc69584011979025604a826f00aa16e413d899b039e036403e876d23e6334c02a807d0ede45940a3922119a216140ff80b907da4c946d5409584de0f5413d856d0b7e02542f780b50be1025613d859107aa16fc13780550b7215b417e82f3028e329c03e876f22ca182406c82372426025405c83ed2492015403e876d23e648841c089850b1211342da8db308c236da04ac3d504de07fc10985ed01ce0dfc03c8c9b012a26144cf8d4507b6105429289be9937015464d4ca980364872653c5910b7e154c2aa8ca88a5716fc17584b5194d09be02f83d504f614ac671806b00da16442df805500fa1db48f9860d0c12) (ReplayFast.packedGroup 6 0x11e0238045050d19163228c630cea3162322c6730cfa315231fd20d196106ae0d587d48a5b1914296863e9a6b180469a536d82421e8a9b1c32300264f249b0c28b00920a229abc04103bd4d3e278833d02b14d26191866309c21c5a928c33d24a14d1e083917aa687137c20584bf08914cfe1cb8cd0a2270d548899190a60b18cc982533b822a044453b53378bf602ec11d53318a9a1514356532d892210a48bd532782424df2992c5730be1068e0d1828ca6471684356532190d61c82981c72326054c6e0c0817f04714c5e0e1937d00d608ea989c4f70e654c469ae8298a5df4e4419e84f125dd4c362ba85f0a61306ec11d46858dfa1a12981c233056d4be6214849125d7137c22052418a8a17c214ac86124821bd419a911110c2494414a80bb0f9a07a411e52e58242046c01352e380e208da96dc4df25050a5619b84f1194e0a540ac4d698df635a296ac045008e0a3247bc3230cae23da8d6c4df23594b2e27187150bc2493a85cc67521714ade3cd92b38f0e04f28ccc349233126964d289a7004d394e278833d22222184729529d850e15dc145529580e604ba684c2531a114a4e434879d18e506ae4308ca6835306ac0d4937aa51f01ac09442e1866621843e482e10f994a2e082828aa507124c88b528189f205a293ec6930571447688e8f0aa4f713e40928168a4ef0ccc19d8bd6a4bf13042598442a4bb13ec89651f18b2247c2929d13306a91e163c28140a49f1bdc47887e509f6166481552098dee0c846a18217096a09f438b426d864209b4904524b8a92153c30252498b3a181a923c3210cc217a438852418bf64e42919c319223d48862cb81e68d1710bc345864b1b49487e3f28d3f0d9a1d427dfc33d09e23efc9c8521d873a3a62887c33d221d486e12982b480c701940314d81863236028e5c09f2395386e18c84d71c3537ae6f5881ea4130834181520790c2325a8fbc065025147c62c98732a3db0bdc10a51e18b261aa28efc4ef067a325c08c8fbe82770c6409d911e84e309c418151d18f921e2a8e5c767103d47161298693056d443e0f88237229a02ec2fd910f24a147060cf8820a373079c0f0806780ce48ca887d10f272136161a78d84a34b1a4c47851a389da33828cec34d2241466634b81250571465e088829ca32313c48ec44d389a60fcc38250e584a6382c89186fb21c9462619583549b03447c78580fb1b0143c607d90f0a2ff137c9b0517783ea085a6dec4fb06a236f28bac25501e20a1a8aec2f7051d44ae1868702a2331a8c39950f1813e0522170c2e10e3943961299123068e1bf467c50d7832208626c2c6030c02361232dc65b03320a32815d12d0eb137161a786030472168469f4dbd9b8a36f469f4fe78e0e0a32435cd1710d53efe88781589ca7329c72981589ee3060c6c34e4da72246449284e2387ea40ca70dc705228a207a70bc2ef050d383e37e81f50605382e190819f0cb60a22703c5a503c9380e12587cc85c30b84116829a9bf3051412a91209bef135c18c814d1bd745147854de7a22605526f1c2f70471377e31986bc9bb7137c2014dd1865e44946394dcfa226056a6e6c5bf042d372619082f704e208526e2c1c9105a01b43d14dc18a764aca6ded34f105a01c40b44db3822a04f26d7c2f705d20bf40634dab85ee0ba41444da99796044c5234da584ae18c26d0c8cf11a2155a56cc5d915b1365e12b864b2399361e12a80269b0b0c84890913f04ae155a680c4df1a0211026bec3031afa13226c0c633051d34be3508d2e81a706e4069823a9afb0f941f381fc9af30d3c37c86a10d36031e89f80c7060535d6197832b148d35b61968d6c9ae306440f14d6d86562c526b4c2570605359629f853b0d59350e1908d429ac301c44164d5d803a04ba6acc62b0aad355620488f080c7018c3d14d5191d644826a6c1f1064200fc89582149a87085c6a0c26d060534fe27d83510e6534de32088410f9d34d630185569a5f1a6c2ab4d2d88561102695c1f5263d347e24f84469a330cac89a4d178ed20d5268acf0b01f618cc2234d11865e056a685c601263d34261a483029a0f046427781589a0312fc2014cff8bae4e3267ec19903cd33e62ab8695038a0ada678c27104391a5634686950aad33be12992e299db06440f34ceb83e2085a674c6f523950a861ce82a0846301641184ce7861a4f8a671c30f2709338619d936c835f156c0d740c38ad2030a66fc4ef27d13376188928299b30c849984cd5807a4baa669c059250109460bd82508eab05e43aa41ef82f207ba658c3151961329e2788ca6992f0cdc64b48ef864623ba40fc319103d334601e9324998701847b84cbd876a4a3a428c03b24bd04c61b781308ea715d43a9407580ea214265ac33d222221842788ca702b219a408584769967133420a8508996313549f34caf89aa0d5489993e699571344188848b0a0e458c9ed4ca7867a1c7a64fc31909ae1e3488a814d262e3c2a64dc1b72469325e27690f0992b13d41a5872e992313a42834c8989ce31e6268850698ef0bc4172821698e713bc089815898db13ac37a85092396205c2fd9111246202ec0ad4c158a0e472438f499b868e3932478c4fb06a21cba477c6570e2123ae17b82e70322085a049c239047a024c981482186422082431c32105a20644410d2092661207e26b814e8fcf))))) (q (q (q (ReplayFast.packedGroup 6 0xbf401f85cd05d6086a98dc02f00011fb603087ec98db0cf46364093a636024a08bc057022d4e2619b9388a6670c84999484580c2211269dc4cf1a7554861859520aa630cac67351c18ade470243cc33b10f14d6627493590a0d54be2348392aa5b0cc4196832b1635536ea7b94db2a573a341d78eb2aa53122c2408aeaaa4f0c540a7552585ca0ae2a91c015001602e2556ccb115595486929814eaa3f13a427584e714f954768a285deaa370cbc639551980e21d2a886cc9f103e0bdc886463184ae194431851f9865e47e21c9c0730725545e8c08508aa2b168c2ab551389122b4aa88c48b0912307a0fdc1fb0b9553e6a7b8e8d29f23acaa87c4bf09621112a86c3150299542e1918716a6b34d6440b550989d24ddaa83c2ef05ca0a22a82c2571f9153f60be94fcaa070cc467440f9885a03e2a72c25729c954061db90749a13050c6844caf862a32baa7fc30b029d53dea7b9083073e4292a7ec181042d53eea7b8e8d29f30e7474d54f787560edc83454f58b9a00faa79c56f0ae20a22a78c32327921c5a60ac4e9182953be2718402a9bf0ce46e7476b82fa537a0abc4eb0ed6055a025c197009553b602380b8a9d7341c4b254e98166009a07cc25501f1539e3328288a9cb19447e454e3891612042448c16a9c3110c1428440887719441454435887610d2945c6512515388e711904a958b2fac6588ac4a9bf05fc0ef54dd8f1a32c2a6dd09721820eac75252278642489aa6cc34b0d3651caa6bc3f515914ee61868354a30346040ac4dcf89d64ee40ac4d41865e373a13ac2751a814afe37c8253257d01b6035806d2435535626784cd17d9361e89f8d870605534e275832f29a314248c0815a962f0cac58b54cf8ffe142aa66c48b0d7d532e240848b17f5357600a8d5ca993154c2a486ac9c9b218488881f1068e3932a63d20d1a0d055619c8154a6f719249bd52cb86a24b2aa1fc4e1287d52fe0898485067252faa62c33918e5530e0388474a77713848eb871284cf0934188810123224eec133422b867a04441154cbb86321e3488a881f1976027ca3e54c1890a044ca5fd2b718e54506670914119fd4c4626a8cdc84574c448c84155a2221f243e6815504560a62a5ec429196952ee26b9385101d4cee12694989b534cec6d4549d866a5272a5cc56d22a152de2bb8666a96b0b1c166825ca9670b2c0db83791335196e168865aa34b0d448d293ab025d35668968d59099152c60c18023003204ac15f46538bd2194c38852cb82861be489f92caa95f13dc9cd4119866a0462a56c4e10881508e0889422a95701c48c254a989f2495aa07c347281d529e34b812aa8bb0cfca2e545f863e0cfca2f54a5863e0252a51c30704d552861868704a403167c900549fa32219cca4ec79b232f1f2c8cb549b866a0cf45eb549983d60c3c1715197849a465aa4bc079027d52561658c9aa5270cf49499340a927445467f5491973231f45b0548fa2a216fca2c4c3795b230dc2ed8af295b3175c56c47df864a1f7aa46c3250c8e1c4aa45c3250605522616582b6a90f08542df85750bdd521604c83eaa907178c2f48d2ea49f0d4437c8143227e493c8b354578d22515aa40c6930e65493e2f1924ea8ff137c224547d8b9a08626d9c4851b65455e8ab8cdca8f70c4408093e3a7c63372a23c3450e7a511aa3cd1430fad51de317843104b950361a0831d281951d61989462a2270cf4889547384b60adaa38c1b7068e4532990c33126411f6612687d8a8df0d342a585510c0a4c6a7b5ceb11ed604cc7d5546d8a961544302546ba222218472654698b6a127c1f15467860e514a170c24d05c1447e88f8f0b01f65092a32c31319fd518e9298cdca8c305f40bf81e0a8bf1d0ca2ec2c906c902562708094a8b7516c62640b7832602dc10c545b8bfa2cfaa2cc53b0c0d1f1e08a87c6a8af124c92b545590ca1e3466e42e18dea19cc170545386620d528f4c36923d15146195833117ad513e089813ca89b1ecca22c4e328894fd60f293f50475512e31386a8a8931384389544785a60d92a22c5e70ca61c3a88cc34b22314b8627187150e2617842f392e0a8870cfc1638364a88316542ab543f8caa1c3aa1ec735234949ee1a4927aa87706dc4cd823b26070bdc98151e980c247a466154398b6a0792a1bc347036e0b1ca1b879d10d2329c9c886690bf64e82a1bc2c7067a13c492881590176042ca10d421133550d61a5869328531cf439754258c664a0a6f1c15702164ea464d87231bc5442e19f873d0d26442aa11c3350f92444414c8155034e02ec11b542185ee326a959d2b30f1d507e2c581b0a83b10b4215825ca7f74fec9f8522d805217e23e3c3370cfa48b464b47898f121f1a3b8c5730ee1506e0e18236a82f0aa411b541584b20c0aa08c6491f91503e88888611ca60bdc726540d83e2450c43287991c995026080813aa80f182c83054058ae20862a01c6130e0950068bd84bf23b94fee3ca885f226d4fde32c86491a694fc626b8cdca7df1f5c8c451438632135c3c691152285393619e8e4ca7db1e2c66e53eb80820422683c3351a0d450e40f91430e094fa664b8b90a7cf1e340a653e38f1e1f14133535d802e042208cc11909de0a749ae8158a7771f143cd53ad8ade199a9c6c34106c94e2e26b938590ba1d9c66e537b8cb2155a62cc3730881) (ReplayFast.packedGroup 6 0xaf48f387f32432113437c8cdb19961aac2cc82c32b121d4c6624ccb8dfa1bdc1af8ccb19cb084c9864cdb8dfa1be4302959f1c490f163fa860d10621ebc8b2826f1b120f1465b958519ca336c6d886bb1b453396abd83bf076e368a65bc6fb0dee09f4a5b86d91b7621162ae8cda8a6318646f243c58fea1ed415e826f078a14c41de83b71b3d14c629886211b3d0f166c488350fea1ed415e87af22ca014c13786fd0dee21141cb83c51b32479c30e80311bfe32dc6e583ed0aea084c2fb4845ab0a211466dc3b7252121166cc88150c3236b23fac05304de1fd41cb83b7075649846cc88151b5920d637d86f704fa1b7ca5b47f584de362437d86f7106a09f4a5b86d91b7600c43fa483584de211441a82bd0a62014c1378835057a20c48f992612362160469882930d0608846d68cdb19ca4954689806b2b1a366490c844d235e01f40168cfa99cb36b437e86f92b1636d2422d58500a649842c08d3105261a0c11085a90d6621140d78ce500624d2c3b791652521339637d86f91b6a20ec6d648458df2182c71047f58aba1bec37b827d296e1acc69991552af515e63108de486f709f4a5b426f908a09bc6c481d91af6324c6af80530dfa0bfc17a86f91b4e00c41bd823719ca183c2bc92e686f703841bd47778fea1ddc9a5484584de36240ec8d7b1926357c0298e0524c21ed415e8da70a6300c49a5437b9b1207646ee837b0c3638121bdcd8903b209bc2988d5f0dfa1be41bd8844983f0d8c357484583b235ec6e38c1f2b3e211260fc1d91af61664422ce0d1b8e16346498ddd00a61be46d383dd00624d2c422876d183e18348f98d310cfa4862137cd8903b235ec6498d5f05fe0bd41cb8da72b0e0ec41da8ddd1bea205411c8e05044e357c17a82fb071e04c468d82bf04de383240ac6fd05fe0bd437c859b25da08dc30745319b1207646af8d7b0a62346c40a8da71a06324a40ac1d91af6324c02986fd0df605f46d3803100fa1dbc3b691650c1a498470288151b8e0dbc7864815902a04dc70686d31be914c66c482cb05a207646af8d7b1926369c01885311be638249a5836f1af6324c02986fd0df605f43b7876d22ca18349308e051e1b166c2ab8559252138261d883b51bba37d42348f0d252a14ec00781a49be735ec6c481d90596324c298836f1b4e00c46af80530dfa1bec0be81950aae166c70292610f6a0af49a58d03876a38443728df48a63324c6d380311abe371cac3858d1be614c46728cd30f6a0af49a545318b1a00c402986f900d64d2c3b7876d22ca18348f981b1243208842269267235e3834681853110a237d436f8e089be7357c0298df31c09567e37d86f90d4e1aa42268293231556763388e2cab371bdc37c95930e8e56662938dd8a317462c90c4d899b1235caa20c59503c936266bd81e51af631fca208d77073e352c0be85712b3216446c455999a961bf437d85572b32362642c8d88ab331be492554418dfa1bec0be836f2b32360c2b89440ab3335ec70355978d66478c64755959b760e7c652494792a625043388946ab271bdc37c85250e8d5646ac88c8f1b860e7c6d15591ab22320c1d48d98ab230e6c1da8c86ab1f1864713558d8dfa1be4ac64d7b83ae076c6c180dd039a075c6bd860d1a9646c466b558d8b36183a6bdc83103ae076c6bd8d82ab1716643074d7b9af61bf437c861906f63622ac4c6191c2935ee37b86f91aee35ccabe86b30c4235ec6ca85270e8d561e6e38da7073e324aac2c55d0ab636c2aa9c31f2aa5560e10391eeab0300541f545178a2e1172abfc4150bae34eaabec55d073a48e2abdc5810b5148f691e8448a82f0bdca0b5579a3aa4622aa5c331099e552aabbc5fd19d155ce18b85d91a75361637c8d84aad30c748a15383864613749c15429868a50a2ab3c111256e47620c7c56b031d418e19091211c1e18223d8d0632ace3a8a3beccd30ac61df43d84fd19fa2428c83983ad2159559e83983b52159418e8318ebb073e422a831c39b07523a5a7e8cfd121160e648654fd186fe0e84ab943758d921b4481d86cf20aa1b1483183751d0e32f43f58777006255a403e805500a241147c985b51da10dd6ab486d10d8a1b24831903b0ace559c82780e31db60fc41ba87eb0ebe3f4290cc58d24313f460ed92fb1fa1559eab486c90da240ec0ed8fd119aa0814ab355698da21b2481d86cf20aa164c1cb9568aaeb40f41cd9032aae742041cd90a2aae300f406f556fa07e40c41da8e7caadb1e34919556b89be102a435c86b26ed55a61cd83b51d0e3fb4822556781ca3b6aab2c4d90881558e27585092392329a258c4bf09621102ab0c4d90882557e25b8528aabb3d6482881391d05556e05a8218aab30c6ca838364aaaf0c7c388555582220cd46e755538e8a1c4a88bc4d9091e445a232d3e50bde1bf4232520da46648340ac555199ba483463947c7849a1f1aaa7c3312a9b5524284554b861a3244aa4cd171045551e3a19394aa8b1d9440e544d8e6a50fc47885e12899550e245850aaa830d54a6787dca94b1d0ca52553f869e1cb2a9ec595071916ae24f85ab07b14c7e2f0931eaa77179c32f8716aa730c1c1aa55378e7220da917c6f503d648bc670553589ce11fc28351c586763052685c2c523890a8602a82a08ca70c9432940c383f2342a01cc03901854f6e18893daaa67)) (q (ReplayFast.packedGroup 6 0x38c6da91dd0bdd36d61b78edd0db641b420383f3133d354e6a7836f135241a46d890729a9f26a41d283a31a9e3a5c84780e303aa037477290131e4a163497e4d4f93521b6c1d183a506e2353c74780e3137e10446a94d4f9352353c6d8c541072e15246c4c6e10b6d353e1d183a51d1a420c0ee9034998f038c7704c6f93ce3a241d08e8a93cf0eb41cd8e988f730ed463746db81d236244d483970dfe153c2a4854100360dc46a789e727f624a40738db10c663c2c42e87671b7e269c26f8cc708161b6c2f88d7119da1ee46da4dbf8a9e15242a0855307da32c46d085ef21ad36d616191869b63153c2a48541004a006c0098553004236c44d28db510ba1d9c9198cb101f63684190819122ba44c26dac54f0a9215042a9916b0bbe173486b8da09b630dc41b984df0892102c07d85cd191f323c9194d4f9b12153c2a485410aa636c4919879510be3c2c8b586330b9a353c4948863101e36826a7d2330f2a217c78586330632009400d801306e6008412f81090892137c6a74db19b1236c432e8101125136c607d854f0a921504012801b0026154c1b980210892137c4d2810112520b4414681911b4236b6a8e8cb09b470c74a234d8993520e5c2118d89103244548b585cd01ce36661b8956a9b13103c4d484890a1535ee40c850a9aef05e40bd82e28fa7135c3e9916a9ae7148c292850f0a3637bc6f8912c9ad7375c2938dfa9acf56646fe4d6386e2356e26f841d0809353e67f89a49a271e5442f8cfe998f0dcc8bd8c8718b1320e3198df6935326a42538d13130926a62538c83137d129e663898509ae26a4253899f130a20643c69115103e45ac04f85cd1a37107420344a7894e346c40c8d258f1a445440f83f522d5346e663898509ae26a628585091352122c4e249a989ca26a264ec0bb19bd129e2538cc718e2261426b8d1b193a20644df89a90a11316626f8c589a37139466384d71a36142440c8985193a129a68dccc718e226fa4d4c36f06e6139c27489bb1352274264ec49f193926a624c8d24894f331c63884d706e226fc6a78d1b103e1e443c687950ffa206442f850922d6129c2e683f91bb626a268dc09f1a9e0dc468d8d53a3ba267a68dccc718e2346c4df4d4f998e31c44df8985083a346c4cf4d33aa8627124d4d5431351346e18c84d72afe33fc2eb84a70fa531c668d85270a3a31c268dd0811b3e366c6654d1581f648ca67dc5252101331e4c28cfb198e344e24d89be9a070c6467f4cc799f6135c6818819198d340e3c69115081e207c8b5809f0b9a101c6504cc788f612446634c7b934e137c63d4cc7998e141a67dc40f19cb0dbc66dc08b07b5332e28a851f2259331e27389ba998b122c24089d8996f0c643c6911509a6207a650c415133d32763c691151a2a48ca64cc3f107de386a647d14522d5320e1b984d91906110c643c63301f637da641c3732ac931fe37c84f5225931ee1b893cb080a173463ac09f1c3531c66db8dbb0a2644b2637c36f07760ea48334c1f897e376a604c6dd0ccd21462df85c30479211629d942a906b0154017920e902b0c5c2ec84cf0e091fd636185730e0e48da3f9c3f1115d1fb620a8c088f6b16fca2c85ee8ea71374aa946bb863244d48b545a38a4a168a35ac6fd05fe0bd437c86050c16167411b460f8c4238022d4c6f70df21d1a2d1c6e5183d157637d86f90b420a9435443c58dee1be41b185270e990dee70886b51c550a9e2fe8c12854305dc8f4427d84fa0a846e183991bb10a861d6839b1b7d09f66cc8d9f0742368a127c27d049e072c6bb817d049e0a9c2ba85a30dfa1be41bd824f039e0a821bdc61d0c32181470a42a78dfa1bec1b7951484fb093c0e58d7b18fe093c0e7827d0543072c6c1427d8756015412781cb1ae60a84893957d0c421accacd8d9484df1bec37c85a10d4d093e6bd8d8904de09f463d8d4f054e354c1508d5b06f635ac36986f70df218846ab824f1add0dee1508d5b106a359c1db837a854f0edc1538d5b106a359c1808d6b06f70dec0d743018df61be436987b4854f0dbc37e84c5060212ec259817d078a35ac9008575054d0f161db855d285a0dee419916510890a9e30e8d6284fb35ec1e28c83078a35ec6c4826f04fa20c430691b118de16a4643806124c232641538cc30442183c2cc8ca124aa31d403591f3106645942ae839d24ea1fb464780f1106a31c41bd8c9c8c1f1bf437c860e8b530a9c1e28d7b04de09f4418860d0b0216a435d958d0442320c8af81b08d770f146bd8c990c3209ba2d4c3c51af609bc13e88310c1a46c4637806f072e4bb464c926100ba31d42d48c8f08d246822d4c3b319050e0625984c108810dee1ce8850854f09f4418860d1af636241e2826f0d660dec64e86b50d763284647838105260a9c9268c7487031bec37c83811076321c9788c9884fb35ec1e2827d19050dee37d86f706f509f66bd8d89078a09bc2c0855d04fa32743a9957d0b52321c1cb8619102a32623a9c6b30d6a32843a98ca48f6b167c23386a68ea71bec37b86f90c3232643a482c7107509f61e2826f0b0236246bd86fb0dee09f4a5b88352b2d0f161378d890fea1ebc8b28cb704de1fd43068831078a0eac30e87b5057a014c8f386fd0dee56143a981af198e339470c475384de1fd43068831078a0eac91c86b300a6362430c861d0f6a) (q (ReplayFast.packedGroup 6 0x1cf41a286df06ca42bc26f8ca1123e4ef466e51e786e2103c2018ca08dbf0094009810923ce50a425683730dbe110a8f3c013004a042436986c7088d472639e83451e570c6c795515f8e7a51728aec30d09ce55fa481c18b1205453e1b7914f276a0e748aac3ab1d15453e1b790670ace426289ac35302e144ce24081131b9d449e08989ba9dd3537440c49f382863ba248bc18b13e5244e4c689171225227e0b590af113e21fc48bc48b20811b7e012801306e60b3c36f86d30212245a859c3512755245e22484ad285122ce48b8cb1116523869ed88e0a16313dca6450af89d62252820c5052033458c9ed4fdf89165552795c2cf06c93c360c588a49e070934a3d4e179c2e0d92775c67306bd3ba637c925c9dbb546c08992b69d67453c42f82dd1a2d38be27093949c4b0c1c6e84e21869e453270cc2c125bd38561868dd09b970c6c6e54e0d86460a2a704c253069649f2702c3730cc6380627084489bff093433a81189bf70dc42f680b522b537ce1b98de589c2110a6ebc8eb19b1374e899814c9b97094c160828a9b870c348c44dbf89c2272a6dbc30b23f5272e0c589ca9b6b094c160833f056935ee0c589ad0a9e15040098021017217dc46b80a719623b94781878d07de35ea6d8c2d103220a326d0d1630a15362689e86089ad70cec9ac49d38db6126c4e94d678662305248fc31b123d342e1a58d0a9903472428149a9935211f46404d53862251d26a7c4d52aa1320664085490a820dbc2db842119b5332e4088108991b137427a87370a5126a61e189a9139532061b789df28620f7a637c01b2271277e1e1898493a7062c4c948c18bae176446049a3831625da3dcc34124050f0e4d183c306de1ee463783a113a6277c0ee957498df274c3dc89a307860dbc63789de8f73268c1cd83ad13a61ee22b2c5652b05277e1b789df20d60ee483349df874e0e8483b49a393be274c1e189a303ba3202642c0dd1e59320681a8399208d31ee10381b498b31b0c3f249eb81c63ba24efc36f20d20f0c4e99097075e31ea4e9c0e90785269e1a5943a9347268c83a839d2181268e1d18399210525b60739130878725b41e148978222045444b43c393460f0c1b7903f073e40d24d1c36f07860ea4ab7896d86de0f0c49483970a8215242db86e30f6124a6a7b83a9077e0ed483548d189ee132228ec39b074e3a3a23ec65512d9063e01e818e87870e5c2a4836f08fa0f0ca7d89291d650f0e23e83c306de0e5c2a4839b076624a474e447d878614742a7854106de23444d1839b08fa31644b689a70bde27ac2eb8e9e934731641cb8ccb0a3a108a4b6c373295923462a08549072e268c1b794fb1d6616dc2a7837318b2110425684e10bde3ad44b688d093470f0c2a7854106de0dcc1cd89a318b2110427085ef11a23a7a4d1c5410a920e5c1b783c307360ecc74e85b706e61104256896d86ea11ca1e1c549072e3a341b78e89074e3a3c1e18929a6561ec2468c9a30bae277a1e1c8d1072e15042a48e8d06de3a241d38e8f0b6e0f0c28e854f004a004ca528c59088e17bc74880e7021238bc12f8209091224a2468c5410a920e5c746836f1d120e9c74785b70f6214741e1837526563a54227848906de0dcc4b689d3048e11cc46884f70e9a1eb4211451d86de564464683c3190a0e6c1d48c810a3934961d98e9c990b32341e1836f2b223494642851c9a4b32341e1836f2b224c6428e4c8d86de56446468ccb0a3b0dc41b9851c99970dbc6658e8d1d360e647524ccb86de332c1d283b120d1332e1b79075073e425a646c36f2632323264cc4eb066a545a638d5790a151df626d93ca831726a40c586db8db60dbc1b883730efa35cc292850f0a360e646e98dd509911df636d836f18e21df41e6840f0a4e35ac1cd8dd298e31b6c1b7827d081e149c6b3839b1ba91df61b7837106e6332c7e8851d8a3a144c26446db86de0dc41b98c71081e1b6c7e8851f0a2a09f41e684c88db71494287851b1b7636dc896418b93520dbc36d818b07861df43dc83ad077241ac637c1dd20611ee61e1836f20ce0ecc84c81dd20791df64d483c307420e6c1d3907703ba40ca1e1c7b906de31ba0c5c9a9072e1bfc2a4854106de0f0c0c583b119320e641d78d250efa3a8c6c48e9c8efb0ebc1cc854f0a820dbc07180dd1a9e076c0e68f2b1dd642d480c808f046200dc858877d03fe08242f890ae8efb089402c854906de154c3be85630b161de4859860d0e461b2c0d682930d51353e1cc83af1a9e0dbc7ef8db11fc9353e06e80e3075e0e641b7803d0ad6353c0ee8f2b1dd6023c1028c6998d24bea6a7c36f208236c48224d25878626a40c583af07320ec41b78e9b18f742940ee903e83170f0c36d818b137d159e1db921c8317142c40c878d222a3494919881f1e1645ac019809f0ace1734203837d0fd61d7c0c5800127e2245c0c8820911810f0e6a783c3013e207c3c688190a1626fa1e1c6db1a9e42041b7906720ea26a41cb85490a820f0c74583ab1b1241da1e1cd4f0db601e44d48c7b20f2354c1e187909aa71b6c6a78c7b20f226a403c8edf0412135c66e89290a1620741e1c7f9078524a62a785490a82154c6d090d712510f0e30e83c298f71bfc2a785410b9a17bc8b583ed10ba1ffc2858c7a9a9f1b6c4d486ff0a9e15041b783711a9e354c83583bd1d12) (ReplayFast.packedGroup 6 0xdc427189ca86e3008443f88050786153c2a08371080617c418f888e900b20148a7488f8a92150470985b690ff0084071851b86e2101428d8406900b05bc20b89be8e1b13a44e8402182de26fc010870d111e00842a48541100a0b4c2db480590fe2014825488f8a9e15042f9887f000621ca43fc87f0c3a223a43fc0210a92150443f94a50b6d223e0018615219d00861b7802101160f72439d0d50c324332010cce50042153c2a085f312ba21cc43f90d890e7153c2a085f31c5d00861eb847b12ba05bc4df802102d60d8c05d850b102e2064888878d111e1ce443988dd936632c446e488f8a9e15042f9887f209521ce928888f196221ca4aec16f194226fa010c013004202e4075494d8ec21c124a3c2ff1c01243e1d183bd1d1123e62fe88f8918327944a389f90cfa276245ec24f042921e6068927a8efb4e4443c87208e1b267c20889848a334124819839d2079140e18d8e18894f081c769447f866e33a206dcda127b5000e1b8847f08f6492c001840f01b626fc28189cb09c653bc4f984050bda027c85784a68a07036c4df8ca10005129e268850710321e340a783151191036e001840f2496036c26d877d29ea31fa06dc47f0936000c4c28413133d000e001870d01b6492c23f801306e2008425385190a0602e420f92788a33137492682eb22cd129e28c870d094e036c23f847b137e142c4118769117a22ec8fc8872917b142c40c818b117a1e34123837100360c542689255029d22f64d1824711ad146600180db249611fc23d816d137e27cc26f89f309c235ea001c70d094e036c925847f0e4e000c28c89bf11071b7c2708750803722ec658895c80071be400d8013004244b444180b90005220e00d837111051c3606d854f0a8217c42e6924b0e1a26fc01f924c8e1b492c06d851b13e6129c962451b8a9e150490085f28a071be427a851b0a9e15042f88371225a102c43f83d4894f492c06d86f908fe153c2a0801b06e2129c386873f0e7217c40b58503225a0f5443f8883a272100a281c4df099626fc23d818b11ae26b445284eb1dd2140a43fc8c111ae176c4d6470d894e492c37c847f0e1a22f427094f527291c3606d854f0a8217c423f847b0e1a136426f8d7b137d1c36386816f137d1c3606d84a724961be4896847f08f6006c1b891391bb61c32253d24b09ea26fc39384ad01b611fc23d84a70e1b153c2a085f3272a35ea253c54f0a92492c27d84f5137e1b7c23f84f709420e5c012801b02561c9c1a280db0a820dbc0098371083a47746ed80e30be20f7418f88112406510c0d281d30002129c7cb8f9d0ad610343f183871efd129e27d84f711050f4e27b84a084bb0e1c3d08c7a81b7492c37c847f0a9e152401285531ae626fc36f80db028627cc1a8816b0c1207c406882370f460f4c4788751064a1c2c10b83030322505c12e40db9ae605c4386831d03e2492c1a780db1ae626fc23f847b0bf6153c2a0836f094e21fc1ee890f016a036411b81d3039e480c2f78cea921f169418e821b0b9a142caa2862290ff037418e81f110fd129e18e81f1069e26fc36f85490a8216dc253914f01ba21fe071920f046d129e37c80250aa6129c39c92031bde52d4181470d8a9e152430440dba49635cc4df86df08fe153c2a480db13e60d440b5860903e2034407387a3046e0f4c47887510e161c3410d43d388d60acca6440db8a9e15244c9860903e2492c1a78d73137e107426890af18de1be423f847b004a154c28288230ed22534192830301b652d490140dba4961be46b98c6f0a9e15244c98609069e26fc20e90af09a211fc23d850510461da44a6832503e20c0c12583d107a625b405d823501b608540c28d71121e534ca3d887e921f51ec487496da4961be42a785490c120d3c19281f1060607c40128553133625b412e494d83e213442a785411e1a17bc92e89a329a6062c18580bb231208dc0db894ca4bb07c418e80e70435264e6b98c6f249626fc36f86f908fe128427b912d09be108a253c4a71325495604f915aa49b137463f521d8e721f7a907c0eb039a08526b9cd7308fd27964a386730cea2792700c24f042d362619e935899974ecc9d849df81f6262604f814a9167153c2a085f3269222ca4aac323270122f61b8837325ae10d4700447f8a9e152430289cb08fe277c1e18989083a37ec4aa8247117926264d489df01ce03a4070854f0a9218241a78423285e262423f8963048e23224c4c32503e208540e7823691130c54104814e88ff332c4ef83c3031611fc20e899288ff26a44df8ccb13be0f0c012801b0dee0c7c271924b0dbe1ce44f987150b9a00fc89684f7083a2634444898908fe04ac0898fb09997153c2a486051b121ce40128013199637ca6c4c9a9137e13444ef840f031626b40b58f0d1b1213ac18e85091dd2235a6c4c18b135a26a44df854f0a8217bc26889df081e3c34275850910321e3465888d713be153c2a480e71b11336e0c589fe915713a427588aa93bf0dbc66d89dea4070c7c39c8364a403138c2f851e9804a004c1b992c902111b7e36f8dbf13e5479e1868cfe92830c1c8c4491f89a2410244bc4cf2aa9220e44b89410226220a36fd2c5068a1cf4795873d068a1b7c1b2831f0a9e150418e85f10026009408490af06e613448f491e7088611ec28288190f1a337448f51e989a2)))) (q (q (ReplayFast.packedGroup 6 0x1bf42b68dbb04ba387a1bdc30110b23752152c1d31add06ce0728e11060237546ca824f1a8e074c0ee8d6f194a4864017877681cb563c1808dd501ca37f41d3857f1b2a1bec25d86f9098206cc6b7859d06f620e415281d10d8e1ac46528e2b089a4d54931882886f7000c37e83011baa03946fe81b31ade16740bf83a70b4a12ec2608e2d08e6113c35c8c1726f61ba20d9c3a7049e351c2af8061036638b4a16926324e906ce030824f1a8e0e9c2bf855f0b32567c359957b036620c414991f3070903961808dd5071e365407286d30aba35bc1808dd52b3e1664ac740e5860237540728ca50756093c6a3802f1c5a15fc2af85a506d205d437b86f9081a35bc1c3923906f616e4149857d1fb6462c70f87af252e19c433591a90a7230842e988128b730c046ea83ab049e351c017857f0abe1be42dc86890cea19b49aa91f523dd1a268c58671176519b60ff85a506f61acc1d5824f1a8e00bc2bf855f06d205d437b86750cda4d543f791a9254a06342e9825f0ee2387a2dcc6f70df230843398bb08afb093c6a386fd0dee4c940ff8cd51b7510361808dd500060eac1278d470abe169437d838724720dec30c861d1c4e1a2470f43878756093c6a38055005e3fa2072cd9503a20c046ea8d6f049e351c37e82ff05da103430c8e271b761fcc6f880e5199a08543f688af08c60fb43d08845070d10361808dd5071f0e746dd4301860237f46dd85b90afa3294441840d071e348a206c40d049e351c01e9350881b093c6a3856b0ede459420648838afa32942dc824f1a8e36ec1808dfd110638444138d2300a2496c1038e1f060237f46ca86e70b2a454a441c6211be115f62be88a51c211fce1278d470fe6220a2dccdbb0b7238441db8ca5114b3d3cac745b9849e351c6dd856b007a0c046fe8d950b2a1b9c2be8ca5076237c49ff8e1f18f61ea43f4837d07ea039c666457d83ba3652180c3011c5a12ec17a82fb098211ec6dd857d1a4611dc22980751ade0afc14b8bad07660ed470883cf194915f61808e2d0afa4ca4708457d849e351c6dd857d0d720ecc8f185b910650c062cf83011fda3292180ced11a46365418081371bf9225637d86f923c1220e0718ccc870b166437d86f910761ac42268385074e0dd470847ed9b76387c1278d4705fe131417684b3199a0874205820b29ad01b6214848f0881011e001834703e2094c8918df9028e54cc023802700da506a386c34526251b6e17b82e9050d154e00180ad29d11526001857528651146001845100bd003e00792428a37105c3f6447d8006536469a437387da10443f6436f81a205c20c5c30b2311059e1298e5282cb1f549fe40258e9e2042010c4d11922006e8ea815680274aa440c4003800611ec28d816d137e1b6c38684d1278a004a001c0031b7e0dcc8f484428027146c0b689bf09a2000c6df86db0e1a050c1b989cb08fa195423d8493089231e407d88190f1a441c0c540039b7e146c0b689bf0db61c340a1802113961bdc89684f9198a31e440b8823000621843b4801312fa36dc48340138042258c4dd93791389000e001851b1b7e050c4e586f7225a059c0b2917d02da1b6c2a4855309f21a9c010836f004a004c1b9881910461e343b4874f1022042422184a10036358c20e823b01c60f740e981b71182419200dc02100362374a3388b28efb03441a6917c8db726fc01080030fca220c4f9451b8db600840b889a90a36274a36dc6db0efa123c01081708db71b6c44a489faa92141a36dc9bb0efa227c4df849d09361b6c4c692931331227e01092c48efb00844d481708dbf0cc49dc451b8006333c92643c3869a3ff20c5c18b00420094009837312d225f44bb86f709c2112407d8109192e05348d18939062a23a489188ba86e313d439541578616514a010c96d078605bc4df816b06e222ac284881710c200840ab818b19b622946708c6d1205055e0b586f7112a25b41e1816f137e05ac1b888ab0a12205c43081570dbe33844e8415792da0f0c0b789bf02d60dc4455850910321e3440b911100420c740018341246207c443f8c6d0176055c0ad91d927b6042c16b8953126a053428d82ab0266037495a46df90c2241c47c877c86e30dc41e1c16f09a226fa1b8c16f137e05ac001837109ca13ac1e98f0c86e30dc439c89ca86e325b40b789bf0a1220643c6881722220d1436f8021063a000c7bb837107860d9427b8503054a227c43f88e10672449c0ac496d804205bc4df8ca11bf6272a4aec4d11191245e19f851a92270b048db48f589d2338246bc48b01b5232619d9576911f0d14901487f86824532402d0ff044e40ba396c1111931153e640905c8a8303ec0a643d38e723dda010c8c902de26fc2688021081e153ca52872d10321e34270854106de004c1b983152a4e053404f80fb089237cc70281a507a627442748805083a3664489870701d208147358fe5073e3f62402c54f09a20c540a680fb1be611ec06d88b287a70c7c010816f00061ce48b38f7711ea0f4a396c021081e05bc69989be8a9f13442a785410be2062c46b872d0f1a2064aa18509122e13a436f89fe8e5b32c4a9389ad013e366228dc2c12639100e19d922e8787000c1a2873121620dc61a2872c80432324010851b06e205bc4df809f06de038c0b583db08f642bc2688315277e053a1b8c9850042) (q (ReplayFast.packedGroup 6 0x128c3ea87d710c21f343c687c30e3e1c840a494a30cf208b42de8203012215a431e884103dd088e4d487c702fe04047a88cf5062209341ad896504461e2c3e08cdd04d6132ca12422386b60ca488887cd232222141a6822311cd26a619489a9135a0d6c4bc49ad8622518a4d4c4d109ae27b43a089fa93470d144d1430186021b5c92f49a386a21cec0b8499f89ee515a15ac0110032008c0a1899902120ad4094899f134621ec0888d0c9347008c00c8143056a04a40bf817d1a92349c6868cf3052e09946c78d8b0d86364a4cfc023056a00444cc81092832242215ac2f3028605fc00c802303060ad24ccc18302fa1974144499591a622c431d88d493270404458498d89d613c462642b5856a529c15b498b8bee470a4c2c69f0e5526062ca91b492fb06dc8db4977a0a21adc82d4953828a051c0138cc927b9084e18d895304260be49b8496d89d655fa49ccf871eaa04cc73f48eb847a168c11b421392da254c1a0831b06ca23ac49c82131fcd24e69a488eb868224e489088eb12da02d44a9896d04260a342b983410bde0364428496d83e244c24a9c1f112720c6c1a089531b9254cc181495383e2254c0c8910892d324a4a6d89e712c71474744495392a615b40718cec92a70d0449c85cd007e07c418d8d69008a37e404985bf089e03643dc494d85ea1ba42c883d892730c6c17d824f05120d041b286f70df205bc32e8746926b44940ac490789b245c424d84bf0885240e27584d10912410247cc59b0842467a474c1f9263d2386240850691bb0e3c39748c18862047423b48bb8d3e1a6417a48b389023222457c09f226122ae19888a5a6823bcc0ab489589a232422a4c1f10a91220e0f8917d0a9308dc89e8549042921662e69348907b0c2c6e9815690731e3488a911e906703ecab6472b89ee1caa418c33110530c1c26b946290271e3488a923322521c0a3f9c4f509ba1cbc1c787308fdf00bc02992851a610836106821106051fb62c9862d05e91ed627a860a8f671c4c25684b50e5e44fc2dc4777841202a22bfc66322d9151e2a282c504a6151c29d857e8ee30c94a46865322ce178c17a438f8b32459c2df838e8eb31a4c64a475780de4682374c5bf0b360bd210fc4f3043d141627591810a091b6631386c30d591b4e35692bf0d4d025e2e0809707d5000e001944c8d9b000ca7846c780063dc235cc0031b0d1ad600193ba8d63000ca4146af80064b9234ac00325c11a260018d348d07000c9fb466d80063612063c003018d19ae0018dae8c1f000c87245f7800634ba2e9c0031af1024e00180928b73000c3d945a3800650ca2bfc00319f115f600186948af3000c9eb455d80064f222abc00326d514e6001935a8a63000c41e44538006488a227c0032425103600191d6871f000c3ac42f58006155a013c003004d0a9e18d8e1681af035c15340e5899e13a44a640d781ca169406b824f03ce039417a80e90c3215e217ac2f5071d0f168d49344871f1bf437c924885eb035c07285a5049e0bfc17a81e72826000c37d86fd02fe06ec2ab86f9228d0e061868d1922550dee42e876727b50a9e06b80e5049e16940f0425d84ba17642eb8aa084bb2e0c2ed8aa881cb0a9c072825d06f6039406b8380870f05bc3a343818dee1bec1c3838507010e1e001824f0dfa1bec17682fb29e61dac2ab859703bd0e1636a93ac8603093c6948d8d04ca33da13ec56d0be1097615381d501ca0e1c293825d01ae0dec18082fb05ea0adc7688593070a09f44c0438580061bf437d83850aad0e1e072825d01ae0dec18082fb05ea0adc36485a8870b15bc1c04301897613041808385070e1abc994847302d604b21c3c3850dee1be40b78748870b000c03286fd0df60e1c2d685b102da0e142ab43878dfa1bec37b86f9000601942d685b10e9a155c0b58385804604a212ec0e504ba0dee370959284bb035c07284bb05ea0bec260837b0d920c0412e82b524b211d21bdc1d501ba12ec260847701ae0bd417d82b51a1e0bfc17a82371b22335c6bf8d4b08a6089463543018d922252153cd8301af035c1e280e48367460c16185f8835f093c0d782a71a7906be10382051981035e0d9824f01ae34e46ee8da70ad606bc0ff830119260ec492d883500a6371c92c8d5e86030bfc176824f04f7038c10a41af8366035c6d38ddd01ca0dec0d980d71b4e093c69c856b007a0c0407286fd0df612cc37b84c10b4606bc2fb83ed19a21fac3af818d04be110436c8666835f12cc26093e481af0c0407286210a62367c12780010dfa1bdc37c80d719160edc13d81ff0bea523c99283ed044237a466887e322ca18344198683035e37b4366838484f70edc1278001007a1bf437b86f904f6204c1f687a10f5246a43da85ef0c1a1fa441982210ae61a0c6f48cbd035e3764372838481af035c12782ff098a0bb425986f7070d035e06b86b4870f10143ab430183660c0430e861f1bb90e166f6855d1aad0dee1d685a31be90c063078de0854f082465641b383660392152c2a7165106ce37b86f90dc60d8c3a440e581ca38446ca83011baa06cc0ee959484bb1bec37c85930d4d06ce0728e111b2a0a940018d95060237540728e1103660e1c37e86fb0df20dec713859104ba155c1c28994870f1b443738e2d089e37f21c2c44d0df61be4353959d131509762c8824f1a8e) (ReplayFast.packedGroup 6 0x6be0d788ad048e239a0d7c243048a22e20afc1af067e080415182e5059e057c1a142a384020b3410085430ed60e1c2a582a2868708040d7833f05ca060c0be82cd05120a1c33180fb0c6637dc4a44201835e0d0419f8201094e22d2151c08b0b6d080615186ff040206bc1a0833f068a15442a585430aaa181c1a186a90cce0d642a885430dfe17c420188ad11fe1764775440382fe2014339824311a50d0e1a182a3040206bc1a0833f068a0ca40f782d30806518427885b50ea6090c45888cf0626338426790fa8ea706bc1a088ad11fa23b4262c3170bb2105c69d440393da24c420188d886870a8c10081af06820cfc1a1832910de21ec4408875049a07ac18b86f30f9a0c5c3e084bb820209aa151c1af06860a8c1a08875048621ba151c2a3035e0d141a08359920a090c46c42a3840206bc1a082a3115a0cfc1a088e511be1bd408883590f324d3a1acc33f06822394126830f06521f0c67182e2854713c40d7833f05460d6425d8909128a05bc65589428977008c19f8019068604a42aa83450a961aa419484bb125619cc08883571f2112ee37a824d2932527c469435985461bd40d7833f06520d64a5288d5267624b21acd4a512910a8e0bf81af09e22194194879902b602ec194872106b6215a100c1af06820cfc1a2834306520d6410088d513f624b4450894905462402100c201035e0d0419f834506521bcc26284eb097624c446c894f120a0c4c0f5824d05c61e648ec44bb898a12ec0d78753067e0d0447283430032008c094811106ae3e4a3a9c201098a13ac3a98ce090af08a41138f1290971224aaa4753898a08040d7833f10d21e7438f919112111c7e43286798f1a4f6a262c1af0686224225dc35b035d100e18b86f3129e2414126881503d6215a100c20103de06bc1a0833f068a0d0c19488cf13da22644a188fd0546249a1acd4a504010a8e12686f529321e648c842018c6606bc19f834506860ca420187530402236445888d310de22d4467867320ba465c4334201880615540d78345067e152c35483410402090c47f42018c660b94a248343068a0cfc1a086330ea60a8c1ac820104862412100c201094f090c472420189d205f4100824311bd0806339830f271208047e742a393da22644a188fd0546249a201c1af06820cfc1a28343132a129c20185cd068a0cfc1a184c70cf212ec31d893109e24244432911522d512ee262892a880715541a2833f0a961aa41a083430e3e0c5c26386790bb20d7c25d892b13ea23fc12684f108051c7e12189008cf3251431d8908898f226c31d887a898b18ec4e044bb8c7624c43398908894f27ec4f7892d1142252448082a3861e13c40f59388835f0a8c0d784a70046004408484b38a86155437b86670966130422444a785a60a8ca3085b501ad0e1e1669460835f0a8c176818302fa06bc1668288835f0a8c176865d070e0d94281827f02de05ac06b854b0df2512c2a186f70c6615442f884c50022007c253847b092212ec0d780b901ce376a25dc6f70df2235446988d91096232a253c023003204a42a885430dee17c425d84c10022007c8bd8477017206bc43788cf232a22d4a949554870f1bdc37c8386854706040c182a3063e0c0c01f85cd0022007c00c805f0172131c89c94ee8547231433c84a7030200640c182a30605129e1b086790e3e038c0be8209094d19e633c89110e3e150c0bf81810aaa060c0be830306ca0b4c0f182cd181205f46a28e29040e2652488c3630ed51c7e01f871f227d1f1e06882368f0b3f341028ed88e3f19e418d80790e3e05bc3e389e9011613444c7810119ba12243c247c78e3e1d8626b8759a70a45aa38fc92d011605ac0b784d7122221ec493848909d61d848b5467982fe05f41ae81de8c7b17b419294fc8b7b32ec9f744cb86560cb447243018e7642ca116c32f0662229a111c32b1359080e0bf81830692049434b82be83df07bc080891a83df05bc0b68023002204240f78223045a25cc44284d7246613643c5911104061cec6fb89790c660cf4941955112c9080e24e82b5040625943ac8c73067a25e2116c31102da08b445088312466229c3c6873b0eb21f5c8c48880845b0cbc188816d0032008c116849d056a276c095951b022655443cc8f4b09aa1e3424189ab0292263c04f8906856b13642148442845b0cbc414422383de242c43d892d09b248cc3c591112a362484641928283df12740f7420b8416088c7b183b11ebd088e1cf83a51ec1082e7228e430732391a101d4eb126d07be3a084dd0022008c0f78529096e195491241ef8caa1d0426e85510a861c3c9af841f0be5058e32a928282bf0ad40c0817d133207bc101890b0656057c89f86f71a5224b426b86bb2a42173404f820b043a22c20afc22303de2664011801102120d3446f815f02c605fc11681151242124c18081351ea208947824301a006089478b422d82fe3dec1128f06844726640f78203004600440848181003205f4094887b02223d1c7ba8171093a3e2409c8e4f01c6085476582051325080e4cc81ef00460ad40c080190306080c1818343025221ec088835b1f25080e0b58019004604a443d81111a1d07be0808023002226640848f5d049a008c008899902120ad4359817f0302060c0be830106060ca44d18101062233d47a68f511352088c4d6883102ae))) (q (ReplayFast.packedGroup 6 0xd4634432789aa5482180c4e927790a0e40c8cb283df4e0c0f74279861613540a6422d8bfa3efa101c17313d106be0d78173226906be48d8203035e20c49ed89e1043b1e3440c88b2835f1a4c253417382e6123c0b9822d050606bc13c817f030605f410e886f06020b9415b86a311362362180c17d0602091c45a430186160cac8c48833054509e613c8666835f09e40b985430022008c2aa8343050608b40d7428384f208b40b9818302fa132c2638283050e03ec180830b030205f41aa87d70f1a23140a4430189960c2c2a8854311aa0d5465787d713561e340a4809f083e17c4203428382e609e4263832111aa0bb41758173099613cc65789ab09b610a414184c884f305cc11681ef13320b94190827906a61cec440427986a64eac4404277854621b4919422d84f205cc2a5822d03de0b140f784d709e60c2c00c84d908521974941883908ee03ec8c187d7107a0c048c4894e845b05cc2a18011004615541a181730a961aa4196832f065209e42798011003210a423b822d0df209dc193913f12a621d2116c32b066208b4092894e8d530c2c1aa82a30fae18cc3c688e68a9709e40b985430022008c2aa854b0d520d0a265c32f06620cac45089fb09962522354c2c30d5121b631988b88d5313cc21484770032008c0b681288a970c2c0f782c512920cac1aa81ef02e6113418587d50fae44443c6865d115a229213cc27905a207ba13cc9c702e6150c00880230aaa0d0c185818302fa09e43518277064e249c1aa82a30fae18cc3c68d15051d09e62a5855505861aa213bc27704f2445a333c173098f150c00880230aaa0d0e3338109222d06be190886e82e722c40b9816d035e135c185834310be1c0c263832f1ba2518c490434386161da43ca93fd2466040443d41af830205f41a1881f013e44bc0d743438f2a217c8b585cd030205f488481af835e0cbc1a141af86160d543eb911510da37441a1417382e613d439d849d035e1cc42a8854b02fe060426c93f30a5106be1a782e506a6127439d84f5030205f493980e7042a06ba462c09f042922c64ed830b1ba22292453c2c312f922960b688a0910305fc0c081af28da08e2419c6330fae20cc146486f830605f41448c87050d21b640788ca843b0cc418584d7043905ce0b981ef05a205cc0f789990642057a10ec2a3260a20f20b9c30b02e621bc10e8331110221b44f789d509da20c40ab86bb05461f542b088610e424ddc2dd867b0cee34da440c21d0662220445289da9103087419885550a961a9c185817f030605f426b88ab054620f4319863b01f6248414782e502da52c210ec9fb13ea135c0c0817d11362364440878d222a207c8b587e1013e173410e893091030c2c440489b86163f4c440c7d727fa2202437c86f13c2253c0c587d52222341c440c16d114d21be19881570faa21844379341136d21be4ea8c9712890a0e008802322f612c414181088e131f5488888610e111f0618693fc843b0c8410e44a782fe060c1a59488856b13ac8ec4201899e44aa0afc15f0402129c15a88d286b352f43ea42b5848e25ba151d11d06a9080615186330402057c2a185550d660ad433382c304f20d644af830b065e0d543eb91150c663c2c4e3435986b222144b9893702da0c9c26b896b12f2100e24593c686b30c2c201816d064e0d62201c8a1110244746e1435986b246243eb91151e1627a44fd8021891600821c3c4850cea1af2193c143070d0ad6193889b056a0d0e123886e856b226c100834305860ad4359824708050d0e15182010d66057c1a142b5864e0a8c0af81710cc60ad2384d251266e4e4215ac0110046042415a432782be257c44c8143054615442a58327070e0d4427d87090c121cc2259cebb1f6204cc7b7432782be0804151816d096622641ac82c3064e1f0424584d1118a32444e643599286122c1ac44b38d660a4c1a1c66305a90a8e45882a3113605b444c8327919e090447e42a3864e1bdc458814305460c8c89f84ff094e4edc40842a3894e08040af82d511361f0449588b102fe060c0be83491132231446f84d10966049493d82bf01ba19a40f185a509fe122c1a1832d0545237e3e088c509961344259d5350965231640c88230f1a1da41aa832d27b6237a265c34902fe060c0928cbe8967232c12088fa864f22c40a184a70402057c008802309960b540848327069212cc89f44cb9162226444d82010586132c18588c506aa1f5c3c6892d0d76271a496c4d1111124ae458889b094e234c44c824111fd249e197832b110122c64588890922313cc2478528856b123c15a49098bb2339a482c4eb091623b62678506912f122c44b48b182be05c444d830b1ba222c2473d233117303ec88b48b1936e01b626c806c915b25244ed91d9222e128c2a044039326100c76e88ca9137057c4af489982fe06041a687c6894f080416881ef094e057c0b848678852124c22047c1860e0c244584607865613444d644a78c0e08043e084a6909f2184402c4e90e411f060bf8019004605f439a91a511e21e8c368875381ba078a253c15f094d181e10082d10286057c1938387094f51bc0d743d987b607741ec440391a6121446543878df20d4489f4359929e00844a1434391fa008448242a386aa213c35f41ab8356055a100c76b02be05fc0c081af01ba08dc11d834f28d9) (q (ReplayFast.packedGroup 6 0xb549fe943f0fae17341fb49798e6e1cfc1b38369106e3254974907292df13541858978926f1cfc3e985d713391f4e4c1899d06ce0dac20987d28e7f1cfc467c16d1125231e3eb815685b30b6485c48ab84a646623fdc9370c66340425885cd18ea47723a2c6330e0a1734680473f8e7e126c3a2842119191d164e7873f0ff61d144b087fb0a2a1cfc3a0849b06b3270c455815706b226e23fdc42109361cfc26e852909e625bc19e899d13721f7c463831518e61e643c688ce87ef1fec1fb496f89361cfc4cc842109ba14a4279816f12dd266639f874509e21bd41b6836b09aa1efc3ea815712c125be4b784f10dea0db41b5896702ae13549ce496f89e20cf437a811309aa202239fc4211392135c4cc89a30e7e126c4e484d90a5213d44f1811309ca1bcc404832f12dd268e4cc89a3022626e24d1c4f1067a272437984d71011266639f888490130db41b584ab0f3e05623adc4ef2a3612143cd880908ad1cfe4e4873f12e61cfc3ad49958faa1f024c9c08b28d11d6e379849b06da0dac26b83190f7e1d6c3c587d510aa1e649198cdd0e06476407d86331326265408993fd222e259a4cad34f02b20cbc4bd499381f6264c9a789331b9625424c9c13506c60d9c81a473f8de60db41b584d706321cfc2108165065e126c277831905460d5435d86330fae17343c68d01246603ec88b85d713411cfe39f8960931f1a8c92b497d89ae25f24c5c5cd22b125f618686f312f30db41b581658f7e05924b9c4f1139d25be0b7897a92d7175c3e9496589ea1cec294445786da0da4089845692bf0c6c90a47ef852e1fba4acc48b17e9129e8888861094d253e1298e0c929b33748e8911a92930dac1b6875a928f0c1c0808945a4a605224a1c3191a7524de26f8df71e1603ec42e91cb247d24c62f082f4925b137438b492b80c20e6c93a92712699208627085428c9716b40c891090cce20840fa864b05e9249e1a382c7274510061a2831f09c61002490c0d104750dc639d83709237089402c81ac9227164c36485b6910715cc2e082f48033006444148c180322302200c0190801131e00c84c68a8700642a1454b8032152a2a8c0190aa1244600c898a8dd3006437448bb803222ea485c01912990e3e00c838e8ee300643b84173803205ca2a3c0190a8d011e00c80468aa700642a9447d803211f2001c01900051b3600c86cc920300646ac46b580321ad2358c0190d611abe00c86ae8d2b006434a468980321a22341c0190d05183e00c860e8bef00642fb476b80321daa2dcc0190b7115f600c857c8af300642bc455d803215722abc0190aad14e600c85388a630064298440d8032103217ac01905e9009e00c802680bb017494648ff8d2234fa47ec65525f123ee17984bd0e610d0e047834291e74ec466590d3076e3ac2473c5d70d75239619092be91bf10a4247847691bb0d3410148d9832a33aa46ac19d0d8d010e0f2804303c10abe15782a90605002602b808f00111bb632e86ec91a7045c3d048cf897212dc8ee90f122f5232e3198dea8de31bb41ba86f0918b14841e89172918305142ab9532917313a499048b583e2266a10ec21d27b5220e1a381f1046e070c37b83251106155c0a2941491070c9437b834703e254cc8df888291630c2c3ea87d722221e348828135029922b67ab81331d01096e1a382f704b623aa452c34b26050836127820c914313842bf489b8286467228ec3a90a3922661da89e68acf0ebc2b3489185de505a442c4d912211fb602992608307060c3f6416389c2058a10fc48f043d220627c88c090f70c749c64875867e244a437c0450bf1215e1628e089067138ca9d455585e2155204bc3ff012d1fce17689468fb3179469541a98632447a0bbc17703511dae37b902a8e130c1c3ec46a9866a527a008c01126c509b6127826c8c1f0b143074035806a3eda335c2572515199e2b691c084eb093c13a463d864a493a2dec2c92215155617f866a8aa313dc8e388e91175152e27b88bb0e5d150e27b84c7863e0d14200c73911ba0f4a0f7c735012906be1a2873d275506063a8883682fb10b422141738e6e1fca0afc3250bda4bfa00cc15f0302060c00c831d29fa173401f817304060d5c0be417f90ae3d0c112902c82fb0c740c0817d042a038c3b54173863a100200cc17f02be06040be81ef29fa0864884832512be246c04f8173035e0cb405a8018835f05cc0be890111fa132c26b881f11ca1e540d7885f0fc223fa0f7c17f02be06040be85cd12be131c1728329042a027c0f7863d048a0c9c47944c78b9a00fc0c0818303de080e37b948a83df1004190891b048a05cc48088fd06f645aa0bfc20302be05fc0c0817d03de0c7400fc01f0f7107be0be889903de25cc26385430f2a256442f80b528fa45aa0f7c8850302060c37b832529fa173401f8303068e0d3c49b897902e231f40f7896e8a870c6468984c789ae06040be881f19ba027c897890a8407057c0be817f0616150c19784c727fa1f543eb87dd22221e3465d87ff0a96080c26884eb220a441c09a85068a9706040c1817d0dee0c9431e94fd042a173404f803f064e0c0c1a789ae8a8722644484023869e0c0a00fc0d90429006600880190046007ca90832709a22692265c30b0b79131e38493fc894f49441149390880315442a1818102fa085420094fc8687) (ReplayFast.packedGroup 6 0x44c66e91d913ba24bc4a583f98d46245a0b2c1650de61ba20b2c27706d60db444684d109d61eec42e83f902ca18cc78589c887f3223427584d1129220641b5836d09561e54243827701f60fe488388b3091622744f84165911a1344275836b06da12ac3cf827702ca0c2c188831912ea24bc6e591d9129505960b2836b06da223426884eb0f7621742e6916b0dd309dc4e44165911a1344275836b06da12ac3ca814f013e11eca8789491032142420787bb10ba09dc8de816522d627220b2c88d09a213ac1b5836d09561e540a78949103214241f9816512b61ba419a893b1b964f6c48a46e9911a1344275836b06da12ac3ca814d026a20220b2c36b06da223426884eb02c9121e13b888d09d6184c268836d06d627f4379831907f212ac3dd8949110e03ec3ca885d103211ec0a78f0b0e0a142404f84d30c661734207917f136109de44684eb0c26134424388870a0e0b6c40b881922221e340a680fb04ee33748ec893312a21d6c3318dcb12f509de0a9872109c2150c13b44878e4210a4270847b10da121c27b870f27ca236c389864d0dd21cac4c2876a8dd30e3c374847291b713dc17282eb0e624f842a5470f89ee10a427086f70e1e459c32f82e505d6152c9ef8730890f21b42708721111a13ac30988db13ee121c4cb897101f64f424b8c613102224cc188888d09a20d9c1b6836b029a1e2c6dc87be91b7184ca52809512f60c9412388da90db21b447bc35302a609de13b817090db184c43689a112e21ce44fb472193521c8444688f7135211ec44684eb0c2613441b6836b294a26bc255879f0f2a26cc4bd951b13c526ce32a888d09a207bc182814d01f6111a4d7c88d09a20b7c89989b893531c8444684eb0c26134428388190f1a13844d493db0fa526a644684d1110e0b7c899472182a6184c44684d104ee268444382df1b9e05c4390811313c52686245888c8e430d9c39c8db88c27223427484d106da0dac37a92dd0916270c44684d113421e5466e87210c25231e34b89168e43223426889a10f2a0b5c0a7809f029a03ec46384e906da0dac9ea88190a12103c37a92dd08f61eec42e94a528021c844d1892f09a62452390c88d09a226843ca82d7029e0cdc274836d06d64f5440c85090dea1eec42e894b09a624ea309c36d06d622349ea886509d21c8426886f5103222cc46385090f762174309916b135252944ee49a9911a13441b6836b13421e5466e86f509d24b744d484891146197448e49ab8cba4be24d4c88d09d20db41b593d50505231e4b0888d06da0dac9ea88c6934b1384206870e934719746e549a1911a13441b6836b0dea13a42554999a2f20e5403787a293230b0410943f986da0dac1fc4987908a4a6a4c1c4e10e261c3c17385e70bc217dc4888fc90d1125fe18f87390e251a6e1a5869b0e6510be2178da491f710a49f0476b8df21cc447d82e50ed613242e09166915334fc21484fb0f4622a423b497d8d6e1c0a4bcc4f90af205a24b9c1f503e63b0a4b7c4e10caa11024b5c4811371253e391838e926f1074491c4b1080923de24089d691bf042c99748cf861a133c7598200916f13dc21483510af234fc0b494a9115311e424892ec9147267497c8982913b27740d78974911b09dc4de488786da0dac27592dc90db1d0c39a897a8fef142c3fb881a8ff323c423584712159032606680c9004d1d6e1b6836b0a0e1d6c40b82db0f7d1f6e2f692f28eb70db41b5889f05be4b72263c4e1098d1cfe162894e84ef09dc0b7896087f348cc26b928887ef04d49194359a3e216da13bc7db07f21cfc13b897f06b205b420f8887065e1d6c1858355130e1f543eb84f30852115c65a83f71321115e88a878d246621b478543f7991a265a1acc7db04ee1cfc24789870eb61fe213bc8cf07ee0cbc3ed86b3083e0c2c2468457137213cc247835906aa273c3eb8c8d0f1a09dc4e4487d89e6237a1fbc3f708f60fe4247887c8fb71f6c4e148718cc61eb23edc3f90fb605b424e887109b2259444689b090e3107c438488d883e136c3ed816d0e7e265c454888d0906278c442874113fa25cc4be488d91520cbc185845713c622143a089fd10724cf243ec457134121de3a088848fb7233c43e8877111a22143a087db1391223622b89b890fb05b426c88930fb621dc23d887d09e614a43a089c890fb1cfc43e89828fb713c426b87da90fb120c4dc487787f2107c4ce487187f20fdc446480189aa26b23edc30d06d60db437a81648fa7278c49188f713ad0fe61fc83ed07ee1f4c23d84570a4a135419789ad091e2044491445789de115c8e7951a8fa71cfc1fc87d306160fb41fb848f1ba227723e9c3ed0bae1f4a1fcc73f10020fe426a873f06ce0da44b5816d114622a44438331135a21f49c1889d0b4e12343ed815687f30fe439f880188261fe60b6888687f30fe41a8834f048a21da1fcc96b09aa0d9c1b587f902e624dc19288b710020fe4053816d10e122de18587690f2a32c48c488b692d70d9c1b5896a926f14e40b6824710e11fe60b688a287ef24dc4ce873f061627241fb89790ff225bc37a89970826149c1b38d9c8ff31d04197873f06ce0da4278899713ee104c2d38355091a1f6e3ed87f9078125e619784d5102225e44b9896e92f31bd44d6893287ef13541858c8d081e1cdc1b38979207620441a9836706d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21644648c0490b31afc30584ff0e9e322c86d80e124f6122c28588d7102e218427f874f122a20445b946bf97ea2564aa188d70486207440d8b6b157e1d943b18ca510b217ec69f86690d7d216642c8622994b16942d38bdf01161dfa650c48b0a9f13a42a74c938bae2bea648c815187d322e58f85fd17f107ee1f481fa9907124492b488da22a2232640c59508e51a7618e825312be383c22981270d3a4c7263fc3192afd223699a888c98f317f46b549e189ee07940d789e098e7305c9244c71982e18224bac2f50c5a25d23f7c58b0fdd228e4518f92965b12242458b2c98df114c10a4c6b8ae60a3a634cf6102663e5a3f9c7f3063a350c1b24c1783ea3732604d3d308e6042c23d8504847f182c204823e976713dc3918478912f3144629889717912ec68ec8bb28e171c2c2f18ec2960b01ac8c2427584ea08524ffc6a310e9234637c88d093fb10a46f249ef93de2d024fdc56d280927e6256926a93ef095c31649f587d202724f3d29b13cd27ce27b911893e329acaaa8bbe93df2d149e38b1093cb12444f249ed821224e24eac9d527a61f9c0f28593133127a60f9809c93cf25d430449e5881a0e242d783de93c713dc6b081e513c347c44cc41c9839211d24eac7b713a9277692c89d493b7086c4e285ee93b30e2c0de807693af461c4cc49d5a88226660f2899903bd274e1da8cd4905b13dc41687b7298527462b989ca898714ec96644c1898613024e7c34103e20c748ac89c510a217ba439c873139b185430e90ce8f5705143d549cb9cde08624e4c1911b5644c24e3cf651d4a04cc7d149c5843615d410a49c380121792260c4c128ee0c0a4e0c4cf099a2ce225dc24d097526fe1df83b31d1526f62148493259126ee2458c04937313dc2f185e90cda22ec8e3459f8b3e164c1f0472b91761caa4dbc10522f526ce33292ea936310a4239807324ad26be198832b149926a6195832d1621268627186cc933f1a242a8499da5f2321c9964847932e0c942148847012926662b885b692c3119c4b048dd83e223724cbc735216526165f18b730912036a423c74d108e52b24bdc39f21011b9637280af004d25d60fa821a80471be40f8802292e3496481047298df21ca470791e492d713aca6849678b1615ac3f749619a7e4bb43d1495b8cbe22ea4a8c66d0125252e2e2948492931024398493f824e047c013491d8432086c0e5920491570b1445545eb85ee33c215fc253057d17962f585e505e91b9648e80268d3b1a9434e8ca88daf1b5c372828a84e3093c138493ba76a159c8aa9066926741547c981371d0d24be9f087d8923b114c905491597ea41745d2490d84b2080a47bd3db1725236e0c8913104321c1c6d548a382663d7244ec41b09360f6a449c325012912ae25582368b73194c2dc47718b7254fa347c7350ca61dc4a4686890d1e54fa316c5e90bc60bd2155c2ab0c5a4c8a0f6c53f1fdd05de0f68176901b13ac536475d8eba2032446c78d2219221e2eb85d915ad1b4e19086d290db106c24d8d00907f0cc41958bd080131bec8df4005800a00220bbc00502ed2036002880c904b001495247cf800a1f3a404c00510491d76002875c8fef07cc35747d3836e266c06e81e48f7f4304861856d06b11eee2918eba8f3f149c291908a8eff33b46b882c31b791dae6fc9123025d1d6e19689ac8e8b122c6214721859a33b2369cd690da51c3e189957e8dd31d14381467f84a6327a320ccdd16bd184e0db89a70176378a29bc10b0cd2245c58245358582503c40b452f922e546443a4173864a05ca280d49d23b1134e3318446895703dc038812e890f0b3c10943c188f61fea1b6c9430c2a540a1b5c057017a0d9e3c69115000a0c6426b9233029e33fc076803326010b7e32b87432ab10b6e334891684ef3ba465941a98f322194653934f02bb19a40858916800f137c2a9923e800b001c446848b000a270a060c59f1331001e00289c302ba09dc44684d106da0dac00392dd0de60b7c16d889f12e9001e0ae8277111a134406089c912c20c64003893f23120cac3eb87dd19ce0e04a90878d222a1ffc2e68633013e48cc28580fb09a64d0c4ce415d911a06a41b3830b078205740608007114624fc20a8c7082bb05741b34369813e54821b3c27712c106a613b888d03520d9c3318cab12190d9e44684d10eb606a613b896106ce06a40604367911a13441958663135a24720d4c93f000f001c24381658d460494454415d911a13443ad40078c26273a002c613139e001c4e48005090e05744cf812504ee25846e1893e82bb001c4e486f3111a13441b6836b018225ac96e40c189562232003c48706ce0da439a88f121661a3c4cc9072800b1f5c3c6888d0352441c07d87dd0ffe1acc26888b319ba001400381631391001e30989dd09c21f4a002c88d0fba1ffc45989b90a6a1acc29b888d0fba1ffc45986130a5e1f5c3c684d119ba44547858641107e210c33f877f06d60db43ea86f30f7e06a4883848702ca001c0028691133e124c0ae80c11e72140409c8f3301d238ea0d4c7dd0ffe1f5c88a878d04ee223445989670852124c4b789751a0606a426f895a8957139c4dc448782ca224a1e0c88d06ce0da42d384170fee0f0213bc16502d6224a0b2c88d09a213ac13b848702ca221c28386f305be205c40c8dcf22221e3408588f712ea) (ReplayFast.packedGroup 6 0x27cc41685c906c627842f7c0dd044f33dc11482271e2117263a3834506c627620fdc4ff0845072607580770aad068e33281070345019e092816b024a10a40a5806703920d8c27f87470a16206c3c383450c462ecc085949713c5072609280d709fe052c3a3806703921c8c3df842909ee133416386231766240c093811f153e0c742ab89e70a7615142ce85ef06f2086a0e4c72308520d1427b831b059a188c2e44067824a0d8c0e484ff02961d1c092834509ee1ccc3df84230fce11ac34f89f303f6019c06e8cf704523c52282c3392aaa14145ae93fb178d07ee4eb8017001627b20e4c4ff02961d1c092834509ee1ccc3df84230fce11ac34f89f306360b3407c876500fe037404289d1004e17d40fd88bb033246e42d281c88f7f0494214850b1032445427f814b0e8e0d1427b80d719f20c6c16686230f7e1c8c2e4cbb308e627044f1807f01c647dc8c1918500be007467a828b060610d42e481fc93830b3418d83451382049c4ff8253037e18242e392bf103b051ca76805e8f7f049427f814b0e8e0d142858819222a33e4166831b084613dc4f987330d3e1efc23580f9103a1d964ea8764903b01fc07189d10bea388c778476593ae03aca918ced0cce244a311c9dd00fe3df4343870c86e7133419c940b0a1620743b295550486349c3118373156d34ae04280ea93a306442ab90d713a227223dfc4f7218a185430c87be959f036c51e4a9f8486036c5014623959e235c54f41c98a1620743b281c91a52188c1148f189a53175c2ed8a128393142c40e8765099a0ce4aaa940b0392349e2eb85db157134666588a8c99f3036c6818b0893b303a44f047e789ee27cc39990c519f2089c3f3902092c3036c50b414b824a52944b089d9099a052c20a8ce9965a5444604c33b19d20a9624482a48a9f0c7c2668a271a2a153c06d8a19142e0cfc9a486630582094c14485cd007e08320d0c5570c5a086c10c81f508a6068417a49ef81b628fa481c339181122866588aba8b4f036c5b343738b4e0726114862282cf0724239414b92c2276409284cd06e6052c0b588c902ce036c4088b0282cf036c1b18167067e27ba0b3c50b102e27bc51081671605052e4b089d9024a05ac1b984cd1a26052c5748d0e82970dcc18f86f7099a052c5978a2b1a02240c19f8b0b06c64d2433182530b9a17a46e59361007e041434e414b899a052c1b18d188297027c28588190f1a036c0a580fb11422e3a691ccb11429345e4648a270a9e235c50c8503142d345626684e9119209dc5004d0f94562a64275827692c3105409294a513b204944b08d0e9a2729d4aaa80db1792140c5c74d0f9a26122c0b584cd13de140c68788c901b62c0a687c0db171d25864ec81251a1e258468a4a9199622a42574c24315d13456689848b06c6039c1ad8d149a2713346894d159a46345428588171a2e28845a28e5301b6094c5814d178bfa345a691c60b0922414a68cc4cd1192345e1218ae901b6236c5c74d15899a27ba687c9d9099a343c2458d13968223246284d0f824a12441b1904699f343141148f2c93df27bc4648cf89a032c6caaa8a2a99f329d4aaa8bc899ef40941128f3093b3208409249cd8e7218b46ef955692c305ac09240838106276249bc4df126d192e168864a9163134445844bb8c3e2732234c46912c10a0618884ba84e30a0413845b98e6a16e267ac32126e90b7e16782de92bf0cfc4af42a9855252aa4d7c32f135d229e1a388a68a8f0d1c2a34839863220e23d9c7350f650a8e18582a2921716fc4854935865e24d24a9c2f312a5011e190804699e70e949874cf1865a0cac5874ceb94ce00845354ca5865a0cc41978a2a978b122c44f4125824a32945e24ce589a2338e185889e99b726b45c74125882a0492208cbe508222f7a66bc101241933466588abe999f122c9ac4bc5824a10545f245058a0a04445e24ccd99622b1a665c5d72941049609292c4998b208c3b491fa997b091c5464ca981da0012638c1f303ea0faa59bc19119752a763919247117528be66e8a2e93830b0c0c891b7037e31c2484c4eb14a11ca679a8225204d17ae268850b102e2064430878d158a17ac5f793c7174517ae6588aad20ba2b1a15fccb119ba2a72092c125057e32a42f5872916762ce44e0833109d20c342848cad10462cdc3b495391b862c044558b0e8e530cb46158c2909d2133c18682410a1232b456a88191046309c88a8769294244aca9c85cd0c66218c5bd45eb99522cc46548125057e0cb42f58ad5121230a22f5cca9057e1afc19684f90286134418589ad195a2dec613832108521a4485988ff0cba124c239859b0e524a6c2f5844699530afc0928cbd099a32a419684cd0616239c62984e92a993306190888c997f2b946d68c4e997b09145a181651352239a656c48b2a81049615f8ca5099a049415f824519532d1400dc4e900361422652c2451661049615f8125191709141238a90824b265c37b82bf048a2d0418588d72a862c0c41181250ed226a41aa491590460c2c68b42bf857e535448a8be5180b2fdc18c8cff10ba1d9c249923319ba03ec9ec8b6a922b0afc5f2895917ee142c42cc3192926206235fc351016202ac06c8978857f1afc5f2412586a213e40a1812522321a8c12990630b3a0afa35fcb1f0d7e265c26688c917f11afe58f86bf099a)) (q (ReplayFast.packedGroup 6 0x19c1a084cd063a07c44eb82a50dee0a0c245850710361d8c1e988df0e1f084c6fc92090b9a17a401f8d4d1ad2155c06788ea87a70d0427b873907a61cbc30186690d322732141c4cd05063374387811122063262387cbdb16c61ce4387428389d60a0a152c06713ae13344f0848b05492786881872d17b1276627589d885071e3414149d783e20c741a084cd1322275ca9b8019019e2304101824b04b2155c10a818528f62e3a4ebc4eb13ae122c5cf89d9a03232ca4ebc4eb099a141c40c878d19ba2e324e8c4eb068213344e8881710324444430946b0f1a47649a78ca703e23374658810b0cd22a8c48b8ab093a313ac659494399ba32c450147f38fe6250c033497b902e32ca4a1c1af0dfe36b444b897b142a13a420a8d29128525ee44b81af0dfe121c63f84e912f60dec51f498f8592394a4b6ccdd19622aaa4b5c111066a335a46fc817103244443c691d9106f33745b347f380ce1fcc41b4897863225b242cc2cd042520de41b8dad18fe13ac5084837899a0c743c991030a12450c40c47f3891621643f947fd89161fce20a850a8e531054650470f89ee0d14397869f0d32150c25a8f77153a18b40fa87f28c7f2f6c31f8af88d4702140f1463f8c7e47621e3ccdd154108a63328446824b30f48b488371775019e0338b310452019c09283c7099e1a721e3c22900ce04941e3851b835e30aa1e3c12500ce08a428d83c70d3b30a44108c2a878f0ce46138c2b09162414aaa8dcf10322ed408591150d460f1a114c06716621a7403381250452133c1fd422980ce0494114851b82d62982114c33b0d3a1c643058067024a23d42fe88c910d24d647df851b0f3a044409b925104522ed234ec0671662134419d8c270b4f17f4667450599ba2c021fdd4a518510f1e48b939716f50dce4e8850680cf1054033414b8ffa0fea033c14b00ce04940b58a20829704941b981af00ce052c0b584cd078e14241e4c4e914e90f1e2668819222a23243f3437380ce052c092837302d6122c54285d70f26250a1b9c067029604940b5850b103244546818a728107340c567406780ce052c26684eb0a12206488a8082844f133468188968107340c5a14067899a13ac28488172222019c092833912d6056404181af0c1647641138137045223245e442298592022c1148e84844f020c09281af0296237c2d3408380ce052c0928083099a13ac284881722220ce44b580bb02b2042c34e850508f60dcc0ce84f7068a10a492b882d044e49943944373899a13ac284881722220ce40ac810b0d3a141423d819d09ee0d14214925708ea20b434f83c707920dcc6b8848b197d0dce26684eb0a12206488a80e706ba0dcc18e89e71eee0d8c0f2450588f6067427b898e83a3133415285df03a1020e033814b024a020c282831b099a13ac2848819222a0a942ef870f03a11416092814b00ce020c26685048e1f0b3444642a5aaaa2f1a0e8d5551561020e0e884eb099a142440b911106720564085896b0d46245c121808315461c3c5734083906e1a8c4f980bb068a0c741b182bb0572167412c89e70106155a0e8c15309fe1d1c0e8419d89163142033c125033a019c4eb8067024a052c0ce850b02d6206488a8d031451019e0928067033a06bc4ec82a509122cba152c4cd09d6142440b8861054a4e424ecc4cd09d6142440c9115024a052c033819d035e27646818b5693b313340a5819d13b2225c26684eb10b214224ecc4cd09d6142440b8861194e19a4888934f021604940a5819d122e133427585091032445467c49d782d627562448a1c8c470cfc164945d05ce394a0cec12500ce06bc0ce84cd1812188a4e8c4eb09122ec24e0c48914bd240e9ed8a348c471224609419d824a019c0a5850b1032067434e9115035e05ac3f3419d833a049403381af0296169e2d382cf0636142c40c84cd0d3a188a2d3c4cd0d3a55542d3469d899a23220cec1250296019c0b5850b10321e340d780d71206270434b82c9067e4c7408f812704a60c6c0b581af0b92382c46085571396067434e49c18a16206488a84cd119225ee5449465147d240e03388df824a1a5c26694df0216245c275814b035e2324629870f171d225eaaa8b188c47188c3b2d55517b9188e266878d111a5554450455f8916122452d43738bbe32fc9cb8aa286bb313c46b8b8c83f7036c58441d1899a2324689406789fe0494033816b099a074423d8b2d19d210a427b83451eee20dc416862311be4bb4211872883a304941ae84f700ce0d1439787650a16206488a814b02d60dcc1b282cd19f207ec86584670486428c0e88729204e036406e8ef71d6200ac4bd929883a3072c0e981d10002434c758855f075620d21b9c50b1032445418d831d19f20dcc54f435d80ce1d942858819222a04940a584cd02d6240c44b82cd06ba33e419c896b017607ec39482290396436c6398372912f04940a5806702d6240c3b2850b102e270425388969383142c40c91150f1a133467c9555063634644468b189207142c40c9115099a345c3f3cd0315111efe03881288ecb142c40c91150f1a205c092814b067e20dca2182c70a060b9c18e8cf90bea05ac2e48e5320be090c64945c99a2a348a033c06702961722311c48b0912296c64c8bae8b9313fc3a384f708f6049459685c90e4626c4214868708e517262148747068a) (q (ReplayFast.packedGroup 6 0x1a741a680d12502048c08e810b24f607c42ab8237034e44c45bd87091769229618584d109d60cbc458889e806b00d40088be4908f33745b447f98216263a3c8d189048e2aba387cbe50d3b091c56a453589a2555228dcceb149d130601a92c487f71d0c4aa403582d6004401a851b0022298401a84d109d2019c00884c10a6a2ed48ec811107f61e647df8319222a500a29ad45f059230a4a07940d10aa203c56a44c189d21424636881915aa445440783fa824f2414092d161102900d626081252206122c0088a6109a255545da9103091600442688a6109d6141c40c911500ce1a7489b803516f50496260801114c2004403384eb09a2142440b8819222247645da91150f1a049438780359322140c3c684d1006a1ce429a8ade806b264428182c106361e3427f8747006a27cc1fc9527114a049c04f805f257d1c3e88a88d7170a54dc5c1880f2ad22a82092c4d1024a0c2440a899115b517ae5048535862a17aa260c06700221304530910318fa2ed424584e909a232ac283853516f5130600884c114c117ae0a6853181f6198c6e544c1984e122c2858817222221849a78ca70216130463e8669122e2ed2260c8d716f512669ed8b5a86f73374519430999ba2e0201ad11515ba2b6c9cb867f1541006e5198cab14cd004620a801b0022019c068927b006a0c244cb837b08e20cac6578a1d19ce2b9a238cacf15610dee06887a3021649ec1a681f10d7e08dc89881a706f61c240c584cd0fae44546658b8c86f713345e38b5d06f6332a184c0350022019c184824701a249ec572848b0a16208c3b483df83162ac2184c0110036019c068816b24f60d3427f81f10d7e4dcc11b8dc50c0244c416a83df0ea20c9410a84c106110f7e2a5904f13f6065407481e6806b00440b583df006a1c3c5fa43df802205ac1ef801a8823340c5b843df932e1334602403580360044033816b006a2afc03380d124f61be41a684ff03e21afc4a89373064a130411b8dc50c020854184c1cd01d62a74211403582d603443d1927b09fe1d4447887e50d3214c423584710ab22fd424587f921963cec02d80e701d2108c77d8ebb072e00d47fc857107bd0c060cb81e6814f13a45fc401b882a019c00880a706120c04068927b00361044214849312dd10461238c93157654c457d401b899a006a184c34d01a24a04091811d0821052e2ce9281023a048c55440a7882a019c0088301061205ac2668499158e33342ed8277014e052c3c8449980ce00441808309099a13a428488190f1a32c40b58abe86130d340689281024604740b581f122fa155c2fd9131082a49ec26684ff0bd62dcc4c293db09321e5442f884712f50c060088067069a03449408123023a05ac93d830115f210541844af980ce00441a680d124f605ac940811d02460c04208c1f122fa155c2fd9131082a1042554c32522920682208d27b099a540c5544301899a104420a8300882345f42ab85fb08212b3e6d68bc6955313345e4832b19b510460f89131099a2fe42f5840f08222a7e04580ea8bd713a423f850920322d62184c4cd0bd60c2454f8aa917b6029c1959520953f0c2426684e92a9d17ae00d8af915760c2c54f43018bd6122c4dd830115892ade274833117892aa62458cad0a160cac40c878d11412a7e1958cac953b138420684910881296e166938c943b175c57349ed86c6503a4f1c347242927861238a1293b3032c067802693af033c0dc823a93a30b2c0db808b287126e64e288ea80230044962498f858a4bda4bdcd0317ed22c618588b127f923661a784f7273618042a5872f0d32180c192862d11b12546192834f03e237e44a884b5007e54cc2e680b122121c5c049819f0c9e1a224a8c34f03e226e497a91090162067c4a8481d94e636b450547f3902e2064888878d23b233746588a9a83f333746588aa8802300440d787f300ce07e440e94a5151120760fc872989d25294394472d8f1a250a394c2af1966121c40c8679147907e60d781f909d65294266827719662bec40c84870f1a33745d041f9a94a13ac1a08729222251ac8ec82f703e2263c0fc472989d625ea1e9c817103244443c691d9114100463f980670022133439483d3103a1cb420a954310321e34691863f12851cb63c9872c903b2a1450984150e1f207465843d38e520d0418e81f114e61bdc4e8848b082a550c40d876307a61c3c4f749d190422a1a40ec78d1032550a394c4cd09d2207439489cd0e5a122c9e382771409273637b84e90682133418e81f114e2122c9e38cab0e1e28b2394c4cd14961ca4542481d89d21334152872d0916141c40c878d1962282a396c27714210abe13b8a12854b0d04266831d03e226441528019019e2304101824b04b2155c10a8185055e32ac51a42afa8f628ea152ca3d19562a12141c4150e59004627587f300ce13344e8828300220a94157848b1956555428388190f1a32c44508a9b0c7f0b3444742af89d6208431f42a589d61334152848b2aaa07e613b8ab8802313ac26682af0dee0c7ca9b881d0916141c40c878d12da094c160801112be051ca76805f024e4df2008c2c104a607dc0fc8c9b114e049c08f86a50022009a40ec27715f10abe27584cd13b20a94245850710321e346588afb15521be44f983f913fe0c6c12982c100e208cc40e82ae854b09dc57b428389d6) (ReplayFast.packedGroup 6 0xb7e008881912a2122c152834b02164c74334881910361d8c3c684cd12a21af431982de9207340c5a5486390c600444818bf1099a1204273850710321e3440b9111123e02ec0688cdf145d247e88a878d00321042481c863054a0044481816b054a0c7448f896d8e72510a48fc4cd0902139c2838819222a205c88881f1063a0d2c0418cdf017608dc4e781c30aae230412c8022810710540414903920605ac4064903899a1d1446fc8190f1a1f7243fc41519f1218e152801110c6237c43f4411a7b6104246fc86302d62dac26684e7090222f680c850690ff05ac5f8486390fe218a450c4e70902141c40d878710321e34517896f08fe040457f487f899a139c240850710321e3443f8902913f337451d487f899a139c240850710361e1c23f896f02022c0a431c7f7101a1d1241fc7fd14f11d1626685070e8a2fc441bc31d22bd1fde40c878d099a1f7666e8b868c1f3294a9c4329848e2852152c60f054a004419487dd06161fdc459881910461e343b4918911411fde41f87e7995e2bba3eec60f054a00441948c47099a139c240850710321e341a984ff12da441c07d887f054a133427384810a0e20643c6860f196244546658afa8f9f139c24087f6865313343f387cf0fba139c240850710321e34190830b029e027c41b8ce3065254b44d781f101a2050c9a48d69137120de185850710320c8444f832b2a5a450c5ee47f7998a141a3eec4cd0f9e20fc5e8830b23121f5c3ee878d0ffe441c07d88370fee317a41bc4150a1611ec26947f7861646243eb9115099a0e0465b87050c6632b42e6886318b91f3e3e784e70902141c40c878d19c60cac41b47cf907e1f3a3f3c4cd0fce311c27384810a0e20643c687f706a613fc88380fb10ff172401247f7899a139c2408507102e4444a8d88df10321e3412983210616053c04f887f117a094c3fb8b56917b0c840f888bd1135237e1968ce290ff094c54487f78586327a3f3c4cd0fce311c27384810a0e205c40c91110f1a546c3fb88df01a200642668c4709ce1204283881910fe32dc62948df99ba28fa43fc7e7099a139c240850710321e343fb88172222546c4f7880b81a222d23fbd3db16151f9e266832d0f9e139c2408ce28f9f26b45cb476599962a5a39fc2f705d20a2a128c2510f9d1ca60c58b128e370c34abf460f8c1e0a92311c7f719dd183e0ab84e90fba1ffc65945fb80f24f3a2e4c6570e7d153e33e880a8a6f071443f447f8902513a1e9d207102d0a96266801108fe0a949e18bff1166120420a82771032247c563878d222a2dcc6818c07159e195c16882df832227244ef828c854b0044266816b2a3e14dc2408507103244543c682a505be340c2a785c90bf60f4c69145fb84260d8c40845c990321e3466e88df147d153e3b28a8885bf05ac09684cd2a3e14dc2408507103244543c68d0112de10544f78d230fce153c0c882de8a9f1204680896f149a0454355897d0cea3ef41b18f90854b1334a8f85370902141c40c878d19ba32c488a854f0442340c552831f054a25b42fd8d22854b517c26684810a0e205c8888019193a0a922a7c4cd2a3e14dc240850710321e3420a854f1a1e25bc2e4454f899a547c29b84810a0e206488a8d030f1a3374658831d0a9e28ac5858aa50bf744cc16082d7029a03ec33193668a9f133420a951f0902141c40c911512de27bc3f382c104a6198c66c4537aa3e133453e8cb304ee205c40c8aef22221e3488a91d919ba340c5e88b9718be0cfc4c882c104a6517c5a6897d0672122c6e7810b1b6a0ae42d086a70c9e336223fc4cd002213fc274853702e211fc2408507102e218464b8ba50692133427484810a0e206488a878d102e21840a18cb119ba153c0688d03157e45f400c85fb16e21c6c3078c028a9f133420a88c9163d11fe27484cd082a32cc464827710322c845609115069a0344681917d17fa17ec00c847f174d14de27484cd02d614dc24089f30a0e205c40c88610f1a445464b854f196210544648d03140a286452587291399153e26684e90902141c40c91150f1a27cc6588d030a9e1ca41528a0a8a9f133427484810a0e206488a89f31a0610544648a2928be153a29bc16b09d2133429b8a450916105465988c904ee205c40c9111222a188c6818af918da4764559462394462aa4141453782d613a42668537196609dc40c8623141a1e344c88a9c8c47205c40c89ed281e39343c6862314a514de27484cd082a32cc46488171032288c888878d2ac64d3c66e853695d74b8c3b54acf89fe0092552cba116ae264457d4283899a0a0c5674a45899a2a9437f8aeb148a105446493c714462be63948a7895d71334283881710c20cf4aaa940b272202ec2fd8415119209dc589923115652a96266850710324454567955515492b3e63f8bce955352945a44aa59a0629ea550cd0314952a7666e8a368bbf2fdc2ef8abe8fe7122c62d472d90321fcc3964a53899a3374658952915d62a949e382c1156527ce19e9132931f52940b843f790321e3440b911123b24d3c1fb8bce92fb25f4543498589ce311a4becb5518ba25be19c91328dbf294c53d86df146d25463c688f717f6316c36fc2c119811a7618683312a961b7c8ed87d710c244544be950889830cc41958bbe80cf0cac1978a40806b5354aaa8ba28023019c26080350022)))) (q (q (ReplayFast.packedGroup 6 0xa848024415899a1204273850710321e3454841fb8616020e26687ce80e30044152818300e2020c122827703f610521aec32506b907ee24084e70822133428388190f1a09e407d88230ed20c2c8c48b11064a07ea309c35109561e8a20ac2a504ee13ec0a184cd0022060c03880830902139c283824510321e3419286f929fe027c20a80230c261384a0e80d10c7a44f43d18d5d0e15184e0f8835102860c94004913d1b8a18b220ac4cd0a0e20643c68cdd16050b6619582d9231107ee331825303220a3a041c641082a1334041824503f6050c1a884111692550c41187690c2510461a881430df21042309c3250e520d76129883683f72294536408381060cb4195832f03f6184c2458b4906ba2f32309c8df0a150d76068801883f7203451b8cab14f1020e1858355195a1f5c3c688f680e3060c152801100e20d748ae8083099a139c240850710321e3488380fb0ae9020e26684e70902141c40b91112a36020c2f98415101609140fd435d80220a940c1835309fe1d4430981d102860d443f288f10b321ac40f886d3082a0d72358c18306a613fc3a882a5002201c424084cd09ce141c40c911503a223c43f2859902864aec20486ad03ea2394122887e8c27457403845f390461da440c878d061633748c48b648aeb19746d84277830607461a992c480e31be426681d102860d4413b81f101a21e8c11b80710ed631143ee9145199509de1228b3c83a3203438d88a514f5072e16092d28307060c152801103a2072c3098bf104ee0c8c26684e70902141c40d878710321e3440b880703de198c2708ac50aea2ab408a8db30cea03ec22c8425089115d69a4866306461be41298d090b8617cc2ba865385860a22309c1cb25890afe16189a6839705ac15281d103060afc31f81ca8bbf0d14309938c8397072c15242af8e7a3caa0e5c4e7039631fc15741cb899a12042738507103244542ef81cb099a12042738507102e44441a282c10c26140a2efc4cd22660b5c4b7848109ce141c40c878d2afe32c454b42bf83a2060c152863f0022203465988190f1a0afc658889715d90afe6588a0c84ef133427384810a0e206488a85de844f0e5c99c41d18306133400881d102d62fc427384810a0e20643c682be83a313fc0b88183054a0044113827703a10a0e18f896c84ef1ce418f84cd0902139c28394430e59089e00881d109ce1334240850710321e3488a81f983f2337412e916a83a3203413b8ae08397074440e41c795c236b46224183838e072c11382a5099a00449628351030611fc14184e70902141c40c911512f511fe19086f90e6a195c47786530bc61eca0c1c2a5258a0d440a186f90022060c208c1f101a22bac3d141838022532c15292c509f60d4419084cd08222fc4273850710361e1c0c886b1027e04f403c80fb0efe47c40c18c170aba11fc913418386a213ec8f88d3f0fca1b649988d6503060a3a358c115174911fe4fb828e88234b14152801109fe1d4447887e505bf4cc420442838e8a2ff2113c16b10b20a9431f82a5068a0c8411382cd06c9089e14184cd0902139c2838819222a089c5508115002204b440d8787082a0d8c09f8f891f0e01e44628cec850705ac15280110c7e0a0c53d84151a0621743b387ff2466550c28580fb0dbe29e20e5c1c7054a00440e584cd17e211fc273848103e20d3c28388190f1a445416f9555145e050c06887a3046e104403892d9040511fe2668bf109ce120428388190f1a4454208847f0c831cd4449447f899a139c240850710321e3416f811510361d8c3c388a11b7a0b5409f807927b62dbc33a8e0729990b7e9ed8b588397071c16f847f099a139c240850710321e3440b911103e20c74152801102d604b43208739111e1ac420a87f7022a3eac07380e1042a072c3dc46b199be02ec9b986010c061ad2320c16b099a139c240850710321e3440b9111010644cc66f82d70176273c04f814e88ff00440b5880d099a32cc40b881922221e3432091d915390b7e0e384cd00220a9416f848109ce141c40d87630f0e20643c688170f920c741a284ff0d621ce40b5812d08fe10544b087f7022a0ccc7d8813f1f5601e4a52812d0fee0454690889f070e19d485c8633053e092c25083d10e22069c10681e28fef337451646b180220b7c113816b0107133424084e70a0e206488a8082844f133424084e70a0e206488a896f044d11fe240896f2aaa11fc0808afc85bf05ac3fb880d19650a0e2758282838f0a9437c84ff10c6094c0e38991113605c20e3c2df10c60a94008883f06420a9437c8903038e34240c881f304a6198c48f828e838f0a9448183210696004433193490bd2178c35892d105ea0b0c9b391b7263a071c3a54903899a1204273850710324454129832106961be427f8903028634240c88e0f03e6094c48f8287058a487c3a88d5492a344543c68d80920713346818902923f041c08286af01921e8a481cb2512de295241fc25306420d2c3a28bfd258a050c41bce0f058633642ae86a1037e46da3a2c4151a0621743b387ff2466550c28580fb17f61b7e23d93d885bf218c16f82c1054a223c266848109ce141c40c878d04a60c840c88cd9050e199407d898913950b7e43182c1054a004441b888f02d60b7c3a284eb107d0b7e12f84cd0022206488a890312a2122c16f94df0dbd) (q (ReplayFast.packedGroup 6 0x19c5e241c782d613440088071008e071c0e8881b0ec61e1c40c91150f1a205c40387c90902139c12d82bf2aaa222c5348a67063248cc381916b0cea03fc31a8639053e116ca66813f05af163403083ab00fa1dbc2e78824857f13440e88819222a1e345de8a41177645ac4b7881f0b9a2c3c04f9159024e2aba0e3cbb7185e122caaa81c68037011c0388011003605ac16b848109ce087415f42d7976e13445be822317cd0afe5ad8b6903f70cac672401b83f6011c008807109fe263c15f84e70902006c16b81012ace32ac5dd42d78a6a2d6a15fca6316fa30bc2758caa83f713440fd804700e20afc0e8881910461e343b4816b108e17cc6e18498857f0044038804703f630c45db8b7d27b61e343eb8dc3057d096e08a8113148100d601a8a4e83f7011c038801109a207ec24081d110321e341bd9555093107ee6188bb714c607ec5be420d899e5282023c013008e096c16b86f906463424129814306960b0c10642d7808e004c12d84fb00e2004416b943d09a2308c27381d110321e34423830919ba0c2c5e2832d1602091c40583c685af131c009425b808e13fc12d817100261ce4281425b80e20044268825b05ae074440b881922221e3466e83f685af2f9c4528a6284b71344023801306961be403880110e720c7c61181d1102e2064888878d06f625bc66f85050176131c27084bd12fe4e54326865f0032096c42280c6808f1344008807100260b5c61181d110461da437c84a50982146c5f6830b058647ec1238b39008e2b7228dc81b0ec6206488a84ff22d62cdc266851b0d661d4447886690c3a533228dc819222a45ac3c6881f04122b6c1228693114e2a3a266c8151579130625284d1002201c416b8c2303a220643c68cdd222a2da45c194a104ba09144058504894b0b5c962447194d2546c5f6441597d6546c53343f796d2546c1bd43078d2634fc685859d04a6050c1a586f920c50b5e0b584d1002201c461182d704a60b0418d81d11032205c88884e7002601c464f8a6912de177c59c42d789a200440388c2303a2206488a878d06f644cc4b782d70a0a33740a78b83013e2054382898b078d071e0b58a62802701c400880131866139c240830717de071c2608ce4838f01c4009801118660c1c1fb8bef09a222cc18588190f1a053466e80fb038e2e121fbcbef0902139c61f830d11da205c40c8823222244543b4951b192246241228a6b15be2efc4058b3a860f0044038801318660c1c24084d102d627c2183c01300e2004418383f714d6050c18f86f7067e30cc26888b310321e3466e8b850582094c1068d0887ef30cc26888b32266206416b878d19ba05342988b84860f00440388013186630fc26781d110321e3488a8f0b2466337431980fb1b962e12009c01300e20044611815d00e22ed20aec48109d20cdc33e8415094a3052009c3d3060e05741fb86f700e2004c0a1834908e20c8c1298d09058a0832238c07109a2074440c88230f1a1da4423946716f5004e23885c901f613444f981d10026293a238c4d113e6293c6a98a32860f05741fb8071002213fc3a7881109a207441839163108d0f4e0388011184508369a486630b860a24106918e82bb05ac1fb8071002205742668071090213a41e984a508e210545204471a94a11c21e9c9f303a20f4c52044cd94c62edc63e94a5185d05761fb807102ba13444f981d1102e2064430878d11ea0dec50f89910bd5057603884e900221344531815d28be30ba1fbc4d1002201c41fb851b03a2205c4308c97103244543c684810c4615d431e84cd174515d65f68cdd220e00841238b8301f630ec2ba8adc8c7b44543c6814311ea20542668847163a2af412991230642093c4a8462382d60fda28dcc3109d205ac5f3833106da187c35d44cd8662528430a935887ef134403883f713e607445348817103221843c69115192e23d41bd880f1482287c504899106420a9428d43f789a213a403880111862298c18c88a517ce057461784cd0a9e33749198b7d01f604d44d183f71f7e186c284454f89d21e2c3c6879510c2206442f939128061422266c3191b1203942fe8887281a2cca238d1df25262eea20acc97022a153a183c307090207446b388230ce21da4a338b80860f2df46178307156d0f7e37a833b238a1f4433b867b04a10afe0b58be6854b0b1433f415d867a122c9e38cab182a373c5db815d16f90a8608092b284ef0c74a2e41fb89d625aa0fcc32102860d24162825326ce4d841448e0f1c1609c42be862283a3139c47041838586486a050c2471401020e1238ae080e3020c0388183054a00440508735061613340e8943d03f222cc40c88230f1a1da46588cdd2312204454d41f986162b84658878d0fae46245e041d1914a133453688b310321e3440889428143060c03880830022028445988190f1a208c3b48db704f203ec1859189099a337465881d103f20f7c152808300e22a8c06882bf102107e668c8a8b038f0c8c33180c185864d9a050cae119621e3440c87fd1885020e050807103060a9400881c7099a22cc40c878d0616208c3b491891962445404181f915621d940db8d0a8143060c0388011054a09dc0e381fb0616133424084e70a0e208c3b49189103244543c684fb06a20d4c27f827929fe03fc07e80a1082a1d440fc84710e5e0b0c0db80c1208a) (ReplayFast.packedGroup 6 0xdbe5dc8641148d0556252814b02822d4c61c8bd724ee13540b5824d06222a0c66e81110f16444422f8154829712940a0816b104236a45c4810106de13540a5802d14fe121453b44a5828205ac2528b888c831354a2a9392894b309453784a509aa19042528c4c8c8333743c5886128b64e422fdc00b021112960a0816b2a6e2e24080836f029629ba1b7cc35166a2994a5f8c2c829713546248641188105065f98141050617ec252836f0c8a052c5bf8b9d09aa062c41e87d501f621840b193e882970a0c0a085fb094a0dbc32281f102e20f0c068834d046e069c0a58709022a3102322d4510cf517ee0a0836f05aa17eca28874f0cf605c414181f1078603441a69149107608dc832814b0c8919ee5b08801177117ee0a0836f0bf62e240a0834f050607c40b880d10f4608dc08581a70e1117ee14181f1064a2d845dc84d510020b746ba947b0286034446e81850c261afc10a436f85060dbc00c414182822fca04dc4c90e16026a0a0c1411ada17ea33bc08b03c905065f98141066217ee122867f166905060a08283064a07bc626414197e619dc612867b05060c943478b53160e28941a584d50202200427d8cdd05ba15443c7947b0f0e1f140c294a309c205943198b470e2e1214316814123e217ea347cb89065a200233dcbf30cf6309233fc801160d19ee5c4832f100118f626a863c8cef09145a7466d81964f32323c12d1f25170e21488d08a630c8c9658663269220cc28280d108e1141693695050d1111c621787a3064634fc11d882b0b850a0e141816b0c8d0a0e5718a6f0c8e0a0c282834108e21d0c795447188e214c433b8c488a0b191ca5284710a622f0c187d1910f3a21a463e9393169d0a0e2388647050652943369491061e19dc5e9919104ce04043cc878d0a0919de63e8bc28cdb2f5c5ce866d294a318a336c101131a14068ec85012ace1e6435b866c8b7304047ad455b962a2c1c3548b4e8983140c1608253063e198c9a48dcb26c249b40789317098208ea298c283189911c6323828308e250dc6264505840a0522141c2830c7e191a22dc4e3114e0b0c29a85b92a150a0e22d850505062e242718bf3063e150c4bf86330ab6291c08082810f1214c22adc4e312fe18cc2a1855a8cdb1f0c140465f9bfe31022adc55b0f321f0c1408bc28c8f14145f94641822618f6242802c88b714145c4828317e61ce41a28a6f184a135422d8bc309ee0cd408893a712990a0e282828317e518e62d682f48187030c4c185e10bce193434489108c47107454f45f38cc64be22f5c0d901c21ae42718663020e48f22efc483090a30722dcc323069e19842dc40c38186260c4d2865f0c0624422a8d2bb0d3510be2a885e10bce267c45d864f085d1546271950b0186268433086030aa1174e32f92ea8b73193c2dc8689236e23a40e2855c8b8720cc1a784e30dee23a411e823b05ee0bf40dd80c7081a10ac22444ef89de31022dcc4e3129e23a42fb4575869e1cd4a2285750d2a0b9c2dc868911d20bd22dcc7350c8e47322bac5450c061dc22adcc411a0e2f0a29ac5e10bce17da298ca4714ee36cc0f78a7e8a3728944f18a388a0b091c57142ef85de133617b825711d5029618583310dea055c3eb8d7709e20c2c26a833102ae548449a883d0faa02940769111000a056a252c7350949067e19281f1042e44f41a786f91bf2067c04986030c0219b425a86cc8983032c01344a986965202252c34f0d1e12b49cd872f0c0216e224cc1f1069e0c9400c80d9019e332489e89c5001218b434481c51c41116e5718c4108b62f0a238cae304862cfa22fc4a902b1116ea638cb082f747c41b885b682f305e40bd87cc888b1cc439792bb0b321024356845f27c1109e26c8444882b51e43e043f78632204a1e9c1912262272464386da85b30b641c643c7909208ea1c3c5f70e650dee293904886e30c942f4856f0e2d07ee0fd90c4861341dc86083b51d4d0b663ab81c685af44c40718d70857f1c1c696862c855b186c83042a183e20d1c486429fa9f224a44b141fb913241ea0e3c59b24b208ea09fc3e30b2a0f6a09ec00b01a901f64e582f718d501c6348837080cf042c43e4047855a174a016c2a119b9006e00d802d0646004c0f7804707a600d401686ff0036097c03881150902139c45988171036208c40387870ec61da40c58beb0cea0e1c6d9845b299a116409f80ff00aa156c1d5842700fa190c4208772808f0f4c2738067006a006c0168323008e004c038801117460c2c26888b310461da40f78bbb178a1e442088cf080cf4b1401ac01b005a18fc009402d87a61344016807103a2208c3b4803500ce062c5f6406783a2208c3b48819222a1e3400d80711b86207c8b5809f0b9a435c266403580e2011c01683d309a2074440b911110461da401a8819222a1e3424084e7177a2e8ca50801b008e004c0388011057d00d6240803504b611c48828dc3148100b6016801b2392004a016c0710022071c6118067022a13440e888230ed2206c3b187871032445440b88070f921204273813d027e00b40fd838705b219d45f6895708b6533414f916b0c6a18e416b41fb83f62faa033c071008e13440e380110026006c611806703a2206488a878d0902139c5de8ba329420afe6728cf111121044557406783a2205c888848109ce11c420a8035061a))) (q (ReplayFast.packedGroup 6 0x5541919349106614d42f082f51a7e167416191b682ab03242a984df02d61d443f288f1034210242e2840a800f083400d816b09f60d4437c814309fe137c11f87510646001c18788170f92201ca658ba517ea2fc42738154847f13ec1a886f902861f94478823f05bd0c3e4598bf0858b12fca3f420d82d611e41068bf717e2133c0e88819222a203c55f420d8862006a0fcc19929cd05561998675022a42e422c824b084a35f2077c19105a211d40f081550af6192a009c0030026134400d84e3041a0cec07789550e8617f44649359082e12045ef89ab17e103be27f816b0049030619d85a715c9004e0098003041a0b140b584e90cba2fdc0608bf102ba03bc5d281f9157d030626f84d1107226ac40c80c117bd03be24080ee858b000c10684d102d60cec2d38bf4841b05ac5fc41eb95ce12244ce8aca81df0cec37a81eb062a13446449359238a039440b8819104617fc33e85dd0f9a1e346bb83df01de0532001c003048a2c0a0c5c6090b3611ca066c819018312242834003848a000c060801a819303349b640c18192083424584991032208c3c68769220e062c07d83230cc61eb40608cbc841b0834064830b0d660d4c27f87510fca23c42cc84d109be11a4204929b0932171440c878d029e027c20542a1a1c21874873420d8d660d4c27f802501920c2c268802116ae2d34a9a88190f1a44540a7820d013e173410490d70541032606482c5000f1be427c8143000e4d241fe91ac858b1184064c0211689000e00d8245093e0c3c5a084fb0cba000c42b8d0b058a12a41b781210b3a154c30482910b8e03243574003800611a424c88230ed2121224ccc89167911a6252841d090212f2187cb410616134432e8469093211ec18788190f1a44540a79107013e03ec2e48b43041a17349a144998cba11a4162825309321bdc19193491066342414485e10afa0de40e786ee893319741a98469058a13fc3a686f088d3126488380fb1a3e11a418788b3097b122459544a588f612043fd8b4a893f091424f84311681127e24f88ab1681127e185952d093e5524187449f8932441c07d8283265a2cb224cc78d0fae12160c58b1088d354b448a430f912a2d12003c32309f60d4437c81430cc64d2441991ad090a4be400385e107ce041c23488bb061d1216271857e88ff02d419088f10fca16644f3446186a613fc359875108c111d619183510cae1cd423f847488f30c8c32b873508eb1c443f292cb130d11863f284fb06a21be40a1823fa35a0f9411f445f883a1fea064c0c9241510c60a186f909f61a4447f91ad1356124c4d8868725610f0e2738c4286df046c07c400789f61be40a191ad07ce0f9421489b3117622dc4d88881020e001a1aec1f324150d2632e842d020a1b5c967430f92f215e423c843101910b5e24f86e8857f12242408c211356317a150ca97099e2a5c34e8a98851f091c55142838cba4b6a107c9ab182103de4d58b0c808706dc1a382cb0d265364a5993a9274a522434480cb019e03dc2d88043004d080e7018e528383155411c41a1a53614ec8a8417b893e057e8ee83e5080e4c9449b4141829605020aac7e51a7e1b243a8414b829626fc184414b875a0ee41dd8e8e828354ac752413d80e604aa05bc00d0279002614180090bda4d241418009016e1f7c1b18283001202dc19280b50bda44f490e945b0c162e242dc8283064a02dc00480b50bda44f490e84e328b6182caa3955b0f5a10e402487db087e17e420e80e922b6277425c847500c6414a05bc283001217b419291d30506002405b874f0fbd04668298f5b02723a1205bc283001217b49a48283064a002405a87ad0bda05c43ef8735043215dc0af81f303ea0d4405b811905aa1abc2fb891c82330a0c00485ed016e13ec1a8815f03ea1eb420691f103e60c9405a913d0232038407487a303ca1abc6de411985061f6c00440638bbe118462a400985060c9437b80090232050c03181f1078603441a68d690a9208dc6fc81b90aad018e08c816b0506002419286f70322018c32b82d11b6236aca8387ab0281018e00488110506002408c814b02860c943a793b71b7a13ec9a48063041e35a40aa82d680c74d2433184e109f60644192913105ee0a3c08381050192114c031877f01d647c40bd83d1057d05568f8862c8297050c1a4835d0e9d04660048811050605c400482cd0296095408c414b859a236c0c88cd92666193c33081f505ea038c91093688283204408cd3490cc6236c66c855704ae01fc31681c126d100260a0816b294a0504141814b064a00240aa8b61173228e463e8b9d0e7223645c886750232092c26384bd004505560aa80090282052c1a0828303e231340d0824d040630d453f84d528464fb2101c6a914dd06865dc8a4709aa51ac9f641558012052c14181410e7223646d48a6f034230d45e9815518a9068632f8bb90c7a2f2a004c14102960d0414181f104420c9437b80190932033c46082a1001206840e282030a36443c5ce4203850605040a58499068207c400c80cf1182080c12583250542155c10a818506de00240d081c5221e0c3c532436f98720c3e26a947a82970504a52814a82ab135419a9550829712940a0814b02aa2d845ce816b061e28e20aac4a5028205540b5845f06de312222fc55b14490dbe1b7831105c21aa43c5931114c9) (q (ReplayFast.packedGroup 6 0x13422084a1072e07f430f8ec50eea424a062c01b0022113412f800709fe0c3c09086ab1022054c010802507f6120411f82211e7643b4856805b0b1203143c187f11fa20e0a1fdc4df02421aaca72834d0942022c11f83dd07f2214428643f98b5e16cc17a4121836e266c09082c3023607dc0cb8026817f212405f823a87bf538c2508fb1215a1154876402589fe10742508024861f0c3c00d42bf8d1210ac15f433385ee094c309430f84be001c068825f000e13fc0b587510e9e116c2718323002211341a681430f460a84342830f2a16179c2828470861f1984327855d0d124c220cbc19726ae1b6a16dc2f704ae1a2411c42bf9fae18c434442a185ee12aa008c16b002109f618d8a5a847f03441a68849124202fe11b9149228e166c2aa402581a20d340a98221083a0b64a7180bf0a7a151442885b705410086068834d028607c4190877d016a35a42a44011804a00440104083883a12e44fc840501c6214413e83dc8023097c00380d1069a00449408123023a154c0aa89790022154c0418d2a82cf07c41909426810703a4083804a804b009412f800709fe1d440b38411010502fe1f6841d29c63cec856805b01ce03a477d8ebb011e00ac05f87810ef602a43bb820521ce4c347fc408381062fc20fed0810eea3ac20d4cdab046d059e06887a311e21f94300801108d611bc4d988ba804b006c27f8167004900865f88c470042310a0b3c25f0a62001a0aac1f7241503062149346800f0304009818b000e000c00980c102ce06a40fe8253003603bc1678481063613440e88155193e20620fec31b22bd06a600d80070006004c060816701de0b3c0d481bd099e074440c911509020c6c63c8815111a28520deca4b02ba2a220d4d1c902cf059c0c5c4d112dd059e00d84ff0316059c0d48871037906a60b3818b0036113427f81a9037b1d1c28141a98582094c26f831b0dee4d2433188330b9a17846e593610512041429781a91b6a1d2c00a81fd007e257a0d4c1bd037e009c22883e709fa24020b3c18b0036120422684ff025a1aac11f81a90e8e059c2678c79149a045433a8fbc8353006c43881a8847f29240ae8a86835312040d482431429062e0c584cf03a2206488a878d003606768b59233103e3c2c2e680fb013e18cc9a1418b8c7e29ca0b3c44d025a292c08a8243142602d41668191226227247c4843f0db504966e7810b18be555460a82db179d03060098003000e03040b3819d14da0c6c00d82bf024a0b3c62388f5047e2192092c4d109fe1d1c0c5850318f2049215fd1c9031631144da8056847f2234622419d90e2006a0b3c0130182059a0c5c47b29c610743fd87f282cf090c570412598ba3f7c5e840c1800e059c00981250182062c008833909d612240ce83df02b247644d5810b118e2eaa107c54f029906763cc847b099e10a426f83f68317133c275850710320c3c18d823e81830044060819d10e2062a0f5c48b057e319a0cec0c1066621c400840c1802207ac060818b891612241078c4e818311ec00880ef0316067443284290cc613443c692cf01f6053418a80c0866706a462941eb89a231e4574418b802203bc2f993932a21049600884f7024a02d4a9981eb0316133c19c8dcf02160fe4187d555127a015a0c5c47b0852137c497818a83d7004427b8401067210a426f892f031611ec268830e831710a427b89b31176062c3864125802213dc2008333024a230c0f58056824b0ccc00881af024a0f7e2458367891226746074125899e13ac09285068667134400884f7080206bc19c8c4f09160c3e6e7955502160fe45e3420d8bfa29d20b3c0070026000c0b381af002203bc10684d105be23244d580f685bf004416f89ab13810b7e26f8839079247f2106c4d10022055424489ab14b9059e00380130006059c00884d1041a0b7c4ce855f18f229d216fca8509160552106c167041a004426884f70852137c539899d0abe03dc285881907ee03dc2858819222a3c2c319878d246603ec6e5881f013e0d1418d8a0b2a6622341b18444841b059c0088a7314e220544ce848b10ba03dca6741678486059a0d4c4d118f1059e00884e30a8617cc43880f712ba28520aacc79151102f63db816680af134419c84eb1b9e502c2838057017a206488a880f06cd03de20b8a5680272c0c0018013000e00d407791c9144205542348489006a03bc5a182df091200d4167831b041a03dc1298c9f03510b7e4ce8b2e841b0ad43cc84df107105561678b43099e13ac283815510320c6c152415589d6133c28388190636223426784eb2aaa141c5468fd31031053e15288188027000c0038b4109fe28840aa80130e8e140c24584d12aaa2c42009c03510e213ac245866300260cfc12982c11b9603ec2688507102e2064729878d2a1a2a62009c4eb09161344aaa85070026238c58d8819062a0cf43c6814d029e373ca0580fd01fe00120aaca2109160c6c31f820d099e2414aaa881902aa2c44160888c82ab241440c848b099e555418d8155047f094c1608c9e841b18fc5a141a1862a15020aacb19024e2a32003d2c50007000c003816b163d03be27183fa80272a6454a84031519001e0b5800700062daa003c0130006006c0b584ff000e03bc438875108fd03be003816b09fe0c1c6de80ee800f006c27d835109fe0834003855106de) (ReplayFast.packedGroup 6 0x2d42f68325227908d620e8992841f13ec3f284a90ea1083620b8c1083ef28a48f38a1e83df52bc300854a83d71c8c23b41e1881e0b5a0cfc6f9069e059c6fc819f13b217342f482ef007e44820e8c34f05b506f61a393a082d309bc0b4414b88f6052a0b3c0b102cd06a627584ee8347004c583400784be001a057c0af06b90686268836c82d30bdc15541618c7609a20aec20d1441055627581690a0d053e1968a2881db0ec4750402189d613442838c790041028e20b8bde8043205c888934f10321e3426883150042549c05180ed000b444437a833d02f20012082c1050d0634fa092ccd117c904163418c5881ef4ef40a640e5840e412a066c4e717e103061958a4a817f221c5764005a69e0014928404b89d60f22012c75111e1008e37c834f1bf20c8405a80252a66008a012c32103e202d403b8167043627140258026802313fc12f80070022009400d8171064207c41a08213016a54cc13a40838b0644547858625222a1bcc18c916b1e1635dc3e685610b760942012c01b002213fc0b8825f000e00940418341055d020e18d8083004a02fc06080cd01ca2bbc57d84811166133caaa8819054a2aea072c65d067a039426789f301de03ec4d18d1f1566212c56640e595da134489940cd818202fc041802501ca0334267881510ba1ffc0e88c46819b317c0f584d103a2555440c8bdd0f1a03344d140e5818202fc012808304be001ca1b833d09d6097c003834101ee133c40a84c5062e1764899885501ca0a5423d845f175903de268865d067a097c0038341226604945e78489062a0a5460c878b1a3e033607d8020818302fc2758083004a03040668afb099e197426f92f90852124c1fb951323f9033612f8007286e0094041865d25f20a0c07d80cd01df133c18c820e819b2ae456884d110950306012868b017e097c00380c1019a13ac32e92f9050603ec26880210f161e34888881906e50306012868b04be001c06080cd8a8e1a5c07782f50dfa07ba060c02501060a0c07d80c1099e0c5c10740c189a203043c5950c8183444415a8bc6817f0c6c04180250022134406080bf019a2834509814f03a10336a8f84d1019a29ec0e8881913461e340d040ef8d2e094c167831b29e6124c8dd40c18022020c26880bf2a3e03040668a0d140a057450a40cd902a55cc42e840f0ffe0f0428340c1837a29ea05fc0110106134401280bf09d20304509865d09be4be4214849307ee033450340c189d20094008865d25f20a0c07d80f709a2142440c878d2a1902fe008808309a2009416f8a888107006c01280ef00224b12012c0250035011e21689b6804b0094008825f000e13fc13e8170804b13fc008825f000e05c4012808304a60d8c1a0831b036e229c0c189a703f2011c056c0cf1991020e27f825f000e00440b8802506821d1c0db88a70982060a03bc1f701960f9c056809c8097033c26640258022097c00384ff02e20c6c1a08363004a04b407c807700960afc0d18083037208d40d4404b8cda275c2a98027020e0214025409389ce203203bc0f90b521d1c9a4866303c217349b0828b051200fc13881f7004e033c05f8076804b13fc008817106c6097c00383410636137c2d48429053e07f406080930a7e068c0fc8083004a0be40dc86b907ce2342049c1fd012616da060c1fd06820c6c0b0823f01ba01fc071895302aa1ae4013866b0049024e0fe842f0682107497c8491265a19440af80c1020a1a242aa8092853f16a43a393490cc617342f0803f03c24d841458303020a07dc01380cf00fe06e49fa41e1a692173401f883305ee133406580cf0bd5020e0cc81e103be15bc06e8082847f0c6c1a7816119fa07940dc8953047e095c36386890cd908fe0fe834f018e0c0c34c82330e1907f6301869f0e1907be1298341063621d448b81c50386047c063855300bd06ee97c827f265901de03f81b900ed0046008801a82d34f9c40c40c5a9f20a7c494851d1a49004600882d10189034e2748984818b097c0038011061e034432e834d09fe03140f781690f460ccc6ae80d30fca365c34481f90cb64d4c8d740d3869a197406880c509be034c013842d020a1122069d35301a607e43448723282105a61a6865d01a203140f781bb061e05ac3a681fd05ee0954150823702d206e425c80270aa602720fec34d0cba034406281ef061e07f4082828d05160ba411b823d039e0c020fec0d103fa4d4c0d441fd869a050c342828b051209c40fb802700fe07f20f7c0d104a60dbc99381a98352009a0ddc34d0cba034406281430dee0c8c408934903de20cc16284cd060607dc013807f01a606ec8c640c589be041c0d180c5047e112421588ea861f124c060811c86034af437542c584aa0d2211fc10725aa4d0a0fec0d30c0a06ee0dd85ad03c9048e8cd91b4823b03441a69281024604744bc81a98aa605520b0c085060104be11d82370b221552090c8a31d0d031617b82e926c1020e0ea81db0351009617b81f90aa9008618a84d10299004612f800701a2097c003830f002211341a680250f4605a411f80c50d562044090801b095a0d3401080828243113427f83de818b0b0ca10402584be001c1878011089a048440880c50df21f9447884110c02180c356865100361134356862b1aca17c40b084ff02860fb426f802512020b14078852b025e))))) (q (q (q (ReplayFast.packedGroup 6 0x28a049c9d117c1020e0258003006a006c11f809309024f6c244878d01061f5c4a082471575024e00d800309a20c4424093db020212243c787c5010622c44d682dd04d618cc04980a710f2030a053c003006a27444e04093891600d4a8892f918b9020e01a89bb17c623f45ff404b8106024c01a84d127b61e343eb88190a0e2f244a080a702d6012a053c035014d024e049808389d2020a057c0b522b1024e18884d1000600d49ed81010f1a055440c8507012621e453a4093806a034a041c4d11179001e2df850c800702bc00380030126020c009c01328cd020e0418b1e8127024c041c083000e000c19d93db0f1617f442740af82d6001a041c00702d6001c001818b015d004e33c87d6800f00d400d8083000e004c51584e909a24f6c655878d144e1f5c40c860f0a0e286c23d89d5294a117c51440078106001c51a80db0676020c01a815d0e3e201206dc083006a29d2041c01b0106004c06d833d020a133c18991330202055459e8489133a2ca2082c083002613ac4528cab163e2d04a528b4281b7020c049c0351689020e275800700360ce406d84cf020a0c644f98093170e26745ba848902aa4d642839555238a502c07e8817103208bc0414093820a036c27584cf13e6229418c86f30672006c9ed810119561e2c3c6920d02aa44444308819022211ec244925127220a0c22f8bab045e024c5ef410581b6133c2758007003600d418c896f020a4f6c0808cab0f1a1e540aa881910be1224284828303c2304a082c035171d036e06d84eb000e0414670871f1719041645284d1067204145b594a50bfa333c5c54105a7b6129c3c540db806a314c2758007006a22945fc94a5006a2e3c6558c50818700d462340af806a2fe2049c2c9067e080a01ac011006900960f8834f01a208dc3d18dc511220acc0129411020a17940574035806a024c147801b0186024c06d84d1006a02d409d80d1171a053c20b862316e9053e049801b1016053c2738b5d170e04740c984ca829f006c18685091a7620642e69115040218cc128413b812600d44528a3481b7030c01a801b047e024c1474035806a024c5b540c38186024c12280128187024c01a800716d5024e061814f02ca13444d682dd28f64f6c3ca885f22d6081c080878f0f8a528c31b856902ea1e343eb8941114a087404986b30e32185430e85cf0c3e036c244817b01a21e8c085813b005e20d48f787a10f52210c40482bd0a664d2c2c7417b8086290a0b2c0c309a226b4196821d02f626a40b28b3c82f7030c26889ad065a2294510414fa7b61e343eb80c31282006c049814f0aea010c5e3414f89a2030c4d688a501260cb44d48b43287a2882061c01b006a030c049857517ee137c0808df70c6608744338bf08187087400d8093006a030c0a78bf08187030c9ed878d10320874268801b006a24245f88509133a028a061c21d0186024c01a8bf7132e2fc20a7c4fb02861be4348814f11fd02be05787a3016a1abc9a180490431053e8d6849307ca347495840cd883a05ea049c0930036053c066819d047e091c572419d829e03345a0818b89a21d6a0c0c2471421053e0c580cd8126030c066821d0036235c2078417030205940a784910c0e2eaa0c0c01b048e1f6c570414f89f6050c37c8429235a174c1f288bb1a7e4ac4258859b0819033600d80c3012613ec0a180350df2122c46b80a309a232ac01680cd021646b497c88a907ca256a060c32f0181049e197814e8127006c01a84ff024e06040c58093018609d401280d10f4611ac237814309ee1be48d684b1033a45ea13ac18b099e05944d6832d162d067607d8633119d024e0c083c30125062e01a8bf48303049c245863b272e216c42e87630ffe1b04310850a824f00d427f81270316134410e89ad18b60cac0c08bd8831713fc01a8127043a3114061848b04be059416a818b004a03443d1846b0ea241520c5c4d1135226b2093c03517ed030e9628035806a006c0b580c3063a02d4011921d00ae368c09384d10316450c3cc8a35056a2d720c5cb9f16ca3f7c51e4127818600d400d80b503e20c7410d85cd243a134418893db194609d202bc34500ae180c29b40c3806a05ac00d81270e7215d420084f7033a0044268818b172628dc245955501862d7a0c5c4d1006a05ac00d8127063e1ce42ba8715033a138c4bf85e100221204459881b0ec6062c51d955501862d8a0cec1270036100427b84e5006a15d4049418b8c661ce435e86692a7e180c2064093843a024a093c127035e0a7c0c58011170d062e00d819d03160a7e09381af04ea08749ed879510be2054570412780220a7c0b58a3515462e3409380111715062e0088b8c80af07c418e91592a66270a01ac057006a000c009801b000e100427b8b87031628d201ac057294a015c01a821d0802139427b80939956310a02bc0070126000c00984d100ae06bc1528b87006a067645988190f1a44540ce42a5947a25bc5ca4057971a2e2c2458a351232015a049c16b053e09d49ed879510be45ac2e6878d1032133c10e8035101e06bc0498ae10a1202d42078406853f09d410e803502d64f6c3c6881927f60a0e267879318860d9c2834275843a09d40d78c4484eb05ac53984eb1956313a0afc41d02bd09c62cb82ba84df0194095426985ce5492128c78d246603ec05a9342847f) (q (ReplayFast.packedGroup 6 0x7e617e8972813b07cc055809d07d2276a038c4d909ea01c43488965136223e410f41cd89ea0bc40f881f512924c1a0d0c671034102563a0809483430cc4435402b8cba445a012c163005606840918007001204041238c8f005209142eb814b004a0a920d0c30706e5058e004815482871e8c1a886f9028607c489091310d7e0a82015c16b00560e2202dc201048a0ac2015c0090e9a0db41a48221069a03441bb91472292058c0f8823711d64964015874d02aa108c1ae90d90342175c0fc402b83fe0d240a983ed016a556c0e681cf06de3cf485a8efd1d7a016c01541a188460d7486c85d7037a20c407b416386da00240aa8163048e0f040594163834252ec0b143c183c220c40b1436d82d60db41c4414182820ad412281628713001c122814a8283090c123814086db0db41bbc77d06e50db600483490e9a0d34068914722920db41b9c029048e001a015c02b0ac6023c961877886df187485d861d07563b121b6c1f1064223ac2a48237042e039c07181cf11e50d9e0ea812e86bb104c152434982da02a20adc5d702b50cee004817a866714ec92042fb9f163d640998e82850f393c7c481391e8d09b66948a090bb229a20b0c2fb049e0a1a057cf010e01015e00480af020a173426b8057090e1d64104405783e20c7405a8215030a00240828319015e1734101916b10b61f1413687470046015c1048161041909b60f8831d016a0854a9980af00120d041b2826d065b082408293fb04050c8e37792d10b6218e218fc0090ea10c5e19083030d722354058830082f3175c647415b8632340c6478e1b10aa00cc888817902b232a40ad43139d223aa41cc8e9e861f12ec439861b0c4243ba184c1051a060842180c2e723d9018e1a58689270d000e001806285df000ca2d400980060022176c0031b510b7e001949a85b7000c56c42d7800630da167c00328a10b2e0018d74858b000c8b742bf8006233215ac00315250ace0018a248563000c5a842af80061062155c00318c10a960018c248547000c61a429f80062c52147c00316c10a0e0018bb884eb000c5d4426b80062f4a130c00317a908be0018bd6843b000c62b421180062992106c003148d08260018a388407000c53f4201800630020fcc00317d107ae001892483c3000c55341bd80062dfa0d0c00316d906760018b988333000c5cd419580062e720c5c003156905ee0018af282cb000c507416380062b0a0aec00315e105560018c4a829f000c5e1414b80062cfa0a0c003164504ee0018b4e8247000c5c4411d80063122082c0031501040e0018a8281ef000c61c40db80063192069c00318c5030e0018b528167000c57a40a980063032033c33d09e2115c4328799194e05643348066811322d407088b501a2036c04580f7036e51c406180db011202a44e8831d05da54cc0f888b512960d1c059819503b205c4069874902062214091410389360f82069c0d302e102260c98089016503de06d81b701ee064c04481de81ef0d1c0db80c328e202a417382b7246a036c4e888b501ee27ec23e80cb127e3fca07bc1b70ced036e061947101520b9c0f89131036e0d1c07b80db0b2227ec2db949529121b3c36280ef8bf2111a06dc0c328e202a445a81b701b608443a940db818608640ca9471015203bc07b831d05da54cc0f89131116a252c06889d901b605c408180d38c021a242fb80d31929040e0db81e5059651c48a48749296e10b426c95610a1e132207bd4710186064c10c81b7258e15b435140b381660862077c0e11169036e06e88b481a7147c28a843313b1030e06c88b481674b1c2b681e2815307c4a43913c814f199412982c3033207e414683050a81028e2e083f88127110c1ed842d027902462b692c6810713743a08528809f1bec37e82f480971e1410382091d9d00d626b830d0de647e4a9082a30d761f543eb85cf0bae1e34919810304c21f3404880a90ef209143aa402980062b8a010c00314dd006e2c881bc802705040a5801306120ec48414013877a5402008c4f703d5001e0018bf2800b3134001c011000a05ac01a84e900060c64014800716d5000e002816b000e2e3400d8007000608fc009824716d5004e0038aa2800b00140038a34800b00d400984e90632134400d8003044203bc2a780fb01fe03f440f8005013e205c283850908f6103ca004013800e2e3400980070042122ca528b8a804300d4025800700422a8a025c01b000e000c11f8b8c806b00d40038b8e8053068430d88b88027001c51a8007114a2daa003c0070036012c23d8481091204046fb863309be117c87e93db0622134401a8c1b1062153c5f0816b14b1001e003804b09a2120424593db0f1a206401484e90a1208349ed878d0fae00a4a33878b0036000c20e8c4525f22fdc1a0816b189e004c32c86490aaa51ac5394029806a314a009c3890b55001e00994a50036000c025821d091612246218c0f09c6107497c808b13ca001c47440138106004c00d8093010613a402584d1062200a42408655009e058c97c80fb014603da027c01b091208d45f040298036138ca65842905aa006c1f6847b0006088401a84ff0e9e05c40a980d11e36047401480b327f23b6c81d8e87011e0ed402782b106ed024e04184d11aa6000c00d84d1010613a402589590caa08749ed84890f1a2064284809325f2) (ReplayFast.packedGroup 6 0xb641cb953d11310b6666a800083f704dc4e98f9680a3004c75290751f46014492d8397073e54f484b417382e61f6c0cd8009064a1bdc279806d08520a8433181f910de086a0b9c00902da0c94007812d0bf2198c12981910ca503560cd809700260dc4004816d05c2111c4fe844304661c1c06a8093006a4ca48f581fb0416185404c40d5938e0bc409a81391ca9033e30d8ec9212a44048008fbb12ce40b204cc3db006a0c4c09c908521860e6485340978336002419286f7013203ac292850f22ce1c4c2e68097007e10d2065ce851f1a04cc7ad40998132033c06580090fb60b840cd848f09360b640b983710b6e15141f5850f1182066c00483250dee10d419b40998012123c24d875703360024192834d118205b437b80d5013214942878348869b066c0b983710012126c17085b70a8a1f6c19286f7002a0fac06c85250a1e54cc1a4c4350e250cde29287128657007400b80d483cf0fe40f3411985f6185408c40b7816202da0c9c193016f46ac05b431782de0022183c32503b20fe42f1917685e33d947a481371c8d0b869b280088027004c1f1803485bb3e8c30d8fae859f104c01a40ef859e03bc1bd42cf8c42186482642c187e6388a150c06d0e0e221214dc02502e10a0e42491b5046d0a0619c8cd684b7065408083350222263490640ed81da096c74983a520f903b684f80ed20dd096e1cc839f1d590946214947e84470e941d89070843f0f844b48034841f0a9476a83ef1dad05ce1ee821f006902a6053836d07420e947404035815200d45ef410f82025302054c16f015104362148464806b0914594803503fe083a01ac349021e00d45698a5f03e20cbc0868c21047e302c0b98b79115e0c9a0b9c32f021e0434610823f1002302a086c32f021e088c4148b78806b0d3c054803502e62b2a01ac0350fae0d248fc8a56806b30441a4820f00460944086832f006904361a4820f0046094418580a908ae0432128c78d27e228c2087c247021e094412d80a51591096e128830b04b6444c5d5425b84b6094418583311c9a476a12dc251048a043c0528b2684a30d2452b410f848e0c2c1a48acb14ae444c1228bab165208fc7268995182104366e88b7680670c3419883550faa21849c884f12222344449a87d7222a1e34919916b1e16207c2b08635006606ac087810d011e19bc2dd875c846712bcaaf4115822a3e947cb839d1f39068627681a0841f091c56541e9869e4dfa0e5c16d0049067e33983370dea093443087c905c21f3438e829b056607a49cc41678e465394344409d8636072a037c06f2545008e19086f902ce0d3c01181f1033e37e44ec8237013a06e4107422386421052107c8c1062d071e8ab8280833b065463e819c838b036c1308c7d0555070e19a87cd03d2508a0e0c34f0d1207020b5c1c71fd9050e0f3936f03bd045617883af07463e52089c113022a290a083c2a104b62eda031c16f00c5031e02780c681df186c82b40d18bb20572031c2c701a2018c07740d1858e06dc08380d106820d9443d82e705d205ac64d899b270e0e5406e80e10b3207940ef8571034a003c235869707b62662077c2c70012041c068816b02860bdc64d87470d2e1b0c365800f01dd050e0db8009133603740a14063836e041c1a094d90b7a1a840319443134e1c8c06e823903ca077c2b8855480c706dca6c82e91336018c3e980dd0b66266200fc1f1003d066e26e800882374fec0914107858e249c1a3811b06ca0b9c083419782f605940f080b323260cf466b416182ca3efc059411b823606dc0b7800901a20d1c0b09473046e03740f281df070a01240cd847d0e8e1b84223416184660de208dc11b05ee09644ec899a82370d1c083c1b7056d034645381b7020e05bc004816b0a060b041a3921b01a21c8c08d92a702871d1c36481e482371c8c00486970e8d034612982c102d6041c06885990d4a4c5c3a541078582041c08d85990b4208ec06e85930285046e18d8253020e0b041458627253a05841a380c70aaa046c056941a828716840f2410786360b04969816110ea245c0e181c508a2257c11980d184a60b0498b831b068e034412982c1262e05ac1a3866d0e96041c49f411b84a60d1c068c16125a60a2c94e84510ca2031a066c5871cc103267e58f75026e3972053d03f1f0a04dc73e407d8bce24c203bc321043201f410a4025804a05ac1c4402586de00a40128307069a03440b1877d03e2451c8a487c70b4622d426b82cf06d20b3c97a89ad02450096068802506de01dc0a1802880ef058c26b836f004a0c1c03b818b051e04044d68c8f05ba17342eb947b05060614aad407782c6135c1b78307061a0cac11181e123121aec1c087d70b9a175c31982510379009606887a3023600240b5820f0192058c183880b014e154c03b824703c24fec0ae80cd004901de06887a302d6058c004820f1016029c03b86af036e266c161819686df091c18340a789ae002416b916b191e21740808767024606dc16180a708f90c1e0b5800682b70c64183815a814b0914052436b8bfa4e4c7df92ef06d621920adc4f10dea056a1b6cf871cfe04dc823435d8bee0ada1a8c34b070d087e10f893b0ace243a183c4f122810bc67d28f9f07323e62152d03720960fc476c42a184b60444531421f9276087c1d883991d39087e74783a520d5))) (q (ReplayFast.packedGroup 6 0x75430f8354847b16cc167840f0ada15bc5fb8be500164abc4968407157e1cdc17282e9228e036411e8243163d0d561aa811902e63a421aad06d037e3a7a188c3111852176c573434d9ec6099484f4349827a06fc84e433785aa191a192c741287d0c5e18b811902e63a5a18bcea3037e41ca135c26b213e3ab409e907c817f176c05f43139d8a42ec09e9092862317642eb8ad4858300d409e90a6854b000498d803d1d1509ae135906f02e63a4a135c1bf04d5083e15282c1041d0c1e29290c28607430c84d952f1f4d0bfe17f908b219606fc75d42ff85fe42040cf8e9685ff025401a8eb085f3140c0b842f19a8247e2170c73d0086191a16cc0e713f5044601280210222053a168c10502220982165cc7507a50a5e67686670426064401281ff04be002408282610562044414b8da3045a036a14bc5b71eea393c017921124dd04768ba87be8237047408d8154822b087c2938297022a06240c990e0857f3ac409e90a2822b3a8c85190b50a46045485642af85ca4ab2156ce9702563a8a14bcebb1d7a05f4751428f9e5e072478f42879dbe3bbc0e48eec850741fc850813d1d5d09ae75081191d5908fe9fd813a8447002c261421b86c61d4210cc05d052e112a0f8c80303e10856185894484170254740420384860afc059836b02c907e6190821a83e30e5c15741e7872e0e0a01ac3b5006907361db803483930ecc01a41c7891a00d20dfc3b1006906be1d7803480f701ec01a419f877600d20cec4830069064e1d5803483130ea401a417d874e00d20b9c3a5006905a61d1803482870e8401a413d873e00d209bc39d006904ae1cd803482330e6401a4115877e00d2083c3bd006903d61dc803481a70c449f140cfa3360a0a066c2ff03f103161a5835c81630be40b440a989c202c204dc059019902660cd950a80e34e0c0044017802e17ea021c071008502561d680348087026402181af012a058c012800702460b2c4144099829609140d78006812f44448c991d9031502560d7829b0d221cec24b82d10dd901c624b8070805b040419a8111005a128c280402d838e00b435b894c810b1d04004407f82ca018c12182b280a30c6426b80510406083408182090fc2067c42a405180a2034c9fd819480a313c4028826b27f60a3a028c96b033900660f8831d06820c0a005c05101d2002a006c08500fd002e0048051084200d40068019012e149c40887b12342387400b800b021203b200cc00900a2148c00484f3001a01442108325012a10a4a56809b13ba00d4239914b01890036004805103360c9465c800900a2144c00c8663012e0024028841f03361bdc22180990b9a178c01f84c907d6003400ec01d021102660cd800900a20c9404c409b8012014420f819b064a1bdc2f4857722ce085c28881f880330144004819b064a006404cc52722cd006618b805100121c1c0738099003214e40e6913105a9026638388928033002402880970e0e03840b686290c5a0c5c2108035102210a4216843905aa00640df860b01321234241817f16910266259813d0f61025e004852300a1024e2ab8c6e80a30144004819b064a1bdc07180970a4a143c3ef8713012654cc0ed809a8127025c02883250336002429287130fbe459c2f485e30a1e038ca99816d0dee024c1c7848f0936193421a9229006a113c63883eb042a005400e81d702560aec04c4093864a066c00480970a4a1c4c3ef850f00a2038ca9986f70126026e10a8c710869026628c81150826041a049c05103ae002404b85250125025e0048c8d00a2025c04c85ed047e556c30581d703b603ba04cc0510152010404d866301c6025c00485150132037425889e900ff01fc01340a989a6026e02880e3012e002428a8099064a4fac04284470e0e086c03f8452813354cc0cd83250dee0074216809a812f0024028819b0a5213cc045803524523f42049c2ad209d01ce5a085fd18a10146004819b064a025c646816d002602a422389fd088605f4119870700a203640c980ce80a300240cd80970152110c22382330e0e05f44fe805102da03ac2ab80f5012601cc01a820b0c3e026207ac19b012e02a40be89fd0162004c07681d3060e54f40e440ed850e03564568135026e3902067c0d92582276410c860b03b20462054c19b012e02c400482e100260dc4028816d064a07fc37f817301aa02a40ec81d3060e00d4a9e914b10a6033c2168439039203b405b85690212097c0c487a7108214b4321848d0c4a088c75c40cf8336025c22086630026002405481d902da0c9406780eb032646ac1958108819f1f6c0cd80970882004c1b8800905c202a405883070b6e151406a953d006a0f3419286f701560fac26480cf0a2a459a067c0970026066c1b882e1015202c418385b70b22452c0e981d902e601440ff8707019d02c63268d2c8153025c0b980d50336004c1b882e1064a079c054854d0a8a16dc4ba93c101624d72054c01301ea1104326840d07f21654054803481eb10ac07a83f90285079e0cd93490cc6064466c85e30882050c31781e681ab05cc028819b012e004c1b8800909e62214036842905424cbc43e864d12260fe4183838b11824f8430f861b20b101460cd809700260dc400480d502e60144442806d10fa1934489830706d9014606a8173012e004c0ff836d03b2000402881fb1d16) (q (ReplayFast.packedGroup 6 0x14c06f901b0c2a40740c7901e81bf05d402d803b00a600c42d9813d00f615c42b6856f0b6215640c780df021d063e7f885210e4e1c8c2118009004a1d4416682c7118a4f4c92285f904a105d601d80310b6604f42b8856d031e1ebc3f690b702ea06b63d487e900c1063e01d803122ca01820bacc7b0c2a3f82087cfe518f642ea029c5b3007604f401a81d303ba15c42b685b10582405c7ee8c7b00a61e8430687ed215242b47f88dc10e460884a0f90aa807707742b8803b1cbe15b474f8c7b0f521fa401e80618ab207ea01dc1d303ba15c42b685b30ab204ac01d80611cb639d405fc03d040100ee3f1803b00f615c42b685b30b62156402d80bf007a0df205fc7e303ba399473186151cce3fc429184a11cd6002421b875106fa2ecc166922c80c315c40ee80610c1a330c93082211b82399c01e81dd0ada15646e082011d7d00ee0e981dd0ae215b42b785b3021e00ec05f82db1d4239e47608565242e1e843068cc324c208846e08ec6821f391471f8e3d1c92018401e85650f42183466192610442370472540bf817e07742b8856d1cbe063c74f40bf8076074c0ee85710ab2016c1be87e30fd618343af80391cb60184661926104423704733407b83a607740de85710ada16cc00082a5017e043c2b287a10c1a01ea05fc175017e06f40ee8827035a31a474541ad82ea0dfc05f847b037a15b42d9853b035a097418181331ed109760de857103ba0a9400082178ab208020d6c175017e15c40de81dd000215b42b78ea91d5a391c0c7c20704ca016c0c741758ae206f40ee82a50002074c2b685b30b6214fc2ac8175035a3aa4100c5650f521fa40fdc05b06f906b60ba80d7006a408486185650f4218343f690c525da3cb448d8cd30526162c864922b05fd05d606b907520f23a2c8048565040e1e8430687ed20f64bb478f8cd30b1641fc76881fa81af035c83a8e8b0312419a06bc0d7006a04f484b40d79d3204ac75240bf81ae15c40de800103ba0a942d9856d021e15943d0860d017d043e0879078817f074c0ee81bd0b6601ee05f85b10b6606f40ee81d300f6085c3f681751b8208840d881ad0b160a4c1008282842f402409e9014840314fc3f681751b8248ac1108cc3214505d61a4907a817f3a2c74c8e71017e054666182211b81035e21e88270ae206f40ee82a50002074c2b685b30b62035c1f6953d026221f42ac8151040e08020a8d1ef0f521fa41be8e8b20123e5c3f7907e81af16cc06b81510ae206f4000856d05d60bf401f8d9b042e081c02d8ad482a316cc29e853b02a105b67568035218d0546a9e919f2b02117205fc0bf1d3239c49788eaa817f04f41a487ed2029016e0a8805b017e0b34161856f0ada02642d981bd04ba0fd42eb8bf702da03042b7856d01320c9c5fb4151817e05442b6856f01320b641f6831082a3016c1f685b301ae0774293856d07aa14f429d83131d8a54f48cf8035002a439c1f5851680b716c42d980bf059a035c2b7856d01320fb40de85710ea2108c1f690d91bde175c16b805b18ee354205fc5b303ba06f42b8856d0ade16c40ba8001017e00240a88263088e0b3c087826b0bae0662167c009104e086c7b542638012098a0a8c0bf001206f40ba856f0b620544131c21b21b905462d8856d037a05d42b88001017e03ec00483ed0402175c16b819904c60542100c009043643620a8c02500120fb42d889fb013e13540a8878d0f2a1f5c42f946506120aac8fc8201058e00b413040bf860e02fa135c34d04ca04f4723417587da02fc2b7806d0b66108a05fc1d303ba06f42b6856f0b6616c429d80bf00124abc0ba825d0a420e34160425d83ba3aa401a82ce82eb14ec29f856f0ada002417286a700160fb41fa85db0ba205d412e82831dea548c426425d8ade15b400482e5255e14ec290838d228e1854875812b217d05d62b7856d00120b9495785710a76185412e8175000214841c691471fee04ac7f041758b16002429d855902ea06d43d0860d00ba2024312826b0a420e348a390e9125642f2135cfa9072609aa12ec53b071a451c1aa40bf86ba06f42b685b306d202fc0ee953d0582148c087d09b027a3aa205fc5b32a7a16c41ae82d506d205b41fa85d717ee176c14985b303a607740de857106de0b642ed85d707da09b405f825d15ee0cbc087436f800206d43d0860d06de03641b8813d1fb639c21b8cf27123640521b7ce31027a3b9a160c2c11d3e04ac75a436983ba16cc2d8875107da128421182fe86bb0fb40de85b30b62072c163812d02de128400182ed08463e8a1aace77027a4072183c56f00d90b9639b92ae85b73f8c09e8e68847b15bc2d9853b04790b3e18390d885474964739423d80da0e3211cc5d9005106f62b681bd0472187c2078c75080d06f630f85b10b660b3c0de8239054608f456d42a3859e0a8c0b782cf048e2faa0dec1bd0b660b6c167870e85b7187c11c823d98ea27ea0dec2390b660b3c2b8856d0ade05bc11e82db063a085c9fd81bd059a36aa11ecc8f01f604040de82cd051908e611c816f02c508e60b185b3059e15c42b6856f047a08e495782e4847308f42d982cf0ae215b411c82e59852556c1238ae68473103c2b6856f0b6614ec0058099125a1cdc17282e9228e08e47f6919f1faa05b49a980eb194a027c1238245128e2a2a11ccc8b0472) (ReplayFast.packedGroup 6 0x16f416480e10d920aec08580fd10ea048405782b703be061412580d2824300941048195045a068a07ec025001204c408240d38202135c06940e18b7a0b241779406804301fc05780250042030e021873d025a3cac39e82d31b4606f4090402180fe009409c815d06c6030c09c8111004203f40704021827233043cc802500424d3c00240e189ae009408880e102ee13c411681e7034505de1178f030329057630582ef05a64182057c02506ae0d041a2833f06b604e405780c382760acc061829f056a46443cb880e827700941014139804a002408282d10263036c11682b0815f02bc07ec18503bd02be26b8025015e4da407040af815e030c14f936904ce068a057c02505de182c0bf832b251e04447dd407f804a081c03f8341068a0cfc06880af26d20142068c0250012071408240af804a080c073407f81fa081c10081830216077c012819100fe04c44ff8063035202bc07d8163241a323c19c85d9056902be07e82070402060c43a8395004a0be40ef81310e4a00e42fb891304a60c6c127828b0c6602bc26f841d07ca0f6c28694f5086902be07e8201040e077c09881910b4a002416b85f502c6323c26b80af01a104c6004874701ff140c08d40fd840e077c012800901fa1d1c1b2831d06364e7c0de9245024103f608880fd040100b6004802d055503f60b1831b040e077c0c88039004a034407e816504861764159803f01fe323a068c31b007205740688243007e323c09d80ff81f607440f681f50876031a07ec31b040e077c0c88039026217642ea85cf0316464c19a83190de6476490687990f3603fc07e9115193e1f2c785824b03a218d4171829902ee0ad2098c20703be06440048e1b013e04c42fa8333261a26642e08d5a826345ac42a87c9191e03ec70d809f09ae0c6c10385a5004a0bec09684f70262085c31980af9d0604e4057421785f60094145824b160a03ac0a783d1066a25dc14e40e7804a039a103c2cd0403002408d402d84c200b40cc41fb80120cec12182b083df0d3c0f741f580c600942d781fd09420bb4001812d1f5907b6004833303da07020f8c18b04860a7a0f3ccd712d60ce414f41e58d1a51ca099c2cd1bae1734099410f804a0082003c00702c60c34012810e82131eac0848049008a0c020dec1df03ca01249cf41b5803217d20d6c1f103cd056e0ad805a831f05b413885b682eb067c0a180951d1105b601c914a82b7067c04a8e9281bf0c5c06f409980fa02620a8c33d02b504f620d84db07ae14a407184b922e104ce16682ca826300e41ac411783861e2a087c005000e053c889802081cf0a7c09d80c318fa0aca072c1f50afa0de205ec429017903861068f0304110176158823f0345014e02e908b00a63aea03dc02f24dd01868199047006a39fa02dc16d20f900e60de805b0b6601ec92c81d50072018203dc1bd00b600e42b6904b0ada06f401c805b0ae20004103807b0f4a1ef43d0860d0a7616cc0ef8fed01c216c407285ef0c2a4274661902481cb3704110824906a6039418f9009202a04ac292902081cb330c81e407b80f640ca070c571037a016c00080390ada16cc29d80e103be3fb486c9081204e428c03d87a10c2a18340a890da81c306f402d85b303aa496406fc2bf210101ee07281b480c340cc81e813d1cfd016e07480390ada16cc030925900b63a0c821813d206d016e02d8571007216c403d8009207639ec7e28751005e159430a820706a61e9481c87bd1b82088412440bf81a20aaa03dc05b0b66108c1f6855900f616cc2b8806124b200e472e813d1f8d01eeab88c7a80b7148c2d9806124b2149c02e805a80c300e42d985b10a76266202ec2ad031200d4839405b8f761e7c029c13d215900ee157938c807300e401d85b3265214ec8cf856d00a6037c0e981dd0ae2156473a8f811f8200c40998f53002e097c0d6818c807316c42d9856f0ada15c40ee81d300f600ec06f80e100a64ca402d80610ab2017401c90e31f6a3fec098835f12ce08140738efe8073037c2ac85b30ada15c40ee803b00a64ca402d85b103a6038429d919f00c20174018837d0fc61fac306875f19a6162c1af81311fea00e40c68f6d04be005a04dc58b043101767328e571d6a00f4098835f00ba49a43d740618a7e156401a8e651cea395c01e837d0fc6183404d891b00ba3afc149835f24563b12029c0e101be01ec0ee85710b62156403080531cd6016c0738207068638ca030c0bf01be00c4087803b104e038406f807b03a615c42d880531f863de4112806101ce1f8c769808f022d02fe03d85b100a605d406f81dd0ae2156405f8e6a82eb037c2b885b3006a3fe4087c0df0062085a070c0df00f600ec98585b30b62038401a810f00a63cea087c5b10b6601ec01d810f01c2074c413930b0ae21564029852309423c3c7898f0908ce081c3f78f44821f4c2c2b680531e81038606f807b00764c2c0ee85710ada156471a80bf1c71037e2d8807b0076014c985823d0ae215b42ac90931fb23c94103800901ce27ec77282d707da0d0a029c3630a4e0c7a01dc03b00f6149c004803b0b62086a01dc5b10b6615bc2b6857100f600ec02981dd062641cc74b8fd9005e15943d080e10c1a3cfc792405383a6403c80981d3200e07747368189201618540c79010807701ec0e9856d0ade16cc2d8803b027a)))) (q (q (ReplayFast.packedGroup 6 0x64059803f00121bcc18c916b191e215407d91110236053c18d81c323b20b3412581a9253a0a2c0fe807e80330dcc05980070006009400480630682004439e944700860ba4176812d019e3ee47d98fa10bea188411a8fab026e064c0748e968023043c08880b30012263416f81590f3244548b58154800f052c12180288007000c01d81228007006401081110022001c004810100064fc4647878b0f2a217c2eb911100364d3c16b8da301ed000e00c802102220044003800303a6069c012800904c2093411582e101b5006e08080190042044400181cf034e4fc4647880f0f1617343e4955b03160cd49c740198076000c0e780250012041410493f102021e54647885f0b9a1764184955b02c9004600181d3039e00940108019002204b4176803b000e3dd40ea8e4f005e165c00f835300120cb4016813100361e943d487bd057a09249378221009a461a00dc5650ec2061a00cc00700760084012805101a100460018597003e001c0108039009e07540e9802500120d142488429105a06e400882a90252460c0a2932d00320b5c2fa955c802300e400383450042000c2cb801f00761244214882d03de13dc02780091906004434c88bb246e155497c8447088212c407984b5036a172a003c021000600e42cb800700ba007c03a801b09ee124405e407580ba0c7c01d8021004a0bb419b405d8042001c00181d503a600942da804300ea0bb4096805d1f0900ee14d80210006073c0ea81d30b2e009418d811d0076084c8c3804d052e0f4c099809f119500ee01d807901f60084012809d191e48cc2ec878b012e059204ec003039e0c6c0e9809d0512095412b95592a0e36ac01d807901f60094010811d0072002419d81fb014e1d1c34490f705222762053c315004200241308025020a000c0e781d503a6511c37080db01920a54102878b0291027601d807901f618cc6fb809d04fa07ea04ec03b00f203ec3198df70042009413981110006073c0e9831b023a00e42cb835b1a1a07ec03fc651018d01e600181cf004a00840e9831b023a07542cb82a7051a03b4248932a8077000c0e780250042074c18d811d03aa165c01d82a7051a03b499583d11272000c0ea81d30012186c30f82fb2972032a01dc0250042002407d803b0c6637dc082826103f60874683827d0f361b543c38db300f100ee00181cf004a00840e9831b023a03ec176825f03aa0a24aac803b0b6a1b8403a80a700bb393c0c4807e8077009401082ed0006074c058805d007601e47c486b71f2101e600482ab017e323a02ec00303a63e3a01dc0030b2e007c1e5802500420bb40e781d503a6393c7ba8569005e06343d482bd0fd249bc68280551f290086010829b0006073c04e80fb04a6074c18d82890c6637dc0b140218536002408d833f000606dc2cb8039009e07540e9800900421b84364873d007603f41588243021603540bd826905720bdc084403b804a00ec104810100421b2436a86e10006073c0e98c8f06c217642eb832302ca084460b87d88077008439e8003036e052c00181cf027632ec4328005a7260012010c0210216009413b8003036e073c0fd803b286a02bc272805d02ca0ad414081e080bb17640988ffe807707ec00181cf004a002430582ef032e04c48004021a8ba000c0e9837504d1007e01c85b68037010c18f81ee80070094001801b0186368c0b8401b800600840ed81dd0072030c03c801b000e0c74071801f027204441e980e0803700940728171063a09ea001c0210116077401c8025001216dc2c880030e8e00ec00d82f900ba03740bf40038072008404585b70b2215140b681dd004a0484250800301ce040c06980c481cf0094176812d01d20b72061c021004a002406180ff0072077404585b702da15142c8833300760484176812d0942000c7d686151f5d00ee0048747000e037401d817f01cd0486395870d063d03fe01080c301fe040e01c81dd0116063a07fc0210186009400480ff0e8e0c7c1a5803903ba022c8f5816d0e1a040a07fc0c301fe006e010803903ba022c2db816d003503fe0a0800901fd030e061812102ba510c19f82e706ea52220aec12102ba0d1c0a0415d80420774090803903ca050406e83668243030c01081dd004a0574090800682bb030c01081dd004a037401d815d0243010c176864682070adc069c25904dd030e36485ad0042077401c80c306f20a6c19f82b703ca096417a800d01ba038c4fa40c38042077437086c903b61b540618103004a0024088812101a60414098816481a704440048161067607ec1238bf7058a0d0406980da82c300840ed81dd0d921b8436a80c302060444090813102c2323c07d8101051a07820b0c111004a18540b0873d02e104c62ec82051c3504868ff8f7282070094106818b03e2091c13a81110e7a0d04069822e81c3502409040c3804a01948c18446816708e40b140af8af648ea010c021053501fe03f86e30dce3ec203fcf930dc23e22010c025001201fc057802100c6044407080b30186036a059c07f015e0084031811101c2040c0128131045e05dc1b186e10daa0d8408b8195090e02cc2ec8c8f01f61cfc14580ed160a08da08bc3190de6093408b93f082ef3cac12d413180c600940614103804a030c08140e1821e034e004910f269e1e6488a8155101e00a2010c07f0042) (q (ReplayFast.packedGroup 6 0x2c03f81cb001e076c2b881cf034a06f40874035800e002c95580e30069003e2c88063003e01fc022808b000e072c00580ed001e04b402f806101d5017e0cd86f71296036403592c100be10b40ef84c9036e02ca022c00b2556001c00e8035809600d200ec045003a02e2031c0970b6a0002030c0b92a4646ca02ec66301f602ba02dc09701050166215862701a1014e74b8107211d01467d581af1f6501360868fa0808301fc0554037814e01ec02b402f801a00bc0068037023206bc85a402f819200bc8694027809a009c02081731d79013686990a303263ac2020c169004d00de064907302d2423a01ac20f15a900be09b90a2804f42d40838ea2802b0c2c6e84001805e009c0008007002a037495c804c805f00d40178027257200d4000800701ae0374793812b1e3d00d60138001000e02540cf803501ae4c5471b403582860254013800101ba4ae478e40278002001c0098027006a025407a80dd1e4500d601380070026000406e828e804f001c0098001190a001c009800101ba3cdc0d78f2080030054003803701de01a40138001006a010407e808f04621a1c86f81af210d01060718014806f005495c8015000200d401b90690b1a4bf46634037800e00540ed802700020464073805d13d5009e00a8001000e009c0ee9046804f001c000801501de3fb400390c10b3618648624015800e004c06b8595002a001c009953d01ad000601a8001005e02540cf819d000e004c06b8595003e1acc0138e5100c21b4436e8e9500b6189404d402f800e004c06b8595003e009c1b686e30dba02aa013c595002a0e4a000c02f004e014400380ef00c604d408281d7000201040e480371da23e92020c035000e41dc8d880e30f5e0f141434037800e014408281d7000200d41128059039243442c580e303620a1c3d791a908c5009e02881c7006a02ec0038041005e03bc03480371da203c4013808d00a60724868858b105e054c9538fed02d61a1c0538111219e01cc2fc81b32375014e020800701de01a40788027011a00d46cf90770b0220bc0a992a71fda1a1c053846d01fe03e40164037800e01440178035006e41dc8d881050f5e038c0eb91a9050e4d140004037800e01440178035044a07247d2810501c6075c1438001011e00dc469846280a30144017d2b9000e0774017405181ea025401a800701de01a40718ee3011e08c4343908c806b001c0288053006a03a404a80f50286403406d900681d3001c01a9009039204ac811901501b7165400a83ce806b036c80480351ce1036e04a819f1cd9014e003805303aa496407740639ec207247b34053800e004c0e9806080a3001c028897100a2014c0d7806324b240a2031c05100a606fc95c82a280bb15ac102810280a7014492c900a80a3001c07780d700a20754805405180a2001c06b80ef0232075480b4051800e035c07781d5204101367908f2902323cb200ac0bf265601b2003c063001201340038015234e54f403689b108521b1407b401581d20144004806300a5001e00380e9001201e40319259002a3fac343842901b6005ca7081e2802b0134028800900f201740318115022e00fc016919f071a00540798429275e1bdc26441178236045408b411b822a43ca08bc61921f1045630e861521e9001e031800901d2001a088c5450a7634fc1a89182821f003c076410d9f3604647d54109803e165c2c8823b02fe2cf205bc0bf2341024e05b809282070fc41a140fd9dc206bc77c40ef81fa03ba06bc0d702ea035c0818e8d02323a6a081c0d702e606fc83440fd820603d407e41038206050c04a906a8207040c83b4105a06641240e49046820704ac84c40ffa0f641e4308907681fb03bc0be81c920cd03e601d8147227503ce05380f281ef029c00f816d1901018603080f7037e082a07bce7b033e40d202dc05b02b63adc0df908881e701e4086402f81e603dc0a1802e81ef40cc095903c81e740fc8238119206903be077907520d205a484140ef81de425c09b90c081df04640d790a481cf000408c8fdc800704f400140e590da000a070c3250005036e943800281ab0a8400140d381de000a015c02b000503462138002819f08cc00140cb90ee000a041c0830005019e0338002819333ec00140c788ae000a062c9650005030e43e8002817f221400140bd920e000a059c7b5000501b603680028163323400140afa22e000a055d5610005029e2798002813b123c0014097893a000a03fc49b000501ee24a800280f31364001407589ea000a031c4210005017620f800280af14a400140518a4e000a027c5150005013628980028077136c001402f812a40c2016c223108900a60f48002804b46d41e34021a67e1a0403d401b82de000a00cc5850359004600184db0b2215ec2868608801b149400140098a46000a003c003043e103c08a4005913a000e002829b0006001c0128009001a0414104805727160c22006c29b000a018c1a0800d0006001c00480110332036c130910f049a069c1154011853600140318341001a000c003940d032a045c11740058296058c087800d0006001c0ff8011001a4fc43c58861000900460f5836b032900360018201000e368c14d40038536004400383210006064439082cd001a45d407c4011800e07cc0559130800f00240aa810f000e0dcc03180110682) (ReplayFast.packedGroup 6 0x6c003800900060c2c00893fd0faa0014000807b014e006c00a8061297a00140038b8501aa4d2200ac00b00060c2c9fe87d70f1a0cbc0528caf100209e402e8aaa80270c2c03793fc8023004400980150022000c185801b0e92002c6e882470006001457780a515a900560088003065e0c2c6e880150016005c05287e6802f000c002801b00be20445be401580060c2c0028dd1002a0294611401380060c2c6e880170026005200bc00306164ff43ea9111000a374400d824503560294889934f0cd2017c5db8b7d0ff22cca00ac003065e001461988e718bd004e001832f000a002c03880130fce30ca009c003065e00141238adf1a9e2aaa008c00f00060c2c6e88c4500060c2c9fe87d7000a374419782471052239c56b8b3716f9003e0008007008900263a480be8007000403f8005000e003c00480e1019601c402d80850caa00b425b800301a2005c8bc803c801300140e58a61001e072c00980090022055c3eb878d06620c2c0d0800b048e200413c8a0d00ba280a009c00100fe001c00780b1001600240e583288023003c0e5800b03020022007c079000e000400d800f011a1d2401b801b0396007c538400f8396002400789e10396000403f8005001e09b4003807900ea015c004916b1c36323c42f809f01f604043b48dc3048a004400980331469004e000808b000a072c03f85f5000e00a4187859f00b200e40e081b7039e074c0258a048023072c050400f8396000403f800700f203140048005001e299c53493fb1466008c1228a1e801f072c004830b000a135400780fb02f20534008878d0f2a28f43eb885f004647ec0fb400f839600240078011147a008c1228a28802300140e5880101820224093400f8396002400285d71a06386c647885f013e04043b48dc3048a003c5168089142d003e002819100ed002600d81cb14a10016002801b0012003c5fb4005800a00260048001000e01fc054807d027e000c0718707126d0016008800f089a0054000807f001200ec00380191246038c009856d0009006600080090ae6022c002c00100fe00240e58007000a04fc009898101d602d45099151048200945144011801e004400c832f003a0084006804f0002006c02380270cba19443a486f9005e020404380dd01c61b940af402f8012001c00085cd007e04fc44191ad1889009e01d8007088e248c07d809f0429008600e800d0022002401d8001000e1c1c05489230132038c09f401d802200ec0038001006e000c0208051000a0a1413f884903bd0066008800f0076072c0008007003200dc4088a7a8033000403f80090b9a00fc01d801b0396001c00c8a7b00da06ec4de85730ca21d2448585c30146034a00cc001039617cc5364011801e00242e6803f0076072c0008007003201fc008801d009e005c0108a7b0dee1c1c0398922804300240e5800701aa29ca00cc00903960004003807f0022013c00e80170032035403684290fea11dc08591830bf2047c4378087009203ac0af80bb01260c14031401d8022000403f8009000e02f48bd844701c610ac383838500250066000807f000e005c9e0808b00010046000807f0076001c001803700a2005c9e0400f800201fc00387fa8013000403f80070002346c0718013183e00ec28680e522f60fe4328862710de005c06193c0800300040078001001a0022007c00d0007022c0018011001e020a008c003001e00640ee80108033001c84080030032003e032800e8033001c851813721a607748274011a08a046481d400380060024034800f800e02da001c001012e001c0048003003a00bc0e580dd007207740c78113021100260008009001e00442d28027017e0e32008c00f00220734083908080231694013859b1d62185c764400f80223ac418b8011001e3af2008c0110032434a008c0110033003c06f4011837e014a001c003000e3eaa001c0031f35003e05f953c8007103c048800f07da01340018e59006200d41e58fa100aa0064010926f1f763de43b681cf0c1a3e0c661822100210136048840f037e013495c8e588033015400c800e80a301fc067917a801f003c028808b00010146007840f012a014495c804c812b0f5c048400f9cb206fc018861f1f7200d400780918c423eca007c3cb1f4233cc7dd800f012100d672c8031037e103c009893303b23de445f856b1d9a036478482270ede459401a408d812e000404585b50119023e0a88b72811b001c0094083800e00ba039c0790aa60ffc94f402f805e03ba037c0c70fad01ae06681f880c74ff41978de680330fb400c406180be0274000832f000e251c4d6809f09460bc405d8a9e80bf2f947128c22808b01fc058403d87b6035a01acd05007a00c473540338452059a00fc01f136a311c5f88c45006629b200fc01f17f24a4c528401f803e314c70a8a74803f4a4c0d0830d14e5007600380be801f018c2c8801f00fe003c0e980390b22066c00380b1003a029c30291490c1623ec17980ad025d007600380630016003c2c881dd003e0f649e0806f2a4603aa007c00f03b600d2007c0070b22018c00f800f00f602c4053819b003a0f6c302838b08a223ea00ec0450b22018c00f8007001e01ec0e580b10016077c00e839101d5007603d801d01da49fca919245254204a2022c00b25564d22007c00b25564d242c88063003e))) (q (ReplayFast.packedGroup 3 0x444401194c5163d002e0058009000a006c5f2400b801601d40048005003600040038bf100f6010c0588bf517ee4fec2eb8dad16d600fc70d8abf00f210a4079809f00d5002e0048013009e0034008801500060014004801b00162fe42148cb50f16049200ac0090006001400d8bf70e9200545f7817901f60404015808e802b019c00140138012001c05f801180362fc2004c0110006004c000801100f6001c00480b1000a30a4001832f0002004403d8007001202c465783271002027c00b80151719005e000807b000e02c401f953314390056000807b000e02c400280f315ce10a403c80a7000a01aa004c08d0022) (q (ReplayFast.packedGroup 1 0x2fe426a833d02a24a4caa88bf717ea01c45b5400180160024001800500360004003800f17ee0c645f2807900fe03145fa8cff1b5a4fec42a8abf16d6) (ReplayFast.packedGroup 0 0x800b0012000c002801b17ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38525 : (runProg 6 (evenMask 217) (s38525,get4 s38525 0) p38525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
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
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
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
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h56 h64 h72 h76 h80 h84 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R Z7563 u64 64),(R u1 Z3 1)⟩,⟨(R u24 Z1096 24),Z5208,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1966,Z5745,Z1966,Z1966⟩,⟨Z2828,Z6656,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z174 72),Z4206,(R (R Z7747 u64 64) u98 98),(R u72 Z174 72)⟩,⟨Z1350,Z5305,Z1350,Z1350⟩,⟨(R u12 Z2249 12),(R Z5990 u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3022,(R Z6832 u28 28),Z3022,Z3022⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4414,(R Z7851 u64 64),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1498 93),Z5512,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2440,Z6210,Z2440,Z2440⟩,⟨(R Z3179 u64 64),Z7029,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4558 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1787 u39 39),Z5622,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6510 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3384,Z7327,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7605,(R u65 Z30 65)⟩,⟨Z1148,(R (R Z5227 u39 39) u103 103),Z1148,Z1148⟩,⟨(R u72 Z2074 72),Z5788,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6692,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u14 Z256 14),Z4246,Z7774,(R u14 Z256 14)⟩,⟨(R Z1385 u28 28),Z5434,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2293 u76 76),Z6024,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3043,Z6853,Z3043,Z3043⟩⟩,⟨⟨Z555,Z4446,Z555,Z555⟩,⟨(R u93 Z1531 93),Z5536,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2478,(R Z6290 u64 64),Z2478,Z2478⟩,⟨(R Z3235 u64 64),(R Z7130 u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z928,Z4599,Z928,Z928⟩,⟨Z1823,Z5652,Z1823,Z1823⟩,⟨(R u113 Z2616 113),(R Z6542 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3488,(R Z7369 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R Z7699 u28 28),(R u65 Z63 65)⟩,⟨(R u24 Z1203 24),Z5249,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 (R Z2183 u98 98) 106),(R (R Z5823 u39 39) u103 103),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R Z2970 u42 42),(R Z6753 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4336,Z7797,(R (R Z322 u8 8) u39 39)⟩,⟨Z1440,Z5458,Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6875,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4492,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1581 93),(R (R Z5563 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6390,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3302,(R Z7166 u64 64),Z3302,Z3302⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4638 u39 39) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1839,(R (R Z5681 u39 39) u103 103),Z1839,Z1839⟩,⟨(R u113 Z2713 113),Z6574,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3563,Z7496,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R (R Z7729 u28 28) u64 64),(R u1 Z104 1)⟩,⟨Z1317,(R (R Z5277 u39 39) u103 103),Z1317,Z1317⟩,⟨Z2219,Z5866,Z2219,Z2219⟩,⟨Z2990,Z6798,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4372,(R Z7822 u64 64),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1477 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6142,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3095,(R Z6994 u98 98),Z3095,Z3095⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4523 u39 39) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1648 80),Z5593,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2527 49),Z6430,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3331,(R Z7249 u98 98),Z3331,Z3331⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4690,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1869,Z5711,Z1869,Z1869⟩,⟨Z2768,Z6612,Z2768,Z2768⟩,⟨Z3620,Z7535,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z7589 u98 98),(R u1 Z18 1)⟩,⟨(R u24 Z1111 24),Z5213,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1974,(R (R Z5753 u39 39) u103 103),Z1974,Z1974⟩,⟨(R (R Z2836 u103 103) u120 120),Z6664,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u84 Z183 84),Z4216,(R Z7751 u98 98),(R u84 Z183 84)⟩,⟨Z1355,Z5312,Z1355,Z1355⟩,⟨(R u12 Z2260 12),Z5998,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3026,(R Z6839 u98 98),Z3026,Z3026⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4422,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1502 29),Z5519,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6226,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3197,(R Z7067 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z905 u20 20),Z4568,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1799,(R (R Z5627 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R Z6520 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3437,(R Z7346 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3771,Z7612,Z35⟩,⟨(R u24 Z1158 24),Z5233,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5794 u39 39) u103 103),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2927 113),(R Z6706 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4251,Z7778,(R Z270 u8 8)⟩,⟨Z1400,Z5441,Z1400,Z1400⟩,⟨(R u45 Z2304 45),Z6034,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3047,Z6858,Z3047,Z3047⟩⟩,⟨⟨(R Z559 u76 76),Z4452,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1553,(R (R Z5543 u39 39) u103 103),Z1553,Z1553⟩,⟨Z2482,(R Z6360 u28 28),Z2482,Z2482⟩,⟨Z3246,Z7138,Z3246,Z3246⟩⟩,⟨⟨Z953,Z4612,Z953,Z953⟩,⟨Z1827,Z5658,Z1827,Z1827⟩,⟨(R Z2652 u20 20),(R Z6550 u98 98),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3495,Z7374,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3857,(R Z7706 u28 28),(R u65 Z69 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5255,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z5829 u39 39) u103 103),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u106 Z2975 106),Z6759,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4340 u39 39) u103 103),Z7801,(R u72 Z328 72)⟩,⟨Z1446,Z5464,Z1446,Z1446⟩,⟨(R u109 Z2328 109),Z6094,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3083,(R Z6880 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4506,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),Z5574,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),(R Z6406 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3312 u120 120),Z7180,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z988,(R (R Z4643 u39 39) u103 103),Z988,Z988⟩,⟨Z1851,(R (R Z5686 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2726 113),Z6582,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3572,(R Z7514 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R Z7734 u98 98),(R u65 Z118 65)⟩,⟨(R Z1329 u28 28),Z5283,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2224,Z5875,Z2224,Z2224⟩,⟨Z2999,Z6803,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4380,Z7827,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1486 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z6154,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3099,Z7002,Z3099,Z3099⟩⟩,⟨⟨Z776,Z4532,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5599,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6442,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,Z7267,Z3339,Z3339⟩⟩,⟨⟨Z1042,Z4702,Z1042,Z1042⟩,⟨(R u109 Z1917 109),Z5720,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z6620,Z2778,Z2778⟩,⟨Z3639,Z7540,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R Z7593 u98 98),(R u65 Z22 65)⟩,⟨Z1139,Z5219,Z1139,Z1139⟩,⟨Z2041,(R (R Z5766 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u56 Z2841 56),(R Z6672 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4222 u39 39) u103 103),(R Z7761 u98 98),(R u1 Z200 1)⟩,⟨Z1359,(R (R Z5423 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u106 Z2270 106),Z6006,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3031,(R Z6843 u98 98),Z3031,Z3031⟩⟩,⟨⟨(R u12 Z518 12),Z4430,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5524 u39 39) u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2469,(R Z6254 u98 98),Z2469,Z2469⟩,⟨Z3206,Z7099,Z3206,Z3206⟩⟩,⟨⟨(R u84 Z920 84),Z4583,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1814 u103 103),Z5638,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6528 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3455,(R Z7351 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R (R Z7688 u28 28) u98 98),(R u1 Z39 1)⟩,⟨Z1167,Z5237,Z1167,Z1167⟩,⟨(R u109 Z2122 109),Z5805,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,Z6723,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z285 72),Z4318,Z7783,(R u72 Z285 72)⟩,⟨Z1404,(R (R Z5446 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2315 109),(R Z6058 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,(R Z6862 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z563 u76 76),Z4466,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1557 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2494 49),Z6370,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3261,Z7148,Z3261,Z3261⟩⟩,⟨⟨(R Z959 u20 20),Z4619,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1831,Z5670,Z1831,Z1831⟩,⟨(R u84 Z2669 84),(R Z6560 u98 98),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3501,(R Z7382 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R Z7713 u28 28),(R u1 Z90 1)⟩,⟨Z1278,(R (R Z5260 u39 39) u103 103),Z1278,Z1278⟩,⟨Z2198,(R (R Z5836 u39 39) u103 103),Z2198,Z2198⟩,⟨(R u106 Z2982 106),(R Z6769 u98 98),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u72 Z334 72),Z4352,Z7806,(R u72 Z334 72)⟩,⟨(R u84 Z1454 84),Z5471,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6106,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3087,Z6951,Z3087,Z3087⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4511,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1595 93),Z5579,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2517 113),Z6414,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3316 u120 120),(R Z7216 u28 28),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4648 u39 39) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1861,Z5697,Z1861,Z1861⟩,⟨(R u56 Z2737 56),Z6594,(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3596,(R (R Z7521 u28 28) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4195,(R Z7739 u98 98),(R u65 Z128 65)⟩,⟨Z1341,(R (R Z5289 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2235,Z5964,Z2235,Z2235⟩,⟨Z3005,Z6810,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z434 65),Z4384,Z7835,(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z5500,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),Z6182,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3104,Z7011,Z3104,Z3104⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4543,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5606,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6494 u28 28) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3353,Z7285,Z3353,Z3353⟩⟩,⟨⟨(R u93 Z1070 93),Z4723,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,(R (R Z5726 u39 39) u103 103),Z1937,Z1937⟩,⟨(R Z2782 u120 120),(R Z6628 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3645,Z7544,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z7599,(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),Z5223,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5777,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6680,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4234,Z7770,(R u65 Z233 65)⟩,⟨(R Z1381 u28 28),Z5430,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2276,Z6016,Z2276,Z2276⟩,⟨Z3037,Z6848,Z3037,Z3037⟩⟩,⟨⟨Z531,(R (R Z4437 u39 39) u103 103),Z531,Z531⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5530,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2473,Z6270,Z2473,Z2473⟩,⟨Z3211,(R Z7123 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z924 84),Z4588,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1819,Z5644,Z1819,Z1819⟩,⟨(R u113 Z2612 113),(R Z6536 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3462,(R Z7356 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R (R Z7693 u28 28) u98 98),(R u1 Z43 1)⟩,⟨(R Z1196 u88 88),Z5242,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2172 106),Z5810,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2957,Z6743,Z2957,Z2957⟩⟩,⟨⟨(R Z298 u78 78),Z4326,Z7789,(R Z298 u78 78)⟩,⟨Z1409,Z5452,Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z6070,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3060,Z6867,Z3060,Z3060⟩⟩,⟨⟨(R u12 Z580 12),Z4472,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1567 29),Z5557,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6380,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3294,Z7156,Z3294,Z3294⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4627 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1835,Z5675,Z1835,Z1835⟩,⟨Z2681,(R (R Z6567 u64 64) u98 98),Z2681,Z2681⟩,⟨Z3517,(R Z7391 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z7723 u28 28),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),Z5271,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨(R u106 Z2986 106),(R Z6778 u64 64),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4366,(R Z7811 u64 64),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1469 29),Z5476,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6130 u98 98),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3091,(R Z6987 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4518,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1639,Z5587,Z1639,Z1639⟩,⟨Z2522,Z6422,Z2522,Z2522⟩,⟨Z3320,(R Z7243 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1030 84),Z4684,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1865 u98 98),Z5705,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u56 Z2749 56),Z6604,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3616,(R (R Z7530 u64 64) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z4200,(R Z7743 u98 98),Z141⟩,⟨Z1346,Z5300,Z1346,Z1346⟩,⟨Z2241,Z5978,Z2241,Z2241⟩,⟨Z3012,Z6815,Z3012,Z3012⟩⟩,⟨⟨Z455,(R (R Z4392 u39 39) u103 103),(R Z7845 u64 64),Z455⟩,⟨(R u93 Z1494 93),Z5507,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),(R Z6194 u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7016,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4550,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5616,Z1735,Z1735⟩,⟨Z2575,(R Z6502 u28 28),Z2575,Z2575⟩,⟨Z3372,(R Z7319 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1083 93),Z4728,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,(R (R Z5731 u39 39) u103 103),Z1946,Z1946⟩,⟨(R Z2786 u120 120),Z6638,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3656,(R Z7551 u64 64),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R Z7581 u28 28),(R u1 Z8 1)⟩,⟨Z1101,Z5209,Z1101,Z1101⟩,⟨(R Z1971 u98 98),Z5750,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2831,Z6658,Z2831,Z2831⟩⟩,⟨⟨(R u84 Z177 84),Z4208,(R Z7748 u98 98),(R u84 Z177 84)⟩,⟨Z1352,Z5306,Z1352,Z1352⟩,⟨(R u12 Z2251 12),(R Z5992 u98 98),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3023,(R Z6834 u28 28),Z3023,Z3023⟩⟩,⟨⟨(R u14 Z476 14),Z4416,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1499 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2456 u64 64),Z6212,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3181 u64 64),(R Z7030 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4559 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),Z5623,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6512 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3385,(R Z7331 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,Z7606,(R u65 Z31 65)⟩,⟨(R u24 Z1149 24),Z5229,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5790 u39 39) u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6694,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u14 Z264 14),Z4247,(R Z7775 u64 64),(R u14 Z264 14)⟩,⟨Z1394,(R (R Z5435 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u45 Z2297 45),(R Z6026 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,(R Z6855 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z556,Z4447,Z556,Z556⟩,⟨(R u93 Z1533 93),Z5537,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2479 80),(R Z6292 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3242,(R Z7131 u98 98),Z3242,Z3242⟩⟩,⟨⟨Z929,Z4600,Z929,Z929⟩,⟨Z1824,Z5654,Z1824,Z1824⟩,⟨(R u113 Z2617 113),(R Z6544 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3489,Z7370,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3850,(R Z7700 u28 28),(R u65 Z64 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5250 u39 39) u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u106 (R Z2184 u98 98) 106),(R (R Z5825 u39 39) u103 103),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R Z2971 u42 42),(R Z6754 u98 98),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4337 u39 39) u103 103),Z7798,(R (R Z323 u8 8) u39 39)⟩,⟨(R u84 Z1441 84),Z5459,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2324 109),Z6086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3079,Z6876,Z3079,Z3079⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4494,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),Z6394,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3303,(R Z7169 u64 64),Z3303,Z3303⟩⟩,⟨⟨Z979,(R (R Z4639 u39 39) u103 103),Z979,Z979⟩,⟨Z1844,(R (R Z5682 u39 39) u103 103),Z1844,Z1844⟩,⟨(R u113 Z2714 113),Z6576,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3564,(R Z7500 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R (R Z7731 u28 28) u64 64),(R u65 Z115 65)⟩,⟨Z1325,Z5279,Z1325,Z1325⟩,⟨Z2220,Z5867,Z2220,Z2220⟩,⟨(R u106 Z2991 106),Z6799,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4373,Z7824,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5483 u39 39) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2363 109),Z6146,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3096,(R Z6995 u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4524 u39 39) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1651 80),Z5595,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2528 49),Z6432,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3333,Z7257,Z3333,Z3333⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4691,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1870 u98 98),Z5716,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2769,Z6614,Z2769,Z2769⟩,⟨Z3632,Z7536,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R Z7590 u98 98),(R u65 Z19 65)⟩,⟨Z1114,(R (R Z5214 u39 39) u103 103),Z1114,Z1114⟩,⟨(R Z1975 u98 98),Z5760,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6666,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4217,(R (R Z7753 u64 64) u98 98),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1356,Z5418,Z1356,Z1356⟩,⟨(R u12 Z2261 12),Z6000,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3028,(R Z6840 u98 98),Z3028,Z3028⟩⟩,⟨⟨Z512,Z4426,Z512,Z512⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5520,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6242,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3198,Z7082,Z3198,Z3198⟩⟩,⟨⟨(R Z906 u20 20),Z4578,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1800,(R (R Z5629 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2590 49),(R Z6522 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3451,(R Z7348 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,Z7625,(R u1 Z36 1)⟩,⟨Z1160,Z5234,Z1160,Z1160⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5795 u39 39) u103 103),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2933 113),(R Z6708 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4252,Z7780,(R u72 Z276 72)⟩,⟨Z1401,Z5442,Z1401,Z1401⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6046,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3048,Z6859,Z3048,Z3048⟩⟩,⟨⟨(R Z560 u76 76),Z4458,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1554 29),Z5545,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R Z6362 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3258,Z7139,Z3258,Z3258⟩⟩,⟨⟨Z954,Z4614,Z954,Z954⟩,⟨Z1828,(R (R Z5664 u39 39) u103 103),Z1828,Z1828⟩,⟨Z2662,(R Z6554 u98 98),Z2662,Z2662⟩,⟨Z3496,(R Z7376 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3860,(R Z7707 u28 28),(R Z87 u98 98)⟩,⟨Z1254,Z5256,Z1254,Z1254⟩,⟨(R u106 (R Z2188 u98 98) 106),(R (R Z5830 u39 39) u103 103),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2976,Z6760,Z2976,Z2976⟩⟩,⟨⟨(R u72 Z329 72),Z4346,(R Z7802 u64 64),(R u72 Z329 72)⟩,⟨(R u84 Z1448 84),(R (R Z5465 u39 39) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2329,Z6096,Z2329,Z2329⟩,⟨Z3084,(R Z6921 u28 28),Z3084,Z3084⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4507,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1592 93),Z5575,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),(R Z6408 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3313,Z7181,Z3313,Z3313⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4644 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1852,Z5693,Z1852,Z1852⟩,⟨Z2731,Z6584,Z2731,Z2731⟩,⟨Z3575,(R Z7515 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R Z7735 u98 98),(R u65 Z125 65)⟩,⟨(R Z1330 u28 28),Z5284,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2225,Z5954,Z2225,Z2225⟩,⟨Z3002,(R Z6805 u64 64),Z3002,Z3002⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4381,Z7828,(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1487 93),Z5496,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z6156,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3100,Z7003,Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4534,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5600 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6444,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3341,(R Z7271 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u29 Z1044 29),Z4704,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),Z5722,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z6622,Z2779,Z2779⟩,⟨Z3641,Z7541,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R (R Z7596 u64 64) u98 98),(R u65 Z23 65)⟩,⟨Z1140,Z5220,Z1140,Z1140⟩,⟨(R u56 Z2042 56),(R (R Z5767 u39 39) u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2843 56),Z6674,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4223 u39 39) u103 103),(R (R Z7762 u64 64) u98 98),(R u65 Z221 65)⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨(R u106 Z2271 106),Z6008,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3032,(R Z6845 u98 98),Z3032,Z3032⟩⟩,⟨⟨(R u12 Z519 12),Z4432,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1507 29),Z5526,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2470 80),(R Z6256 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3207,(R Z7106 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u84 Z921 84),Z4584,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1815,Z5640,Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R (R Z6530 u28 28) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3456,(R (R Z7352 u28 28) u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R (R Z7689 u28 28) u98 98),(R u1 Z40 1)⟩,⟨Z1187,Z5238,Z1187,Z1187⟩,⟨(R u109 Z2128 109),Z5806,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R Z6730 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z286 72),Z4320,Z7785,(R u72 Z286 72)⟩,⟨Z1406,Z5448,Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R Z6062 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,Z6863,Z3052,Z3052⟩⟩,⟨⟨(R u12 Z567 12),Z4467,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1564 29),Z5553,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),Z6372,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3263,Z7150,Z3263,Z3263⟩⟩,⟨⟨(R Z960 u20 20),Z4620,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1832,Z5671,Z1832,Z1832⟩,⟨(R u84 Z2670 84),(R Z6562 u98 98),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3503,(R Z7387 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R Z7714 u28 28),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z5262,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R (R Z5837 u39 39) u103 103),Z2199,Z2199⟩,⟨Z2983,Z6770,Z2983,Z2983⟩⟩,⟨⟨Z343,Z4358,(R Z7807 u64 64),Z343⟩,⟨(R u84 Z1457 84),Z5472,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2337 45),Z6114,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3088,(R Z6958 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z724,Z4512,Z724,Z724⟩,⟨Z1606,Z5580,Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z6416,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3317,Z7222,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1024 84),Z4676,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1862,Z5699,Z1862,Z1862⟩,⟨Z2743,(R Z6598 u64 64),Z2743,Z2743⟩,⟨Z3613,(R Z7522 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4196,(R (R Z7740 u64 64) u98 98),(R u65 Z129 65)⟩,⟨Z1343,(R (R Z5290 u39 39) u103 103),Z1343,Z1343⟩,⟨Z2236,Z5966,Z2236,Z2236⟩,⟨Z3006,Z6811,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z440 65),Z4386,(R Z7836 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1491 93),Z5501,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R Z6190 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7012,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z830,Z4546,Z830,Z830⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5607,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6496 u28 28) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3355,Z7307,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z1076 93),Z4724,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,(R (R Z5727 u39 39) u103 103),Z1940,Z1940⟩,⟨(R Z2783 u120 120),Z6630,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3649,(R Z7545 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,Z7600,(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),Z5224,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2067,Z5778,Z2067,Z2067⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6682,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4242,Z7771,(R u65 Z239 65)⟩,⟨(R Z1382 u28 28),Z5431,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2279 106),Z6018,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3038,Z6849,Z3038,Z3038⟩⟩,⟨⟨Z550,(R (R Z4438 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1527 93),Z5531,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2474 80),Z6272,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3232 u64 64),(R (R Z7127 u28 28) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4590 u39 39) u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1820,Z5645,Z1820,Z1820⟩,⟨(R u113 Z2613 113),(R Z6538 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3463,(R (R Z7361 u64 64) u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R (R (R Z7696 u28 28) u64 64) u98 98),(R u1 Z44 1)⟩,⟨(R Z1197 u88 88),Z5244,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2174 106),Z5814,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2959,Z6746,Z2959,Z2959⟩⟩,⟨⟨Z300,Z4328,(R Z7790 u64 64),Z300⟩,⟨Z1410,Z5453,Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6074,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3066,(R Z6868 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4479,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1568 29),Z5558,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z6382,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3296,(R Z7157 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4628 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1836,Z5677,Z1836,Z1836⟩,⟨(R u49 Z2682 49),(R (R Z6568 u64 64) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3522,(R Z7394 u64 64),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R Z7724 u28 28),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),Z5274,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2214,Z5860,Z2214,Z2214⟩,⟨Z2987,Z6793,Z2987,Z2987⟩⟩,⟨⟨(R u72 Z383 72),Z4367,(R Z7814 u64 64),(R u72 Z383 72)⟩,⟨(R u29 Z1472 29),Z5478,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),(R Z6132 u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3092,(R (R Z6991 u28 28) u64 64),Z3092,Z3092⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4519,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u80 Z1642 80),Z5589,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2524 49),Z6424,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R Z7244 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u84 Z1031 84),Z4686,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1866 u98 98),Z5706,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u56 Z2750 56),Z6606,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3617,Z7531,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4202,(R Z7744 u98 98),(R u12 Z150 12)⟩,⟨Z1347,Z5301,Z1347,Z1347⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨Z3016,(R (R Z6829 u28 28) u98 98),Z3016,Z3016⟩⟩,⟨⟨Z459,Z4398,Z7846,Z459⟩,⟨(R u93 Z1495 93),Z5508,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),(R Z6196 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7021 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4551,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1736 u42 42),(R (R Z5617 u39 39) u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2576 49),(R Z6504 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3373,(R Z7321 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1088 93),Z4730,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1948,Z5740,Z1948,Z1948⟩,⟨Z2787,(R Z6650 u64 64),Z2787,Z2787⟩,⟨Z3672,Z7558,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R (R Z7587 u28 28) u64 64),(R u1 Z11 1)⟩,⟨(R u24 Z1107 24),Z5210,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1972 u98 98),Z5751,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6660,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4210,(R Z7749 u98 98),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1353,Z5310,Z1353,Z1353⟩,⟨(R u12 Z2252 12),Z5994,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3024,(R Z6835 u28 28),Z3024,Z3024⟩⟩,⟨⟨(R u106 Z495 106),Z4418,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1500,Z5515,Z1500,Z1500⟩,⟨(R Z2457 u16 16),Z6214,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3182 u64 64),(R Z7042 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z883,(R (R Z4560 u39 39) u103 103),Z883,Z883⟩,⟨Z1789,Z5624,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6514 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3433,(R Z7344 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,Z7608,(R u65 Z32 65)⟩,⟨(R u24 Z1154 24),Z5230,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2083,(R (R Z5791 u39 39) u103 103),Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z6696,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z265 14),Z4248,Z7776,(R u14 Z265 14)⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R Z6028 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,Z6856,Z3045,Z3045⟩⟩,⟨⟨Z557,Z4449,Z557,Z557⟩,⟨(R u93 Z1535 93),Z5540,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2480 80),Z6350,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3243,(R (R Z7136 u64 64) u98 98),Z3243,Z3243⟩⟩,⟨⟨Z934,Z4602,Z934,Z934⟩,⟨Z1825,(R (R Z5655 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2628,(R Z6546 u98 98),Z2628,Z2628⟩,⟨Z3491,Z7371,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R (R Z7704 u28 28) u64 64),(R u65 Z66 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5252,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u106 Z2185 106),(R (R Z5826 u39 39) u103 103),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2972 u42 42),Z6755,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4338 u39 39) u103 103),Z7799,(R (R Z324 u8 8) u39 39)⟩,⟨Z1443,Z5461,Z1443,Z1443⟩,⟨(R u109 Z2325 109),Z6088,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3080,(R Z6877 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4502,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),(R Z6398 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3306,(R Z7172 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z980,(R (R Z4640 u39 39) u103 103),Z980,Z980⟩,⟨Z1849,(R (R Z5684 u39 39) u103 103),Z1849,Z1849⟩,⟨(R u113 Z2719 113),Z6578,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3566,(R (R Z7512 u28 28) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R (R Z7732 u28 28) u64 64),(R u65 Z116 65)⟩,⟨Z1327,Z5280,Z1327,Z1327⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨(R u106 Z2992 106),Z6801,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u72 Z392 72),Z4374,Z7825,(R u72 Z392 72)⟩,⟨(R u93 Z1484 93),(R (R Z5485 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z6148,Z2382,Z2382⟩,⟨Z3097,(R (R Z7000 u64 64) u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u80 Z759 80),Z4530,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1654 u88 88),Z5596,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),Z6434,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3335,Z7265,Z3335,Z3335⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z4692,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5717 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z6616,Z2770,Z2770⟩,⟨Z3633,(R Z7538 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7591 u98 98),(R u65 Z20 65)⟩,⟨Z1128,Z5216,Z1128,Z1128⟩,⟨(R Z1976 u98 98),(R (R Z5763 u39 39) u103 103),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6668,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z194,Z4219,(R Z7755 u98 98),Z194⟩,⟨Z1357,Z5419,Z1357,Z1357⟩,⟨(R u12 Z2262 12),Z6002,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3029,(R Z6841 u98 98),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z513 12),Z4427,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1504 29),Z5522,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6250 u28 28),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3200,Z7087,Z3200,Z3200⟩⟩,⟨⟨(R Z907 u20 20),Z4580,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1812 u103 103),(R (R Z5630 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6524 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3452,(R Z7349 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R Z7629 u64 64),(R u1 Z37 1)⟩,⟨Z1161,Z5235,Z1161,Z1161⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5802,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2934 113),(R Z6712 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4314,(R Z7781 u64 64),(R u72 Z277 72)⟩,⟨Z1402,Z5443,Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z6048,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3049,Z6860,Z3049,Z3049⟩⟩,⟨⟨(R Z561 u76 76),Z4462,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1555 29),Z5548,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3259,Z7145,Z3259,Z3259⟩⟩,⟨⟨(R Z957 u20 20),Z4616,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1829,Z5666,Z1829,Z1829⟩,⟨(R u84 Z2663 84),(R Z6556 u98 98),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3498,Z7378,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7708 u28 28),Z88⟩,⟨(R u29 Z1255 29),Z5257,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R (R Z5831 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u106 Z2978 106),Z6766,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u72 Z331 72),Z4349,Z7803,(R u72 Z331 72)⟩,⟨(R u84 Z1450 84),Z5467,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2331 45),(R Z6100 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3085,(R Z6931 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4508,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),Z5576,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),(R Z6410 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3314 u120 120),(R Z7204 u28 28),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4646 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1853,Z5695,Z1853,Z1853⟩,⟨Z2734,Z6586,Z2734,Z2734⟩,⟨Z3589,(R Z7517 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3963,(R Z7736 u98 98),(R u65 Z126 65)⟩,⟨Z1335,(R (R Z5286 u39 39) u103 103),Z1335,Z1335⟩,⟨Z2230,Z5958,Z2230,Z2230⟩,⟨Z3003,(R Z6808 u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z408 1),Z4382,(R Z7832 u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),Z5497,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),Z6162,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3101,Z7009,Z3101,Z3101⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4536,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5603,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6446 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,Z7273,Z3351,Z3351⟩⟩,⟨⟨(R u29 Z1056 29),Z4706,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨Z2780,Z6624,Z2780,Z2780⟩,⟨Z3642,Z7542,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7597,(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),Z5221,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2044 56),Z5774,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6676,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4224 u39 39) u103 103),(R (R Z7765 u64 64) u98 98),(R u65 Z226 65)⟩,⟨Z1376,Z5428,Z1376,Z1376⟩,⟨Z2273,Z6010,Z2273,Z2273⟩,⟨Z3034,(R Z6846 u98 98),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z522 12),Z4435,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5527,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u80 Z2471 80),Z6258,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3208,(R Z7120 u28 28),Z3208,Z3208⟩⟩,⟨⟨(R u84 Z922 84),Z4586,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1817 u103 103),Z5641,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6532 u28 28) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3458,(R Z7353 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R (R Z7690 u28 28) u98 98),(R u1 Z41 1)⟩,⟨Z1193,(R (R Z5239 u39 39) u103 103),Z1193,Z1193⟩,⟨(R u106 Z2165 106),Z5808,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2947,Z6734,Z2947,Z2947⟩⟩,⟨⟨(R u72 Z289 72),Z4322,(R Z7786 u64 64),(R u72 Z289 72)⟩,⟨Z1407,Z5449,Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z6066,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3054,Z6864,Z3054,Z3054⟩⟩,⟨⟨(R u12 Z569 12),Z4468,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1565 29),Z5554,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z6374,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3291,(R Z7151 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z962,(R (R Z4625 u39 39) u103 103),Z962,Z962⟩,⟨Z1833,(R (R Z5672 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u84 Z2674 84),(R Z6564 u98 98),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3505,Z7389,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R (R Z7717 u28 28) u64 64),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),Z5266,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z5854,Z2209,Z2209⟩,⟨(R u106 Z2984 106),Z6771,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R Z352 u103 103),Z4362,Z7808,(R Z352 u103 103)⟩,⟨(R Z1462 u76 76),(R (R Z5473 u39 39) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6118,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3089,(R (R Z6982 u28 28) u98 98),Z3089,Z3089⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4516,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5585,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),Z6418,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3318,(R Z7240 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1025 84),Z4682,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1863,Z5700,Z1863,Z1863⟩,⟨(R u56 Z2745 56),(R Z6600 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3614,(R Z7523 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4198,(R Z7741 u98 98),(R u65 Z130 65)⟩,⟨Z1344,(R (R Z5291 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2237,Z5968,Z2237,Z2237⟩,⟨Z3009,Z6813,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z441 65),Z4388,(R Z7839 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),Z5502,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),(R Z6191 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7014,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4547,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1733 u42 42),(R (R Z5609 u39 39) u103 103),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2555 113),(R Z6498 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z7309 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1077 93),Z4726,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R (R Z5729 u39 39) u103 103),Z1943,Z1943⟩,⟨(R Z2784 u120 120),Z6632,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3651,Z7547,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,Z7601,(R u65 Z28 65)⟩,⟨Z1146,Z5225,Z1146,Z1146⟩,⟨(R u72 Z2069 72),Z5780,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6684,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z244,Z4243,Z7772,Z244⟩,⟨(R Z1383 u28 28),Z5432,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2280 106),Z6020,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3041,Z6850,Z3041,Z3041⟩⟩,⟨⟨Z551,(R (R Z4439 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1528 93),Z5533,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2476 80),Z6274,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3233 u64 64),(R Z7128 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z926,(R (R Z4591 u39 39) u103 103),Z926,Z926⟩,⟨Z1821,Z5646,Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R Z6539 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3465,Z7362,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R Z7697 u28 28),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),Z5245,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2175 106),Z5815,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2967 u42 42),Z6750,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z314,Z4332,Z7791,Z314⟩,⟨Z1411,Z5455,Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6078,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6873 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4481 u39 39) u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1569 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),Z6384,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3297,(R Z7162 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4631 u39 39) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,Z5678,Z1837,Z1837⟩,⟨(R u49 Z2694 49),Z6570,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3547,(R Z7397 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R Z7725 u28 28),(R u1 Z102 1)⟩,⟨Z1304,Z5275,Z1304,Z1304⟩,⟨Z2217,Z5861,Z2217,Z2217⟩,⟨(R u106 Z2988 106),(R Z6795 u28 28),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4368,(R Z7816 u64 64),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1473 29),Z5479,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z6134,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3093,(R Z6992 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u80 Z755 80),Z4520,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1644 80),(R (R Z5590 u39 39) u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2525 49),Z6426,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3325,(R (R Z7247 u28 28) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1035 84),Z4687,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1867 u98 98),Z5707,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2752,Z6608,Z2752,Z2752⟩,⟨Z3618,Z7532,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4203,(R Z7745 u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z1348,Z5302,Z1348,Z1348⟩,⟨Z2247,(R Z5986 u28 28),Z2247,Z2247⟩,⟨Z3018,(R Z6830 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4402,(R Z7848 u64 64),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1496 93),Z5509,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2433 u103 103),Z6202,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7026 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4552,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1737 u42 42),Z5619,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2577 49),(R Z6506 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3375,Z7323,Z3375,Z3375⟩⟩,⟨⟨Z1091,Z4731,Z1091,Z1091⟩,⟨Z1953,Z5741,Z1953,Z1953⟩,⟨(R u56 Z2796 56),(R Z6652 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3675,Z7559,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3716,(R Z7588 u98 98),(R u1 Z14 1)⟩,⟨(R u24 Z1108 24),Z5212,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1973 u98 98),Z5752,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2835 u120 120),Z6662,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z180 72),Z4215,(R Z7750 u98 98),(R u72 Z180 72)⟩,⟨Z1354,Z5311,Z1354,Z1354⟩,⟨Z2259,Z5996,Z2259,Z2259⟩,⟨Z3025,(R (R Z6838 u28 28) u64 64),Z3025,Z3025⟩⟩,⟨⟨(R u106 Z505 106),Z4420,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1501 29),Z5516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6218,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3195,(R Z7057 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R Z904 u20 20),Z4567,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1791 u39 39),(R (R Z5626 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),(R Z6518 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3434,(R Z7345 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R Z7611 u64 64),(R u65 Z34 65)⟩,⟨(R u24 Z1155 24),Z5232,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2095 45),(R (R Z5793 u39 39) u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2921 113),(R Z6700 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4250,Z7777,(R u14 Z267 14)⟩,⟨Z1396,Z5438,Z1396,Z1396⟩,⟨(R u45 Z2303 45),Z6030,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3046,Z6857,Z3046,Z3046⟩⟩,⟨⟨Z558,Z4450,Z558,Z558⟩,⟨(R Z1552 u78 78),Z5542,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2481 80),(R Z6358 u28 28),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3245,Z7137,Z3245,Z3245⟩⟩,⟨⟨Z936,Z4604,Z936,Z936⟩,⟨Z1826,Z5657,Z1826,Z1826⟩,⟨(R u56 Z2645 56),(R Z6548 u98 98),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3493,Z7372,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3855,(R Z7705 u28 28),(R u65 Z67 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5253,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R (R Z5827 u39 39) u103 103),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2973,Z6756,Z2973,Z2973⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4339 u39 39) u103 103),Z7800,(R (R Z325 u8 8) u39 39)⟩,⟨(R u84 Z1444 84),Z5463,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2326 109),Z6092,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3082,Z6878,Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4504,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5572,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R Z6400 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3311 u120 120),(R Z7177 u28 28),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z982,(R (R Z4642 u39 39) u103 103),Z982,Z982⟩,⟨Z1850,(R (R Z5685 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z6580,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3569,(R Z7513 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R Z7733 u98 98),(R u65 Z117 65)⟩,⟨(R Z1328 u28 28),Z5282,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2223,Z5872,Z2223,Z2223⟩,⟨Z2994,Z6802,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4378,(R Z7826 u64 64),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1485 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6150,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3098,Z7001,Z3098,Z3098⟩⟩,⟨⟨(R u80 Z760 80),Z4531,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5597,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6440,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,Z7266,Z3337,Z3337⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z4700,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u109 Z1906 109),Z5719,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,Z6618,Z2777,Z2777⟩,⟨Z3635,Z7539,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z7592 u98 98),(R u65 Z21 65)⟩,⟨Z1131,Z5217,Z1131,Z1131⟩,⟨Z2030,(R (R Z5765 u39 39) u103 103),Z2030,Z2030⟩,⟨(R Z2839 u103 103),(R Z6670 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),Z4220,(R (R Z7758 u64 64) u98 98),(R u1 Z195 1)⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨(R u106 Z2269 106),Z6004,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3030,(R Z6842 u98 98),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z517 12),Z4428,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1505 29),Z5523,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2468 80),(R Z6252 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3205,(R Z7094 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z908,Z4582,Z908,Z908⟩,⟨(R Z1813 u103 103),(R (R Z5631 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2600,(R Z6526 u28 28),Z2600,Z2600⟩,⟨Z3454,(R Z7350 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,Z7630,(R u1 Z38 1)⟩,⟨Z1164,Z5236,Z1164,Z1164⟩,⟨(R u109 Z2121 109),Z5804,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R Z6721 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z283,Z4316,Z7782,Z283⟩,⟨Z1403,Z5445,Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z6050,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3050,Z6861,Z3050,Z3050⟩⟩,⟨⟨(R Z562 u76 76),Z4463,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1556 29),Z5550,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),Z6368,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3260,Z7146,Z3260,Z3260⟩⟩,⟨⟨(R Z958 u20 20),Z4618,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1830,Z5669,Z1830,Z1830⟩,⟨(R u84 Z2664 84),(R Z6558 u98 98),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3500,Z7379,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R (R Z7711 u28 28) u64 64),(R u1 Z89 1)⟩,⟨(R u29 Z1267 29),Z5259,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2197,(R (R Z5835 u39 39) u103 103),Z2197,Z2197⟩,⟨Z2979,(R Z6768 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u72 Z332 72),Z4350,Z7804,(R u72 Z332 72)⟩,⟨Z1452,Z5470,Z1452,Z1452⟩,⟨(R u45 Z2332 45),Z6102,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3086,(R Z6948 u28 28),Z3086,Z3086⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4510,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),Z5578,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),(R Z6412 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3315 u120 120),Z7207,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4647 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1854,Z5696,Z1854,Z1854⟩,⟨(R u56 Z2736 56),Z6590,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3591,(R Z7520 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4194,(R Z7738 u98 98),(R u65 Z127 65)⟩,⟨Z1336,(R (R Z5287 u39 39) u103 103),Z1336,Z1336⟩,⟨Z2231,Z5960,Z2231,Z2231⟩,⟨Z3004,Z6809,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z414 1),Z4383,Z7833,(R u1 Z414 1)⟩,⟨(R u93 Z1489 93),Z5498,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z6178,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3102,Z7010,Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4542,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5605,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6448 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,(R Z7277 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z1065,Z4722,Z1065,Z1065⟩,⟨Z1936,Z5724,Z1936,Z1936⟩,⟨(R Z2781 u120 120),(R Z6626 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3644,Z7543,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,Z7598,(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),Z5222,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 Z2047 56),Z5776,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2846 56),Z6678,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4232,Z7769,(R u65 Z227 65)⟩,⟨Z1380,Z5429,Z1380,Z1380⟩,⟨Z2274,Z6014,Z2274,Z2274⟩,⟨Z3035,(R (R Z6847 u64 64) u98 98),Z3035,Z3035⟩⟩,⟨⟨Z524,Z4436,Z524,Z524⟩,⟨(R u29 Z1509 29),Z5529,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2472,Z6262,Z2472,Z2472⟩,⟨Z3209,(R Z7121 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z923 84),Z4587,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1818,Z5642,Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R Z6534 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3460,(R Z7354 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R (R Z7692 u28 28) u98 98),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),Z5241,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2166 106),Z5809,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2953,(R Z6738 u98 98),Z2953,Z2953⟩⟩,⟨⟨Z292,Z4323,Z7787,Z292⟩,⟨Z1408,Z5451,Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6068,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3055,Z6866,Z3055,Z3055⟩⟩,⟨⟨(R u12 Z574 12),Z4470,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1566 29),Z5556,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2502 49),Z6378,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3293,Z7152,Z3293,Z3293⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4626 u39 39) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,Z5674,Z1834,Z1834⟩,⟨(R Z2675 u120 120),(R (R Z6566 u64 64) u98 98),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3506,Z7390,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R Z7719 u28 28),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,Z5855,Z2211,Z2211⟩,⟨Z2985,Z6774,Z2985,Z2985⟩⟩,⟨⟨(R u72 Z380 72),Z4364,Z7810,(R u72 Z380 72)⟩,⟨(R u29 Z1468 29),Z5475,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6128 u28 28),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3090,(R Z6984 u28 28),Z3090,Z3090⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4517,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u80 Z1638 80),Z5586,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2521 113),Z6420,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3319,(R Z7241 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1029 84),Z4683,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1864,Z5701,Z1864,Z1864⟩,⟨(R u56 Z2748 56),Z6602,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3615,(R Z7524 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z139,Z4199,(R Z7742 u98 98),Z139⟩,⟨Z1345,Z5298,Z1345,Z1345⟩,⟨Z2238,Z5974,Z2238,Z2238⟩,⟨Z3011,Z6814,Z3011,Z3011⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4390 u39 39) u103 103),Z7844,(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),Z5506,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R Z6192 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7015 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4548,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1734 u42 42),Z5611,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2557 113),(R Z6500 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3359,Z7312,Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1082 93),Z4727,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,(R (R Z5730 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2785,Z6634,Z2785,Z2785⟩,⟨Z3654,Z7548,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7604 u64 64),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),Z5226,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2071 72),Z5787,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6688 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z247,Z4244,Z7773,Z247⟩,⟨(R Z1384 u28 28),Z5433,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u106 Z2282 106),Z6022,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3042,Z6851,Z3042,Z3042⟩⟩,⟨⟨Z554,(R (R Z4440 u39 39) u103 103),Z554,Z554⟩,⟨(R u93 Z1530 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2477 80),Z6278,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3234 u64 64),(R Z7129 u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z927,(R (R Z4592 u39 39) u103 103),Z927,Z927⟩,⟨Z1822,Z5650,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R Z6540 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3467,Z7364,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R Z7698 u28 28),(R u65 Z62 65)⟩,⟨(R Z1199 u88 88),Z5246,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2178 106),Z5816,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2969 u42 42),Z6751,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R Z321 u8 8),Z4334,Z7792,(R Z321 u8 8)⟩,⟨Z1412,(R (R Z5456 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6874,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4483 u39 39) u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1580 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6386,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3300,Z7165,Z3300,Z3300⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4632 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1838,Z5679,Z1838,Z1838⟩,⟨(R u113 Z2708 113),Z6572,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3559,Z7493,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R (R Z7726 u28 28) u64 64),(R u1 Z103 1)⟩,⟨Z1307,Z5276,Z1307,Z1307⟩,⟨Z2218,Z5862,Z2218,Z2218⟩,⟨(R u106 Z2989 106),Z6797,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z386 72),Z4370,Z7819,(R u72 Z386 72)⟩,⟨(R u29 Z1476 29),Z5480,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6138,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3094,(R Z6993 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4522 u39 39) u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1645,Z5592,Z1645,Z1645⟩,⟨(R u49 Z2526 49),Z6428,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,(R Z7248 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4688,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1868 u98 98),(R (R Z5709 u39 39) u103 103),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2754,Z6610,Z2754,Z2754⟩,⟨Z3619,Z7533,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z4204,(R Z7746 u98 98),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1349,Z5304,Z1349,Z1349⟩,⟨Z2248,(R Z5988 u28 28),Z2248,Z2248⟩,⟨Z3020,(R Z6831 u28 28),Z3020,Z3020⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4410,Z7849,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1497 93),Z5510,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6206,Z2435,Z2435⟩,⟨Z3158,Z7028,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4555,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z6508 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3382,Z7324,Z3382,Z3382⟩⟩,⟨⟨Z1095,Z4732,Z1095,Z1095⟩,⟨Z1960,Z5742,Z1960,Z1960⟩,⟨Z2802,Z6654,Z2802,Z2802⟩,⟨Z3677,(R Z7560 u64 64),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38525 ok38525)
