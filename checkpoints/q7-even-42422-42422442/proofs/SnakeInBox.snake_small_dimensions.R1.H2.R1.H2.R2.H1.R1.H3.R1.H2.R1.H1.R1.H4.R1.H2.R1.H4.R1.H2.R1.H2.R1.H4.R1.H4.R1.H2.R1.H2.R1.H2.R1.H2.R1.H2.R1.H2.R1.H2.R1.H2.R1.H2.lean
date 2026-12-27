import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s25449 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 8264925054926368129048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 90169483231246) (lf 1581121) (lf 1581121)) (lf 7047274535)) (node (node (lf 40133852274697) (lf 711647910458277904) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 7084333445201925619756) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 13289062470) (lf 57729796874249) (lf 57729796874249)) (lf 16175194343)) (node (node (lf 1187857) (lf 1008898681950724136) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 1269883) (lf 106114751733905) (lf 106114751733905)) (node (lf 16174948553) (lf 129754721550444) (lf 16174948553) (lf 16174948553)) (lf 7986913385)) (node (node (lf 7895918115861830975622) (lf 1080987063388209219) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 972885279906660420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1007709) (lf 3408145))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 8264898036627138740254) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 12349243412) (lf 565315) (lf 565315)) (lf 1908841)) (node (node (lf 7379454317793297612932) (lf 1008895936393117712) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577765) (lf 8265105209906579554348) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 118760544075846) (lf 128107668906181) (lf 128107668906181)) (lf 1657386792662171752)) (node (node (lf 792713258540826760) (lf 819750800632234030) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8929043885775664726162) (lf 1044920335231418382) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14161584277) (lf 8560262135479863541828) (lf 14161584277) (lf 14161584277)) (lf 17181868220)) (node (node (lf 119307280507017) (lf 7084306408210998558736) (lf 119307280507017) (lf 119307280507017)) (node (lf 499755) (lf 1044953871208480856) (lf 499755) (lf 499755)) (lf 1585320401457315920) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 8855247890182446678046) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490495621) (lf 7231862349700968775702) (lf 13490495621) (lf 13490495621)) (lf 1925227)) (node (node (lf 9887652990688889487364) (lf 1008889885857701912) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328842320922066958) (lf 8855337970971087274030) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15906414733) (lf 17181868148) (lf 15906414733) (lf 15906414733)) (lf 141303419314353)) (node (node (lf 10268876947) (lf 1008905279020490804) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025301) (lf 13959913552) (lf 134702591025301) (lf 134702591025301)) (lf 103366625961301253300994070) (lf 17248952513)) (node (node (lf 156136825651212) (lf 8264952072126085890064) (lf 156136825651212) (lf 156136825651212)) (node (lf 1400987) (lf 127552476479496) (lf 1400987) (lf 1400987)) (lf 1925351) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3195253) (lf 2617434119) (lf 2617434119)) (node (lf 128105521225897) (lf 8264916056523206393896) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259987013) (lf 114360350015526) (lf 57729259987013) (lf 57729259987013)) (lf 1974509)) (node (node (lf 87420906365067) (lf 963877533244899358) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651726) (lf 8265006136212335362102) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192777) (lf 891813892295540772) (lf 62128917192777) (lf 62128917192777)) (lf 7852564533)) (node (node (lf 84022336846697872777953286) (lf 1008911880586788928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 1044925281758674980) (lf 101717107957927) (lf 101717107957927)) (lf 6510288983) (lf 3514795)) (node (node (lf 1351843) (lf 8855446040869469945872) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 81373255860236) (lf 4362592311) (lf 4362592311)) (lf 7852564549) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 7084369463003828371480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 108861181181966) (lf 175926223028284) (lf 175926223028284)) (lf 7986798631)) (node (node (lf 79791760605869319544422404) (lf 783715955024183312) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 7084360466799689891884) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 15839199340) (lf 119310502125765) (lf 119310502125765)) (lf 1958123)) (node (node (lf 44531361882121) (lf 810742501865848876) (lf 44531361882121) (lf 44531361882121)) (node (lf 8855234388183685070992) (lf 101165472743432) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709085524113) (lf 1071964475802632260) (lf 123709085524113) (lf 123709085524113)) (lf 1693418338862825560)) (node (node (lf 7896026205551422750854) (lf 7084234350616960499728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719529) (lf 140750642700356) (lf 106115288719529) (lf 106115288719529)) (lf 1728667) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 7895981169550786134046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1614019) (lf 91269531746326) (lf 1614019) (lf 1614019)) (lf 62129454227529)) (node (node (lf 1006739467) (lf 734173610880778264) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 7084360467899201519662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013001) (lf 118761215164496) (lf 119311039013001) (lf 119311039013001)) (lf 132507192107241)) (node (node (lf 1543675923) (lf 900827139535339566) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412501) (lf 101165137092630) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443449493) (lf 9002947965552190685254) (lf 16443449493) (lf 16443449493)) (lf 17249001663)) (node (node (lf 119309428007049) (lf 7084324422609508073488) (lf 119309428007049) (lf 119309428007049)) (node (lf 1007679) (lf 1108004263844298840) (lf 1007679) (lf 1007679)) (lf 17181712600) (lf 3359007))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824393) (lf 8264961087021922041886) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027664485213765386246) (lf 107763145932836) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16040943787)) (node (node (lf 11611021453) (lf 878296495940796446) (lf 11611021453) (lf 11611021453)) (node (lf 97318524510351) (lf 7084369478396991160372) (lf 97318524510351) (lf 97318524510351)) (node (lf 15839297676) (lf 7969741127546529169444) (lf 15839297676) (lf 15839297676)) (lf 8892402629997261095088)) (node (node (lf 12147957909) (lf 864791188510081078) (lf 12147957909) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 15570264168) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 119311441748119) (lf 17248821441)) (node (node (lf 1288081172555022350) (lf 7896026197850478526480) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362575917) (lf 7674728314962298044424) (lf 4362575917) (lf 4362575917)) (lf 1990891) (lf 3375401))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 8264952085320225423400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453641) (lf 1507504) (lf 44535120453641) (lf 44535120453641)) (lf 15906676909)) (node (node (lf 9731956871) (lf 1008913529518686238) (lf 9731956871) (lf 9731956871)) (node (lf 106114751783085) (lf 8855401025763917086774) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513271053890756680) (lf 1098979475154960420) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2007269)) (node (node (lf 100615582834835) (lf 1080969471201927232) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505339063) (lf 1044926383417786406) (lf 135802505339063) (lf 135802505339063)) (lf 5973401625) (lf 3211529)) (node (node (lf 1351717) (lf 7084261376612771282968) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 12349177868) (lf 4228309023) (lf 4228309023)) (lf 15906709733) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 7896071238244798824472) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197744817) (lf 792723703900438542) (lf 141300197744817) (lf 141300197744817)) (lf 15638257863)) (node (node (lf 92919001325701) (lf 864780748316999696) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532865973856059404) (lf 7379517379178834346028) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 2097336) (lf 128107132035271) (lf 128107132035271)) (lf 16040911023)) (node (node (lf 1225023080250834952) (lf 878307491996762156) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1466419) (lf 10403020812) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 1108019661100728436) (lf 1990867) (lf 1990867)) (lf 206715971502168)) (node (node (lf 48929945346057) (lf 8855121781696298680336) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703129) (lf 1044943975603830854) (lf 106115288703129) (lf 106115288703129)) (lf 6510338079) (lf 3162391))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 6715398556030482104350) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1459221259681833026) (lf 108861718052886) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 108807456308923179341512744)) (node (node (lf 11476770955) (lf 864780748853870616) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 7084369475098456277038) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7969930299079227113608) (lf 135254426697816) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192074417)) (node (node (lf 7748434236364146507923) (lf 1008913530592428078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950764785684) (lf 1441947) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134154513055892) (lf 9003074066341757288518) (lf 134154513055892) (lf 134154513055892)) (lf 140753999085758)) (node (node (lf 7969822186296669536392) (lf 6641611572038928285712) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548467) (lf 140753863925876) (lf 1548467) (lf 1548467)) (lf 942183) (lf 3522847))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 8265006123018195828766) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430052551) (lf 127554355527716) (lf 14430052551) (lf 14430052551)) (lf 1639371844329750628)) (node (node (lf 17043571204107) (lf 864780749256523806) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015240155279) (lf 7896071253637961613364) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730767) (lf 882802294994272292) (lf 16040730767) (lf 16040730767)) (lf 7852679219)) (node (node (lf 17044108140563) (lf 1008913531129298998) (lf 17044108140563) (lf 17044108140563)) (node (lf 30239992635415) (lf 16375570548) (lf 30239992635415) (lf 30239992635415)) (lf 135804116164807) (lf 3219847)) (node (node (lf 855771350710796430) (lf 7896071233846752313360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499757) (lf 7674737322161552801800) (lf 499757) (lf 499757)) (lf 8929278100447367282850) (lf 3391789))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 8264961092519480180776) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 14496956504) (lf 48933703852101) (lf 48933703852101)) (lf 62129856929839)) (node (node (lf 96217938911371) (lf 783718705078321192) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524493969) (lf 8855337980866691924032) (lf 97318524493969) (lf 97318524493969)) (node (lf 1712329) (lf 9076680879959936892964) (lf 1712329) (lf 1712329)) (lf 7986896983)) (node (node (lf 118208171548823) (lf 1008916274136809539) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418983) (lf 135251742384246) (lf 135801968418983) (lf 135801968418983)) (lf 15101272279) (lf 3391755)) (node (node (lf 88255274378863047984037892) (lf 6420241640352802766872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 118756651761676) (lf 12953575583) (lf 12953575583)) (lf 16443613413) (lf 3506491)))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 8265042148516679974936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197695665) (lf 9076536752677232869390) (lf 141300197695665) (lf 141300197695665)) (lf 16040911015)) (node (node (lf 110512261243017) (lf 900827137522073616) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577771) (lf 8855301941074556616748) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 127556503011396) (lf 128106595147913) (lf 128106595147913)) (lf 62129856946257)) (node (node (lf 114910844559503) (lf 1008900880973979692) (lf 114910844559503) (lf 114910844559503)) (node (lf 12148170899) (lf 1044920335097200652) (lf 12148170899) (lf 12148170899)) (node (lf 14564352197) (lf 9002902928456405270596) (lf 14564352197) (lf 14564352197)) (lf 17248985277)) (node (node (lf 1261056275853246472) (lf 7895918111459421437968) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 864792845495992472) (lf 1107994368239648838) (lf 864792845495992472) (lf 864792845495992472)) (lf 12986944728738600517712) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 8855220868584682405918) (lf 57727112241161) (lf 57727112241161)) (node (lf 1459221259480481796) (lf 135249997512726) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8855486620552901755048)) (node (node (lf 1140957195) (lf 900827138058944536) (lf 1140957195) (lf 1140957195)) (node (lf 61027123585063) (lf 8265006131814288850990) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443753096) (lf 17181802604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057856689)) (node (node (lf 3556974613) (lf 864790088998453300) (lf 3556974613) (lf 3556974613)) (node (lf 103916265447589) (lf 13154607172) (lf 103916265447589) (lf 103916265447589)) (lf 48934106488855) (lf 2105585)) (node (node (lf 1269899) (lf 8264925050528321617936) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 90169080578056) (lf 1564843) (lf 1564843)) (lf 1925349) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 101716168319113) (lf 8265105202209998159902) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 17181212708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941739)) (node (node (lf 25840603750411) (lf 900806791725080606) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384938639) (lf 8265105214304626065460) (lf 131403384938639) (lf 131403384938639)) (node (lf 15973613710) (lf 1071953479344177188) (lf 15973613710) (lf 15973613710)) (lf 16577880243)) (node (node (lf 47832447000599) (lf 963875879145439267) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578662) (lf 2097275) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 972895731106496662) (lf 3326211)) (node (node (lf 1335331) (lf 8265042144118633463824) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 7969930263337716285448) (lf 12685058221) (lf 12685058221)) (lf 7047258181) (lf 3440943))) (node (node (node (lf 13356032135) (lf 94568939282476) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 8265042157312772997160) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 16376004724) (lf 48933166948361) (lf 48933166948361)) (lf 1648378493627318318)) (node (node (lf 10671480967) (lf 864783491928686632) (lf 10671480967) (lf 10671480967)) (node (lf 97318390276241) (lf 8265105225299742343240) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027399313) (lf 101166882275366) (lf 14027399313) (lf 14027399313)) (lf 16577781975)) (node (node (lf 100615985488019) (lf 1008923975214694486) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 127555698122856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564270233) (lf 3162383)) (node (node (lf 125905692598437) (lf 8264916047727113371672) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564855) (lf 17181016076) (lf 1564855) (lf 1564855)) (lf 16443547813) (lf 3440961))))) (node (node (node (node (node (lf 155659) (lf 3178821) (lf 155659) (lf 155659)) (node (lf 8412526040113757855906) (lf 7084360455804573614104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028284) (lf 91268994875406) (lf 175926223028284) (lf 175926223028284)) (lf 7449927751)) (node (node (lf 40134926016521) (lf 878288798419763216) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 7895990184446622285868) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 13960151120) (lf 57730333745161) (lf 57730333745161)) (lf 1974511)) (node (node (lf 9346855575561) (lf 1008913530189774888) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030800529) (lf 10402988040) (lf 132503030800529) (lf 132503030800529)) (node (lf 14027399313) (lf 130854233178222) (lf 14027399313) (lf 14027399313)) (lf 7986913369)) (node (node (lf 7896026205551489900690) (lf 1080987068958376032) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 1044942873944719428) (lf 106115288719541) (lf 106115288719541)) (lf 1007711) (lf 3457297))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 6420241643651337650206) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 135249863294996) (lf 581699) (lf 581699)) (lf 7584161895)) (node (node (lf 7379454317793767399558) (lf 1008885487811190800) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915728511117) (lf 8855401020266358947884) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502109321) (lf 127556637229126) (lf 119310502109321) (lf 119310502109321)) (lf 1657386792662171728)) (node (node (lf 936828446616682632) (lf 864786796906020910) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1482805) (lf 101165472841748) (lf 1482805) (lf 1482805)) (node (lf 16443400341) (lf 1153040265016705092) (lf 16443400341) (lf 16443400341)) (lf 17181802684)) (node (node (lf 119309428007063) (lf 7379454313390888255504) (lf 119309428007063) (lf 119309428007063)) (node (lf 1007677) (lf 1044953869060997208) (lf 1007677) (lf 1007677)) (lf 1585320401323098192) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 7084369466302363254814) (lf 101716168335525) (lf 101716168335525)) (node (lf 1876165) (lf 91270471270436) (lf 1876165) (lf 1876165)) (lf 7449976939)) (node (node (lf 9731940491) (lf 1008913529116033048) (lf 9731940491) (lf 9731940491)) (node (lf 11142328850567594852366) (lf 8265105211006091182126) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15839396036) (lf 17181884534) (lf 15839396036) (lf 15839396036)) (lf 132506789224625)) (node (node (lf 12147925139) (lf 1008913530995081268) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 14496784472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 103367511432038939215151126) (lf 17248821441)) (node (node (lf 1279072875734794252) (lf 8855247882485865283600) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 855787295240175770) (lf 135249057988616) (lf 855787295240175770) (lf 855787295240175770)) (lf 1990887) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3277173) (lf 4764917767) (lf 4764917767)) (node (lf 128104984289417) (lf 6641611585233067819048) (lf 128104984289417) (lf 128104984289417)) (node (lf 40136939708425) (lf 127554489745446) (lf 40136939708425) (lf 40136939708425)) (lf 16175177901)) (node (node (lf 96216999387275) (lf 1008893184392323102) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 8855301946572114755638) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750363153) (lf 972878685588357156) (lf 53331750363153) (lf 53331750363153)) (lf 1675403390463279156)) (node (node (lf 84023517438318590189256710) (lf 1008911876090257472) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 96768164323366) (lf 101717107957911) (lf 101717107957911)) (lf 53332287348761) (lf 3547567)) (node (node (lf 1368227) (lf 6346391613663047041048) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 90169349013516) (lf 4362592303) (lf 4362592303)) (lf 7852564517) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 7379517368183718068248) (lf 1368103) (lf 1368103)) (node (lf 21475369022) (lf 127552879132686) (lf 21475369022) (lf 21475369022)) (lf 6912794663)) (node (node (lf 84122371432583) (lf 878297594512916496) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068316684945203691532) (lf 8264952087519248678956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 15973417070) (lf 128106595147973) (lf 128106595147973)) (lf 16040943791)) (node (node (lf 1224988445433233416) (lf 819749701120606252) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8855301943827497320592) (lf 891787501265010696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 1098986073566904388) (lf 132506252353681) (lf 132506252353681)) (lf 206716105818216)) (node (node (lf 1253401) (lf 7379382255796850196496) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 936857582399258694) (lf 106115288719513) (lf 106115288719513)) (lf 1720474) (lf 3195157))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 8264916051025648255006) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630403) (lf 11812388886) (lf 1630403) (lf 1630403)) (lf 7584161865)) (node (node (lf 2885787659) (lf 711652308504789016) (lf 2885787659) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 7896017207143898185774) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035209) (lf 135253889826896) (lf 128107132035209) (lf 128107132035209)) (lf 132507192107185)) (node (node (lf 10134659219) (lf 963865983540813870) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 1044920335768289302) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154915823812) (lf 8560262136579375169606) (lf 134154915823812) (lf 134154915823812)) (lf 17248936127)) (node (node (lf 828746454143238280) (lf 7895981161854204739600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 140751984877656) (lf 417835) (lf 417835)) (lf 17181712592) (lf 3408159))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289447) (lf 8855256897381701435422) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736542807803314182) (lf 108862657576996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 130857723322538)) (node (node (lf 11610988677) (lf 783715955963707422) (lf 11610988677) (lf 11610988677)) (node (lf 105015240155303) (lf 7379517383576880857140) (lf 105015240155303) (lf 105015240155303)) (node (lf 129756332327052) (lf 9002758795676143108132) (lf 129756332327052) (lf 129756332327052)) (lf 9445818463007429755056)) (node (node (lf 12147925125) (lf 878307492667850806) (lf 12147925125) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 15838961772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 135804250415303) (lf 3162371)) (node (node (lf 1288081174635470870) (lf 8264961079325340647440) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 532541) (lf 7969876220142187741192) (lf 532541) (lf 532541)) (lf 1925315) (lf 3424553))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 8855247895680004816936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745223) (lf 13154779204) (lf 57730333745223) (lf 57730333745223)) (lf 15906676909)) (node (node (lf 96217938927759) (lf 1080953531370700830) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524526737) (lf 8855446061760190873654) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513262256791027728) (lf 1107986674409717796) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 16443547829)) (node (node (lf 118207768879251) (lf 1080971125838446656) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 12349472891) (lf 101717107859607) (lf 101717107859607)) (lf 6510288969) (lf 3227913)) (node (node (lf 29140078370853) (lf 7895918115857467949080) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 107761535320076) (lf 4228243487) (lf 4228243487)) (lf 16443580645) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 8265006119719660945432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557171377) (lf 828752500919402510) (lf 106115557171377) (lf 106115557171377)) (lf 15638257831)) (node (node (lf 92919001391241) (lf 864770297789153296) (lf 92919001391241) (lf 92919001391241)) (node (lf 11068532865973856010252) (lf 8264961094718503436332) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614601) (lf 108864805060676) (lf 114912455614601) (lf 114912455614601)) (lf 1958063)) (node (node (lf 79724190736521) (lf 963864889196724268) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691421747) (lf 738675560435449868) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 7674737355146901635140) (lf 1728659) (lf 1728659)) (lf 1007731)) (node (node (lf 48929945329673) (lf 6346391609265000529936) (lf 48929945329673) (lf 48929945329673)) (node (lf 101716973658265) (lf 1044943973456347206) (lf 101716973658265) (lf 101716973658265)) (lf 6376054815) (lf 3277079))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 7084333437505344225310) (lf 1384489) (lf 1384489)) (node (lf 1459205866317692932) (lf 114359276273686) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 132506789159081)) (node (node (lf 11476787339) (lf 864774695835664408) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 7896026214343152943150) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 135255500439656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 141303419363505)) (node (node (lf 1220629) (lf 1080959579020197934) (lf 1220629) (lf 1220629)) (node (lf 11363716799950764670996) (lf 1441915) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 134154915709076) (lf 9003083073541012045894) (lf 134154915709076) (lf 134154915709076)) (lf 17181884606)) (node (node (lf 972878684850651272) (lf 6715398548333900709904) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548459) (lf 76974940848136) (lf 1548459) (lf 1548459)) (lf 843843) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 8855301933377975222302) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503794375) (lf 130852890460196) (lf 15503794375) (lf 15503794375)) (lf 13429734148749317144620)) (node (node (lf 25839664226315) (lf 864777994370547742) (lf 25839664226315) (lf 25839664226315)) (node (lf 131403519221903) (lf 8265006135112823734324) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040648847) (lf 891809494249029668) (lf 16040648847) (lf 16040648847)) (lf 16577896691)) (node (node (lf 47830433718291) (lf 900825489529700416) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424633258023) (lf 16510050422) (lf 65424633258023) (lf 65424633258023)) (lf 135804116164759) (lf 3227907)) (node (node (lf 87421510402190) (lf 8265006115321614434320) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953559221) (lf 7969885227341442498568) (lf 12953559221) (lf 12953559221)) (lf 1876069) (lf 3457325))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 3020251147) (lf 7896071247040891846696) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 15570698344) (lf 57729796874309) (lf 57729796874309)) (lf 1648379043718709350)) (node (node (lf 10671480971) (lf 878297596123529256) (lf 10671480971) (lf 10671480971)) (node (lf 106114751783057) (lf 8265105220901695832128) (lf 106114751783057) (lf 106114751783057)) (node (lf 1843409) (lf 8560181053094384680996) (lf 1843409) (lf 1843409)) (lf 7986667575)) (node (node (lf 100615582834823) (lf 1008916280780783688) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505322663) (lf 107764488822852) (lf 135802505322663) (lf 135802505322663)) (lf 14564384969) (lf 3178765)) (node (node (lf 88255274414891845003001860) (lf 6641602569237720039448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581247) (lf 127552744914956) (lf 1581247) (lf 1581247)) (lf 15906676933) (lf 3350935)))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 8265105198911463276568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869299194305118384) (lf 101166882078734) (lf 869299194305118384) (lf 869299194305118384)) (lf 16577781959)) (node (node (lf 6198790635083801870468) (lf 963849490866135056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125925) (lf 7896107278036934131756) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013061) (lf 135253084520516) (lf 119311039013061) (lf 119311039013061)) (lf 62129856913489)) (node (node (lf 97316510998665) (lf 1008913530458210348) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308936883) (lf 10403037198) (lf 16308936883) (lf 16308936883)) (node (lf 16443449555) (lf 1153030369411907652) (lf 16443449555) (lf 16443449555)) (lf 17248919741)) (node (node (lf 84122774184073) (lf 8264852992934283558928) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495894168) (lf 140750776918086) (lf 864792845495894168) (lf 864792845495894168)) (lf 12986944728738600517712) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 7084360459103108497438) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646789) (lf 6125057705276382412822) (lf 1646789) (lf 1646789)) (lf 1049465172316979368)) (node (node (lf 3020005387) (lf 963853888912908312) (lf 3020005387) (lf 3020005387)) (node (lf 61026049777679) (lf 8855301942174068244526) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906513093) (lf 135255903092846) (lf 15906513093) (lf 15906513093)) (lf 141303419347121)) (node (node (lf 3556941829) (lf 878307492533633076) (lf 3556941829) (lf 3556941829)) (node (lf 134702859493557) (lf 13154345028) (lf 134702859493557) (lf 134702859493557)) (lf 65426915254295) (lf 2105569)) (node (node (lf 156134677839884) (lf 6715425569931664982032) (lf 156134677839884) (lf 156134677839884)) (node (lf 1564827) (lf 91268592222216) (lf 1564827) (lf 1564827)) (lf 1990885) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3342703) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160357) (lf 8855401012569777553438) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 11812519974) (lf 1646665) (lf 1646665)) (lf 15906726061)) (node (node (lf 25840603750407) (lf 900827138461597726) (lf 25840603750407) (lf 25840603750407)) (node (lf 7010555477762724118670) (lf 8855446060660679245876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855843971214) (lf 1098975077108449316) (lf 130855843971214) (lf 130855843971214)) (lf 1108019665060905138)) (node (node (lf 47832446984211) (lf 963875884313002048) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512784544503578646) (lf 747687708499165220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1108004270019068054) (lf 3350935)) (node (node (lf 303139) (lf 8855337954478412857360) (lf 303139) (lf 303139)) (node (lf 1548469) (lf 8560226073697495678984) (lf 1548469) (lf 1548469)) (lf 7047258149) (lf 3457327))) (node (node (node (lf 7305658333200028598407) (lf 734170311808974864) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 8265105207707556298792) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 16510222454) (lf 57729259970569) (lf 57729259970569)) (lf 16175194347)) (node (node (lf 11745222791) (lf 900812295390167080) (lf 11745222791) (lf 11745222791)) (node (lf 132503030833321) (lf 8855401035659521736776) (lf 132503030833321) (lf 132503030833321)) (node (lf 16175079633) (lf 107764488994884) (lf 16175079633) (lf 16175079633)) (lf 16577781943)) (node (node (lf 100615985488007) (lf 1008923970718318659) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 134152767889524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1008925627905540248) (lf 3211535)) (node (node (lf 99517145063557) (lf 6641611576436974796824) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 101166882062348) (lf 12819226783) (lf 12819226783)) (lf 15369543845) (lf 3473729))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 8264952076524132401176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028284) (lf 11812323342) (lf 175926223028284) (lf 175926223028284)) (lf 7449927719)) (node (node (lf 79791760533807327459983364) (lf 756694357259911184) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403964965) (lf 8264925065921484406828) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877828) (lf 14497022040) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16175194287)) (node (node (lf 44531361898509) (lf 1080971124227833896) (lf 44531361898509) (lf 44531361898509)) (node (lf 7084346957107568115856) (lf 738675560167014408) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101206673) (lf 1044953872617767000) (lf 15101206673) (lf 15101206673)) (lf 7986815065)) (node (node (lf 7896026202252887867526) (lf 5829855753602429288464) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974313) (lf 1098986069473263684) (lf 101717107974313) (lf 101717107974313)) (lf 1007691) (lf 3490065))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 6715389548831227346974) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 792723704303091732) (lf 614467) (lf 614467)) (lf 7047274537)) (node (node (lf 7379454317793767399556) (lf 1008913528579162128) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304007577741) (lf 8855446056262632734764) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 135253218738246) (lf 128106595131529) (lf 128106595131529)) (lf 1657386792662138960)) (node (node (lf 936845489248256140) (lf 864786790463569966) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 29140480991253) (lf 10403102742) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449541) (lf 7969930297422576746566) (lf 16443449541) (lf 16443449541)) (lf 16376496316)) (node (node (lf 101715094446217) (lf 7895963147455695224848) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 1071975466825269336) (lf 516147) (lf 516147)) (lf 141302345441489) (lf 3473693))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 7379517371482252951582) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613957) (lf 11812503588) (lf 1613957) (lf 1613957)) (lf 16040960235)) (node (node (lf 11610988683) (lf 756694358199435294) (lf 11610988683) (lf 11610988683)) (node (lf 11142328850567594819598) (lf 8855401021365870575662) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13960249484) (lf 792724804888477732) (lf 13960249484) (lf 13960249484)) (lf 141303419117745)) (node (node (lf 99516071190661) (lf 864791188308672547) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 14496522328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 103367511405016791359471638) (lf 17248952545)) (node (node (lf 1302559) (lf 7084369458605781860368) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 17180983304) (lf 1548349) (lf 1548349)) (lf 1892547) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 8264925063722461151272) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852103) (lf 135251071254566) (lf 48933703852103) (lf 48933703852103)) (lf 16175177901)) (node (node (lf 9731956875) (lf 1008895937332641822) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 8265042165009354391606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843385361) (lf 1044936279626416164) (lf 62127843385361) (lf 62127843385361)) (lf 2007283)) (node (node (lf 84023517546404981246148614) (lf 1008913531800387648) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669491) (lf 101166211096614) (lf 135802102669491) (lf 135802102669491)) (lf 5973401673) (lf 3383707)) (node (node (lf 1400995) (lf 6420178589958019465240) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 91268860657676) (lf 4362592287) (lf 4362592287)) (lf 6778560549) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 8264961083723387158552) (lf 30239724216359) (lf 30239724216359)) (node (lf 21475369020) (lf 135249460641806) (lf 21475369020) (lf 21475369020)) (lf 16040927463)) (node (node (lf 92919001325703) (lf 810737552788455440) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532865973856059428) (lf 8855247897879028072492) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 16376070260) (lf 110514274869385) (lf 110514274869385)) (lf 16040943791)) (node (node (lf 1225023080250851340) (lf 864785690750451747) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8855301943827497287824) (lf 972852294557827080) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1728595) (lf 1098997068683182168) (lf 1728595) (lf 1728595)) (lf 206716105818200)) (node (node (lf 13745439023113) (lf 7895891089861657165840) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107875993) (lf 972886381565771846) (lf 101717107875993) (lf 101717107875993)) (lf 794717) (lf 3227925))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 8855211861385427648542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 12349259798) (lf 1728707) (lf 1728707)) (lf 7584161833)) (node (node (lf 9814001136676590682123) (lf 774708756306296856) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 8707709976289488486540) (lf 8264952088618760306734) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906121) (lf 17181573200) (lf 128107668906121) (lf 128107668906121)) (lf 141303419363561)) (node (node (lf 12013723795) (lf 1008901984982138926) (lf 12013723795) (lf 12013723795)) (node (lf 11363464594523139899412) (lf 11007123492) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 118761350267028) (lf 1153040265150922822) (lf 118761350267028) (lf 118761350267028)) (lf 16577847487)) (node (node (lf 972861642219094152) (lf 8264916043329066860560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11585104751533025017898) (lf 1062977063663534184) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 843877) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335497) (lf 7379562407478526738462) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821732469624815622) (lf 114360215797796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613)) (node (node (lf 774698310208405636) (lf 810737553727979550) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 8264961099116549947444) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730823) (lf 9076545771971115532324) (lf 16040730823) (lf 16040730823)) (lf 1990771)) (node (node (lf 810731505810817156) (lf 1008906383028650038) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 15972917358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 119311441649815) (lf 3187075)) (node (node (lf 1288081174635470862) (lf 8855256889685120040976) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4094074925) (lf 8560172030501967134728) (lf 4094074925) (lf 4094074925)) (lf 1990851) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 7084369471799921393704) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 13288996934) (lf 48933166964745) (lf 48933166964745)) (lf 1941677)) (node (node (lf 10671497359) (lf 1080971123556745246) (lf 10671497359) (lf 10671497359)) (node (lf 132503030849709) (lf 7896107289032050409536) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513271052884049936) (lf 140749837729828) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 2007221)) (node (node (lf 87421443301511) (lf 963880277192015939) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669479) (lf 118759067967576) (lf 135802102669479) (lf 135802102669479)) (lf 6510288921) (lf 3293449)) (node (node (lf 29140078338053) (lf 8264852997332330070040) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575607) (lf 108861046964236) (lf 12953575607) (lf 12953575607)) (lf 15638241477) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 8855301930079440338968) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197728441) (lf 7969732108252646506510) (lf 141300197728441) (lf 141300197728441)) (lf 16577847527)) (node (node (lf 110511187435657) (lf 878307490117713936) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 7896071249239915102252) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906183) (lf 114362363281476) (lf 128107668906183) (lf 128107668906183)) (lf 1974385)) (node (node (lf 97316511015053) (lf 963864884029186092) (lf 97316511015053) (lf 97316511015053)) (node (lf 7717969971) (lf 101165472776204) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 7969885260326791331908) (lf 16309215443) (lf 16309215443)) (lf 1007723)) (node (node (lf 1261056275853262868) (lf 6641539514444890226704) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115288604825) (lf 1071965571220619334) (lf 106115288604825) (lf 106115288604825)) (lf 1843297) (lf 3375385))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 7895990176750040891422) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940559313576148996) (lf 118757322850326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1080992019110461640)) (node (node (lf 765696608578928779) (lf 878307490654584856) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 25841409253391) (lf 8264961095818015064110) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 17181769832) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 141303419347177)) (node (node (lf 3556941843) (lf 1080971124630487086) (lf 3556941843) (lf 3556941843)) (node (lf 101716973740197) (lf 1507483) (lf 101716973740197) (lf 101716973740197)) (lf 1761367) (lf 17181819070)) (node (node (lf 1302683) (lf 7084333429808762830864) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 78074452492296) (lf 1548443) (lf 1548443)) (lf 106994141370981130044981282) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3211631) (lf 1543577607) (lf 1543577607)) (node (lf 97318121808009) (lf 7896107270340352737310) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 134151425392676) (lf 13490512007) (lf 13490512007)) (lf 16175177963)) (node (node (lf 25839664226311) (lf 878307491057238046) (lf 25839664226311) (lf 25839664226311)) (node (lf 96218744414351) (lf 8855301945472603127860) (lf 96218744414351) (lf 96218744414351)) (node (lf 15973613766) (lf 972874287541846052) (lf 15973613766) (lf 15973613766)) (lf 16443662547)) (node (node (lf 30238650343447) (lf 900825483422752832) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 16509788278) (lf 65424633159703) (lf 65424633159703)) (lf 135804116066455) (lf 3260675)) (node (node (lf 104464276209814) (lf 8855301925681393827856) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953559213) (lf 8560181037701221892104) (lf 12953559213) (lf 12953559213)) (lf 7315726437) (lf 3359023))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 8265006128515753967656) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 15839133804) (lf 44535120437257) (lf 44535120437257)) (lf 13503521126143666995246)) (node (node (lf 11745222795) (lf 810740302842593320) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849681) (lf 8855401031261475225664) (lf 132503030849681) (lf 132503030849681)) (node (lf 1974481) (lf 9076689887159191650340) (lf 1974481) (lf 1974481)) (lf 16577880279)) (node (node (lf 118207768879239) (lf 1080973874818842696) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968320663) (lf 108864000188486) (lf 135801968320663) (lf 135801968320663)) (lf 14564384921) (lf 3244301)) (node (node (lf 88255274414894044026257412) (lf 7084324427007554584600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 134149814779916) (lf 12819292335) (lf 12819292335)) (lf 15906676901) (lf 3375425)))) (node (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 8855446045267516456984) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 90169885884436) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577781927)) (node (node (lf 7379382255801213173892) (lf 963859940119330832) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 8265042159511796252716) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 17181474884) (lf 128107132035269) (lf 128107132035269)) (lf 62129722695761)) (node (node (lf 114908697043081) (lf 1080958479508570156) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282388627) (lf 738675560569667598) (lf 12282388627) (lf 12282388627)) (node (lf 14564352149) (lf 7969930296323065118788) (lf 14564352149) (lf 14564352149)) (lf 16443613373)) (node (node (lf 101715094462613) (lf 8855148803294062952464) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845361676440) (lf 972891876976427088) (lf 864792845361676440) (lf 864792845361676440)) (lf 1585320401457348696) (lf 3522841))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 1333122667058085924) (lf 7896017198347805163550) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 15369576645) (lf 792723704437309462) (lf 15369576645) (lf 15369576645)) (lf 1080992019110232232)) (node (node (lf 3020038157) (lf 963877532842246168) (lf 3020038157) (lf 3020038157)) (node (lf 11142112669538808283150) (lf 7896107279136445759534) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027366541) (lf 17181818990) (lf 14027366541) (lf 14027366541)) (lf 132507057660081)) (node (node (lf 10182836929063844724740) (lf 900827139937992756) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 13288824902) (lf 101716973625493) (lf 101716973625493)) (lf 65426780905495) (lf 2105537)) (node (node (lf 156136825323532) (lf 7084360451406527102992) (lf 156136825323532) (lf 156136825323532)) (node (lf 1466539) (lf 11812274184) (lf 1466539) (lf 1466539)) (lf 1876163) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 8855446048566051340318) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453701) (lf 12349390886) (lf 44535120453701) (lf 44535120453701)) (lf 15906726061)) (node (node (lf 9961376916589078724614) (lf 963859941058854942) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781505959783715651750) (lf 7379562420672666271798) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15973531790) (lf 1107982276363206692) (lf 15973531790) (lf 15973531790)) (lf 2007157)) (node (node (lf 47832447049751) (lf 963875879145463872) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512780695877238806) (lf 101166076878884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1108004270018969750) (lf 3449251)) (node (node (lf 319523) (lf 8265105194513416765456) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 8560262102494514708488) (lf 1548461) (lf 1548461)) (lf 7315693637) (lf 3391797))) (node (node (node (lf 1122313) (lf 878285499884830736) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 8855446054063609479208) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 2097328) (lf 57730333810761) (lf 57730333810761)) (lf 16175194347)) (node (node (lf 11745353871) (lf 963862690173468712) (lf 11745353871) (lf 11745353871)) (node (lf 106114751766673) (lf 8855446071655795523656) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206673) (lf 118759605272664) (lf 15101206673) (lf 15101206673)) (lf 16577650871)) (node (node (lf 118209782210711) (lf 1008923977362178134) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 891820486613844036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 778333) (lf 3244303)) (node (node (lf 125906229469349) (lf 7084333434206809341976) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564847) (lf 82472901722126) (lf 1564847) (lf 1564847)) (lf 7449944167) (lf 3506497))))) (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 8855247886883911794712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028284) (lf 12349194254) (lf 175926223028284) (lf 175926223028284)) (lf 7986798663)) (node (node (lf 79791760605864921497911300) (lf 774708755769425936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723173) (lf 8855220876281263800364) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 15570763880) (lf 114912455614661) (lf 114912455614661)) (lf 16175194287)) (node (node (lf 44531361898505) (lf 783720904101576748) (lf 44531361898505) (lf 44531361898505)) (node (lf 8855301943827497320616) (lf 747682759421771784) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16174948497) (lf 1062957276547874884) (lf 16174948497) (lf 16174948497)) (lf 7852597337)) (node (node (lf 7896026205551489900678) (lf 6641512492847125954576) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 1107993268728021060) (lf 101717107974297) (lf 101717107974297)) (lf 12765696389844770111562) (lf 3522833))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 7084324430306089467934) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 90170020102166) (lf 680003) (lf 680003)) (lf 7584161893)) (node (node (lf 1138699) (lf 1080971122617221136) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 6715425586424339398702) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 17181491270) (lf 128107668971721) (lf 128107668971721)) (lf 1657386792527921232)) (node (node (lf 936845489248239752) (lf 878307492130979886) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987412517) (lf 738675561106538518) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564237461) (lf 8560226107782356140102) (lf 14564237461) (lf 14564237461)) (lf 17249001711)) (node (node (lf 119307280490633) (lf 8264898028930557345808) (lf 119307280490633) (lf 119307280490633)) (node (lf 516139) (lf 1098997064589541464) (lf 516139) (lf 516139)) (lf 15101264080) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 101716705222823) (lf 7896026205547059920926) (lf 101716705222823) (lf 101716705222823)) (node (lf 1630279) (lf 12349374500) (lf 1630279) (lf 1630279)) (lf 15906726059)) (node (node (lf 9731940485) (lf 774708756708950046) (lf 9731940485) (lf 9731940485)) (node (lf 97318524510375) (lf 8855446057362144362542) (lf 97318524510375) (lf 97318524510375)) (node (lf 15839395980) (lf 828753601907441700) (lf 15839395980) (lf 15839395980)) (lf 9445818464107210014928)) (node (node (lf 10268876933) (lf 864791194952532022) (lf 10268876933) (lf 10268876933)) (node (lf 9002857885867424759956) (lf 15570526312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311441748167) (lf 17248952513)) (node (node (lf 1288063580368977934) (lf 7379517363785671557136) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362575925) (lf 7305793433487435923464) (lf 4362575925) (lf 4362575925)) (lf 1892515) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 7084360464600666636328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874311) (lf 17181229094) (lf 57729796874311) (lf 57729796874311)) (lf 1941733)) (node (node (lf 96216999387271) (lf 1008893184392585246) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524526761) (lf 8265105215404137693238) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192721) (lf 1071957877390688292) (lf 62128917192721) (lf 62128917192721)) (lf 16443662517)) (node (node (lf 87421443301523) (lf 1080969474624847936) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091751) (lf 972868787232243750) (lf 105015777091751) (lf 105015777091751)) (lf 48934106505241) (lf 3178761)) (node (node (lf 1466531) (lf 6641539518842936737816) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 11812306956) (lf 4228309039) (lf 4228309039)) (lf 107598678076773038304034852) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 30239724199943) (lf 7379562404179991855128) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115691389105) (lf 17181032462) (lf 106115691389105) (lf 106115691389105)) (lf 16577798375)) (node (node (lf 110512261111943) (lf 819744752043212816) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068532857727317475340) (lf 7084369473998944649260) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013063) (lf 16510287990) (lf 119311039013063) (lf 119311039013063)) (lf 1958119)) (node (node (lf 1225023080250851336) (lf 864785697394393132) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8855301943827363070096) (lf 1044920334828765192) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1761491) (lf 1108004267937939544) (lf 1761491) (lf 1761491)) (lf 206716105719896)) (node (node (lf 48929945346069) (lf 8264825971336519286800) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703145) (lf 972886379418288198) (lf 106115288703145) (lf 106115288703145)) (lf 6510338135) (lf 3277077))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 6641611579735509680158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 107762206408726) (lf 1613893) (lf 1613893)) (lf 7047028777)) (node (node (lf 9597722763) (lf 783715955561054232) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 8855247898978539700270) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769540) (lf 127557845188696) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507192074449)) (node (node (lf 14161207443) (lf 1008901980485607470) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950764785700) (lf 11141341222) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 134154915823764) (lf 9003056051943247773766) (lf 134154915823764) (lf 134154915823764)) (lf 17181884654)) (node (node (lf 972878684850667668) (lf 8855211853688846254096) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564861) (lf 1108013062084804712) (lf 1564861) (lf 1564861)) (lf 827459) (lf 3473695))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160359) (lf 7896071241543333707806) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736550504384708614) (lf 118758262374436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 62129722662957)) (node (node (lf 1171471) (lf 819744752982736926) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 8855256909476329340980) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 101166882258980) (lf 14027382927) (lf 14027382927)) (lf 7986913395)) (node (node (lf 1237015) (lf 1008906378532118582) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 16375832692) (lf 1499191) (lf 1499191)) (lf 135804250415255) (lf 3195139)) (node (node (lf 10551960982613777367054) (lf 7379562399781945344016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 499765) (lf 1153029265873731592) (lf 499765) (lf 499765)) (lf 1990819) (lf 3375405))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 7379517376979811090472) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 13960085584) (lf 57729259986953) (lf 57729259986953)) (lf 1957999)) (node (node (lf 11745239183) (lf 774711505823563816) (lf 11745239183) (lf 11745239183)) (node (lf 106114751783081) (lf 8265042170506912530496) (lf 106114751783081) (lf 106114751783081)) (node (lf 12396716473473078722576) (lf 9002893903664964468772) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2023543)) (node (node (lf 100615985504407) (lf 963880284506996808) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 127555160989800) (lf 135802102669463) (lf 135802102669463)) (lf 5973286937) (lf 3326217)) (node (node (lf 55528894341157) (lf 7379454317788934766616) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 114358605185036) (lf 12953575599) (lf 12953575599)) (lf 15638241445) (lf 3473723)))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 7896107267041817853976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197728433) (lf 9002749776382260445198) (lf 141300197728433) (lf 141300197728433)) (lf 16040911047)) (node (node (lf 110512261177481) (lf 900809545336029200) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292621) (lf 8265006130714777223212) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 118760409858116) (lf 119310502125705) (lf 119310502125705)) (lf 62129856946281)) (node (node (lf 97316511015049) (lf 1008900885470511148) (lf 97316511015049) (lf 97316511015049)) (node (lf 12282405043) (lf 882790748511567884) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 8560181070686570725444) (lf 14430134419) (lf 14430134419)) (lf 17248985325)) (node (node (lf 1261056275853262856) (lf 7084261372214724771856) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 864792845495992488) (lf 1098987168984891462) (lf 864792845495992488) (lf 864792845495992488)) (lf 53332555800657) (lf 3408153))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 8264925058224903012382) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940559313576148996) (lf 134150485868566) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1080992019110461608)) (node (node (lf 1155085) (lf 900803493190197272) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 7896071250339426730030) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 135255768875116) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057856721)) (node (node (lf 1677893637) (lf 864790095440904244) (lf 1677893637) (lf 1677893637)) (node (lf 99517816152213) (lf 1507451) (lf 99517816152213) (lf 99517816152213)) (lf 65426915254343) (lf 16510730430)) (node (node (lf 1269907) (lf 7895990169053459496976) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 82472499068936) (lf 1564851) (lf 1564851)) (lf 1892581) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3244399) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289445) (lf 8265042151815214858270) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430036103) (lf 135250937036836) (lf 14430036103) (lf 14430036103)) (lf 16175177963)) (node (node (lf 25840603766799) (lf 900806791724818462) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971407) (lf 8265042163909842763828) (lf 131403384971407) (lf 131403384971407)) (node (lf 13960265870) (lf 1044931881579905060) (lf 13960265870) (lf 13960265870)) (lf 16577880275)) (node (node (lf 47830836387863) (lf 900827140743299136) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437260579116744491030) (lf 2097307) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1108004270019068102) (lf 3293443)) (node (node (lf 104464276209806) (lf 7896107262643771342864) (lf 104464276209806) (lf 104464276209806)) (node (lf 1581245) (lf 1153030365385375752) (lf 1581245) (lf 1581245)) (lf 7852597349) (lf 3408175))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 7896107275837910876200) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 15973351534) (lf 57730333745221) (lf 57730333745221)) (lf 1648379043718676526)) (node (node (lf 96217938911367) (lf 864783498371137576) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751766697) (lf 8855446067257749012544) (lf 106114751766697) (lf 106114751766697)) (node (lf 1712273) (lf 1153030367264423972) (lf 1712273) (lf 1712273)) (lf 16577880247)) (node (node (lf 118209782161559) (lf 1008923970718318627) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 118759605100632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101272217) (lf 3293453)) (node (node (lf 95119098552453) (lf 7895981166252251250712) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 135249326424076) (lf 12819292319) (lf 12819292319)) (lf 16443547845) (lf 3408193)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 7379454321087469649950) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231151792) (lf 11812372500) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15503777959)) (node (node (lf 7379454313395251101828) (lf 963849490866397200) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 8855337969871575646252) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 114362497499206) (lf 114912455598217) (lf 114912455598217)) (lf 13577312605488510992464)) (node (node (lf 114910844559497) (lf 810743601377476654) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308953267) (lf 101165472792590) (lf 16308953267) (lf 16308953267)) (node (lf 16443400389) (lf 8560226106682844512324) (lf 16443400389) (lf 16443400389)) (lf 17181868268)) (node (node (lf 101715094462601) (lf 6641584550441164013584) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 1044949473161969744) (lf 516157) (lf 516157)) (lf 1585320401457348688) (lf 3375389))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 1333122667058069512) (lf 8264952079822667284510) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 15369576645) (lf 828752501456273430) (lf 15369576645) (lf 15369576645)) (lf 1080992018976014504)) (node (node (lf 3020005381) (lf 1008895936929988632) (lf 3020005381) (lf 3020005381)) (node (lf 11142328850567594852390) (lf 8265042160611307880494) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15906513037) (lf 135256305746036) (lf 15906513037) (lf 15906513037)) (lf 141303419314385)) (node (node (lf 99516071190675) (lf 1008905283517022260) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 13288562758) (lf 134702591025317) (lf 134702591025317)) (lf 103367511432038939215151174) (lf 17248952545)) (node (node (lf 156136825651220) (lf 7896017190651223769104) (lf 156136825651220) (lf 156136825651220)) (node (lf 1466523) (lf 12349145096) (lf 1466523) (lf 1466523)) (lf 1876131) (lf 3162407))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222793) (lf 7084324435803647606824) (lf 101716705222793) (lf 101716705222793)) (node (lf 48933166964805) (lf 108862791794726) (lf 48933166964805) (lf 48933166964805)) (lf 16175177957)) (node (node (lf 9961448974183116652550) (lf 963857187447791646) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 7896071254737473241142) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 140749300858916) (lf 1712209) (lf 1712209)) (lf 7852679221)) (node (node (lf 47832446984199) (lf 963877535526600768) (lf 47832446984199) (lf 47832446984199)) (node (lf 11437512784544503480342) (lf 1044925283906158628) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1777753) (lf 3482023)) (node (node (lf 352291) (lf 8855401004873196158992) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 1153040260990173192) (lf 1564735) (lf 1564735)) (lf 7315693605) (lf 3424565))) (node (node (node (lf 22541666230281) (lf 734173610343907344) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633859947400709554314) (lf 6641611587432091074604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 13154844740) (lf 48933703852041) (lf 48933703852041)) (lf 16175194343)) (node (node (lf 6420178585566483398790) (lf 1008898686447255592) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132503030833297) (lf 8855446079352376918102) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 127555698294888) (lf 16174948497) (lf 16174948497)) (lf 1112522164304265398)) (node (node (lf 6715326495144419672198) (lf 1080987066810892384) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 972885282054144068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 761939) (lf 3375377)) (node (node (lf 99517413499013) (lf 7895990173451506008088) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564831) (lf 6051207674188580175886) (lf 1564831) (lf 1564831)) (lf 7047274567) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p25449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4050485b8f8e1fcc42d47e990ee1fa41d64e558c2239521b2c2970245086e0ee834f06ca0e0c10d82b30609396672c8e629ccf399c04245ad8b5a112a733c76f0fe62064224c4230891390e0328e43181139960f18d829c87390c3e34e5981be1df440948738c1e18da402c80510e6019472c4e5d894a3972722c037025210dc0b288030f2321c43c8436980b23914044436586ca0da414b4e398db20f0a0eac1d51be936b61668dac9c5f108c1aa8e2f181238e440b4e558bda3952731c60308950a661648299016609fa720c0591c810dce12586b90c6d0dc61b883730785398624586389cbf078c1174e5d8bda18ea72dcdfd010939664088d109caf39140424e55891618d2729c36d045d36960ce8da49c9710847254e518d6218f2727c7850f5537f66fe88049c9b00b47194e4b805a10da724c61304961b0431b4c0983ba182c10c47718c263022056c7710159391e40b8e39042d39163b78e438fe620646884e418846181c29b844c9c7f0b3c6d64e3d8352097c05142a387fe370214bc2a3052e0f0a71dcd85102138e641787c48a9315242c54e379bc6211a71ac2a31c2d38ce21085e1086d38c62ba8db082c7108c22681630f262052717c6070a7a11323b6c82f0ed90dfe30d806d08b10df61be83b706fd38b62f5863a90b3077442c4e2b8f861df6432877c9c53002c003817e9c4f380404448598c02018410c479390b21e4a712c265095a028a1a6c1fb02960d261a683b10691388e22885569b0701e46c144fb89f616aa710c6830e5d36361fe8d8c830f12742f686348307061c00981829c3f078402282009c3b0f942c88dd09c3704ac0a647d390be1f4a70cc271058508262fd82088a4314842c54e17815e03320ebc3b5075e075a70ac0f30045384e1fa83769c2304ac0c0484d8fe621323a6c74d108d07c60ed8031051207c26fac0af01fd359e0da8d670b151f9643587e49b1f0fec6c7486190e6218213bc1e504ee008a407c0591be91d363a6880f0895383e28886da9c1b00542e84d118c16112e211844a9a1f34443838d0e9c1706941ce4e09884601942264e078dc61ee4431c85910c5381618b83c29c07078c30c85d09c0335443b34dff8a26162a6fec8730ed137ee6a888469bf314642c54df79bc6207a6fac4230896021c6f9c80f10e21d9a6f8c70118f537be34980ff09ad37b62e886d70b1537ae25086349bd3183431b4de787c610126f2c3cb080d21a6386875d8eba21a221ac4210869378e438880e9bc33114639823718b5377e0ed81f08a37146c2c54ddd80f2135a6edcb5316861c145a34dd98842176423984349baf1dd43db46d58daa162a6eac6ed0e41374e1ff87349aaf0fdc6ab4dd19b8a16726e7c43b0989373637e87329b970fa40aa81ca9b931ba437285d09b8f167c6e2c4091b8720e441d87fc9b8306d40ea4dbf87e61d0c399861507ae36f639186450ea136ee3a18db987e61cd26dbc5431b6b209c3d64da38d121cd41dc864a8ea31c8439186d30be21742052c1e1007e17e419f8259040d028e052800701451d3e00287510e9d1e66435879898bf0ff439b4c0983c60dac127822e97fb015402b805900a601445fe8c09186231b462f82cd03c63204123836b045131862ed81f097fb042402a805318c230cc2678bfc98c3042402b80511b4631bc630861f1b6a320a6d1c10900ae016402980511b22368c30f8db5099e301a6dac1e3048e0dac1174db387f21cc26d8c50f0ab536be28f858a9b5b078c309824b045936ae30d86d306de1bfa6d4c31f0785369e18b83789b4b04ac0c24da3899e300a6d0c42903c201340114d558a1e162a3c5c8730f15214e4388852901720bc40547bd8d8635523dac8730f691d6e36986fe85971d6c3de40b5837202d2163c2cb058e0f0a6ccc4f309891ec626784cd05c11d8e3d8859f0ec620f23d4cd990f5108c611886190c3a1cda6cfc61d045d367613a82e705c1366e34980fd05c1366643b88309b2f05040a380229b2b09d41704d9389a2134c64f4d9198de30142678c6c9b1f06d407e81d69b1b1a4c39a4d8b83c6187c1184d898cda13223bac8650ee9361e1eb841e8f1f21643c7484f90ca213a6c2c8731009360e30f822e904b21dc4124d818f0a20ca3e8c8750fa1209e3ae88269aff202c41787ba9afb201443988489af718b40f58cd69af30bbc20d4d778eba1f941ad466b84ea0b7231fc2750cd607e4154463d8c7a16dc31f485d82961114299475f8ebe217220dc395083534fe1c88d3e9aeb0ef41724d7383ca079c1e14d7184ea0ab26b7c20b019e0b926b6c3dd0cda1c926b5c3e11ab135a63af878302191e863fb878590ea1e823b0c7fd021a1d843c24d67825e07526b2c7f70fbb21d43ee4d63885a162a6b0c0cb03fe0aba6afc3171abb09d41ec83c28ecb1d9441285429ab7083462d4d5986260d6a6abc1b502de07526aac2610619354e3d98d5190e21efa6a7c7f508091ffe3b187fe907f1d3441f85b48fb7217c3ed47d590ee1f526a6c12b0045352e0da81d69a93143c2974d4787ca10246a2c1cd1a871fd46a0c8770f5134fe1e9841a9a7b0f8c69dc3cb081202f43fe81c10f4f1d843d3440d817a070408687a110ea1e02205c40d073e102a69cc58d079606fa2d1c59107ca072a2d0c5a30afa168269bc3e1081534d632583c10b15) (q (ReplayFast.packedGroup 6 0x1a6c42d8676943f211c46bcde31a21054612f8151187d21d636b86fe82a3135c045808f0132125c2468875025604bc296408b82a201ac04588d70146028401d88711c5d235e57d8150916f050c09841a1806637620a8cc4502a23afc72841539afa10c20a8cc01188606840458e4702a239b40518101116e054c6258e47189a3444409882318a218b427648b78342309a0a8ce4701160684626806d1d5639b405180a102020094020803b007a05420a9ca6f1d9e287a0a8c1d3184e016c45b815114aa23640a988d701522f8a0a8c05b18a2310c0a8815717c631240ee896d01523ad245bc05b116e310c5f18c531d9202a415d877b01bd287e4f78a7702ae287a537c9ef14ee05645374e6d988e097c62247538ea6037a723c08b1d4639b4723857b188a3aa431e4ec790a619da754cec109f53a8e7488e6c9d43183c31d4e47989a391c036886b1d41022e72e808a9ca3394426d4afb849231123bec0371c65022e60081a10efa3a8c57d808b0236311257dcc4d09b6169c0e98ec71d52035c7628abd15f21a1c2738afa9d9f0fdc0e84ea99d8a2952751ce5d00da21ac7514ea78d0e18f23becc4d1d521df47538c4c9d9b0944035809e9d533aa42f68ecd09b621046224ea99d523b36626806d10d63974750408b9cba022a75aceb51bb1235e06e88d70ea53a9e625845d18911df6036886b1d4d1d4e3be87528117022c6004ecb9c761132045c08b1d7e135a75cc24900d637aa045c08b09ad3a7e41188068117022c0d0806d06fe21c475c81a51d3d3ae66138c4f00b6314460e8c4917c6310c4008129005e108405481dd1d69022e600808b1cbb06a4623408b9d72311c0d28c4d1d4a39740d08ec70126022c09284db1d9637ac6214ecb9896108c68888111d9301740ee8c1d17c6309c094802f01521d3a717ce2f02493b1e4eb8ec59896313c29c8c269d8717cc2634eb980da3ae2751c37f1d453b06360863c9d7f01b44354ebd8c1a136a72ecebd00da023473684db0c1a397275ece6d10d617b426d860d0c6a1aa42634ebb9082136a736cc4d1d7601b47364ebb989a39b475cceab09b13ade6c284328b5b16b421a41a180d2068443584d69d6b1d2c4014eb3801621d20d0c1a109ad3a96600810517c50686752800b00d221d42aa819f03423a7a758cd8508693abe1a78da4942f15842b68a169d5b17643184eab8c2e1162754ce6d18993a9e628847318913a9662280691d4a02840cf8c469d4b097c6234ea398a2313c3828c569d43314423e8c4e9d3f338c74bcceb0e0a3392748c263188938d671a8d109d1704ac43a4e6d98a2119c6254e47989e11946254e458d660c1a715c0df1c56085a71ac8190f8e085a717c4db1bd70b3c6dfc619045936ee6c28e8b19a1318601b843490ef0ffc6a54875830206141fb8d4a90e3187c22c486b8c221162432c18f1c8908be123822e82c7018c0b1440d87a2103242fc6031c8d08c60f18230908b00ec74b484380ce3a42420c60d1cd90dce2f483729077045471a483980ca38ba417c1db18c120b66df8dba905717b46f541f583b607d20f9c1db03e510c62108430886710842194439884210e2109c1dd04251136211844c842f077410b421583ba085231fc2e70c7d113e211844e900311dc74547e790021f9a3cec8010f391e1e40087868fe720ec41c479b90761e6a3acc7f30eb11dbe3f9876e8eaf20bc3ab4817905e205a3bbc82f0eed207642f881c8f9b217c3e6478390be1e0a40dc86b10351f7e43587de8f9721ac3e545e790ea179a3f7c8750fdd1d5643a8754815b21d4056458790ee161a3f0c8770fc1208e43288228e9721c43a545e7908a179a2dac8430b691fc642085b48b0f20ac2c347ef905a161a1d6c7f107591fb63f683ac8fd71fbc1d647558fd60eb2002c75500091d4e3a980048e971d2c00247578eae00123acc75900093a76032844a9cc7017c7314e2583523892604c06518110dfe215837e9c8311b4720420983c208220f8c5df03e134460328d10826306dc098427f83ca09fa116c1e3045908ae0f1822a840f0784103420383c2080a102c1e1040908a60f1822888b310ac22c432183ce0c82100c1e10401074e0da81d283a306d40e8437580ea0dd22aac61b0aa91dc603a87708533079414c4dad80e236b26e6c3f91b99362e03c8d8a9d37143c2ab4e9982ce008a74bc25f1d2b046c04d40e181c2008a749c24d1b050ac603581e304920b3411642ab85560ecc1584e9184be045c04d4e8f88ee10da746c1171c793a2e01b84369d13125c215854b06fd3a1e1868d5d061d357e1fa8d5e9d0b01ac1268e528f8f1fcc3e34e8388320e726fdc3610785367e6fd86308e9b17fc3a6437583c60dd46cf4e379c6e18c2740c74f102108be0f1822f045a0d841634e5383c6394a73fc2471b0539f63d084029ceb108c73a421983ba086214cc647053139ee123836b0735391e0ee8e630576391a73cc5ff0895360e0f18d829cef00a40c9808881eb03d40114e758a72113221bc4210bb210da6c1c36b1b051efe43887bf10b1394e30e8e52909b1dbc42686309ce71a4c62f4e719bfa0222737c129031e0592734c1a51cd1147628e858a8aab10ac03b855508b139b61318e6c9ca3098c72840038006037a736c6b10c7139ae35884da8ef321c43bc485790ca215a0d3c1a71cd3) (ReplayFast.packedGroup 6 0x4e40df4e958e86107a748c15906b53a3e0758d4a9d0b15dc2d44e838c2608aa740c5ef040539d602b846d0c1602246f9844c9ce3066c7084e6d807e0812735ce61093205dc0504e6189323afa72ec5ed1cc135360378d4c9ca3182c10b4e498c920f0a723c5db00561da43b387b51aa220bc0f98821079a09c4717c60100ae208471782189c6f1f5c1614e2f86260f9c3f5c2c30fb61faa357c6af0c7138067388e329bef00a473b8dfd1d1d3766080880e9b7f00b466a460780e2181a6d2c0291b4936ee02282049b57201421a41878d5e061a67ac04919e921662f288589b4b11e421a46498c9209fa6bfc02d0111339e1668ce69afb094c19f82069a93009c2fe8109109b1a6c42680868a8f151c2c547b98f7207ca67bc419048e0c3a369c5fd0da530960268245184933d612d85ef067a081a679c5eb0c69336e30280270206336a678c5e5086933be361849d0c7133b6361863c99d7184431c4ce9862e0dea673c1190611339622d863c99c7235c3b34ce18bda128431d4cdf80f208ba66ec60500ae041c66dc2bb010e380410b4cd599aa022266cc4a70c79335e30884950c753356758876899a7334411785b7040e081419a8295058e0f0c1b3822899a30a7419c8200999b187c1164ccb852a0f0a664c2d1081e1ef2663c027020633160298e631be602123b9c773018131562fc820698a717bc24c86110c75313e0a48d48989b01a40cf80a084bb097401f806b1849312e2f782049893203416581f2988300e42f28eb0987f235c3d94a1f943e18c2098c51302611ee63dc878f027930f66ef8c3b9afe10d2612c6130bde397c11682071abe08122fdc5fb040d30763618638983317ec1024c1780d2067c04d4c1588463a042e94c139d622042608c759089f20642274afb80da126404f485f8082129404f4859807210d2410c6010472085a40fc7690ece1ed46a881f31bbe085c10c83cd064a09c41f387550fdf1f8c1ad47bf80ae08e473b46a9806e10ca070c12b01c23842303c2d91b7d174e0318e748117022c60045ad8c8e02c2275c03309d514a62ce87ef106513ae2768821103e36146f185ac882b0c5c1a1421b8c3a08b20b1c31f1c1d023e13e85d08117023c045821b188e3a1462b8163095a313c3818c5518b217ac7248c4482c7017c22d8e8518ae181c22588111b0a31440b18701189e31542518c490bb214a421a803718390cee71d8e62847f0cec20a839c816302c413f421b8116086c609416382c6314210dc08b011e086c669849919ae1c146678e8519b9086e047806b15f637ac10d84db01161264628421b811e058e62387051d0a315a06fc3f11a95034630685e90d5218da047cc451802310c04580df095a313c045845b043634444088d8501be1294047811b18922f8c0198432811f058c045845b043634444088d8501be129424c84ad011e1efc42f823f1892309c76280d1183a13ac62b860f1cd618dc2e9843089d71c0c62a8c5906823a0a068c60b084601740ee8129031e034211fc08b0c42116c03e823e82c7022c06f84ad189e022c04a818b08b6086c68888110c16108c02e81dd01be129424c84ad0c42023c03e8c11033e0694624823f183a309c762812901a300dc3a780d102c508fe275856110b208fa275c4eb1899304604580df0932023c42fce6b1822217c62c4c118e0633a426d85eb1bd1086e04580df0932312a06fc08f01be304460a8c43189e314404584a308b6313468888111b0a31240d0821b02362f8a10dc08b08b6313468888111b0a017c40c87c7094631240d0860b188e305c2948b2d17c631543808c5718b2106410d4c17989a361460e80371bb1305672e8c4e9827304c6274c1181163044609c4971895304606f8c4e8eb73a7c27640df811e30443ad8c131886314402e8c4d0116157c21784af00da19dc752845b188e037c5f14c139886314462686010e0a311c62b8c59034a1c9c60e8c5310020aec34d8ec7100530462238c5118b21c1442fc85f09b51d6e624808b091a33cc382875b19e913ae6888df709d52ffe3588de88f7f01a43df421b8736086c1ce4a6f87f20f0a4d2c4190d660c323e5c419061d08fe4d289d1047e1f2c3fc840a90bf1c9c62b485b86c6061206fc0a9034200cc40188070ef21dd441180df018213b415982810d2a0c1c42cc41918b120e61a0852a8f7f3acc04d467780763a520a8c0d102c1023e7488c5102a23044626808b02a2023c33b8cc5011608cc02d845b19a620e442f88588eb733dc39384da8cef116c24b848d198a335411987050e0e216c3008cd119ba336c756861b0eb6211c1a787be811f05446088c4d011605441348677187a331422d8a6f011e08cc5ff834f1b4a334c66a8c251a22128c6dd881097ff116c7218cd294df08cc3828cdd00ba334c66f885f0e4e336233bc08f0466116c24b848d14de19dc5ff8c150e0a1c1c60c8dab182d29be61d8cc90e0a1c1c6668dab199519de66a860100ba1c1438386770bb2216c3188849108e36146a88801043230947578c3c90b71a6c42cccd919ba1c9c66f4677988233c46d58cee82a3097c672825f1826054412f808b189a19dc66346d388961a6c71b467780b6097c119845b0cee338441c885f19d6339c3938cec8cef1804119849719c63a5c383861b19d233b436986ff0e4e0d3c67388590576))) (q (ReplayFast.packedGroup 6 0xe0018b308ab717a46d040039696000c35c85e904660eec43980d10e6d000e5a580030bea08cc15086bd0cbe2c3c7b1804d009214ca001cf6b01162c145838003000e01c458e855b0202040c35b8b188ab708cc58786bd01162c145848b27160e2e840018079172214e42368b5f0056064402a8e66800708cc58786bd01162c145848b27160e2d7c0158ba1032201542c48e53175e156c58a80030ece021422d846d10e22e42001c53b032201541198de30ef21e447208b91199a399415982cd069e2c740018164962b022c5828b07020233ac58e8103020e2c6425f8b9e961306dc2c481b500ea0dd41b58d830aae0622583c23b16591af604586bd16d22c2235ec08b160e2c3c1198f63054201240228025009a2c8435e8ce716062c7c5bc80531e9a2c8c58a8b7316ee064c40081031cb52c865838233000e37ac5954b0f84662c845878f63008a01342624b07960e2c22587cb0f01162c24590823301162c3c5ad8f5516d23cfc24a84d696b72d745844b0f9642022c1198b0f1bba2d6c5b24ddd84660ed42fa82a10cbe1c843e5c6bb0f952d961198b051eaa3d646ee8b048d6f06e435b4b0f84662c3c0038f631642022c5b28b0500f201c426b4b6584662c845adc5e916c92c3e590808b04660ed45878b5b1ec60a84022865f1ea61c8420c8f41860e03bc0914b5b961e2c841198b5b16cb335c7a04b5b8466022c5828deb16422cae7aa84d8961f022c2f485f516552c165ad8b05161d2cae7a38b0296433da427c8b2b1ed61af41198b210bea0a8466c8233168e08e45978b351ca6197c5a98701169d2c867b58f471ed608cc5904b2b9ed608cc0038f631ec92c867ad8b64963b2c8411d8b1c964f2cac11d8b269ed7022c5814f6981162c0c35e82331ed20a841878b3508322d5a7b4c2331ecb3d1c7ad84a716cb3cfc5aecb65046a2d727a3cb2d04762d1a5b4cb7904762d725adcb5b16d208d45af4b5b847208ec5ad4b0796f208e45b24b05960e08dc5824f3f8d72184c7a34ceb837206d416680fe962f066c04d46b7854a03321b9c61306e5022e59a8233011606a46758b171ca6376c0d4819f0b12394c2ad85e91cc2184c31b80d10d6d2c5e045819f035208cc2c48b171eca17a424c8f3f1cc12c5e7b282331ed22c5c5984f69846612ac7a04ceb8466019c035806d19d63d961198b311ece3d94596408b81162cc2675c0d109b9022e1198f65011606dc0da8b2500d206040bf836f06d62cb47b386b919d53d9601f8f6299d718f42c48499095a155a045c08b007a01042c48b570e2e14c258bc6b90c7920e635c85e919d519de376834a8117053c11988391eca2cc44218f69014219dc2628589094a128c58b848d0ab2078c7b3808a9ed301b459888431072135a7b3cb2f046e2d1a7b2c2331ec62cc241cc839023e2cc241cc4bb0466162405184a910713d8e1508eec9ec337f473b4d7d8bf235f27afc80305663d7a3dcc5e306561ee27afcd51042d112e231844a9ebb010c0664f5b8d86098466c411d823a00ec04f4f599bd613627aac2cd00e237ac7aa4f57846a021a715c2bb0c0a38aa713ce27104117562ea82390c613d5666684d49ea72cc435d8b569ea30f2c2c68e1c9e9f350c2034f4d88f6120c5bf4ccd80f233327a5c4810bb608ec6a44f498fa61fea35bc6b709a93d1e2f486389e8b064429c8e749e733ce459c4f43885613526d0c6b50c6d2c5e0db81b9085201040114b13836e06e45898da1162d3d0606884d49e7f3a842ad4b17804e00b458b424f8c26093c31b4dd79bae0302799cf330f752c4e01580271625113602c844c9c0719147014f3d885210ac25a48398a5a06dc2c4883902993cee38b852a9d6f021c75b87689e732cf42308b46830f18340c34f37886a37f40434f358b223c3a116c61304593cce40584389e6310ac26e4f2f87ca101a0e4c157039137561ed8dd48cbf0cfc10146578cae197c2e845f18be617c42954f2d880e3cae3f287f89e53163474b4f2784f60b82792c42909853c8e37386eb0ba13c861fb817d1b813c7e1fb816f03a13c760b88dc09e3719842644f198b1a3c2278bcdaf09853c562c68f091b021672789c58d1e1236042cf47878f0e20f2788c08302213c3e0e682938f521672147c29307420a3a786c0cf09b93c2e27a84d89e130f4405e81c097b7347c5ed84631a4d3c1e2b5856514350b8e1e48eda84430e34110826685bf0b8c1dc82de9e0b01cc22c4f038cc2130a780c21d06f93bfe3428efc9de31bf47784efd87fa1cd277dc73b0b553be6170824705c93bde18883c29af30fbc6bc4ef587ae1c8a1e9c3d307221072779c07104513bc60bb837a9ddf0fcc39e841c9ddb17d41024edd87de3b72775c7490e453ba62fa82029dcf083415e47098e123b9637787369dc7080c2fc85f50e493b86177841e9dbf193476d4edd85e634fa76dc271052113ee3a284fa844b089470947f18eae1fc22ccc5990fe621b2763c3dd0e760fe439187330e6a196c7634ed987f23b5e34187349dab1bcc6b54ed38c5a1c3a768c73b0b51073e1f4859302ba1bcc0e7835b1d9f1f943d64ec98456362c34784da9d8f18543a84ec58d0e0b7275fc7ff10dd3ad631686a69d67143c2ac4eaf841a0d622d3c5770b4d3aa60a483469d4b01c40114ea389fa16aa747c3fb1d1d3a7e2b085a09d2f) (q (ReplayFast.packedGroup 6 0x1cda806c2e504820b82805c7f508153f561db8fd4a01339f40dd500782ce38527cdcaa10b263e6a802c27d0c95400e34c810ca00318ac388445389e2114a7a4c6890c950b8e6ee8f4905c53ffe6a080d71ffb3e742c181cc866f3c4419b4fcd8b26351a788c3871fd13a0e7e68a64866f3f8c7418f11066d3fe66b187509e2304041c98feb061e3fe47884ffb817a2f9a7fcc40b0fee0f2c0a487fb0ebe1f441fe83db07262cc47fc83c304de1a4c2a884d509be0f6c3768725069619340f48eb5051a29827fcc3fd07260ef43498e731f22187416e4f1182920e4c53e8fef15fa18f43178c72866f3f8c7418f11066e3752775c1fb0685389e0fd8348866f31a420587f702923bac1ed8101061e3fdc19b8717068d0cde0a4818b1fee1c5c1a4823305660cdc1d2824104ae308462e8bbf190e015c014862b1c4d3fde1ed8fde9dd71f441ed8aa5017a1bb40a48eea9e233c447414ff58e163f1e3778e729e2331a41ec82e70dda05247e383491ec61c92741cfe31fd63fcc7c28de50ff61e0c3fb878507260f2c7418ac714ca2a1405e81bb02663fbc55f84e51e213a0e7c28de50fee0f2c3e8810106163fdc1e58f851bca1fdc3e8839307b63fe47418ff515253fe61ed8ff514c13fde1ed8aa51feb02f476d864d1fbd3fce0808ff1861631a2775c725069219347754fef8dda3de27f6c3111c253a0e3168d5b1d0631ca7eac3191fa93fae3768d6c9fd30c5c7094fe78e7236327f2c6610e453f8e1ed8fe18cc23f7e37687249fbb068c6e04fdb84f60f0a7ecc4db1cca0b927cfc1e71f3d1a163428dd286eb1a4c1ba4fd784f20f0a7cecd410faa3e743f44e9982da3a627eace151a953d561ff8f549ad335a43d74e1581f238527e9c15d1fa3164c7e7c4031a86072a7e0c7e10faa08347e04fcd94423bcc53d4fcb84de0aa27e4c3ab056e0d626aec3eb039903d607d80f481ef06dc18c8d5c81e303dc0784fc783fe05141a44ef381ae0fac7b54ec99de63b227e2c7d30f493f0e06781d29f833abc1d582bc9f7f340c67c82b70fd13ef63ea879e9f7700840c04fb98aa213527dbc6dd0e193ed65158aa113f23ece1f28f4f19cd132e21d84ca9f630f8c1f28a369f5f05241a44fad846201c46a54853958e29745758aff01ae214a7d5c15903293e6e5498aa11f3628aa7d4ca1b02ba27b2078c0f100453e9e6e08d6703093e965068ae702ae29227d1c31b0db53e861a28347009208126cec917123617423cdc1950f361ff21bac3fd1eee09d407e8db71b3a0dd41724f9f8632008a7cec2bd06a2071a7b9c1491ef121d637d8f7288a7135422984511eb2162c5bb83ff10ea1cda7c8c2dd1f220b827cdc15d0395154662f858b0c361b5c2a886fe9f330ff437d86f7011f35cc04783c29f2f0f941f08a489f2b01146254f93808a385a7c2c3e31f093e460388e5e8f431e842054f8f980a3e3653a8ab915c23bcc6ad4f8b9c622bca7c4c26f055d3e1e5f38c6f020a30127c2c3e1156936561fe8d949f070c6c1e1485382ba071a2ddc5bb0b6e1bfa3dbc84f0f6d19ce429867299970f6419a8cca9aa7354c0f94f8180d608a27bfc3ab057d3df61858c7c9ef702cc13f4f79887615e42994f7787fe1cda7bac6910ba13dce37b85d09ee314442954f6f84f2192a7b6c1f31aa608627b5c59303993da634187369ecb13c46e74f5989e2131a7aac0cf1a953d4e06b8155038d3d361fb83c29e8f140479fc43b09853c1e0ae8ef18b26072a777c66f057d3bae0f4828e9d9719f434085d09b5709d41544d4989ca36aa3a6c45d0e99334e2408d4889d7117427542438486334a729ce411ca50d7e230835e96d300d45b44639895618e2595c467165538ae02e8e2a8bab18042ea4df788ee37da66fc61f19bd396602f8e588da7119c3694cdb80ba336a225c05908953b0e1fc8ef09d6f15bc7834221811a08820e4c59303913a5e1e78e968f7f120c3df4cef8bda33ba678c03119e1216e096885a942f15ac50b4e3585ce38d2758c24b1e7d39460328e509d4b0f5c7774e5d8c223972726c4791c9939c60348e7099a3094c668483b808620ea687cd0f0e021c146864c19809a306272dc3d71dd521c603c8870841301341044e539ba630f46ab86150dfd39061f88f1c9c6b0ff4348821f0cd538ce2c683cf0ada16746c08f289c270f6c0a486ed068d383610e8e129bbb0f242014db787f603f40e84da18c36154422c4d9f9d8613126c1c58f0b1a1672675cdb70395339e2c98157039533560768d4a987b0ffc3994baf82de0fdc1bb4ba18d06374a5cfc2dd05c202bc7524b7796ee13625c8c66d0e452de627a84c696ef37d403984d496e70f8420143a5807e09547b1435f805a176466a85ff005a17642b48ecb08690d761af83a506b92da6195813c9043015c4104b659aaa3982435cd5510d518e630982511d9a141c31c4b5f8ade15b42b48af896bb2c440818b1a96b713045a54b2b80ca1b4a593c253068d2c8e01c8eb09643367c10b4b1f89e2135a58ecb311696010c35b4b1996722d0c22f8b3c962b179458a4b0f8bca00e4587487380ca21ca58ac03918792c3e719832b18912c262708b4091e706dc0dc88f111e6008a583c02d1d6d2c1600b8e0c8d7b191435e48738c1638d23bccd53105d1af61da865f0e4e1d4232fc3bb077e162436d87170e65) (ReplayFast.packedGroup 6 0x199c340882118f51a063808de918e5088e1c7833707ea0c5c1ed86810d6e383410e837904462c141a281fd166a2082582c31707b61b9c37587170dfa1bec3938821036a16240db81811a6a2c12410cd631f31088e59a83db0e421c8c32c8c69071e0cdc35b83171c1a1a041fa8d7307860b2411188771b9a005c7dd452b885a10a429546b782023fac7f18ea51f191a163768fa08d033fa419bc38f1b1e0cda2d6c7390d090cde1c782b306460cdc82085ad104202f482083371aa60e6c2d68feb06460e3c15988210d6e1a041f28de50fea35041fe8a9313f22c740aa86930782071c0678ef89aa73fac2d68323071e0acc19b904110421adc59a80bd163b3fac1e58d551f6920865f48be70736094c123826104be08cc5f18be517e620845d946b7817a2a5a324ca511426055457045ad8d6e0f6c1c78feb02021bb4392864d0cce196425f85ad1aa6094c32483bf163a0d2a6a9c3db0dda1c9425f838f166219263498fb88b5b0ff47ec85ad166a19247c18d731c2e05ec2e8821f05c91ade19b90411fd60f6c080839b1fc23e322a4c3db0e410cde7f585490d6e0cdc54b80bd1aa60e4c5f44d539fd62a5c05e838f02022f9c7f3830e8d6f0f6c1c78feb07de0e446bc8d3f0dda1c947d083bf063205246aa83491ec600fc0038189035515261ed838f1fd604042a48d5307261bb43928e27097e385c6dd86b7166136ee349855109ad354e19b81011fd60f6c1c78a750dda417c392830f15ee199c7c7454987b60e3c7f58101072235e42a481b9077e36ea2a4c38f07de0e441ed8d7902023fac7ed83191cbe354c0038145007606cc0d585490311397e0808feb071e0f6c1f783911af23f6c18d8d731fb2397c392866702f5397e7f581011fb20e3c375817a9aa704047f580cd0022385c1c783db07de0e446bc8fdb06360ef46b982e51cbe16dc3768725097e354a7edcfdb1b753f7e1e4828c964f2c9c1a54d9b87f6366a7d0c3db1f421c927aec34700920d126ddcf5d1b753f6600e800f0199354e70b80cd1fb200740bd4343901600fc1a148219042176c0158d529f1b0c3c6344f7585ca399426e4f338d0e3c2a775c36f03a53a2626c84dd09e215526f8c15902aa29622e4c5c90b821bfa437c43b0a591f9e3f3886e9877187437f4bbb83ca078c16e480b8686418c102417b8d1a3dd20bcc17b02f2008a324c043008a0d222d6c3bd04f603340218eea871f0f6c7f5905302020e3c1c18385060a2cc41c3831707f20f0c2d68be70dda1c9432c8f7b04fe301400480110206026c5de45ad9fd6414c080838f07060e1418283db062e2cc41fc83c30b5a3f7a1c7cfeb20a60c8c08083db071e3e347f1830b0c922f9c1cd823310162ef40818109004e301463786ed0e421c9463c8659097631ac2f08f7b1776311479981f297772cc419a825b078631cc3948df090173fac324905302020e3c7f1830b17ce3e341cd823307b60c8c126825904ca316c6228c730062176c0f987bb10161bb4390872518f21c043838c7b18e21c9c7448c7718da2cac63784bb18d6118442c4649a0a60e3c7c681011fd60e6c1198fe306160f6c1918bbb177a192462286ed00561c9463c84c1097e178c6358c3b18dd192608083db067e07ec3928e17097e192261dc475187607ca5ddc1011fd6414c1c78f8d07363f8c1858265007631cc70b80cd10ee004400d801d013a13c45bb84d72076125c63c870718e10e3e1ed90531fd604041c7873d07e641cc20f4bb997822eec11b8bb8a0e73b5c18450718cc22de2324cc05020e31ba059c0b30c913e368298feb02020cdc1c983051f1941be39186591a0141b6509856915e53a463798e908a2f145c2c5506b9a821f540e382bd029e082c1bb506989e221c2777c20b1ddd419e3d690658f3206526ddd0631b760d0a831c3430bf20d1a830c68309ea2dda33ec0770309195e27a84d90cfa195a7a6c3171e993e861a285f51f41414e8208dd50e72414a82fc6610e493f167e282909c4f051471347f18422083c3f8505d97f633e470b82b51835050e0a18346a08f0fcc823505b9aaa2a8282cc4c720af130c0238e16a0ab1cd4344868f1b39414e0808feb1fe137d66fa80071c2d414634184f51eee155426a411189ca0442827c62b0d4d3b2e7658f0aa09b1934391502187d61f5481082c2a0972cc46aa50499ef60f0a340c0bd1455195e27a84d90d02174432b85f70985411e3a08ed6a0571834815486990d21fe2111c3f9062e1bac79188750445410e34b8c8a99d7164c675503b8d1240ea7c7c62d208631ca7c6cae114ea2ae47c68f8f1ab6035c1148a5102da074a822c4510ab1410e31b860f1ce5340e11b8c5c844b05cc1124d01987a374c30a8ff899ff340c680869719fd410639e8dd4a07f0fc420e503d8e6a1ccc3448874a0771a3c79150398d260b927c8c6931ce618747c8503788c22f4281ac31706ed40ce03f8b02a06337040378d4aa05f316c60282bb18ed40b670a81d09bd337a431b902b8c1e1cda814c45109a9409e31b8de90c1e1cc2772c66f1dc94096272810ea0470c641e150079b82401c6a550218cde1cd280fc2e105b6186480ec06b1cbd406e0408b148447088c1bc50198c9a1a9a80bcaeb0c562b9280ac15506b50666040856f0331404e1fc86fd1ed140466aa8a589f5b0ffc7d6500f8dfa)))) (q (q (ReplayFast.packedGroup 6 0x1fd43fb87fb1a821e0c1d683fd1ce61a4c37780bd07a21e140dd81331e1216042be8d41044609cc51f86b71b96072c3d28ad9140a053c1a88d550aea2cbc5988249035909ce3c28f090b0215f405e83d103761f8415983131fe604e41ac87a504de082c52e82e5019e043408584e504e50eb605e83d10f0a06ec0998f090afa3e5c1fe8223159a29247f981390d26351c0e5826f141a033c0a782e105ca3be412481aa85230ff405e83d1044629445698ae115ee0c4c73986930dde0a44784857d0b021e943bf83ad019e13742a883c11df22cd21d6c22315a60c4c0e7810d075a2bca3d2c3e91a821f843f481cd06b209bc6b7429187d2088c5698313017a0f443cf87a50f4e35043f087830fa61adc1ac8af304160a44067810d075b137c272902915dd0a4616f82e504de0eb41488b37169a098434b8b488cf31b7c16283f5043a0f4411186790f860e3442b8a3f07ca10243fa87f70d2635043c28f090afa07340e580cf029e3cb41724857858a2dac10e86df0cf21f0c1c683f507a2215c1f284090fea1fdc6a087851fe63c24137857d039a072c067814f05ca1c9c7804857858a239447486408f870fd41e882230f8628fc50283e508121fd46a08e7319ce1bf456c47c3817a0f4420587f70f0a3c240dd857d027227b46a383e5019e3fcc13790388cf3306c36f82c5043a02f41e88cf9071a25844b282c50c8331741a782b31ce61a4c6458605042a1f0c42b86790c82190c43a8667191133e61118ad314a2284c09c81bb0f461e6467c8cfb8dfa39ca67cca1315e641b40ab81948ec31d8420545b382de3f0a139c0bd07a20f846ee87f70f0a06ec01487f50fc20c4c7f98d6b026a0d640ef827300aa02243b487670e9e35442d98216999f0b3c26e906909b1306e39e8b6a97f704e460f4b6b9b1a0b123c0c64d1de91b7e6c782c48acf0fbc77042c58f9e159c1628a2b150a035c1118a8b079e040436f873d152e0c2c5988d470b26416a36fc56702023df41f983d70e461c8433386e520a9159e16285670dbe299451b87810f9f1ce476b8739075e3f923c0cab907ca02f41e88223155a04041858b3108121fd43fb8d410f0a31a478481bb0afa04e46aa81cb14022b0c0ae838d15691b7e16285670dbe09c411183d10e721f3c1f5878115a6353c1f580d704463ffc81083f915991e061f580d707a209c43c08ff30cde1eac3fb81cd0afa1cd478483f90f3e3ffc2018ae08f9f09c41118a3f14a23ec47f986d68dbf040418586de8dc30fe480746df82022ccc1388223017a2f9c6fa8c0501ae28fc5288fb11f321b5e3fb8ddc8acf02f41e883d7058a088c2b38a3f155a035c138873d07e6408482687cf1db5159e2b383d70e7a0fcc498892d0e6a1ccc3478dbc8b6b1b7c37085b48acf0b141eb873d07e61cd4399866f0d1e1a2436b878107d6159a36bc0d70acf23944748750858b1b5c16289171236040433081b51b750b167ed86d7150a04041858567152e0f8c1118a8b079e245c48d8a61036a37943fa87f70fba162c288851307fe2fec05b8ccf15263eb41898b6b10ee3f7407980f91c2a365c04884450a66013c36e82c496d72dac67c8fbf0fd20ad43478689183636742688d9e999f0ffc0da858b0a2605bc0e8902d088a132426286590cce134443a8f7697f71b5c0da8a851fb62a5c55283e31bca1fd41118a8b079e1fdc3c283ff0b16144c28887fb0f0604041858567122e246c53081bb038204cc2c08ccf15260c8418987e904de3eb41e18bfb10ee3f740678e15021a111426f85330e3a130a5fdcbfb20ba02440228266999f0fdc1c6816f17f6074481680cf008a011c0868ccf19f6139458a4567952e0f8c1118a8b079e27e409c8de5183e1fdc3c281bb016e06d46aa85210a3a2a842628c7109e2159c54e4e378cc241626ddc4f516f2130c2c584450886144470b8eca8daf1b5c433c73917411e061388ff31c6d1b5e7ed8223017a1b5c5698adb155a0f8c138887705c6377406787f50ff61f543c1900305851b5e05e8fdb02020c2c36b8a6515722b1c6348877019e219c7c2838d0f022802433c0bd07a20ffc0da84070fee1fec3fc87850f061d740dd810d021604cc09c84df09ca01f45008abf1fba0e346aa843b1ef212e455a8ac30dba1884379870a8daf02f47ed810106163fa443b80cf0dae0f8c1f38a7515c20e34509878197ce04e46dd46d784e202f41e881b51fe61e043eb87f710ce0434161840309be19bc53a8af71eee139434d86ef15de40a4387858b09aa41b436b861b071a1bfa7f9c0bd0f0a3e642c08f089fd33f6c7f94fe196d61fa27edc3d70e7a06d41f88d7320dd3eee03e810a9f330f443c287d10eaa06ec7c7c32505153e363fa8ddc9f070f946ee4f2d877a3832783d0650f453b3e169830a85af144c288832081670b5c0594dbb9b76307a72fc569032936ee0218e169acb04d409d87589aa705dc37e8e30840f17bc10343a7816e373a162c1e9065d0b0616283a70581340e6a08ef31aaa2b62265c501099531561f5906a963b3cb46b54b0583d20aaa410c03d02991ade1f48f068d03355457345fb809a17ea1c7c15d0b260d6c76781ca8707100c6b2832e8027002c009809a855b0ab4154804518a90cde6818c8684470e3c19b83f5062e0f6c7f581011fc6088c1c18385061e2cc43768c790e4a) (q (ReplayFast.packedGroup 6 0x3f32046c08d0446034c1e581f71f62042c51f8aad1662102468187f48217034c0fb8fb10796023407d82ab146e042c59884090fea35041298d55156a1adc56142ab81a607dc7d8808d01f6042c1e584090fea35045998b310cda35b436e82530d020c4c1c187e903d23f2a129cb311ada1b546b1866d07f235cc3748d4e83ef0ffc0da80d3079603ec111810103ee2ab41f183c1172219b46b687390dba2b6c20487f50ff21f543ae8877019e18fc0da866f1eee1bbc229870b0c562b5a0fbc1b507fe35cc06983cb011a03ec1118b4d1f5a3e141298931156a2dcc3fd87830cda35b436e86e90dca07dc1c185d103d221dc81582ab019e09ac05b8fba84a7042c0698b4d0796023407d822302021ce443b80cf036a35b436e866d1f0a10243fc875d0fea1f541ff87a5078609bc161866f1eee1bbc129831316661fa2129c66f0e16114c80b41f78f4a3f5a0b5c6831eed042e0468c7c81a7088c42b8ad31572023407d80d314a2035c0858ae10626073c8258af28217362c5c840d58272053460f40d38446215c56983cf011a03ec1e081f71eaa088c55c8d6d15c20f9c569831307fe06d44b0896501a63ddc3378c691fba1e941e18fd704de37243f5902b16de2dc43828b6c81a735b43728b910e722bdc33683ff12c2259439386090dfe40ac63a8c770d2e31ca046c08d10ae189c07d82fb04462e443368d6d0dba094c7d883cb080a1fd43fb87f91a821e143ae80d3147e2ab456d8acd01ae3bcc7a981cd038e2b64502857d029e06fc09986491c61034e42b8627011a03ec6b68b9104a60f2c7d884050fea350429187f70fba1b7433682fb0216034c06b892d12622ad418986b706622b0c099850f0aea18246aa852d0aae39546ed40d387963ec420287f70ff21d743ee80fb050228dc47188e71492034c06a831307060cc409a813b0eae1eec6ef882f0bbe1c2c5a586f32021042e42b8627011a03ec6b68b9104a60f2c7d884050fea350429187f70f0a1fe43ae86dd0cda0bec08581cd038e15f40a781c1037e02dc099816b0c9238c442985931585214e6a08ef315ce0e0c7ff877983d23e22324c6ef0e4e1c34385855f1bea097c0d6416b92fe260c42986091c61042e1e580fb080a1fe43ae87f70fba1fd43f08d6d0dba19b417d88e511d22974524831307060cc40f4813302161de43798a590a1e15d4718852d02ea05ac3244779991e35ac386825f029e157c0d6410b81f635b436e83cb070607a447488e711c623945c884050ff21d743fa87e10dde18246b5870b14b2057c310810a8a47088c1cc8b350b16148c6108139140227b42878ef31435094e1118ab915a6294457080d7079e0c4c0e78af304a60fac4b0896504462b4c6b686dd0cda2e4428785750c12246c71887ab02ea05ac3ee8331065e04cc0f4852d0c93111413b8023018a0aba304cd6d0cda1c9c37c8f6f1b91094e56981f987321922046c0fb1ada19b45c883f90502094c1c68b351ae6358c36a8d4f03f217dc2f58c4718fe13246438b15052e032c062847b063a008c0468bbe84a703ec6b686dd172219b417d8dbb08161fe43ae8253125a24c456386e90dca29845d6425381f62e443138dbb08161fe43ae8d6d0dba19b41fc834f02020a0437486e51b7a35bc75b8a6104a6035c4748bac84a7301c606825f048e09841298bb51806302c6008057005618243bc82189d6f35cc4728e5f81ae2c6a6b7c2fb12fe260c6b74dbd88161fe43ae83f905f636f47148a61175a1cdc2688f2494c31bbc37e87270e1a1c2c2af8eb70c4237d412f8a611e7a25ca714c01b002a03fa6fad043191136f64bf89831a9d36ee42b80fb1b1725944b08d6f9ada19b437486e51a9f29845d6c3f90efe1a2439b462781f6088c1e08d6d0cda0ffc0da87a5052e3402085c3cf08061fe43ae87fb0f061fdc3ee87f506260a0436e871706620e0c386870b026a04ec3158627175a377c08587bb0eda39da680c58b0a3e132267cc65b0cd221d23e1c3ff036a35cc3e187228f3704e43cd840a983704e472f4bad850202dc05c82af0eae09bc3dd87e903e220bc5d64b6b8af240ac67941f790ae0ffc07d82810446284c6e081390732308470d81f7009600f46238c7f20362efa5a6c3c101f529863938f6f10e90f061ff81b50781246e06b81c71de6053c7c5463f858609bc3d283c285b318fc16c485781f61f4e1ea873d17211f0e32d8d008d03292477986808f4f15a47d547a585ae162a3bfc5d110ea1a3c39b46499426192409c8c2d184238a470d46df863e0de233cc2e7043a0fd433542d984ea087c16c85d10cba192a320c5cd00420c822b3c3bf1c1d106e33187471de90f066b9829087070c4c1c143ad9b1613721a8ce7d1d2d0b160f081e304d10a460da858b1ac635b433685130a3e132406580c502f240b2139c3f1083503ee11182c504e62984545891b122e0f3c1fe8291152e102c3fa8d410fc21b7c51583e51ce61a4c377835115263e6c189835b1aaa0d640a7815503720f045988b35041627e4172825f0aea03ec6cb81ac86a339cc48b891b14c2087437e8fb5071a1902148c3d70e7a159a139cb6b18360b14111810107a209cc5348a750dbe28841f284090fea1fdc6a087851fe63c24137857d039a033c1fe87390d260c3c170427396d6306c16286790dbe1ce41488f970816) (ReplayFast.packedGroup 6 0x10ac21490591ac62c6459e845d20c1325622d85c50b7a10ac64a8c9f2036329a64acc9508c6418c6568bc50b7a171460e8c7ca0c7116c2e285bd0c6a1afc3608c6e992b116c2e285bd0852327464a901b8d7e18d25e8d01b085610a45e8503788f640da5e8cbd1178e11945e44bd188e2117c5e8501b88f2406a830d0431682358a82ec42920b7140c262505988522ce46b15055885603b426b5053914a088c4a1504d8b22299446d50438b4a40865ab8d62a03710ac214847f08da344a676c4ab19d937ee1b38dfa9cd301ac734501780a6041c24080869d53176c3184c318dda3aa2019c5dd006514de29b8c310a76329229bc5390a6e30e2402c45d100a216280ac4a50bda210226dc4df09b529f680a8a7d0c5629e280ac62d0c5e2bf2808c1a901412c5e0348b16964308e402b8b20a01f124c08f8dbaa017017c08284eaa00b017c73c4033806610d2801c11f01451abe4018de30895183630686ae9fff1da473bcd851c97176423d8e4a9c8b338c73b42d988560b62013c0270212021a6bfc47b1afd36562f782570542080a329c6990c860a243294d2d88323912590c6011641310e5dc823b0472310a1abc3e5078e0c4c20183570fe9348e09c8f070375346e1f1840907420b0a5efc3e50b22371a5ebc3f51b292f3e5e78bd71a3611e46964bcf979e2f7c2318d22979f117c2368bce9f2b095c7ca4f5780563d5a7cac29f1f293fe629a8e08983b12ac60e4e098c16382260ec26318393fce301883e9fdf311c62e8235177d3fa601c81f49cfb39f469c4fe58ada16827f0c15507d20a4a74ac3d71d293aa618b83871d513f6e351875f106d3f5e0da8b4d1ba630f433386590d1e1c127eac1b51aa93f2e33087390e3d3f0634784d49f7f1ce47f24fbb8cb2192a7dacf2b1d3d3eae33386e90e493ea61e384069f4b163c2b0859c9e530f3c0df4e4782923fba1afc05906bd389e1c98e26849f17ac1274e2f879e3ca2346c68d2009207e01a881e982b08e47174bbb8472391a5cfcbbb173d21960318c1481c301bc07046bd884221922e1c5c30d793dfe1e58f988a9b15347bf4f9b87a207026b7cd6f0b453e6673e81c09803035c6004f8b87ca339a6f2c3e51bc9357606b8d5c9f1312242bd4f7f80ee11627a9c011000e03326d1cda30b3d3be65e58ef917b93d366c783049e7b0f6c3924f2d8b423cae6e1840a85530784154414387b2050c1a2834903ce052c7ea414387b203e407981e103fe38547cf8142931715ac4c548b78a2622da4c5c56d13153c9604081969def06d47a64d2b87960702690cef71a42118c69542a983ca0aa2787cef717963be62308bd29def11bc23d8d149dc30f6c791872482e30ffc0b88dc09c930edc1a54e2b83c238aa0b8c3ff1eee3c746ab8e4902e13b2e2b58aec818f031c01148b7863222da736c5f51cd93ade37c8e72866f0cdc6234eafa0c22de2741cf7707fe15546e04e498b9e171c37f4e2b83c6099a6fac3e31f8137c601e834a9bdb301c641810517d136f605482371c5536ee036803f013d368e3d481ca8527164414981ca9b370f946a24d9590ea1cda537c31714dd362e5478f151389361e0a2813f1c2935de1de83b3069535be6a0900a9a9f0cfc299486990d2102a681cd411b95302e3d481cc98030fac79a4bb58ac2293a5c8c59107ca3c3a5b8c58f0a7d05c60b890070b9a171437f4b6f81da3c7a1abc3eb06ad2db627b84c6969b368c38f87231b920ebc347873494d30fdc66a4a6581da21da3abc3d707e629a46dc86890d1e1ccc3ab890311fe29925a5cc471d02321a3abc0030ead1e0613882be80071e040014b1d9b921c82534ca6906020fcc6c34a718ad2055c8338ce694d336e43478689011a22944508a6587e61ccc1eb875086af35043f087e9038e0ad41ab4a61816e132248dc91b1f4925fe27884c2923737c47d4485780320c747244853873232423ddc3e116391e965f38bbd02063012046c38301191d5e6b98ff88e0b358c6f6408b81160aba340c26904ce026431a4679872607ec04882668cd71b641904649862609c41f382c31aee1f62320c313071f0fa41c7408d9b1a02341198101061231f231fc20d1efe3aba313c3f11b8118260f58c448a470f1c1984453829e35aa16cc61b1bd907de13883cd0ea9073e189901481f71f443aa8327051902360fb8857039e29d416c8a2107ca0f2c48188ff011a0ff407d84090fea350473986930cda35b430490050dd21b9453d877f0d6e29c21c1c3dd17210b66046837501f50aae3d08e96839f023442b80fb03ee0e0c29182e7039e1a4c1fe82751b2a2eec33580cf041639cc11183cb1f2e101c3fa87e105560f7437782d9159a2cc477b835885b31bbc1e583c11492182422941cf87ba2944570869304462b4c189896112ca0b9c1fe8d950cd6033c0e78af318be1bd416c45238d2619e2229cfcd15cd10165b98f2b06b90f0618983e116e63cac1ac438381f6023413a82e71b350aae1118b3105550ab66a18b7285571904129c3dd0785023642b8223020202345348a6514ea0f3c1f1825303ee10243fa8d411d06412c39c830c84a7215c0468a7514ca0f8c1118a69079e03ec08081f708121fd41ee87390cda35b418682ad04de0f045348a71072e0c4c7f041f781f60f745c880fa811b03ec1ee808c8217134426340d381ae))) (q (q (ReplayFast.packedGroup 6 0x25ac273851b08ca23542c8859f106614ac5e687850dda04cc794893a8a37157c44588950b36020c474896b09ce168441987851e322444007858d002e10ac46d88d50cda2f6c1cf8f0d1e69003e00785bc80431fd4797400f801e146c43e400f8abe00840078bcd0a561bb40a6451b8a36222c2c688330f0a3c247958911116a38bc7f5893a90fb005c21588b88a37222c28d889510fa0f2c232888312e625947f248b9979e16822e2c4e70b41146e28d85bd8b36020a28dc5c50a3616f4238863511722f6413248b99116146c4ab904d117215b42c68e330b3a24f44198785120634e25eec0cf205d2f3e26f84d4979720c47d24bc99fba40fa175c56d05d52f1e59883c297430fcc39b4983802e3cc24bacc6519760aec60649038266240a4b7c133037d24d63c288331fc924a65e38c58924f216c1e1488b8e7a222a482c5611e29236e00b800f02e1222e00b8db88a3713e428d47a98af212c22d6c73d1b71166e76890430a37005c7a1446187ee370200bc683002d0bae5e58e2e802f005c5d084df085610a44b74017802e146c6b183b50e45007621483d10b1a25d200bc51b002e0bac2d68d6308ca10a400e84c30b4a020c5e484608a37005c2d6855f0cde193423290210e76020c28e896b114e23b2230c2fd12ad0e862798efa85fb229c46d40178e7a0bac2d6855f0cde146c77a80030c9a2cc417e808307420c0428e80168743147448242fd9d4610a47ec8d98803b003c214801d0986132428180cc85d70bac2cd8c6e85d7166c5e78083074216b42af866f0b8a16f421582f905fa0bac31b84d7019e045c4c184610b4224a44ab459b89ee0e862d690610d26166c2d6855f0cde020c3e985a1107a1ffc1d0889511160f2c6f343a18106157c2d088330f0a163421483a10796070428e80b70c9a13221d0c0830abe1684419878510621f542c689270a3a193449a8bdb07420b0c06780d70f512f6e214897594c2070249ac3eb08ca23522cdc59b002f24d42328016926b13c42e285bd085610a44ba86351e72358a2cdcbcf010616b42af8693126a166c27c85c50b7a18d44ba85ad17b310ac2148f390a35166e2c6842b09ae4154067859b11d92f3e83085ac8a3b3f6c2d0451b885210b428e851b0a612f262e285bd085610a431a8f38925320f43ff88310faa346c49445ad8b8a16f42d686351792358a2d6c4f10b592f265ab88998e4e376a2d6c8990b5a32a244cc5c50b7a10ac21484df113212c42578637012e2e8623289729133137c7688083085610a444c896f89ae13146b18115166116b6768808304ca10ac2148561195a1c9c68a85ad12de12c42e285bd085610a425780990c6d260e215842909f212ca156c3c7055a1ada4b9c4df002d229e2c683cb17bd166e2c883eb1816166a00bc42b002e00746f784d49133226445384e312e9226627384e111311186215842912e62f6c230846f179125ce21584291a2640dc693496587ca37124a1c7391db124c639c842b002e007477f868309ba11c45d080fe91d310ac00b801d0d0613744338fe701fd22f62c6840c8f5321dc46a45cd827206522e5c7a91fc916b62b685611179020e47490530b96020c2148943079e25942d685cd0fee1e140dd80b71e3523a623885ca8b5b172c1f183e5126216b447448a58e720e0a238c50708e117364a1840312c9172e4c180830b9617142de85cd0852250c4b283cb12e6229420587f70f0a06ec05b80bd099219b46ce497392862594205894312ca0f2c04184290fee1fec3c2875f037602dc26484c520ba193426f904f12e52f0639e875692871cf482387569187198c6d540838106230c09981391206250a4bec3ff1e3925461ed8346920710a421686ed0a61020e0418bcf12a2240c2bc89729207240c215842917b1240e2e285bd012a024c4b989030c7618bc6434951979e15e40d485c50b7a10ac21489730aea25441c689030c7618bc64c8ca308c62f02041cbcf17ba06a4041838d0af225cc2ba895192a2171421585cd085225f437f86f31786326c2318ca481072f3c4528bdd035215e448185c50b7a25cc31d80830c5e2f025eecb351ac52f665df8c7f08c632025eac3130de60e3a5e9c4f709852f461c88ea4979f04cc5e6c429085a14b25e5cd810b412f1e5e2823518cd11c62148f0288cb10b422fc1b50b150996132847108ca117c5e58c95178d2f2e132847108d6117c5e5845b0b8a16f4214901b193111c6214845f0856324a22fc26508be11dc238842b192a328a5e5c265085610a4653845f19392f1e2158429178e345c23e8d12978f11ac2328d1e84cb2f2c5e38bcd04ca098c67e4bcd995e2f342308429192d2f362158ca0979710ac650845b0b8a16f431d8429195e118464b4bc7885210ac5e38bcb08b617142de8635085210ac5e38bd117961afc5e74bcb9a4211b424184791a2d2f1e5e88bc717a61afc5e68bca97a710a42158bce979b10ac2148bd508be11ac5e64bd197a22f4a5e5c42b08523be25e3c5bd0b8a116c5e3842908563c3c31a8bdc978f16f42e2845b08562f1c22f8bd8978f10a4215845b0b8a16f45e38bcb08d618d45e64d15885610b42ab4bd5978e11dc5ea4bd988ee18d45ea4bd3885610a468a8bcb17a611745ec4d15885610a468e846908ea345268ec42b085234742318d24993f16441f48da29633) (ReplayFast.packedGroup 6 0x2fac2928bf0866f078c5f281e117c608cc5f3826104be2fcc5d985db0c02015c7b642c1921204e4456408f804204040f1800d002a078400d808f11de0b040668be317ca344c11a8d151766231c343809a811f00840478215842a2fa2160c00d003603345f4421383c6078419b86c11921023e01081010b8e16fc0f1800d002a07841a7821517c62f940478cfd046e08d45f98bb315f6217c60e8bed17d620145f7408f8042085458882130202171c2df85cf03ce23c41fa808f07ae23dc5f3830f17f219143a2858d11fd0856080800d00360332109c0210202003400d82b3019a2c445f383ed0609008605e80208393366c20540218e7e23bc1098385071a0e2448488ad121e0f1c0e48d8f118e00846a08f8b19f6244a0e4c73f11de084c1c4890f07f20e1448483c7071a22b41a7890707c6100c3fa87f91a821f543cc81c91e42244c2b488771b82033c0a7836f1e4a065c39b81090cde364c72182c08393241c08088c71c52035c0e48c051226404c18542138202084c483821507ee231c71480d7180d085610981e318ba07846238b350e7e23bc08081e7069e0de41bb8d73042a1ecc3da8d511092302464085550e8e31a4185841719211d1e22d86950c661d1c643421580620852109c1e1188e00c40f18c5d166a1cfc47785c70b7e173c0f3834f05660fd4706808f06f2084c3e087b5042b07c46ef8c890bc61c746464213981208541098c810c022ff42aa8c8709322efa654c3d71ae52ebe63a828918891cfe05e82330202003400a8d13175e231c67c8687013622b403f8b0307da243c654873e87db0fb42098d728e7f08cc1ce46878202078c0f2838707162424182830f121e0fd41f283c708061fd46a0868705ca033c0e685911b1a1cfc48b4baf846604040f1800d002a079c0f08d151fde2ebc04d4d1587ee06d411981011ae6104c7a64d1382020d3c6348cfd83c6316c0f08c4503c63784119800d002a08d45de8c171c4a027c04d8afb10be30ac638845b034a31b463580610a72307c2f286bc99f308cc05b810103c6003400a81e100360cdc7f78afb013e31a42558ded01fe0b4c26a4ca9880232a41198101001a005404d8cf9178932a60f181e100fa01fc7f78387195133e60f181e1177a2ee4360830e995f02f44774ca9817a22b232ac6550e6a0ebc3914c4f90ea36ca58fc6f90e5d22d63768c4e8f0f08746d342e185c222d416d410f821e1e1c2cf492784462762313c451163d037e1f890310c4e037c0da83d71cb61d2474a841d0532249a653c15d0de60fa46ac4c99862e0e1c1a34c9787ca3d3c6ae427d84fa3eea64ac1570ac60a4a618c3ff10ee359c4644c0b8c2a1cca5efc6f90dea17425edc5631b052f666e1859c97af16446ae4bcf817a3f1478c4bcd9f5606d42c5851109b2135c5e68b1d0a3e1c925e6c4d909ae2c742614bbb89a2374a2a4c73b0a912eb639986150e692e7e34786890ba10a9e1b58f8085370a6c15383c29723023445047a1805a11d402b8f36801f02bc021800e8c8b1e8478446158c2a1c8c3228750969b0e746344b2382721e840dd4b1d8c8a185c2e84b19995630340838bc2930705a40b9801c92e71a2426c46198c320b3c6fd822a801f003c6a6496b801e2f5a4afc00f1fad255e0078ee09297003c7cf4143801e050a49ec00f1b0d24ee0078b1c9263003c5a64911801e33e20bcc00f02f1240e0078e988eff003c3bf48ed801e2eb20bdc00f02f523a6007903a8caf003c32b48e1801e40b246dc00f200d2356007903c81eb003c07a48c9801e3852078c00f01e1023e007808e90eb003c43a48b9801e2e7a45ac00f1c05170e00785c2912b003c6cb488b801e3c8a441c00f1d8d038600780e084ef003c13b487d801e3722416c00f10591d4600787508ba3003c2e84023801e008a3d4c47510b11e7e2118ff28e9b015c5dd851a8e8f1804754470980da12346aa84588b7b041c407459b84aa403a2accf611b49153630580651a921d34754421b84360dec114425180d609440d3452b99e237f4013451b80ae3d5a26dc11b1c7911c60fb87f688cb0934808415382a618c2216cead16462122214c25f20050bf630f854c84cb0f941e5858d1f31031e3a380030785020e0548e58803b003c06180c6802f13e425c400f88520074232859b010624c413288ed001e20cc41b87850ebe10b41cf858d038202dc00b88830992131432684df0a061a9c31582fc802f166c041846504ca1634007842d073e20cc3c281c1016e10a47848d891191003e007846504ca238400b859b1b06020a216c26508ca00742cd8083001e23842c78017085716341e58dd084cb00742cd8083002e16345c880cf1305003e0078575085a10a4296842d0856156400b800f033a321200bc59b0106003c232842b085a157c00b856111c215645e68d63033a2cd200bc59b0106164400e83e5002e10ac2c68265026634e43cf87851a8220cc0e6859f019e136a132c55f1799007628d800f003a0254215842909f21ea200ec88b12ae099400785751116257c44589570a36003c295808308e225ac31584e108ca2354132855f002e10a42168d830b1a20c44198837106a35043c2875f0eba1adc4a583f9003a0f74618893b1e5204cc29886dd0e110076445891120320072295c88b1632255a28dc88b112a166c04188e90b1a)) (q (ReplayFast.packedGroup 6 0xa461fb82908a470ff47c842e387c60b8a285c3c70f7514261668cce8a030fe43bf444f87ce3f220e7c3e9039d107e1ee87c2883b0fe446a44178b9e170a208c4f71aaa135c0dc81b708ae007401183f3888a13121f7cc5f04fa2f7a1e2c4f709b10d4e1eb83f306a50d56287857320890d4e39e8c0b0b590bfe2738fb485db39cc349827d10e90ba639d8bac858b171c2df850b05890aee0f18c6703c2316415d8c7d181e0bfc1818117022a04645e28bf9195a08d402b8f4b11de32d414486b9197100c601882e881570a0c05582e99bae377a162c5090c6905fe1ff817e856b17943d0417f98fa042c0bf82b4856f24dc006801f01aa22c215ac3bb07f21ca44a38c7b0de62faa0bfcc7d02fe078c62d83fd07f21ca439d88cb124231ec49683551add05fe0f18c5b18fa0ad41ef808f07f21ca439d872b18f62f7463b82b702fe0b14462417f9666078c62d8015003e076420587f5058a233c1a983550fd230ac1e3817f07262332162c40b0fea35040e481c70b220d544a642b583c2078c1198bb31bc107662e385bf058a38ac04b8634811f000c0858891011e07645f183dd07b6223415a873b11421634155840b10f61ff44be87f31f4a227215ac8771ba63b3c63e41d980060f2c0f281e703c221fc1f284090fee07642aa8c5917f22d645ab83c307ba0f6c443888d05060a2465c80fb0e3a33020ecc003079621fc1f284090fee1e1439d88a10b2216346e888a7038215ac26f80b71b9e225a047c003021622441e581e307be0ff41ff83f9111238a444784090fea076439d808e83b30f7c6338b59181e0ad415d87e9197a0d4c3968cc282170f5c1f9873d16ae35ca047c72b011e105a05cc3130a45000e05c8d8f000602e408582e90b1a0f2c0ec8265038223ac3c284e70fee20cc204859f17da163c67d88dc83b3000c08581e503c202dc05e82ed037b0f2c1f28591114e10240828d448007042c00182e903ca078446889670b22139c789890f07ba06f405b8c86837b000c085859105d2259c2738f13121e0f742c6859f10661e140f381e1038206f41e781330cee24da05cc10b00060ba405c81d9124623444b3832b8b1a083e2c88bd709ce1d8a0ecc0b902160ba40ec83e3021602e41d0800305d204040ec820f0b1a07940f08c631a7602dc176c8c707ba321a107c1011c5207940f3859101ae325c58d8c05181e0f141e18411061507664998975119502e6085810100060ba40f1800d03b2006c2c68be310ee0f141ee83db019e0c2c066802118b62f9c48580bd0172241c48e8879121e24241f38211041e139c6e38e7d1aca36442c7844e82170e8400182ed02020ba45c88961125a0f8c1e584090fea3504111832b001a006c5f1887707ba1c6c0668d17021605c2195c92d020238a447280d71de62c6c6aa897885db0e84001896103c607941fe840b0fea1fdc6a087851b1e23941f2832b04460ff40f181e51ce61a4c17280cf039a15f42c98f0912f2245c37e8d5505ce0e5c59a42e985d207841768101001a006c0669070860b078c0f28c4285db0f7417642e98202003400d82e920e203342aa8663055235b436281b51e2d0ba608082e905df41c4006801b019a0bec15442e9820238a4006801b05d203342aa82a90d663c2a174c1011c52000c006801505d20c147c387a50a02027a174c1e503c20f7433182ae8007411c00182e9178e0bbc080800d003603341eb83ef1ae6171c2df81e303c22cb45888caf0c6e3d9a174c3ef05d2244a001c3f30e7a0f5c6b98101118638a400680150aaa000c20f841d16ba2c0c12f88f31cbe231268fc3cb1cf924fe49f88e5129a2f544bc4d1d8792325a485c0bd1215346e2c686449a2f007c006814d00420e645f48c21017a0b0268ac3cb1645344e3158bd899f3251c1f3892298070e6461048c3836a230a208c2f90e561044047497589ce229a047c3df075e0ff439483f903ca0784336808f055d03fe5eb80d71ad1023e05b808f09be005400d80ff03c6318c491889111a225844a3897501ae163464f83551805318e1e584090fea1fdc6a08785038215f42c688e5125a357445042f9875e07940f082f901920aba0d1c1a307350be61ff82f9082233e426f84fd023e318c47b88c5114e23fa67cccf919fb1cac26c4cf9875e0454654c1e503c2321e33682ae98c7171c0f181e10ab622b2628cd991bf23b42621c3fd1d8930767d2895a97fb3cac6c14787870a1e1a5fac00d003603344478ffb12152fce1f083e317da0b6c4904bf18b22372a5f7c5690de61c325f1c1b517c52fb61f283e1119d2fae6aa895a85b7078c0f283fb05b52f9605e81ba97c70ffc6b94be1817a2c8a2a7c54f0af52f662038ebf0e1d2f1e1f981e503ce0f5c5e34bb984662ece2e385bf0c6d0b6e07582da922707940f383d5178d0aa633683dd0551230e1f88ca8915b310c5dc8c63046a31423a3c0931c551cfe1f083e312411a1e36e83308aab003400d83830199105e18581e3205e22221a8c3cf06a10fb62c6893e85db0bb446143898792379a10ac3f71ae5023e71484d88043023c010821486571a4c16e408f8202003400d834f0042023c1c2838d019a0caa19bcbd908150cae0f18be503c22f8c119800d003e05345f08035066e0cac5fa8be704c2097c5f98bb30c02015c10c87c10f8a36143b68e4b0f7e) (ReplayFast.packedGroup 6 0x17c6528c8f00e6308c6588193090600a473f8079048e30e40d68deb13de333402a8cbb090e0b346558b19109901ce30085fd18ca32ec03c82471bd5017e64780271966308c6588035178631ec02f806798ae01346be806680bf01642ff84470326120c0148b550bb608ec04487690ece330c3da8de3083207cc22685d3064614dc40f8c65048e0dac1cb4035996231ec0138cb3184601040398c570bb601d402f8ca50bfe323c661825f03aa1064408881510321ed43c987c7031e00d461c819f1cf60e6c632834f046e302201ac03503b604a403185391cde21941a780a707360e5c04a832303ea0a0405d80cd17ed063e658807318ae01d402f8ca518f6009c6598c8f04be075440a879310221e2c6618419184600d40208c4d187214dc2ae812900c6063c7378aed14ee04f411b83c083ab009c65985ff008231ec2e98c39189a305c24f811700f732ac2338c0c80bf01cc62b8027196631ec020848d00da2d4c647825f013e1c2408081170236017c30b8c0d17ee31946de8cba80eb010463d80271966116c235847d194a32ac036811f099901ce0138cb31962323c05280678e0e32fa02fcd5510e1009e63d802700be019c10a80731d7a3382039c5ed19ad01a623485bc80cf3d6c647405f804e30342f68c2316a632c40338bc316ca010425282631082329465d842300be180c03984bd0c72047c5fb8c65013e00bc05481dd00d230e429b8129182101ce5a98b650bda129475d40679962009c61180290326019c10a8c0d0bda01cc36184bd093a183472e8bf7197632942368cc680e7303403e8cab163211fc0398ca51cba1b04661407380a602143b38de31a2233146328e3f1975019e6118cb1032600a40138c0d00a601f40338c3900ee01d46528c6508da08540398b191cad01ce2f684bd093a18345fb8cc71975019e6118cb1032600a4013807d029e06b410a807d1962019c62b807318ca01ec11a8611091627bc677847f195501ce606805300fa184c03c8cef194a14dc58c846d1ccd019e003807d196230347ca8bf70206019c03d855d0a6e184c4c68cef0245019e7ca8f630c2233bc26340279846009c003806f00ce01cc0388c3917863294632818d0052075462b8c7b04ae312c10385271962222423684ef1be63822293c25709420da67608cc2804f009c65882858a322d4c2c5402796a6009c62b8369194a3094632804d18460a145e18029032611b463d82571896081c67184ef9f2a2fdc02b8b53010a323c0808109199633246554369891621aa142c28518f5009e611802718ca0b4e6d68c7a804f31ec1428bc3046a0b4c652848b09a6133c65d8cab004e04545fb87b7196e085441c42d398f60a145e1803516a60b4c65584ef06d211b46fc8cb086d308d41b444ef8326323c7ad8cb085a7182c63d8285178608d401384691bb1075663d8285178608d4015806f00e630e46528f451962149c2928c23197e063409487b8804f31ec0ea8cb3004e08561308c8e815f235c652402783aa32cc057848b09423a6c63d81d519660a145e18235005602bc2458ca5094232c47a28c3905a613bc611812b00ae2d4c2ea8767004e02245fb818b110e20ec70882150309175663d81d519660a145e180af0916329416988d689df31ec0ea8cb3050a2f0c11a8cb100ae3912057c1d5196631ec1428bc3046a0b4c5a989a311f604245fb8047015e37fc01142d38bda11a423f8ca519ae32c2142c067022e098c42f41d598f60b4c5fb8047022a130465b869d03aa2f0c033828508b61332142c06718f6045402382370c02176c318884711ae13bc65241d585a62fdc63d8115098232dc34e82370c02176c0678b5316aa015c01584810baa2c846478849108e212c15987b51aa21db441781f304320224143828506260f9c3f68755182a1f943fb8b2b1ab2100c652814f0322056403981d51962103c244854715d90b4e0678b5505a62f0c02b84810212187e7a5874c85a708dc2ed8c7b00ce045c020861f194a01943698cbb05a619cc3598843191d1ace11b8ca500ca176c3698cbb18f6026464789a5198519ce02084cd18f5187e0208c7b022e019c277c48d099b223404f44af99760c362668caa8563216464d423f84aa31ea0d2c69b0bfa11cc2ec84310c8619cc4014151993617642108cb10466188422d8b530c5a1c1c6618c8f197e10640528c5703b600e411b8c650562303418684931d26399466f8cab18720d3c11f805b0316069461188590d7a04a44018807101a15843ac879110460544277430d8c4210641588c0d1d7232ec64d8cb108b632942578e63023e1b144088cf71b0a1ed414088010d66308c1918e0a8563045c15882cd0c3e0c3436284ae912f045c447c88d0e0e330c6478cbf0d8a1064052830f18ae0a0458a488d84be323a444c06f00e614da443c1930322308c0078c3890f714442c548798bd617a438f4857805a11e470047f18016001c0c247b78bbe07c43db86528f8738bc6c08bda8f77143c82247a587961fd43fb8d410f0a168c0c781be87830f1c1e0477f8aea22d23b1c3c71f6510e601b84388e5b0f7465446558e721952394c03d162d09462568250849b0934734471d84c633b2233c46720091ace2f28fe88cbb19747b740fb879a03ea33bc1dd0fe118fe1f38f9c8c6f40c47d345c387ce18fa2aac1b710ad))))) (q (q (q (ReplayFast.packedGroup 6 0xdc659806719361a7463d8cab04aa166c08f8ca5013e01946c2803317ee0a7c7a9406580ca204473c4051806e32cc3008067193608dc0288ca501c22124756809b196e1a7434b84ae813700dc659823718f60144652806d013632fc057c7171985026e0338c9b006e32cc3838b0f1962308c647825f034d02160338c9b00df3104408405198f622340328c7b00ce326c01b8cb300a232ac08f8e79007208dc30088111032205c3da87c7109620bc7288ead05020acc34a830880a331ec0338c9b007200dc65982370bb215344d1811b022e2fdc60681a11c76119a01bc03718ca026c62b806f00a22f0c0338c9b10b2200c6f180850932020a042cc7b010a0da2053c33b1975026e04d80a71845026e0288bc3010a314c652806f006e31940338c9b1a2220446c286a880df01bc042c051033d01be22d81f480a3019c64d8c8f00a211e423a8cb119563d6c63d4051991e00dc6328067193602bc028806f1846021462b85ef04b62ffc63d408580ae179411a855880df01440578c8f006e319467a8c5718f60984042806f01a232da042c2610bd62ffa037c23500ce326c2f28057005a32fc7268857162a20340c5819105120b2c61c8bf703e604ac02183230299014663d8cbb00a232dc32180671936177401b8c650c0a02bc6478057005a07742108b5500de33d462b8235010a32fc7268857162a200c40681911aa220fc165821704321b440f982b903ee1f8c6ac4085806e3194647806f19ea315c11a8051196e019c64d85dd00ae0d041308dbf03160e7420c8ef480df00dc63280af00ce326c0288cb70bba308c6d288031bc6015c2ac823518ae3e545fb802d032620343b7808502063034084809b19550146057855f191e00dc632806700a208d462b8c7b19ea353c6ca4051815e323c01b8c6500ae019c64d805118ae33d461185590bc232fc19f8d9518f5014601b8c65197618140578c8f00ae019c64d802d16a6179463d855904c21ae46118051195612fc5fb8cdb181a133c14c8119194a3d1461c819d00de0a0461f8dde80df01bc184830f05660b44209821707861f1442d88171ff1014601b8c6500ae019c64d8c7b0d72323c1308605005a14ac66e8bf7181a0a9408a80511ebe0c22057cc8f006e31940338c9b1962041462b8c7b04c23d6c65580af1976047466b8805194904760338c9b0bca17a465b87a90d32190c083c807109e1942057ccb1191e00dc632810518ae31ec7ad8cab04c2019c64d86b10c7a1ea424a80af100504166478cb10bde096c66b8ca518f6323c67a8c2304b617bc01b8c6500ae019c64d8f951eb62fdc655810917fe32ec68884eb10221a646c28cb719861df438b8cbe81c33614028409b899e020e6888ca480a3019c1584037806e092c63d4037991e038463d86c3006e315c04d8083178601446118771048e093c61c8809197e04a43c78b68806f31ec01b8083178636b47ca8c0d02062fda01bc0e10136020c5e1806719360144611803718f636b43618c0d00a604143b48d8503aa323a082c6c319ca0212070c083195604140708c8e820b0b4c58c40e181062f0c3b88c3900aa019c64d8475013601446118037010a1da46c280670866326a04dc08317860144611818d191e1dc461c408380ce326c0288c23006e2d4c12e806b18ae08b4159809b17ee0b4c60680a901c232ac0828c7b1d7232ec08380c1051232dc758845b0932020c65241078bca1ddc3ba8851100e194c6788cb708b63ac2070c71d18f5026e0338c9b16a6097462b85e500d608b4309901d07ea0d3c0288c230076041c0708dad0c0e0b5408988b915f63b3404d8ca508b612b40b48cb11872018c0c7410789560472070cc0d007601ac1168cab01c2041c65284991d4e1362083cc3900b6019c64d8b5304ba315c2f28613203a0d3c03580511846111c22e818f196212b423281070141063e29b86bc820f01446118613035e041c2568e2d197d038601d806719362d4c12e8c570bca184c80e806b00a2308c7358ca508ba0384630410780ce326c22e877d01c3200c6f18c7b1cc601d675c8cba80a3184c0f180510a6a01d45e1825100d6407401e8e61196208b41fa853703361ca473880e11a9501d60c78067193601d4655847500fa184c5a98c8f18f636b46068b19020e08ac1b3836106e632dc1038cbb198634b41b289a480eb01440fa84a7092232c403a853680a3323c67a8c5700a208545e184ab049908560338c9b00721dc461c8055048e20343b7821519b232c423c8191010a040463d8cc3083239cc3de424783aa085635f8cc283ab019c64d8cd9049e32c47268cbe80a3019c64d8c8f19ea315c65581d5045a3334028806b194a2f0c2318449102236143d441d580ce326c6478cf518ae179401c8771187207545e1824d08b612646528063182611220eacc8f19ea315c0ea8cab18f6041e0838067193611d41678cbb040e0dcc65b420790b21a643ad41f586d231ea0eac2d31819067e5e1826318f5063e62b80a799ea323a03ac771191d019e0138b530a41017e3838cb0806b17fc0398ca4804f0a1463d8027196632c46478067004e32cc63d805f194a323c0398cb1006a2f0c611802916aa176c11d807518ca015c3df881f0ed21d9c0a787b51aa206b40f9821906460d3c1cc8419198501d60138cb3006a2f0c11d85db18f6) (q (ReplayFast.packedGroup 6 0x2f1426082b5193900c600a804509ee32b45ac81e118b2078c6338101019e045c08a8bc517f2015c6488261196a120430f40158216011427b8067022a33f40228067022a13dc018806b00ca04042e3801500e635cc38d8f3f1aaa116426b40738b8e078c0f083b509ae13645978b2d16822c0c03982b5167213043928cf30a4a2262039c45b03c607845978b2d16822c0c28d87690ed63614411885909da2ce45ad848b0d3a2d1a033c04509ee01945b684c50e36019c0398d730876259c4a9873b16122582039c067008a13dc1dd83df0e5601cc06780ed18a223444b08591039a16346a08f35106230742b5902912a501ce39583c50089019e2e380670e560eec02284f7002a373c6aa845909a9019e022806705e22db438b871b006201ac6b983cb036a2c0c03780151626011408081e108122c445a78b2d16021fd42f180ab0fd20c9c3688e0703e5019e022806709ee00c40328f4080cf032439640318216011408d8117023e01ac032810103c201cc26284d9165a2c6c588901501522d1c2ed80310502011408b8067060e097c59a4073808a046c08b811f00e3135c26285c70e1101ae085804500e2046c0358073010501ae032806b00e2011408b823300ea01ea041c04500e2045c119806500f7019c1834075808a0be40f281e704a501ce0f281e1076a022a038c06503c607845dc88ac80d708cc03281e303c22ecc62c8cb5046e319a032d07100d6011408d806480df0f8c1f288ca80d71ce4022830305ea1a0c47882bb197901960f181e100c9019e0f181e507fa40e202fc6831e15011602282ef011d01160228003110a07940f3808f00be0f5c20780c680bf023c27d805e80cb22b4360892880c70fec129405f80062244047800311421634029c3cb08161fdc3c281c100a302dc838404580062214109808e806f04a402d874a806b016c0548752805b323c01b8cb300ce326c016847b178611cc65584771962116c0d4842918f500ce12c80a0805b323c01b8067008a326c5e1802d196600cc4248d85086d00ce0228bc3006e01440338053096631ec03d80351956326c0198cb31d5a1a6c65d8fff006e0144033804500a612cc64d8bc3005a00cc04384d31631014e0228bc300ce326c01b8cb31ffe01145e1803300a200dc65980671936017c24784cf08a211546588c0d00a637dc6bf8c23031606447458c3880bf019c64d8045178600dc6598ca500b239e473b8810808b31ec0198067193600dc65985d9008a32dc02f8cab0d3a054c01b8cb30c0217f403a8c6480bf00cc02880371966019c64d84a9023e223c6584045874a315c0228cbb1d7231940428037196601440578cbf0e0e32c424b8082808b019c64d83a518ae00cc01b8cb30bb217f421680371966019c64d83a518ae00cc028869b195612a42498cb1194a225c606806f1cc500ce02880371966019c0198cb7008a32ec02f8bc300c61a6c63d8cab0952054202fc06518ca08cc01b8cb316a608ec63d8c8f00be315a031c033196e01946328051046600dc6598067193601ac0388c5718f6323c0a88497095206a46528cab108a2fdc678900b100630346f182cd1cf20a9c0318c3880e300cc04f4065806e32cc11c82371786026c62b4045806e32cc63d804518ca08e411b8bc3074a315a022cc7b046600dc6598b53191e017c75c8c5704762f0a019cc7b046601440338c9b006e32cc2ec803318ca08e411b8bc318ae323c0a8803f0352125c2548843194a32ac606869d08ce402c4088bf71b0a0a7c70f8439067a308a019c05100ce326c01b8cb30066315c11d8bc302a23ae42548cbb034a32aa019cc8f0466019c64d8037196617645a980651bd632ec34b8643048601145fb810700650196119806719362d4c008800700e201e46068ca5191e3344032829f052a2fdc30c80a7006501966688201040a0cd42db85b9058e08ac13f8dfa80bf17d41508f63040600240038339066a08bc16385c104fe37ec114405180a22f0c0338c9b006e32cc73b8051178600dc65980671936204442a8c7b00be08cc11c823b0c5a18946478c6518ae01945a98ccd19be0acc167829d067232ec77486750c8632da02fcc7b0f821da40288bc300ce326c01b8cb30bb2017c658835f0e0e329465f8c8f198601cc20c807b1afe15640c58191184630e41a08e7f073231941a7821880f7015c02a8c651cfe30e202fc76900ce326c0288bc3005a330c02f818b0112015c02a805918ca30e417e8ca480cb112c6524035806e00d4659405f90921da40338c9b006e32cc2ec805f0c6217fc2fe8ca500ca32ea02fc769006e32cc5a9862300be32940328cbb0d3632ac2d285470af501960338c9b00a22f0c01680371966134c60690170619017e4088067193601442258bc280a331ec0288c6504923ae4647873718be0d9c7c04051806e32cc0288c57007e01941198c8f014a32fc03d8ca500da02840d4805e80f7019c64d805118ae00dc659806518f60e9465b80d117ee00cc4018de3046600fc6478c4d187218042e98cb11c7a3a3408f807a81a3014462b80371966323c0528cbf18f6136c02f406580a2315c032809f996e026e1d28c7a80cb014462b8037196618040338c9b0bb2019431888491b0a00cc5fb809b194a08fc6dd811b18f5026e0338c9b006e32cc30085d9143e01960288c57007e) (ReplayFast.packedGroup 6 0x186c3078d191a6634bc34b869b1a6212ec694424f87421ba437689410dca045c12b8981046e25ec127892f1ce63bf437787170d1a02844a78313071e363c4734257874208dc4bd873910ce1cbc03d88e70dde19044a7424f8742000c4b186ed12821ba43728117079608dc4bd84211bce1fd43fc87e10eba093c39b86ef0e1a1c2c2af85690aca188431688c112e2240404c8257129e01bc1c6825b0e2e1cd212dcd350a3e342434b8d0684af0e8437486e5022e1bb44a0824f0e6e08dc4bd834f194e1bfc473861b036a36bc25a424f874208dc4bd83ff07f2239c653894e846f093c11b82570e6d08de11b86e9046e1b9408b42378cde0e8412d873d12c60f2c127825d04d2098c28a86db063e253c11b8b7284d30974333872484c70e8412e825b0cde1cf44b183cb011e24bc11b8de684c314547d142378ff61d7c1d0825b0e72260412787250c9a143c1d082370d4109761da8d5484b7093c399825787763552018c0310b15093e12b85530742093c22f88e684b319ec32a425787420a8c12788e684ab0ed42c5424f87421bbc37e894f0006258c12788a308420752128c65b1a69093e1e58f2f0fea1f841d082231282073c460824d8aea05d2125c443088a045c10280851d123dda123c4f11e7d090e287862710de003c6e7423f8e4e041211dc43b20b508de31589710ae6388a117c427084a1644294422d8b42206c41a41d59aaa049c0dc81b7167203a40ea422b8b1e085a114c827106a168210cc3f1010506c621384230361085e21384250b3a084c41883a30b0d08562108427084a2e242944213884e10946e883a90a51081e0a78084840b37fc03942038446228a100c3a10446299445141f5841a0d720f6c5771da1079e39d8d8c834b108421181a483cb21dc2698e8283c710842118ca11926328c815882a83b307646aa41e18df63c120bacd550a1e06e40db81e102ea115c75941e180d60054222852c83b306dc0dc842108462e345bf845703ab111400a41b182ba1adc6da8540835f042c710409d8bee1c7a036c04100da02720d3c8770e762eec77d41a596762cfc72a8b4883430c5c1c38ec2833f10ec79f80230cce3dc408c41938b263e2c2b487ad104e064a0cec0950361066e3a185a88327109c21181570a8106461fe83b107660e040c7c72705c906362b68f2c82ff0c5c4a8417b87ce3b9a0bcc3c70272402201cc6590035003601c800c82d7249c56b4153876e35d20a8c4e71e25000e0018352829b000c1f7412b80060bb2093c0030821003e001800e823f000c5e6411d8006313a08dc003130504660018b1c822f000c5cf410b80062f7a083c00318610416001861481eb000c174401d80060072078c00312d50386001895e81ab000c4ab40d180061c12066c0031279031e001893a815f000c49840ab80060b62054c0031221029e0018178814b000c48140a18006140204fc00311d9026e0018290811f000c0bd408b800623a2044c0030cad021600188e08107000c46d407b8006107203ac00301e901ce00188c880e3000c078406f800621d2035c0031129019e001888a80cb000c4414023800621f2010c0031059007e00187508037000c2e840158006008a006c8590bca3122001c0030b8e16fc119800d0c7601942ad8f471765003600a800303c607846f04003802a2f1c03380210006006c00a8c7d16620aa4006801f03c201bc0a68c1f058201c45d78f7f00d60fb2038c0150cc21c6c0bf8d7280df005459883db1ae63f8c0bf406b8796101c3fb87851efe06ec2c68139117d019e0018071002a2cc40bf8d7307b60ada00dc06b00e5000e0338003003601bc039c08f0e8a0192037c01503c60784049826b058a049a00dc0150552003400d80cd00d7141477d400380d6062c033801500de25844688073071a0e4c4a3893717aa256c2ba800305522244487809303c2005403381e304d6311462d8bbd18e207bc0f680570ad636fc73a895318d631b43198e5480e700543a38003112101be035802100ce00542e385bf03c6078403782690e8e1a046228c7d0d5a1afc35a830518ee31bc63a87b718c501be1c9838d002a01bc825893e80df01bc04780718e720192037c58d1efe02dc00a809309ee049a035c06b14ca023a035c5c70b9e25f46ab86ff02d50086033806b002a008403783e117e62fd2037c015178e01bc4a383e900e22342037c73f19f1008600a8bc7004201bc4488073060a248c1f58a6511a101ce00a8bc700422244006801f03b20e341c288b101aa24da037c0150042003400f83e500e601bc43f830503b20e341c288a9029a2fec466407387c60054006801f17c6355c03888af07b605345fd891e80e300547478305011d01ae00a82a880cf019c001888480cf042c47b8067002a0b6c47883e307960aa447782711bba31f459987f50fee1fa43c2806b0b1a1cec47f406b83c200541548c4518fa23bc0f381c1037e2ebc09983250e361c5c1a588f480cf00540338bc711ed019e46283e5079610243fe87f30fea3504032873b11fe16442c68e1d039a3e942b580cf11fa189c47d4065802a31f2022cdcb1a8634da018c3bb0e69005600a806502160e0c0188d8d060d00c600a804509ee01ac0f181e116ae319c62c803100e2019c2618daf0e3d01c60188015008a2d5c27b811b00e1019e65681010246))) (q (ReplayFast.packedGroup 6 0x137c27080b70063373c4eb402789be13844eb866d1e7d005e1a581e91fbd0006013887702ea005c00085610ad625b4001895d004e06d407e806d09e208140658dce800300040ba8105004e005c6c78d6d0062163c0364191816e3dfa036c027002e1634495891514ca34f444f40018006005c000858f032100060138003002e163421384250a52064c000886712d1000600b858d084e109429483a30b3a20cc3c281c110622094001842300da25540008215175612245cd4001800601b44aa8421000216bc21181a5171e2df425084a309362e4c5858b8b0e0218b46698b990e4e2e520d2c00300da255434a8421034a2e042438e55173a2e8c34d8701174a1c9c5d441a58006005c21084270846122424a8b830e022dc45c3854b12b9064e08280030842108c5d38bb1172e2e1439c848912d201b44aa4105802e163421381050b3a109429483a3107a1ffc1d48409004e005c2c68427020a167441888250006108c37486e5022e3ddc0ba86ef16e22572082c003002e163c082819192ba05d67ea8026820b1b7401386e90dca045c7bb86ef10d100c61e580170b1a084a013c027002e00c4082856111bd041601380170062157c2b68175115500c601381050062237a082c0270006234c00b858d045500c61268027006222aa036c0170842108c31584e1045a1212018c0270842108c6aa81d903aa15cc44088d9167a2ce4040806d1605009e00b858d006208bc5a281910062005c2c6822f16b21ce41d185910b3a20cc3c281bf0266108421181a516762cfc292854b16a21c0401340318322143c2af8193033a17c412a87210dca00c408281190aad067628782550e45064e0ce83e50322064c2af8f4f002e16442c689650b3e137c0c883e50b4607340a780cf1b621c9c26c419d8322157c00b84210ada15ac001873912aa22cc4b4819d09ce0754449419d8322000c6a98949002e163464f814f0f75064e00b83cb079e15b439e88b30efe24e20c8c0170b1a06440c9822f074210842118b4516763e2459f4193802e15b42b088ba8323005c2c8858d000606444ae83cb07ca101c7bf82170ffa02dc2b587f312da167c26f8dce8323000c00b85910b1a15840d8822f07520e8c0c88dd11291064600180170ac2163411783a907463e9441e87ff10661e140df81330846109c418882516e21bbc149814f106a1d7441b881d1a82101c0c888931de639cc49241919e221bbc00b8421084606441c688f9032606744aa862f090a1c4427086dd1f9625a20cec421084615e404a8b67171e2e0458682350472122c2fd8b608327108c0c98579171e39cc6664193884621c459f41918dde0df40c8857903390646211887116e903ae011871e814f02dc3268b6c802f005c1d086dd014e258c0c888e70326253c1ff83a1046e25ec21384230546352c6ab814f118215a407588290a8a1bbc38087331eee1ce426981e281d70f2c1d087ff0f3a101c0ca83e3027224bc4a080eb0405064e1d0823712f6093c2b28971002e1b74053896307c20f2c0c888e7080e1fd4412819311821f8437983ff1c8e3de44a081470282081c6b5424f874208dc4bd80170dba029c4b183e10796101c3fa8825032623043fb87850de6109c2118bd90a7e15f47e581bf130204cc3158f7912e1064e3798427084615a40ac854483230e8400b86dd014e258c11b897b07ca064404c894e83230e8411b897b002e1b740538963032623040c88f111281064600b86dd0742096c053896307ca08dc4bd8593079e3f2c4c084070fea35040e680cf0ff61f343ea824f029e35b448c825d125e04ac12b81911f5509761d0823712f6164c0e680cf07f23bcc13888a309ee13644b9866f0e4e0afc105838107620c7c7d580a084b702bc333807a84af0e84105821d120218b40f5823c823b1c8438f83b10cce1964037811d1c1e023a127c3a1046e25ec100c3e51fa1029e1eb873d0e41005e1d0800312c6093c7e58981002e250410083a107b60f941f183e111ce24bc4a78ef71ce636dc13d831706de3d7405342018742093c7e58981002e25040018963079608dc4bd8201129e3c4446081930ad2101c11188e70ff2228c3cc875d01da1c440e9862d029e24040ca8385026605fa100c3a1046e25ec04c820111cd02661e58fd2802f0e840018963049e0f2c11b897b04ae1a4c49783e31bce1fd43fb87f90fc21f743ae80991182005c4a786f3194e35ac05c870d11ce053c099855f0aca06d40e9853312e2110410240178742000c4b18693125e1a24127823712f61084211801711ce06d478f84d3040a111468c4099874215a40bc8711016e18ac7b28970802f0f2c6f387f90eba1fd46a083e307423ecc2c98ef311823f3c45180170a761c44315862d12e224042bc838d1a19005e1d0870d0e16157c2b286210c5a25c4480809909f20e3400b84b71a1e2dec21f80aa84af0e840018963049e0f2c11b897b0842109c211825d04ae096c1fc87370dde098c47383e51f66164c20388c10fea1fe4412875d0a7e1c2c2b2862d12e2240421f838d1a15098e127825d04ae0fe439b825b0842108c33384430986342c68c84cf1dd509761d0823712f609744a786f306260e3c47381b510f509761fc86f70e6d096e12b80a10cb21c941d9864a84af0e8411b897b0842108c4a786f306260e3c4738f770dfe) (q (ReplayFast.packedGroup 6 0xf947e742a787a22f3a152c3e307ca28e20e9c00303a50a86221852c853f110c264429d862604e419842998d1e2c7a14bcabb17ae294a14ac3d91ac10a461f083e31365074e7f581d2851f023c0a6406384ea018a13bc4f509a908e62b589ce83a7074c126823883a709340e98277051b0e64142cb351aa909de1ee86e10d121a3c128c0230e4a058c14241d387ba143c37a86f90e4e0a1412880230e4901ce03981d284d706dc28b426989aa367c08b41d383a6031400a426587ca3ea2131c63305f61b2c39386c8847337344294237862e0e020e9c01504ee02d20d8c5150db506b61e38b72833740ac2ad411d8006011204dc73d008b0e84022809b1fce198475740898daa0222023c66109ea2de426180471c2e017a04dc867008b026c5798aff004e088c56c8045023a2a8405e840b0fee19142c083c70f0a06ec0c88ac3026615f46c78e730d26296437783e51a8e3f3c067814f09b21374278837f15f206b4315855f17b106463e883c707c609c47c781f6823b2bcc57f840b0ff21d743368d6d0dba0474561868d004638d453d862d1fe904761118ad908161fdc6b686e50dba0f747d5866d0fba1fd41e383e3022e19740508ae70626097452c8c970afa064408e40fd8c9e07bc14740cb80ea137204dc045004e026c0658af50b1a09a41ba8aa31a760f8407e8f1f15d1032e04d802709ce032c0cd81a51b1e099478c88bd0f0a033c34984d9106613c411b85c48337009c065809b06ea19b40d2858d03a6102a07fcf2b0b3d032e01384e70136032c54a8f130b22363c52740cb8136009c27380ca814b04340528fc2819709d41ee858d06ea293c2c8859f106220cc6a087850cda35b4065839f07d2070456f80b7025617e415740cb8d260ff407f81cd1662033c28482e48137009c04d84e715ea2b141e5858d034a066a04dc0270136032c56283cb0b1a229c0cdc3e31a7a296c2048aa3036a066a065c09b008a032c01381b104ca078c6ee87f70f0a3c620d8c58d04722a0c45e81b11a7508e62c683cb07c634f420487f70ffa1e143f98d2b0b8a02dc2b58f651535032e04d8027008a032c0f1866d07961634453840903a71fdc3fe87850fe634ac2e280b70471032e0da80df016e031406580a503a6033c3b041b18b6606c204dc0270136009c022826304bb06d406f80c50196029410281d282cb136426e84f11b4100160b28793000903fe1fe83c3039a033c739869304ae0b92022c027008a03fc50d8af304462b64550812f879a2f8207fc0ff004e04bc135825c84cb0694514412f81fe009c0228877019e04bc2738d1b154504be0c688bd13ed041e097867c81ff009c57a84e7008a2a5450889351e31026e54a80bd117a3d5407f4045804e026c083826514362bcc1118ad914b20aac2be80451ada1ba40958ae684cb041c132802704d6009c0c681a513d509960838a4f0b2216340138af509ce284404d859f106220cc6a087851b9638bc56f8ad11abe15b45988b4116860b9c2bd84a9206629ca096c6871ad9041e6c7809b820e026c1324107804e286c5798ac304462b641f183c71f5204e459187f7016e1f743368d6d0dba04b4582833281370a8c04d87f1020d0a16334865b003504b6013812d04ca286c5798ac30446296456c81e304e7035c1a8857d03910996013826304ca09ae2738269834a296a132c02704ba098e57a8ab70656293a12ec18d114e27aa07fcab701fe293a096c09b0259096e06580de830b386c610412d87fe06d46e09031030a04b414b80de84af0dc436c8c3a84ab0f3c0e0424f87aa0bdc139424b88de120c65042399eb208de2b58a5483630f8c0d842358a6608be2c5851310f60ffc125422d8c5a1c42115cd5d042f393c78c4037887a130a000c001006d085600085b4842700046b24207800219da002c0010009080e000874a83d300043a741e387ca0f8c51a41d98c561c3a0dec08120490446040811083630f8455941a789ce06320d2c1bd04c902ce2b68f14806b2f5c27385ca80630ffc0da83d70b5a1cf472980b31c7230f2013c0351332069c01a899900062744013857d036a0f2c01889ab06ea26dc1f1840903371fdc0c9c7851a5605d605b80de823b160c3f48779065d037e6b6866d1a0100c601a89990006274401389dd10ce277c1e583ff0b0615f40da8d8f0b1626dc20583e304e21fd43fb87fd1a3e1fa43c287d10fe604cc1888d2b016e00c44c680e101be26fc1928313051a2724289864d02de1324222808481bf3fdc00bc3db0c9a1c5c00b40319fca137c2708030804f00d44cc8027034e2772036c3f107ae1d2406f8bc90335009e036873d13a20f2c39c89df0b1a00d44cc811d13560dd44db83e3004e371a08ec06d0e7a27441e5873913be163401a89991b1e26dc1f18ddd1b8e1fdc26f84e10f0a275c1d38d2a820b198c0da8d6d09ea3c5a036c03501c2266201ac06d13a2041439d873913ba277c01a8027114d04161c1803480db1f4c01ac0350b220e844ee4035800627441f289ab11361f3c4ef8ddd0fea1fec6a0875f039a072c03689b7006a277439d8efd0cde1a2c348802301d6047432689c90d46011426f85a7131900d600083e51bba1fdc3c2858d1a3e3e6c09480bf006901b600189d113561f3c4ef82b3061601b44ee873b18f901b61f28ddd0fee1e142c688a71f36) (ReplayFast.packedGroup 6 0xde6a9803680f3072c067814f00f100de6ab8a2b07962a842c982a90392053c0678037011713dc00b40058232022c002810701da049a083c18b07fe041a08cca69011502be09c8fa9062602ba045c061000a0f2c0918119011628dc7fb864d05c602dc0c5804b1eca246c0c18b5f0af630d2045c04b1f0a022a08ccf85031610041e584f70732100c08c8b3717d21fd42628209188e0a0c3f4815f147e0c4c524415f9f0a0f2c200818b08061fd46a08399166a339c6aa840107320aec56c40af815e1fda091c12302b70c5c1ed8ff70dda3eac32c83411c1e0282091c0050316100408c807b060e2d3208cc0b7023209ac09380e9003904661e58d15024501ee27b83f916da367c08c8659068201ec0508f7b0e36197c6d44123947e3ecc56c411989ee136426b83f916da048c0928d9f0682046412f82490dbd047e1048ee90991029e7ef80a70515042e1c3831700ce3cf47d08341055d019e1ed83fd0dd6019a077c56503b100160308005021609344f6804b08023c840778399166d042e00283cb0216047c7888a651f0a296452486f3029a391c52b414d8aca344a08fc10b000a047c4f64107836a03b40e884f70b16041c26b411f87b603b427b811e821700141e5810b14ca3e1420187f711c628dc52c8a3f14920354379831305fa13dc05b80bb017e142c1e080af0e261c5426284c71eca057c0ad8211040e084c217864d14ae08540f786290bcd042e08580051aae28dc1e583890fee2dbc27b8a37147e035408dc0b7098e367c32c834100f61c6c166410b879600144f68a0107c6281420187f701aa02dc07dc4f7045e131200ac0e501d2005400e83f281ab1e147cd81bb0b020642002c061000902ae05586590cce0a3c08586e704c102ae79e868d01aa1bac348814c809b143c29782a10dca0a3a002c005079602ac07d804b87b613dc093826b01ca03a400e8015098e13146cf804b0cb20134197810b0e5e1cdc38b8e4881f70f9420187f51a8201bc0e68583049a03be5068a0105fa2812057c7dd0f0a06fc0dd832d06621604144828301f502ae00283e51bba1fd43ea8d410dc219bc37e806f038e38640a78e31140101be067812680cf1b9c037808f1b4e09f41138066813b13dc049838d0246046c01b8078800b001403083e50796022e6ee87f507ca13dc04580cf09b2005c1da887b022e199c22184c2811735047b58ac315ce09c419940179f5613644b9868f047e045c011856710f500161a383cb000a0f9420180610fea35041ed83e5002e32641c3809d029e071c06784f70116136204ec31707b60fe404e880b206a001c10d40178fee1f443fa8d41062e0f6c1f28a1b14023dac27b82fb019e135c00b84d912e6185c06a409d87b60fe41698385082a33a41228241047e0d0467f400580c20012037c23f04fa01ba030c0ef067100161f283cb08061fd46a080af000a2b642c98f6b09ee072c0678973029e136401b82ec800b0f941e584030fee1e143fa87d51a820d3c04e80cf1ed607340e389771586160c19f827103220af409d813501760184002409d87ca0f2c20180af0fee1e143fa8d41067a02740e5857d04aa02dc27b803709b2135c7b281731d55027619e83e50796100c057814f006f0ed41d883f909ee135c26c8973006e0e34666838106821c9c055809d098500de1da83b107f20ddc1bd8871068200dc055433d89ee0cf2057c7f50faa35041fc8a1b1402164c7b584f704e2072c06784d912e6053c33782bf04160bb41d880af07010d1e1e5813307ca100c3fa87f71a821e1419f81cd019e13dc26c89730d1e06ec05b84c71b3e0d1c38d83af076a03443994347826613dc26c823f037602dc2638d9f022e197c43d43418cb2199c03740af8e4e01bc33380ae867f15f40df433d92e61364176c23f059b3eac17682cc80f313dc1fc84d909ae08fc2aa837d06f601e418f801d09ee367c04f433b8cce035219cc69307890cde3fa85831a050cae5428a931b96055419542bb95862b9c550818312362ca417e41af84b21ce40d7427989fe13620d7c2bb035d09461ee82751ae20ff407b88b90d221a2c06a414584f23d22063ca6514b902a61fc83dd01521cd43478689018d02a6054868f0d121c9c1ee825081530fe41ee873701521c947b782ec827f04fc0a28014866b02dc17143339a823ff215dc5750a1e0aea197c6890116045c0858260833b0f740ce865b018d0cae2c18356864f0c9c51542fb85f601ea193c09915250c9657b8a750c5a2bbc31e85651a090c36388853b0e1507fe0ff8014860b18ac34f40f587b603d2181c57100890bf61f1831308e20e2217dc5b70b72031a17cc4b90c2212c20cdc62d033631ca16dc2db1d2d0bde2bf876485970c4c16542f587c210aa165c3e1035a0b2c3fa42ef87f21cdc777838085db1b9437480a085d315b419b42e587d21bcc67542db82723c1a16cc39918590b560ac815714850b4e1c2903485a30f8c7d442cf8d6e2a3a166c16301410ae613d82b885971f8474842c7877a0ecc1a3401784e2005a0f4c1e90ef50b161f58c9485630f2c2c6859107ca0ac46e842c180fe065a15dc5f103390ae61fa8e04856f039c00a42b187960ac479742b587ce08343c042438ae6090a04cc3e901310ac62c687a4853b0f3c14e422f836a08ba08ec1d302390abe1fa87868553)))) (q (q (ReplayFast.packedGroup 6 0x27f454085910ada16341e88fe10b3a2ac441983170f0a25bc59340098dda3fdc32c8b31001200ce01989e50b220f94215804b02e500ce158858d00960ba42c78a3480130f6c51989fd150216442b6858d07a216747f0883315621e1418b8a6f037e02c47bd827f02660494090800900220d2c0bf8503006502967f18feb014a033418583db0dda3fdc0628c78819b14d40b940c58b2a0c2c29a8c710af6116c21d8fab0cb231ac2f08431100620246f188630dc616c436686f1003600b430d861d18da3a7462d40a5808a0246185904a80fb299403e8141012202945548e41155616347d288350eba1584062824f14c6355c20d8aa7155e1bcc76940c5828201f404880a51552390455589b114fe163478c878510663e92052c00307b63efc55d80a51fd62a02052c17113690246001807d0282047c554407d94ca02440a080cd0362074c03e89bd004e093c4cf8d570546106c4dd814f138615840d0407d836203340488141023a163c43380a5049e355c43b82a3019e059c2c68219018a139c2cf810f106e01f43c1810d016e051c1ff81b5045e21ec02784c906420a6a062cacf14d61bcc0bd8bca814b163c56a84e70b1a167c41b8783036a096c06f80b7018a02920d8c0cd012205040d88031137906c606680910282219c0188a8915aa05c62c684e71eaa1032066c091028203340b887d3137905c6048814102e203343e980cd0122050408e8563036a2f6c43b82a3106e20d4067814f0f061e641608a6703622b542738175021906c615183ff0cca3da427a826320a103360488141019a000c4de40cd8122050406681718006280a066c0910282000c0da8a890ada3c542c78d5515a102461ff8cd50122097408f4091823e0ffc0b883911aae34fc1e988771f5a1d041848219019a07ec0488e2704da2dac0d94171823e05044338f1112fa0c2c0228fad0ac201141ff81b11fee1934022858f1e2a360c54c883709ce14743af866f1d6a297c33c8170836327144ea88770546020c067814f0cf206844d0819314bd068631686f303ea1f9c3874195836a08120c9c4e7117906462b08eca82f71f843ea85c3089e05ea0c4c4f104860d520a0ca65028105ce2b6856113fd056e1f1842a8113022482f405d857e0b0c0ee805c828305040ad817314fe04742b081b50b1a360c0c9883282e705040ad8d1b1361056e0ad811f08021dfc022858f0ac210ac6ab829082b70504098815a82bf15845fe415b8802219c0ad8d1b150e139c3bf8fb50089056e4338d1b13e2069c543414187c610040da858d079610243fe87f3022904c60e981310802074c5fe804482631004091c561008900ee01d8e16823f0f6c0da8ff71aaa3eac43d865907fe028431b411b8fe63e9208cc561085504567d28d550089042e1e5858d07c615846e840518f0a0144695410784e20a9a005ce1f023d001e0058007031103ee35586bb1ba50016064800481bb1fc470d405d80ba07a406e40ed87720ef41c68376800300043b940c9819219b45b640eb8d0609e2002c005018f141c330873904b23efc07583af0cfe1cc430786c6813b038c7934093863a0504098407b8272065404982da800b01ec0028bc115ed00c6018887681270bdc3ca407b94ca01ec00280ec80f7024c03d80c7000a2f44528409380f6031c0498edd000a042c0558ae115e61adc37987ad0eba391c0778aee812701ec0638bd1000a2ae427b809314ea0c1c7888ae11d92356a049c4f707b60e4c376834d002e384c07280e9129501ee063800500f6294451f83d7012628dc1798d79013a2882049ca3f01f6288431681eb01260e2c5248313041a0f9c11e87c90faa1f8415a83590cde1bbc5d040fb872a0c04634407b80c201ea04ec62d0c123a04639409383d618b45a5407b818e2f040028ad3012601ec570409397aa0934579407b800a2ae427b8ad307f2354c579807b012629d404e83b50b16041c79f84c30a320c9204ecfab1dc637a46bd409387f213dc049838d013a0ed42c5851301f6041e1a0871b0e6503ee27b84c316da0824110801c813b0fe41f58271002e033c7b587af0fb6386415e866f04161cdc13383410412130a03dcd53060e027408a807a818f031c820800514a2284c07d8ae102aa031c0258af3030615a4172850d164a162a033c2af070a0d040338f3c81f7056c063c00501f6031c5e081f881f7001406380051782284c528813901f6018455c40fb87d613dc5388af30dc21bf4093826b01d2134c00e826916da0c7c32f86d5036103b65e08a96818f2f0456940af90f2409a037c3c916e61fd43fb87f90fc21f743cc806e80f30f841e480ae800b01840028aa5158e01e457580c704e20f8c1e483890fea350419986b7019e049c57f4079800a01e45348a5c80f300145528ac707c601e450e83890fea35046738aff009603b203cc005154a2b1c1f18f8d000a03ec0d08aff0b260e1c18b83db07f22a94563827107c6350403c8c5481f700145528ac701db2b6c1e483890fee035427b811a80df0a746b580378e061732002c06114ca001401b8a93150a0f8c1e58a2b01da2a2c037840313f21fd46a0832a81db0c9c0258aa080df0ab41268aa0806f001454283cb006e27e4037815b151501be1f1813906a23ea42be87f50fee35043c281bb016e01bc07d8a2a80df339c0e6806f1541) (q (ReplayFast.packedGroup 6 0x18401880bf054a10ac2c7824d14b503064b984d909ae0be40cf40bf9e5600c46c185a109be1384093897309b2135c52a868f016b15e40cf40a58d4a3b943874031836a35540da887b0b1608bc00380a510ee15e401880f9016a137c7bb8da109a9029615180bf1eee03840da858b0a26363c1ff816f02da3a2405280f30e3201ac11a40bf836a21ec11780b510ed00c653281b50b16143443d822f0062157c43b80b51eee0a8c377858f029e08a42a140b589a2045c33384c2814b17243359048813b1bcc07740318062011202dc38d1e01013e27b8015008306dc6ff40078b1a0c8c003804b0ac2013c7fb864d0646005c02080070096163c03e80a50b3a20dc41e875f0ffe41041c48fe31c8e294c0878a4c809f0c8c00b8f110082001c025853500fa032c06140418646001c025858d0ac20c8c00b90411e22001c05283eb0096163c29a818b1e6a167414980d9106220cc41e815d1a821e143ff80410712013c7cd80bf00b5010600b8f110646001c02580a507d6163c29a801717a210ac060403f842e3bca003cfe31b1e02d406280171e221dfc7fb86ed07b6001c0a4809d007e157c2bc8041148a291c52584e11f69032e5148a250ac2163c17a40c5816a363c00380171dba1634788877f1486293c3798fa51fce20d45298e470eba03bc52640c3a082289a05acfe3018a02d40618017000e05241ed86ed1fee00fc2af8f50807f0ff4299852f183217cc2c485111aee0d2c047873704ae054c01f885d01ce252a062c0171e22163400b80071dba02d406080c30b2203142ce8e470321031641b875f10661e144188d411fee19342c88323002e062c1e881c1037e02fc05d805b07d229b45718eb51c8e138456e405b839a072c02d8129027a1e24101894502ba2562061c017013a001a060ca8f00222a5204ec2f1072605243768ff71c260d347d782c7076e0c6c18c81fd011e0b8404e82b6816b1dfc00b40078dda005c0a4800707260d347098faf058e0edc18d831903fa023c03a900c80672a644d48033151d01061f08401085602ac02c4029859e2a52003c017000e0f6c01481491baa3fdc3768e6d069235dc1a581a90f960edc18c8533203e010403a4029862e0e1c014405580ea3dd2014c0a70685001e00b877f002e001c1c880450ac2005c1c880450b1e0e1c0148055016a362a02ac58f021900a66ea8ff70f962cc40a48391008a0e1c0c5832318e2307c5de81a30af200a4615812900aa04f43c4878f0f2220240b086f3005a16ec7508c731c9637e463540b587d20574066857f0525029e18b822500ce04fa003cd8f002e029c3bf81491fee1bb40d58349000e3bb2053cf11002d019e0dc82b8802f3fac00b83231fce003202cc58f00c20112027c097151d00fe13d80e3018602d200bc0170646018400640198b6e16e419d4017802e0c8c6c6800c802f0c8c00680170156158404d401780320c8c0068595014e4104376803f061e019c0c188b70d26005c278857b168621742a880ca802f1a4c03386ed07b6005c26a80750aa2052c1df8b26807f0f6c7d58323001a04ac8208ff7166219641ed8fab0dda029c191800d07fa00640c188b701821a4c739855101a2137426a821f00ea12ec25f8059029607ec01f804e81830c8c00683fd07361a141de852300b1029e19180ab001900fe01f8df0812f0f442c681be80b30ef418d808f05b900661918d8f0019004635b815d1a8220c474f8fa50afe165c172400da0823f8c7f5807d07b6012c004800d00b20c5c1fc80190022016629a8183014e0c2c18380590ac20fac04b858d0525025e2c780c080b308cc08083eb0b1e14d42ca82c50ac6055c673857f186a1eb42bd882708b610ec04b8541185e2edc02c8b06818305740ad8a08814f14d40c183eb0b1e029c615815d02322822053c1571855003603e83db0096003418b83f90022006618383851fee1bb41a2824106820de2008c3f907b614d45988ff714de191c13f8011003206041a08c2b062e00b41bd82370a7a0e146668c6c801b002403e8595009614d40c180c1020203142b180a7186a30ac2bd83070dda116c21d8503012e08cc61b8c2f18662edc2f0800d0f42309c1208c28818b163c08589e8818314d40c1830b18563fdc32680a713c6041c4c240a78b1e158c0ad82d48097000c025401d89ee0754093826b085e03a400e84c480973f8c025409184e23b9a025c00901220314025811f07d61644080858d05620f2c68f84090fea1fdc6a087850fa207342d18d2b01b2036c094802f027a1e243c682030eea077c0ed80a70181047e08f856d0322391c508411f87b616341f58f35019e022a087c62b09c21a9a062c07d0012012c52d8a4f0b1a0f2c1f184090fee1e1469580b7018a15b42b586ed13d63dcc52a40c587c610243fe87f30b4213847b28a54816304cc437404b8096024602281d30121002605280b1014a01f451783e50b2204640528aab049a0022058c003155100ce2738032814b00245e88009014a02c42b0856b1c8e2af2058c07d001202940588591018a04361f2842a818b002455b80c51b0503360ae82e4818b20c46a086b71e222ac2058ca33146a15846c1883d0ffe34dc7888a30814b1dfc004c003001227ec03e8a2f05622aa2019c15d193d0026820807d014a3f8c06483db00120c1c37680331466) (ReplayFast.packedGroup 6 0xa5400c82510dce023c17383fd00a900461ec838700ce01ac18b8415044a07fa006c00900c20034004801d002a000400889c3140e363c04b40118002007401784e7034a0042017c001003a261c1588d8f13290056098800c8023363c0c689e6801b0074001800d1476363c004400d8006007456a800900c2164400e8003137a139c0068fe5106235045f88ac902a202a4544400d803a000c501800103a600c2004c0150022007403e8009009e00344ca81a71481003600482b10021002600e8009001a00047f5801d00120034000811d002201f44ca82ff1481002600e8009002200bc2c88007000227cc68e8986805f007400480110b220f8c08c811c8023005400e800900fa000c008804f15aa28ec01a89bc8023007403e80030022003451d8feb00010046017858d003a00240018095137a001c6b6866d005e007400189bd00321b9c008814501422712017c01d0006012c08e80011405007600e8a65003a00bc151814f0ada163416d402f803a06d4001802f08161ff43f9858d022900be00e800310ce00bc020800113ea05c450a40419ada1b941ee8fab07fe06d4020825b032a045c039808500ee1372017c01d036a000c2c68989000204747d288330f0a05d412a401d803a005627b8041005e005406084d880671ce44a18852803b0074019858d055500ce00e80030066265c3e182eb008a138c0c48a4c806716447194029914a011a00ec02900ea00cc045805f003a27aa02fc3c70b220f9402f80cf00ea049c2c68f7f085602dc11d8a168117057c019403f8dde0bba019c02900ea000c0528003005201d406489f5079a031c2b08a150b1a360c4198785038202dc017809d000601d44fa83cd0b1a15846c188330f0a070405b84f716da1c6c656402f8082005404540298052000c017803303a600042c681a50c8a278a019c0030052057c022402f8b1a057c022811d0a1e00044c2859104ca0f943fb842b0f0a157c049898a8053000c01980291fce074c00089f513d226240178a148053000c0228561005200cc01f8e730d2609f40538d6d0122008c436861b0fe63f0426f85a0814f000478a89f4812339cc3778fb71ad900fe2b08003131200046c188a50cda35b441a89d50d1a1b743ae822d004638d44d04033800600cc0e9800113ea27a44c489fd0b2208aa019c003008a029c01f858d006500fe00089f513d200fc4fe40339f4a20c46a080030cda22940548247052e02445eb8a4300662932053c0031312265c000801101522712052c01d142102762708f65141d025e0038a41151a164405940958ac23002007cbe9001e3082049c0b11e5102465198bd515610036006807d13cd00c6054803080eb0324000406b870e029a031c3e7012101660da806280a30024556404f8316005a006c3230019012e191804a806715ac270858f0b320272000c003000100be2c881508053163c2c88a4e800300bc000802900a500c65688011159100be0288001006200bc54c8a530b2209340278af5120a2752017c58d00a200040188007049a01645138a89152a16441e7804f135200cc273820f005e167c540883300ea1e142228e7303820d045304059849a16340288001019e001c1e8819300b2010400a89bd008a2f542b08fa5138a3cd441983eb0f0a26d40e08e7300ea02dc1a084450991005627b801480b300040678193049a01440188997017e293c0358d83149a20dc270805880d713dc07280e9002a01ac21d85790a2614b202cc62b09ee20743af86a50d4e19bc32684d517a6111c217848480a713d471b405180a2164400080cf0391014601483cb0b1a00c402980931326288c6f387f700a202ea029c58d0062024c02c80531459016601880290126264c2c684e708161ff43f9859f049a0162049c0291a36025202fc5911a8d00be0b480928053013c000c05f0b1a02d40188001000e00bc51389a915122a642c883cf09ce083c2cf8a81106220cc6a08785038202dc12680290d2639cc13e80f106820a7a017c0b5000200bc2c880971e2a054478984e315e2189c09140978b22001c4ea89bd014a0c2c4da83eb04e2025c26f84e109ae273c22880270ac215e4638409796660f442c6859f18de20c4419883509e21fa43c2875d139e025c11c8329200102962c6869307fa136426f84f10b3e273c41b88350ebe1d7411c862b014900be05a80310002294c4cb802f02a102d605a800100be00c468d80bb817600be2c7802e8177069451684e70b1a03fa05ac001012b1634205824d0ffa046c013405d8682091a017c24d00890006075800100ba13dc00e897309ae136434780b503210006030809500ba040405d85910b1a16744198785000e24345448a8104aa3ca41f5802f1e6a0a4c06c8000817702542c8858d0b3a20cc3c28f9b016e13dc05d40b589ee02d2060c3b510f6045c221866717a5025602e8031012a02fe00e8bb4812b00c402e858d14a6289c27b801d09b2293c3378d83106620dc3c2875f1f3602dc7b28b6d149a1934270830480bb02fc02e855f0ac215ac06180950876140c06040c3803a2a6a02ec05d0b1a3e0c3fb87851a5602dc45384df017713142218b6d09b2045c20b887a80bb02fc03083cb020200c400384f7024e158451e8a2903c628d46ee8d1f04e21fd43fb813b026a1f5406a80bb00ba19bc26c40bf9ea2))) (q (q (ReplayFast.packedGroup 6 0x3ac0098dd5013a0c4c00281af008a1bcc1c7803c800f004c00f8005000e00f643380b2800f001401e801f002600444528049000e02fa024c01300a60124097807c8093004c02981ad0ff21e641f0800502f204e405b86610996066402440538022032c03a8093079a02f409c81bb0f461f7c14e86dd1f95012605380f9019a01e4023403da08e004a00fc013208e001401e8049002605540c58fe7003e014c06d401f84b2071400882d90306388476b8299075e007a029c0e91fc6041404e4049807a062c075801110a500f639c801380921cf4039805f007a0294009805507c2014c0458fa90fea1f8403680b51f8e073a039c0a500e601b405a4073807a004c02a8053020a022a036c0a51faa00f4009805500a6022c16580c480b33f54022403d807a00ca029c00500da014c008803280a70014036824d018a004c02a80f5014a026405a80530fea1f840184053802601540528011035a00ca009c0f5014a001401e805300da023400980b507ca00cc1e38059018a034c2c9805f04ca0aa43fa814f1a8201cc7b580cf002d01666a98053800a004c05a80f5014a00f4019805901161d8c1428044809300140564013800a01b46ab808b1e42004a021c3c7013d00f600880e08027062c0628059002200cc09c8013007a010c0ab82a30169010e02c8c2c807b00440c24013807a004c02c808100a60044019813908823084024804318fe311c5f480bd162900f600880330272062c062805918422efc01e8e1b185a055c23080b48027004401981390202062c02c823300fe004a02cc059014a03d607880e1800a01b202cc401000a01b4070808b002200cc02c80b507ca1d8c02286e10d2609cc02f405980b20a8a070c00508020e1c1c68033078e354c02280731aae02d204fc0bd01a901ce036840107f2034c2c981c900be033c095869309ba02a47d584d9061e0ecc3d84059800a10040a78059011605dc1c3816f008a00cc05a83c7040101661b1814f000a01b40088033078e01640be86e1016a0f9479787f51a82071c349809e80b301b4200801100660f1c0a780450ec615a405a81390b9a1e5c3cc87850ff206ec16880bd00be016403940ad811a01b204fc0d700bd020e316870a80c70f840d683131efe1fd42c087e8805700ac640400da08e003201ccd8f01d1009633380388037199c04f400f803602c453280db0546053c0078f21008a15a41e880bd0022348c049400f8036299415188770162036c05e801101260e6409c800e8037006c5328d5701960a8c0a78877019e0ffc81882810d2a0acc185823101c219bc3388f770dde020c01280ad012619e403580630fb21f940fa40ad85021a54159830b07ce036c05e83130fde0c4c1f3827107a21e143e881f701fa16142c0871316c602b40e18135040d03866ab80cb07ce09c453280db12fa011405e83d10546053c43b80cf05861f5c3e88edb0c9a3fdc37986490125006e6c7805a8013002400d406d82160384083899d0aee15c44c8802700da053c0ac8461139901b607085771322041c4ce8571004e157c03689cd07ee1cec39980f50dde00cc03dc07b0afa0b6a036c0e10aee2644083899d0ae201b44ea873b083e37544d7806f0065041e070810703da2642083c1090272041c4ea83e5021a29c4013410d81c215c4085ced101c1042608486ed0065042607085490065041e01080e0820b05540d6833706ad040e6c780be80e306d4164902300e1004e6108bbf00262082078c73d011902460788406806700cc04885ab09e6024207fc0d707d63c247de8e18800300047d840f9800205aa07bc00114f903ce000891a811b000404640f180023e5a077c00113d903b600089f881d700044e540e9800226e2073c001150903960008a3681c7000450040e18002278206dc00113a503660008ab481a3000456640cd80022b92065c00115c103260008af8818f000457940c580022bfa061c00114ad03060008a48817f000451f40bb8002294205ac00114b902ce000899a8163000450940a780022bba052c00115ed02860008a8a813b00044e040978002281204ac00115b1024e0008ad28123000456d408f80022832045c001143902260008a18810b00044d6407d80022a4a03bc001145501d60008a9680e70004552406b800229d2034c001134d019e0008a7880c300044c7405f80022b1a02dc001157101560008aea80a7000457e404f80022762025c001157d011e0008a9c806b0f445f2403380021cec56d402b977e311c0158233166a3174133826d0c1600d463f8033180e011c407846d1bf23212019cc47177e012c64186c3093a12ec019404b8002033c305802b166e11a4688880f10e6390c408881302120f9c3da882317d2130464485df1bbe07cc138828706261fac34c84e8808f01a40818c83097a2fa201ac4630bca00ac21a860b0d5d00ce6238c890bbe076c25e8be903e21ecc0198c8d0bda18d40c3860f191600b432186cf0f3d00ce25e8be9177e00cc2368525190900ce61f81f0800b00040024031854600be3798452803b10ec79d8f3e802f0fd410e805b01da063a00ac00115c22f5452840118002088a006c0010ead00260118162800f06d4082805303ae0222000c0011fc6001a000c003000200cc003400180022294003c009001a001c1fe80f7002e004413a866d1ada) (ReplayFast.packedGroup 6 0x3c2a005c00b000a250c003800101520c2c03a830f1ce61a4c05e821d071a1bdc37d8be9166a00947a9858b048e05946d080311f2600aa005c005001a024c00080a900ea31a41c6800b0c1201aa000c0011b1e001400380210002005c02380bf01de345405e803c808f37941f287f50ff235043ae8cfb008a3dac0678e730d263ccc26c86ef002600fe2788037806600dc3874017816202ec049801719f6031a00bc56902ae3f1c03d4001928600840098001002e003c01f401794ca001c790840b0fee1fe43cc804914ca001c046809b0546053c60d8016806b04e400b4001804200a400080b100b602ec0498139000a0fac00380d714e2031c370866f008e1eac3d787850fba1f6c01a82c300ea0eac09640478272016c1f58005000e29c406386e10cde35742be80ff007f02a403a4001804200a400084070fee1e140028007007e011c024c0e3012e010c05480ec808f0014003801702723a5c01a857d192e02a4073403f800a001c07280bf008600f60548076807703c40034039817e1adc0684015802a024a004c4e5001100de2b28008806718ac0044031822600ea013c08d000d008e3728f70804300140064019800a001a00bc017208e023439e801780320044049801707c60f940818050802f004404980130052062c08084090fea1fec6a08783002e02fc7c58095031235540048b31010206f40888b0301ae02f4051805105ce028200bc0110126004c01484090ff61e0c6c7805110ee033c0de80090082091c7b280a10c9a0cd2006c011000d0026004800d0742029a006c021208e1cf4006400980121cec75180090e76008c1ee87210dba019400b80310abe100443486f30605008e004873b004e008c34a84011ef900c67688008804f009c004873b070600dc1f1803113b62a7c01986d6806f008c00484fb158100ce004873b07062a7c0218dd5006500c627d8008804f009c77d8008804f13f4004402383ce002200cc6951286007a004c005009e008c05e80f9003205e404483c7080210243fa87f71a82010c0258027002e363c12680090089009e002804f004602f407c83c700320a0420487f70f0a06ec0998d3b0086012c2be8e7302561a4c6c783410dd2110c06184c90a6207247a980cf02c9008e02380230082030a011c0470032008c0258005009e03e41e38c970afa164c1a880c9049a0222011c3dd000a03e41e38401114a004c20187f50ff235043ae866d1ada1a3436e80231f561b9471a8691051e019c07b804501060c343778ef11eee030a00cc3e307ca012c6c780c2802f033439d80171d46033200bc01715ba00840664017819a1cec00b83831521005e4e380cd002e02f46ea8acb1a2a3a1450540178e760332006c08d000a013a004c6b70185001e00380090019001e00480310166036c0038027079632447d9809900c203ac1c683f900d2250c009862d015e32d2003c0091b9a001c34a8d8d053206747be4009806202cc39e8017001202747f580db07ca0f2c20387f51a8200640138f8b0d6e018407583870e723fc200cc0db07ca03a400c808504e2101c3fa8739065e0c2c3708b3301d618fc06783ad17b9005e004873d006202cc04e80db002e02ac0224017813a0f941e584070fea35047c586b700c23c4407540098e7a00c405980db07ca0f2c20387f70fba1e1400480eb01320c4c022801701d200dc05c81bf03760cb436e85811ada1d541418084806f04cc09c804d0aea018200bc105049a0182004c73d006202cc00480db07ca0f2c07484070fee1fd43ea8d410e7202a4009808506162cc4599827103ee035418880b71aaa3d94013804f1de205340a7803e80131cf406d803101660f941e584070fea350401b87390012009c7c58ef11ed601840a780cf002e02a418740378e7a00c405980db07ca0f2c20387f90eba1fd46a08739002600240138f8b1de23dac030814f019e005c034862d18e631a4186863d0af231c4381802d06da1c9c16f40098dc21bf475b8d530d1600240308179016e199c14f401d8af213c400e4031806202140548036806300dc0188003050200e40308f21004e15a4642857b1b1e31a418580fb1e8d00e66ab80378006036c07583e100620a8c43b814f0072018401e8d370fea1fdc3fc87e10fba1e640248053013a356401b829c80a71bb40a1404981b60a8c0a7887707fe0214037809d18d20f6c376830b061e0d34038403d8d2a007a01cc031000603ac4be80270de60a8c0a780db07c2014c3fa87e11daa00f41ad403180060124018839b00d203ac06d80530fea25f401386f310ee033c6fa803880a7036c69b80ea806308cc02480eb000600c41c9805300ae1c9c02a802c80af375401840558de60162029c2a3029e018406d80eb07c20f2c7bb86ef1a6e1fe43cc805303ca013c2a7856f17b2092c0cb405381d60a8c0a78f770dde036c1f08d370fea1f841ad83150ff21d743cc806107961014191845b1faa009c2b48bef0f4e2f640cb81370bae015c043876910c21b8a018c00300920e644be80db01d6027469b87f50fc200c401340498006036c024838d070a018404e8f21004e15a4151814f0f3501266ab806907ee000c0da839d062e0a8c1b78c3d0e723fdc0098e87033500f67f6809c80530f3c1e58092803f004c00381010051001e0018005000e01840098739000a)) (q (ReplayFast.packedGroup 4 0x60018101000a000400980410015000600080210012025c1e3840102020044006808f16e61fd43f0808d000e0a8c017809a8013004400680210026100404681010052102c3fb87f90fa21d747ea809b1b1e002406880510de601041178037014225fc05e8ede8013004420587f70012363c006800f0086010403e40098042004400681b50026040404684010052102c7ea809b0b160b5c6c787f90eba1fd43f083ff0de63b5401b814f03a200541378063016e037c004401589e2094c1e1871b20ae3d62004c08d002602dc05e800901cd004620080148003003400080f10022062c01a8c02802b0404002400181e2004400a818b0202001400080dd05450056080803b000f04047ea8005800e00440148005004e004c00f809b002a02443fa87f91a821f843ae80390036030476a86f301e600b401b8727003a3d9427885891f722dda00fc005000e0044126828c8037004400980d31f9a006c0678e730d261364377803e8037014415680d8802f1a54002801e801f0364006c0030009002e007807480130404006802900ea379c3fc875d12fa026c002807d0de63d9401b4005800a002c00380011aa601140048579048e10ec02e8023003500261fc801700260024019840b0ff61fe43af875d0d4a3b9401b401787f23da4341827703c2) (ReplayFast.packedGroup 0 0x74200640009047002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25449 : (runProg 6 (evenMask 217) (s25449,get4 s25449 0) p25449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h60 h64 h80 h102 h103 h106 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s25449 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,Z4974,Z930,Z930⟩,⟨Z1606,(R (R Z7068 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2579 49)⟩,⟨⟨Z159,Z3983,Z159,Z159⟩,⟨Z1095,Z5420,Z1095,Z1095⟩,⟨Z1837,(R (R (R Z7435 u16 16) u28 28) u80 80),Z1837,Z1837⟩,(R u103 Z2819 103)⟩,⟨⟨Z353,Z4295,Z353,Z353⟩,⟨Z1244,(R (R Z5895 u16 16) u80 80),Z1244,Z1244⟩,⟨(R u102 Z2068 102),(R (R Z7638 u24 24) u28 28),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u60 Z3054 60)⟩,⟨⟨Z560,Z4695,Z560,Z560⟩,⟨Z1412,Z6543,Z1412,Z1412⟩,(R u45 Z2300 45),Z3393⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5203,Z970,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2628⟩,⟨⟨Z191,Z4030,Z191,Z191⟩,⟨Z1134,Z5494,Z1134,Z1134⟩,⟨Z1858,(R (R Z7454 u16 16) u80 80),Z1858,Z1858⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R Z400 u80 80),Z4374,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1304,Z6146,Z1304,Z1304⟩,⟨(R u106 Z2171 106),Z7748,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨⟨Z600,Z4788,Z600,Z600⟩,⟨(R u29 Z1470 29),Z6630,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2460 u16 16) u64 64),Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1016,Z5243,Z1016,Z1016⟩,⟨(R u106 Z1753 106),Z7310,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2681⟩,⟨⟨(R Z270 u38 38),Z4103,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1171 u24 24),Z5547,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u102 Z1969 102),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2884⟩,⟨⟨(R u106 Z489 106),Z4451,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1349,(R (R Z6318 u16 16) u80 80),Z1349,Z1349⟩,Z2211,(R u127 Z3299 127)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4833,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2511 113),Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1033,Z5322,Z1033,Z1033⟩,⟨Z1821,(R (R Z7415 u16 16) u80 80),Z1821,Z1821⟩,(R u126 (R u102 Z2774 102) 126)⟩,⟨⟨Z328,Z4232,Z328,Z328⟩,⟨Z1198,Z5658,Z1198,Z1198⟩,⟨Z2047,(R Z7513 u28 28),Z2047,Z2047⟩,(R u60 Z2961 60)⟩,⟨⟨Z533,Z4534,Z533,Z533⟩,⟨Z1388,Z6379,Z1388,Z1388⟩,(R u60 Z2248 60),Z3337⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4894,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2530 49),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z4991,Z934,Z934⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7073 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2590 49)⟩,⟨⟨Z165,Z3994,Z165,Z165⟩,⟨Z1114,Z5432,Z1114,Z1114⟩,⟨Z1846,(R (R (R Z7439 u16 16) u28 28) u80 80),Z1846,Z1846⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z366,Z4318,Z366,Z366⟩,⟨Z1250,(R Z5986 u28 28),Z1250,Z1250⟩,⟨Z2074,(R Z7693 u28 28),Z2074,Z2074⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z564,Z4740,Z564,Z564⟩,⟨Z1444,(R Z6567 u64 64),Z1444,Z1444⟩,(R u109 Z2324 109),Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z983,Z5216,Z983,Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7294 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2640⟩,⟨⟨(R u1 Z195 1),Z4054,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1143,Z5510,Z1143,Z1143⟩,⟨Z1862,(R (R Z7461 u16 16) u80 80),Z1862,Z1862⟩,Z2867⟩,⟨⟨(R u1 Z408 1),Z4384,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1317,(R Z6251 u28 28),Z1317,Z1317⟩,⟨(R u106 Z2178 106),Z7773,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 Z3244 127)⟩,⟨⟨Z611,Z4802,Z611,Z611⟩,⟨(R u29 Z1476 29),Z6647,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3460⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1021,Z5253,Z1021,Z1021⟩,⟨(R Z1787 u39 39),(R (R Z7401 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u102 Z289 102),Z4196,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1177,Z5587,Z1177,Z1177⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z7494,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,Z2889⟩,⟨⟨(R u106 Z501 106),Z4471,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1357,(R (R Z6327 u16 16) u80 80),Z1357,Z1357⟩,Z2219,(R u126 Z3306 126)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4843,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z6840,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2515 113),Z3508⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1037,Z5347,Z1037,Z1037⟩,⟨Z1825,(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),Z1825,Z1825⟩,(R u126 Z2778 126)⟩,⟨⟨(R u103 Z333 103),Z4236,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1229,Z5694,Z1229,Z1229⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z7519 u28 28),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,(R u126 (R u106 Z2989 106) 126)⟩,⟨⟨Z541,Z4539,Z541,Z541⟩,⟨Z1393,Z6426,Z1393,Z1393⟩,(R u60 Z2252 60),Z3352⟩,⟨⟨Z883,Z4926,Z883,Z883⟩,⟨(R u29 Z1565 29),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2549 113),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z954,Z5006,Z954,Z954⟩,⟨Z1641,(R Z7083 u24 24),Z1641,Z1641⟩,(R u113 Z2604 113)⟩,⟨⟨Z181,Z4006,Z181,Z181⟩,⟨(R Z1119 u24 24),Z5444,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z1850,Z1850⟩,(R u127 Z2831 127)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4328,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1254,(R (R Z6042 u16 16) u80 80),Z1254,Z1254⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z7730 u28 28),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z574,Z4747,Z574,Z574⟩,⟨Z1451,Z6578,Z1451,Z1451⟩,(R u45 Z2386 45),Z3422⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,Z5223,Z988,Z988⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z7298 u16 16) u80 80),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,Z2651⟩,⟨⟨(R u65 Z226 65),Z4078,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1147,Z5521,Z1147,Z1147⟩,⟨Z1866,(R (R Z7472 u16 16) u80 80),Z1866,Z1866⟩,Z2873⟩,⟨⟨Z455,Z4404,Z455,Z455⟩,⟨(R Z1330 u28 28),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u106 Z2187 106) u110 110),Z7788,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z615,Z4813,Z615,Z615⟩,⟨(R u93 Z1485 93),(R Z6707 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2496 49),Z3467⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨Z1025,Z5263,Z1025,Z1025⟩,⟨(R u103 Z1796 103),(R (R Z7405 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2755 u38 38) u62 62)⟩,⟨⟨Z302,Z4210,Z302,Z302⟩,⟨Z1182,Z5602,Z1182,Z1182⟩,⟨(R u103 Z2013 103),(R Z7502 u24 24),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u49 Z2902 49)⟩,⟨⟨Z513,Z4496,Z513,Z513⟩,⟨Z1374,(R (R Z6339 u16 16) u80 80),Z1374,Z1374⟩,Z2229,Z3320⟩,⟨⟨(R Z771 u80 80),Z4853,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6848,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2521 113),Z3528⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z5358,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,(R (R (R Z7427 u16 16) u24 24) u80 80),Z1829,Z1829⟩,Z2791⟩,⟨⟨Z340,Z4258,Z340,Z340⟩,⟨Z1233,Z5713,Z1233,Z1233⟩,⟨(R u103 (R u102 Z2057 102) 103),Z7529,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u60 Z3002 60)⟩,⟨⟨Z545,Z4571,Z545,Z545⟩,⟨Z1401,(R Z6487 u24 24),Z1401,Z1401⟩,(R u106 Z2269 106),Z3363⟩,⟨⟨Z906,Z4952,Z906,Z906⟩,⟨(R u93 Z1582 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2553 113),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,Z5016,Z960,Z960⟩,⟨Z1650,Z7093,Z1650,Z1650⟩,(R u113 Z2614 113)⟩,⟨⟨Z187,Z4012,Z187,Z187⟩,⟨Z1125,Z5460,Z1125,Z1125⟩,⟨Z1854,(R (R Z7447 u16 16) u80 80),Z1854,Z1854⟩,Z2843⟩,⟨⟨Z389,Z4351,Z389,Z389⟩,⟨(R u93 Z1286 93),Z6078,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2164 106),Z7738,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4778,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1462 u124 124),Z6595,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R Z2456 u64 64),Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,Z5231,Z999,Z999⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7305 u16 16) u80 80),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2677⟩,⟨⟨(R u14 Z249 14),Z4084,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1166,Z5537,Z1166,Z1166⟩,⟨Z1870,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1870,Z1870⟩,Z2879⟩,⟨⟨(R u14 Z471 14),Z4427,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1344,(R (R Z6310 u16 16) u80 80),Z1344,Z1344⟩,Z2198,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4821,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2507 113),Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1029,Z5298,Z1029,Z1029⟩,⟨Z1815,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1815,Z1815⟩,(R u126 (R u102 Z2768 102) 126)⟩,⟨⟨Z314,Z4215,Z314,Z314⟩,⟨Z1193,Z5638,Z1193,Z1193⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),(R Z7508 u24 24),(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,(R u113 Z2934 113)⟩,⟨⟨Z522,Z4529,Z522,Z522⟩,⟨(R Z1382 u28 28),(R (R (R Z6347 u16 16) u64 64) u80 80),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R Z2237 u111 111),Z3327⟩,⟨⟨Z830,Z4863,Z830,Z830⟩,⟨(R u93 Z1531 93),Z6856,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2525 49),Z3539⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3915,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z5377,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1833,Z1833⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨(R u103 Z344 103),Z4271,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1239,Z5774,Z1239,Z1239⟩,⟨(R u103 Z2063 103),(R (R Z7567 u24 24) u28 28),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u127 Z3042 127)⟩,⟨⟨Z550,Z4674,Z550,Z550⟩,⟨Z1408,(R Z6510 u28 28),Z1408,Z1408⟩,(R u106 Z2283 106),Z3382⟩,⟨⟨Z922,Z4961,Z922,Z922⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2557 113),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z931,Z4980,Z931,Z931⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z7069 u16 16) u80 80),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u49 Z2587 49)⟩,⟨⟨Z160,Z3984,Z160,Z160⟩,⟨Z1101,Z5425,Z1101,Z1101⟩,⟨Z1838,(R (R (R Z7436 u16 16) u28 28) u80 80),Z1838,Z1838⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨Z354,Z4296,Z354,Z354⟩,⟨Z1246,(R (R Z5970 u16 16) u80 80),Z1246,Z1246⟩,⟨(R u102 Z2069 102),(R (R Z7639 u24 24) u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u60 Z3055 60)⟩,⟨⟨Z561,Z4696,Z561,Z561⟩,⟨Z1440,Z6547,Z1440,Z1440⟩,(R u45 Z2304 45),Z3395⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,Z5208,Z971,Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7200 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u60 Z2633 60)⟩,⟨⟨Z192,Z4031,Z192,Z192⟩,⟨Z1135,Z5495,Z1135,Z1135⟩,⟨Z1859,(R (R Z7455 u16 16) u80 80),Z1859,Z1859⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R Z401 u80 80),Z4378,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1307,(R Z6190 u28 28),Z1307,Z1307⟩,⟨(R u106 Z2172 106),(R Z7753 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨Z601,Z4789,Z601,Z601⟩,⟨(R u29 Z1472 29),Z6631,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R (R Z2461 u16 16) u64 64),Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1017,Z5247,Z1017,Z1017⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z7398 u16 16) u80 80),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u102 Z277 102),Z4104,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1172 u24 24),Z5572,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,Z2885⟩,⟨⟨(R u106 Z495 106),Z4452,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1354,(R (R Z6322 u16 16) u80 80),Z1354,Z1354⟩,Z2212,(R u127 Z3300 127)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4834,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6791 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2512 113),Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1034,Z5327,Z1034,Z1034⟩,⟨Z1822,(R (R Z7417 u16 16) u80 80),Z1822,Z1822⟩,(R u126 Z2775 126)⟩,⟨⟨Z329,Z4233,Z329,Z329⟩,⟨Z1199,Z5659,Z1199,Z1199⟩,⟨Z2048,(R Z7515 u28 28),Z2048,Z2048⟩,(R (R Z2971 u42 42) u62 62)⟩,⟨⟨Z534,Z4535,Z534,Z534⟩,⟨Z1389,(R Z6403 u24 24),Z1389,Z1389⟩,Z2249,Z3339⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4922,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z6932 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2531 49),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z4992,Z936,Z936⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z7076 u16 16) u80 80),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u49 Z2591 49)⟩,⟨⟨Z172,Z3996,Z172,Z172⟩,⟨(R Z1116 u24 24),Z5438,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1847,(R (R (R Z7440 u16 16) u28 28) u80 80),Z1847,Z1847⟩,(R u127 Z2828 127)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4322,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1251,Z5995,Z1251,Z1251⟩,⟨Z2076,(R Z7694 u28 28),Z2076,Z2076⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z565,Z4741,Z565,Z565⟩,⟨Z1445,Z6571,Z1445,Z1445⟩,(R (R (R (R u109 (R Z2328 u101 101) 109) u110 110) u111 111) u125 125),Z3413⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,Z5217,Z984,Z984⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u60 Z2645 60)⟩,⟨⟨(R u1 Z200 1),Z4055,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1144,Z5515,Z1144,Z1144⟩,⟨Z1863,(R (R Z7466 u16 16) u80 80),Z1863,Z1863⟩,Z2870⟩,⟨⟨(R u65 Z434 65),Z4399,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z6270,Z1327,Z1327⟩,⟨(R (R u106 Z2183 106) u110 110),Z7776,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u127 Z3246 127)⟩,⟨⟨(R Z612 u80 80),Z4807,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),(R Z6651 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3462⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1022,Z5254,Z1022,Z1022⟩,⟨(R Z1788 u39 39),(R (R Z7402 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨(R u102 Z292 102),Z4198,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1179,Z5588,Z1179,Z1179⟩,⟨(R (R u102 Z1976 102) u110 110),Z7498,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z2892⟩,⟨⟨(R u106 Z505 106),Z4472,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1358,(R (R Z6330 u16 16) u80 80),Z1358,Z1358⟩,Z2223,Z3317⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4844,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6841,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2516 113),Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,Z5348,Z1038,Z1038⟩,⟨Z1826,(R (R (R Z7424 u16 16) u24 24) u80 80),Z1826,Z1826⟩,(R u102 Z2779 102)⟩,⟨⟨Z334,Z4238,Z334,Z334⟩,⟨Z1230,Z5698,Z1230,Z1230⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z7520 u28 28),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,(R u126 Z2990 126)⟩,⟨⟨Z542,Z4540,Z542,Z542⟩,⟨Z1394,(R (R Z6451 u24 24) u28 28),Z1394,Z1394⟩,(R u60 Z2259 60),Z3353⟩,⟨⟨Z894,Z4931,Z894,Z894⟩,⟨(R u29 Z1567 29),(R (R Z6936 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2550 113),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z957,Z5007,Z957,Z957⟩,⟨Z1643,(R Z7084 u28 28),Z1643,Z1643⟩,(R u113 Z2605 113)⟩,⟨⟨Z184,Z4007,Z184,Z184⟩,⟨(R Z1121 u24 24),Z5449,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1851,(R (R Z7444 u16 16) u80 80),Z1851,Z1851⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z380,Z4346,Z380,Z380⟩,⟨(R u29 Z1255 29),Z6046,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7733,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z580,Z4769,Z580,Z580⟩,⟨Z1453,Z6579,Z1453,Z1453⟩,(R u45 Z2395 45),Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,Z5224,Z989,Z989⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z7299 u16 16) u80 80),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2673⟩,⟨⟨(R u65 Z232 65),Z4079,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5526,Z1148,Z1148⟩,⟨Z1867,(R (R Z7477 u16 16) u80 80),Z1867,Z1867⟩,Z2875⟩,⟨⟨Z459,Z4406,Z459,Z459⟩,⟨(R Z1333 u28 28),(R (R (R Z6303 u16 16) u24 24) u80 80),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R u106 Z2188 106) u110 110),Z7791,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R Z617 u80 80),Z4814,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2497 49),Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,Z5264,Z1026,Z1026⟩,⟨(R u103 Z1797 103),(R (R Z7407 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R Z2757 u38 38)⟩,⟨⟨Z303,Z4211,Z303,Z303⟩,⟨Z1184,Z5603,Z1184,Z1184⟩,⟨(R u103 Z2022 103),(R Z7503 u24 24),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z516,Z4514,Z516,Z516⟩,⟨Z1375,(R (R Z6342 u16 16) u80 80),Z1375,Z1375⟩,Z2231,Z3321⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4854,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1527 93),Z6849,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2522,Z3531⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1050 29),Z5367,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1830,(R (R (R Z7428 u16 16) u24 24) u80 80),Z1830,Z1830⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨(R u103 Z341 103),Z4260,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1235,Z5738,Z1235,Z1235⟩,⟨(R u103 (R u102 Z2058 102) 103),Z7533,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u60 Z3009 60)⟩,⟨⟨Z546,Z4572,Z546,Z546⟩,⟨Z1404,(R Z6494 u28 28),Z1404,Z1404⟩,(R u106 Z2270 106),Z3372⟩,⟨⟨Z907,Z4953,Z907,Z907⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6940 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2554 113),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,Z5042,Z962,Z962⟩,⟨(R Z1653 u80 80),(R (R Z7107 u24 24) u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2615 113)⟩,⟨⟨Z188,Z4025,Z188,Z188⟩,⟨Z1128,Z5467,Z1128,Z1128⟩,⟨Z1855,(R (R Z7451 u16 16) u80 80),Z1855,Z1855⟩,Z2846⟩,⟨⟨Z391,Z4352,Z391,Z391⟩,⟨(R u93 Z1287 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2165 106),(R Z7740 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u126 Z3199 126)⟩,⟨⟨Z593,Z4779,Z593,Z593⟩,⟨(R Z1464 u124 124),(R Z6599 u64 64),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R Z2457 u16 16),Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5236,Z1005,Z1005⟩,⟨(R u106 (R u102 Z1749 102) 106),Z7307,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u14 Z255 14),Z4099,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1167,Z5538,Z1167,Z1167⟩,⟨(R u102 Z1962 102),(R (R Z7484 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2881⟩,⟨⟨(R u14 Z476 14),Z4428,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1346,(R (R Z6311 u16 16) u80 80),Z1346,Z1346⟩,Z2199,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4826,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2508 113),Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1030,Z5299,Z1030,Z1030⟩,⟨Z1818,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1818,Z1818⟩,(R u126 Z2769 126)⟩,⟨⟨Z317,Z4216,Z317,Z317⟩,⟨Z1195,Z5643,Z1195,Z1195⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z7509 u24 24),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R Z2942 u125 125)⟩,⟨⟨Z528,Z4530,Z528,Z528⟩,⟨(R Z1383 u28 28),Z6350,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R Z2238 u111 111),Z3328⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4864,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6857,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2526 49),Z3540⟩⟩,⟨⟨⟨Z139,Z3974,Z139,Z139⟩,⟨(R u93 Z1082 93),Z5403,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R (R (R Z7432 u16 16) u24 24) u80 80),Z1834,Z1834⟩,(R u127 Z2815 127)⟩,⟨⟨(R u103 Z345 103),Z4274,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1240,Z5775,Z1240,Z1240⟩,⟨(R u103 Z2064 103),(R (R Z7633 u24 24) u28 28),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u127 Z3043 127)⟩,⟨⟨Z555,Z4675,Z555,Z555⟩,⟨Z1409,(R Z6522 u28 28),Z1409,Z1409⟩,(R Z2293 u124 124),Z3384⟩,⟨⟨Z923,Z4966,Z923,Z923⟩,⟨(R u93 Z1593 93),(R (R Z6971 u24 24) u28 28),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2558 113),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z4986,Z932,Z932⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z7070 u16 16) u24 24) u80 80),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u49 Z2588 49)⟩,⟨⟨Z163,Z3986,Z163,Z163⟩,⟨Z1102,Z5426,Z1102,Z1102⟩,⟨Z1839,(R (R (R Z7437 u16 16) u28 28) u80 80),Z1839,Z1839⟩,(R u127 Z2822 127)⟩,⟨⟨Z357,Z4300,Z357,Z357⟩,⟨Z1248,Z5974,Z1248,Z1248⟩,⟨(R u102 Z2071 102),(R Z7667 u24 24),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u60 Z3060 60)⟩,⟨⟨Z562,Z4734,Z562,Z562⟩,⟨Z1441,Z6559,Z1441,Z1441⟩,(R u45 Z2309 45),Z3397⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z979,Z5210,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7203 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u60 Z2637 60)⟩,⟨⟨Z193,Z4032,Z193,Z193⟩,⟨Z1137,Z5499,Z1137,Z1137⟩,⟨Z1860,(R (R Z7459 u16 16) u80 80),Z1860,Z1860⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R Z403 u80 80),Z4379,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1315,(R (R Z6234 u16 16) u80 80),Z1315,Z1315⟩,⟨(R u106 Z2176 106),Z7769,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨Z605,Z4793,Z605,Z605⟩,⟨(R u29 Z1473 29),Z6639,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2478,Z3455⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z5248,Z1019,Z1019⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u102 Z283 102),Z4190,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1173 u24 24),Z5573,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R Z7489 u24 24),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,Z2886⟩,⟨⟨Z499,Z4469,Z499,Z499⟩,⟨Z1355,(R (R Z6323 u16 16) u80 80),Z1355,Z1355⟩,Z2213,(R u126 Z3304 126)⟩,⟨⟨Z724,Z4838,Z724,Z724⟩,⟨Z1500,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1500,Z1500⟩,(R u113 Z2513 113),Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1035,Z5335,Z1035,Z1035⟩,⟨Z1823,(R (R Z7421 u16 16) u80 80),Z1823,Z1823⟩,(R u102 Z2776 102)⟩,⟨⟨(R u103 Z330 103),Z4234,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1200,Z5667,Z1200,Z1200⟩,⟨Z2049,(R Z7516 u28 28),Z2049,Z2049⟩,(R u126 (R u106 Z2978 106) 126)⟩,⟨⟨Z536,Z4536,Z536,Z536⟩,⟨Z1390,(R Z6406 u28 28),Z1390,Z1390⟩,(R u60 Z2250 60),Z3341⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4923,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z6933 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2532 49),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z4997,Z941,Z941⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z7080 u16 16) u80 80),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2602 113)⟩,⟨⟨Z175,Z3998,Z175,Z175⟩,⟨(R Z1117 u24 24),Z5439,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,(R (R (R Z7441 u16 16) u28 28) u80 80),Z1848,Z1848⟩,(R u103 Z2829 103)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4325,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1252,Z6003,Z1252,Z1252⟩,⟨Z2083,(R Z7715 u28 28),Z2083,Z2083⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z567,Z4745,Z567,Z567⟩,⟨Z1447,Z6574,Z1447,Z1447⟩,(R u45 (R u14 Z2333 14) 45),Z3415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z5218,Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7296 u16 16) u28 28) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 Z2646 60)⟩,⟨⟨(R Z218 u13 13),Z4062,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1145,Z5516,Z1145,Z1145⟩,⟨Z1864,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1864,Z1864⟩,Z2871⟩,⟨⟨(R u65 Z446 65),Z4402,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1328 u28 28),(R (R Z6294 u16 16) u80 80),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z7781 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z613 u80 80),Z4808,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6655,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u49 Z2490 49),Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z1789,(R (R Z7403 u16 16) u80 80),Z1789,Z1789⟩,Z2734⟩,⟨⟨(R Z294 u78 78),Z4202,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1180,Z5593,Z1180,Z1180⟩,⟨(R u103 Z2009 103),Z7499,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2893⟩,⟨⟨(R Z506 u78 78),Z4494,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1359,(R (R Z6335 u16 16) u80 80),Z1359,Z1359⟩,Z2224,Z3318⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4845,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),Z6842,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2518 113),Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,Z5352,Z1039,Z1039⟩,⟨Z1827,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1827,Z1827⟩,(R u126 (R u102 Z2780 102) 126)⟩,⟨⟨(R u103 Z335 103),Z4240,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1231,Z5711,Z1231,Z1231⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z7521 u28 28) u64 64),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R u126 (R u106 Z2991 106) 126)⟩,⟨⟨Z543,Z4567,Z543,Z543⟩,⟨Z1395,(R Z6467 u24 24),Z1395,Z1395⟩,(R u60 Z2261 60),Z3357⟩,⟨⟨Z900,Z4932,Z900,Z900⟩,⟨(R u93 Z1580 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2551 113),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z5008,Z958,Z958⟩,⟨Z1645,Z7088,Z1645,Z1645⟩,(R u113 Z2612 113)⟩,⟨⟨Z185,Z4008,Z185,Z185⟩,⟨Z1122,Z5458,Z1122,Z1122⟩,⟨Z1852,(R (R Z7445 u16 16) u80 80),Z1852,Z1852⟩,Z2840⟩,⟨⟨Z382,Z4347,Z382,Z382⟩,⟨(R u29 Z1267 29),(R Z6058 u28 28),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z7734,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4771,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1456,Z6587,Z1456,Z1456⟩,Z2435,Z3432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z5229,Z992,Z992⟩,⟨(R Z1735 u38 38),(R (R Z7300 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2675 u124 124)⟩,⟨⟨(R Z244 u101 101),Z4080,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1160,Z5527,Z1160,Z1160⟩,⟨Z1868,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1868,Z1868⟩,Z2877⟩,⟨⟨(R u14 Z465 14),Z4408,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1335,(R (R (R Z6306 u16 16) u28 28) u80 80),Z1335,Z1335⟩,Z2189,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4815,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2505 49),Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3820,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1027,Z5271,Z1027,Z1027⟩,⟨(R u103 Z1798 103),(R (R Z7408 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u126 Z2762 126)⟩,⟨⟨Z306,Z4212,Z306,Z306⟩,⟨Z1186,Z5604,Z1186,Z1186⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),(R Z7505 u24 24),(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,(R u113 Z2927 113)⟩,⟨⟨Z518,Z4515,Z518,Z518⟩,⟨Z1380,(R (R Z6343 u16 16) u80 80),Z1380,Z1380⟩,Z2235,Z3323⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4855,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1528 93),Z6850,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2523 49),Z3536⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z5368,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R (R (R Z7429 u16 16) u24 24) u80 80),Z1831,Z1831⟩,(R Z2810 u39 39)⟩,⟨⟨(R u103 Z342 103),Z4262,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1237,Z5739,Z1237,Z1237⟩,⟨(R u103 (R u102 Z2059 102) 103),Z7537,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R u127 Z3037 127)⟩,⟨⟨Z547,Z4576,Z547,Z547⟩,⟨Z1406,(R Z6499 u28 28),Z1406,Z1406⟩,(R u106 Z2272 106),Z3375⟩,⟨⟨Z908,Z4955,Z908,Z908⟩,⟨(R u93 Z1590 93),(R (R Z6943 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2555 113),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,Z5047,Z967,Z967⟩,⟨(R Z1655 u80 80),(R (R Z7188 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2616 113)⟩,⟨⟨Z189,Z4026,Z189,Z189⟩,⟨Z1132,Z5468,Z1132,Z1132⟩,⟨Z1856,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1856,Z1856⟩,Z2852⟩,⟨⟨Z392,Z4354,Z392,Z392⟩,⟨(R u93 Z1292 93),Z6114,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2166 106),Z7741,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u126 Z3202 126)⟩,⟨⟨Z594,Z4780,Z594,Z594⟩,⟨(R Z1465 u124 124),Z6603,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R (R Z2458 u16 16) u64 64),Z3439⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1011 u24 24) u28 28),Z5241,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u102 Z1750 102),(R Z7308 u24 24),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2679 u124 124)⟩,⟨⟨(R u14 Z261 14),Z4100,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1169 u24 24),Z5545,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z1963 102),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2882⟩,⟨⟨(R Z483 u42 42),Z4432,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1347,(R (R Z6314 u16 16) u80 80),Z1347,Z1347⟩,Z2209,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4827,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2509 113),Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,Z5303,Z1031,Z1031⟩,⟨Z1819,(R (R (R Z7412 u16 16) u28 28) u80 80),Z1819,Z1819⟩,(R u102 Z2770 102)⟩,⟨⟨(R Z322 u39 39),Z4230,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1196,Z5653,Z1196,Z1196⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),(R Z7510 u24 24),(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,Z2946⟩,⟨⟨Z531,Z4531,Z531,Z531⟩,⟨(R Z1384 u28 28),(R Z6358 u28 28),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R Z2240 u111 111),Z3333⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4889,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6863,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2528 49),Z3564⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,⟨(R u93 Z1083 93),Z5408,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z1835,Z1835⟩,(R u103 Z2816 103)⟩,⟨⟨(R u103 Z346 103),Z4290,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1241,Z5779,Z1241,Z1241⟩,⟨(R u103 Z2065 103),(R (R Z7636 u24 24) u28 28),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u127 Z3044 127)⟩,⟨⟨Z557,Z4676,Z557,Z557⟩,⟨Z1410,Z6535,Z1410,Z1410⟩,(R u45 Z2297 45),Z3385⟩,⟨⟨Z924,Z4968,Z924,Z924⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7053 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2576 49),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,Z4987,Z933,Z933⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z7071 u16 16) u28 28) u80 80),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u49 Z2589 49)⟩,⟨⟨Z164,Z3990,Z164,Z164⟩,⟨Z1113,Z5427,Z1113,Z1113⟩,⟨Z1845,(R (R (R Z7438 u16 16) u28 28) u80 80),Z1845,Z1845⟩,(R u103 Z2823 103)⟩,⟨⟨Z360,Z4314,Z360,Z360⟩,⟨Z1249,Z5978,Z1249,Z1249⟩,⟨(R u102 Z2072 102),(R Z7692 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u60 Z3066 60)⟩,⟨⟨Z563,Z4738,Z563,Z563⟩,⟨Z1442,Z6563,Z1442,Z1442⟩,(R u45 (R Z2312 u13 13) 45),Z3399⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,Z5211,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7293 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u60 Z2639 60)⟩,⟨⟨Z194,Z4036,Z194,Z194⟩,⟨Z1139,Z5509,Z1139,Z1139⟩,⟨Z1861,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1861,Z1861⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4380,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1316,Z6238,Z1316,Z1316⟩,⟨(R u106 Z2177 106),Z7770,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u127 Z3242 127)⟩,⟨⟨Z606,Z4794,Z606,Z606⟩,⟨(R u29 Z1474 29),Z6643,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1020,Z5252,Z1020,Z1020⟩,⟨Z1765,(R (R (R Z7400 u16 16) u28 28) u80 80),Z1765,Z1765⟩,(R u113 Z2714 113)⟩,⟨⟨(R u102 Z286 102),Z4194,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1175,Z5577,Z1175,Z1175⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R Z7490 u28 28),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,Z2887⟩,⟨⟨(R u106 Z500 106),Z4470,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1356,(R (R Z6326 u16 16) u80 80),Z1356,Z1356⟩,Z2217,(R u126 Z3305 126)⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4839,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z6839,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2514 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,Z5341,Z1036,Z1036⟩,⟨Z1824,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1824,Z1824⟩,(R u126 (R u102 Z2777 102) 126)⟩,⟨⟨Z332,Z4235,Z332,Z332⟩,⟨Z1228,Z5693,Z1228,Z1228⟩,⟨Z2050,(R Z7518 u28 28),Z2050,Z2050⟩,(R u126 Z2979 126)⟩,⟨⟨Z539,Z4538,Z539,Z539⟩,⟨Z1391,Z6423,Z1391,Z1391⟩,Z2251,Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4924,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2548,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z953,Z5002,Z953,Z953⟩,⟨Z1637,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1637,Z1637⟩,(R u113 Z2603 113)⟩,⟨⟨Z177,Z4002,Z177,Z177⟩,⟨(R Z1118 u24 24),Z5443,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1849,(R (R (R Z7442 u16 16) u28 28) u80 80),Z1849,Z1849⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4326,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1253,Z6006,Z1253,Z1253⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7716 u28 28),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z569,Z4746,Z569,Z569⟩,⟨Z1450,Z6575,Z1450,Z1450⟩,(R u45 Z2383 45),Z3417⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z5222,Z986,Z986⟩,⟨Z1712,(R (R Z7297 u16 16) u80 80),Z1712,Z1712⟩,(R u60 Z2648 60)⟩,⟨⟨(R u65 Z221 65),Z4066,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,Z5517,Z1146,Z1146⟩,⟨Z1865,(R (R Z7468 u16 16) u80 80),Z1865,Z1865⟩,Z2872⟩,⟨⟨(R u65 Z447 65),Z4403,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1329 u28 28),(R (R Z6298 u16 16) u80 80),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R u106 Z2185 106) u110 110),Z7784,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R Z614 u80 80),Z4809,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1484 93),Z6666,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2493 49),Z3464⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,⟨Z1024,Z5262,Z1024,Z1024⟩,⟨(R Z1791 u39 39),(R (R Z7404 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2747⟩,⟨⟨Z300,Z4206,Z300,Z300⟩,⟨Z1181,Z5594,Z1181,Z1181⟩,⟨(R u103 Z2010 103),(R (R Z7501 u24 24) u28 28),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z512,Z4495,Z512,Z512⟩,⟨Z1360,(R (R Z6338 u16 16) u80 80),Z1360,Z1360⟩,Z2225,Z3319⟩,⟨⟨(R Z750 u13 13),Z4849,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6847 u64 64),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2519 113),Z3527⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,Z5353,Z1042,Z1042⟩,⟨Z1828,(R (R (R Z7426 u16 16) u24 24) u80 80),Z1828,Z1828⟩,Z2787⟩,⟨⟨(R u103 Z336 103),Z4254,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1232,Z5712,Z1232,Z1232⟩,⟨(R Z2055 u39 39),Z7528,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2999⟩,⟨⟨Z544,Z4568,Z544,Z544⟩,⟨Z1396,(R Z6471 u24 24),Z1396,Z1396⟩,(R u60 Z2262 60),Z3359⟩,⟨⟨Z901,Z4942,Z901,Z901⟩,⟨(R u93 Z1581 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2552 113),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,Z5015,Z959,Z959⟩,⟨Z1647,Z7092,Z1647,Z1647⟩,(R u113 Z2613 113)⟩,⟨⟨Z186,Z4010,Z186,Z186⟩,⟨Z1124,Z5459,Z1124,Z1124⟩,⟨Z1853,(R (R Z7446 u16 16) u80 80),Z1853,Z1853⟩,Z2841⟩,⟨⟨Z385,Z4350,Z385,Z385⟩,⟨(R u93 Z1281 93),Z6062,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z7735,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4773,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1461 u124 124),Z6591,(R Z1461 u124 124),(R Z1461 u124 124)⟩,Z2446,Z3433⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z5230,Z993,Z993⟩,⟨(R Z1736 u42 42),(R (R Z7304 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2676 u124 124)⟩,⟨⟨Z247,Z4083,Z247,Z247⟩,⟨Z1161,Z5536,Z1161,Z1161⟩,⟨Z1869,(R (R Z7481 u16 16) u80 80),Z1869,Z1869⟩,Z2878⟩,⟨⟨(R u14 Z470 14),Z4426,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1341,(R (R (R Z6307 u16 16) u28 28) u80 80),Z1341,Z1341⟩,Z2197,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4820,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2506 113),Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3821,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1028,Z5272,Z1028,Z1028⟩,⟨(R u103 Z1809 103),(R (R Z7409 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u102 Z2763 102)⟩,⟨⟨Z308,Z4213,Z308,Z308⟩,⟨Z1190,Z5612,Z1190,Z1190⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),(R Z7506 u24 24),(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,(R u113 Z2933 113)⟩,⟨⟨Z519,Z4516,Z519,Z519⟩,⟨(R Z1381 u28 28),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R Z2236 u111 111),Z3325⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4862,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6855 u64 64),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u49 Z2524 49),Z3538⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z5376,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R (R (R Z7430 u16 16) u24 24) u80 80),Z1832,Z1832⟩,(R (R Z2812 u39 39) u63 63)⟩,⟨⟨Z343,Z4270,Z343,Z343⟩,⟨Z1238,Z5743,Z1238,Z1238⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z7538 u64 64),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R u127 Z3038 127)⟩,⟨⟨Z548,Z4673,Z548,Z548⟩,⟨Z1407,(R Z6506 u28 28),Z1407,Z1407⟩,(R u106 Z2281 106),Z3378⟩,⟨⟨Z921,Z4960,Z921,Z921⟩,⟨(R u93 Z1591 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2556 113),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5198,Z969,Z969⟩,⟨(R Z1656 u80 80),(R (R (R Z7190 u16 16) u24 24) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2617 113)⟩,⟨⟨Z190,Z4027,Z190,Z190⟩,⟨Z1133,Z5469,Z1133,Z1133⟩,⟨Z1857,(R (R Z7453 u16 16) u80 80),Z1857,Z1857⟩,(R Z2861 u64 64)⟩,⟨⟨Z398,Z4370,Z398,Z398⟩,⟨(R u93 Z1293 93),(R Z6126 u28 28),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2170 106),Z7742,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨Z599,Z4786,Z599,Z599⟩,⟨(R u29 Z1468 29),Z6606,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2459 u16 16) u64 64),Z3451⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1015 u24 24) u28 28),Z5242,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u106 Z1752 106),(R Z7309 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2680 u124 124)⟩,⟨⟨(R u14 Z264 14),Z4102,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1170 u24 24),Z5546,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 Z1966 102),(R (R Z7486 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2883⟩,⟨⟨Z488,Z4450,Z488,Z488⟩,⟨Z1348,(R (R Z6315 u16 16) u80 80),Z1348,Z1348⟩,Z2210,(R u127 Z3298 127)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4832,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2510 113),Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1032,Z5316,Z1032,Z1032⟩,⟨Z1820,(R (R Z7414 u16 16) u80 80),Z1820,Z1820⟩,(R u102 Z2772 102)⟩,⟨⟨(R Z323 u39 39),Z4231,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1197,Z5657,Z1197,Z1197⟩,⟨Z2030,(R (R Z7511 u24 24) u64 64),Z2030,Z2030⟩,(R u60 Z2950 60)⟩,⟨⟨Z532,Z4532,Z532,Z532⟩,⟨(R Z1385 u28 28),Z6378,(R Z1385 u28 28),(R Z1385 u28 28)⟩,Z2242,Z3335⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4890,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,(R Z6868 u64 64),Z1553,Z1553⟩,(R u49 Z2529 49),Z3566⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,⟨Z1091,Z5418,Z1091,Z1091⟩,⟨Z1836,(R (R (R Z7434 u16 16) u28 28) u80 80),Z1836,Z1836⟩,(R u127 Z2818 127)⟩,⟨⟨Z347,Z4294,Z347,Z347⟩,⟨Z1243,Z5853,Z1243,Z1243⟩,⟨(R u103 Z2066 103),(R (R Z7637 u24 24) u28 28),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R Z3049 u124 124)⟩,⟨⟨Z559,Z4694,Z559,Z559⟩,⟨Z1411,Z6542,Z1411,Z1411⟩,(R u45 Z2298 45),Z3392⟩,⟨⟨Z926,Z4973,Z926,Z926⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7054,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2578 49),Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25449 ok25449)
