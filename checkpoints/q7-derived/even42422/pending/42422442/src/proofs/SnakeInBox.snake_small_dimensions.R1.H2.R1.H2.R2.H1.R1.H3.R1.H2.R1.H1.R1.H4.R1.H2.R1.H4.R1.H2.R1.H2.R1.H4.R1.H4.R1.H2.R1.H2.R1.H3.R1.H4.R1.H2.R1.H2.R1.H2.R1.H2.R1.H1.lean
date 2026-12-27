import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s32033 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277145) (lf 129755660517446) (lf 286725)) (node (lf 10847144907794593103878) (lf 1080987068958376032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114897932) (lf 9298077843139431333934) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911047) (lf 7674521149379438624776) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778631) (lf 954852741401444376) (lf 8781623065464292442182) (lf 10268778631)) (node (lf 1482805) (lf 954846689523990552) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 7896161332227578953792) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211053) (lf 7674512144379207122956) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108525670547) (lf 878297596391964716) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564843) (lf 963856087936204828) (lf 1564843) (lf 1564843)) (node (lf 48933972287513) (lf 1130511267736879112) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443449529) (lf 7231862348601457147924) (lf 16443449529) (lf 16443449529))) (node (node (lf 14564139161) (lf 1080969474624847936) (lf 14564139161) (lf 14564139161)) (node (lf 97926681115941660810297348) (lf 8855401012569777553438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 16846028880) (lf 15101321431) (lf 15101321431)) (node (lf 3473695) (lf 9002758795676143108132) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 130857722298476) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 8855139800492854706200) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 7822284277342989189172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 9002758780282980319240) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611119757) (lf 810737553593761820) (lf 9003074076237361938520) (lf 11611119757)) (node (lf 101716973625493) (lf 8855392002071987912728) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 116553870327880) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507124990160) (lf 129751768203276) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 17044108140563) (lf 1080971124496269356) (lf 17044108140563) (lf 17044108140563)) (node (lf 4094074909) (lf 9298113862040845713436) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955020955674) (lf 1130533258238197772) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1139548161054572732) (lf 7305739396888977145876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12684861589) (lf 117658683621448) (lf 12684861589) (lf 12684861589)) (node (lf 126457193447558) (lf 7527136367765052981292) (lf 126457193447558) (lf 126457193447558)) (node (lf 1892581) (lf 1130531062167699512) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 8781478931584518651940) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 8707800052675719594040) (lf 11074117765)) (node (lf 130304812884133) (lf 7895981166252251250712) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 963869282075787316) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091621) (lf 8707691939896383438856) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745353871) (lf 963856087936163868) (lf 11745353871) (lf 11745353871)) (node (lf 16577454247) (lf 7084324429206577840156) (lf 16577454247) (lf 16577454247)) (node (lf 47834326425623) (lf 1135019264605536332) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936101521842143284) (lf 90169483231246) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7895918115861830975622) (lf 918833285130903604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 8855220868584682405918) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 882790749048438804) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 9002983966861419020308) (lf 3219847) (lf 3219847))) (node (node (lf 1581215) (lf 1008918477656555596) (lf 1581215) (lf 1581215)) (node (lf 57730333745221) (lf 1008900880974069804) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852597349) (lf 1130534361642156102) (lf 7852597349) (lf 7852597349)) (node (lf 3342661) (lf 9003074047650059616292) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 774702703288090648) (lf 9076734940747651481668) (lf 4765048839)) (node (lf 105015105872015) (lf 810731501045317656) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 954868679756546112) (lf 5839167571) (lf 5839167571)) (node (lf 7584210991) (lf 8560226073697495678984) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 86866250981406) (lf 1543675923) (lf 1543675923)) (node (lf 1515701) (lf 7527082315773431414812) (lf 1515701) (lf 1515701)) (node (lf 135804116066455) (lf 8265105231896812109908) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 7674737325460087685134) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10330573028832560971784) (lf 107215269199936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 565315) (lf 9298023791147809767454) (lf 565315) (lf 565315)) (node (lf 16980353237) (lf 16845668388) (lf 16980353237) (lf 16980353237)) (node (lf 3195157) (lf 7969822184643240591382) (lf 3195157) (lf 3195157))) (node (node (lf 1368227) (lf 1008922875703066708) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 8264952088618760306734) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 78074452492296) (lf 15369543845) (lf 15369543845)) (node (lf 3408207) (lf 114361557975096) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 118761215164496) (lf 1204357)) (node (lf 3825524773) (lf 1135039058432458864) (lf 3825524773) (lf 3825524773)) (node (lf 112713566560397) (lf 1135002771931119662) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 6125057697579801018376) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 1008895936929988632) (lf 9076843028238220197958) (lf 13624254603)) (node (lf 31339638464533) (lf 1134990677303164952) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 8265105220901695832128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211025) (lf 90169349013516) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136316053) (lf 864785690951942188) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466523) (lf 7822338307344378200092) (lf 1466523) (lf 1466523)) (node (lf 123709622509781) (lf 1130531058946473992) (lf 123709622509781) (lf 123709622509781)) (node (lf 135256306548920) (lf 9002749779680795328532) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 253979) (lf 1135012667535679552) (lf 253979) (lf 253979)) (node (lf 125908377182341) (lf 9298239963929923944478) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 16846225512) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 114360215797796) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 8560172056890246201400) (lf 2483101701)) (node (lf 15772016811) (lf 6641539518842936737816) (lf 15772016811) (lf 15772016811)) (node (lf 44535523106831) (lf 9298023803242437673012) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 114358336749576) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 864776894858919964) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 9298122867041077215256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 963886874261880904) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913395) (lf 7969822179145682452492) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777027746147745798) (lf 95668450951214) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107741) (lf 8855446047466539712540) (lf 8389107741) (lf 8389107741)) (node (lf 2056413) (lf 828747553117241358) (lf 2056413) (lf 2056413)) (node (lf 1720439936224313406) (lf 7674728321559367811092) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1302559) (lf 123151745351747) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 8265006130714777223212) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925351) (lf 1130531062973005892) (lf 1925351) (lf 1925351)) (node (lf 3522875) (lf 7969876235535350530084) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 9002983986652628320312) (lf 13221798021)) (node (lf 1062944631225090188) (lf 6641611576436974796824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 7896161325630509187124) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091565) (lf 7674728314962298044424) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722761) (lf 1080949679992627228) (lf 9597722761) (lf 9597722761)) (node (lf 1107989974287270054) (lf 7822194192156302082076) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103366625961301253300994070) (lf 9298122895628379537484) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576213) (lf 8560027918612425900046) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48929945346069) (lf 954862082686738484) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228243487) (lf 810734799580200990) (lf 4228243487) (lf 4228243487)) (node (lf 6510321693) (lf 1130517865612050452) (lf 6510321693) (lf 6510321693)) (node (lf 3326211) (lf 7305649325995941199894) (lf 3326211) (lf 3326211))) (node (node (lf 15100780697) (lf 1080976073842098252) (lf 15100780697) (lf 15100780697)) (node (lf 48933703852041) (lf 8265096202707324796972) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564549) (lf 1130531063778312272) (lf 7852564549) (lf 7852564549)) (node (lf 3260743) (lf 114360350015526) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355786375) (lf 810731500307120152) (lf 8707908145663846449220) (lf 13355786375)) (node (lf 1071952929991475342) (lf 8855247886883911794712) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 1135012667535720512) (lf 14430150867) (lf 14430150867)) (node (lf 7449927759) (lf 9076734907762302648328) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 86866653634590) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 9297969746852769595420) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 9298167936022699835476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023667) (lf 8560262105793049591822) (lf 2023667) (lf 2023667))) (node (node (lf 12416393367) (lf 105558351282211) (lf 12416393367) (lf 12416393367)) (node (lf 1614019) (lf 1080950779504295966) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 1130512369261789222) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 8560172038198548529174) (lf 3408153) (lf 3408153))) (node (node (lf 3557138469) (lf 1080980466318344259) (lf 3557138469) (lf 3557138469)) (node (lf 59928551710733) (lf 7527136368864564609070) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986815079) (lf 81372987424776) (lf 7986815079) (lf 7986815079)) (node (lf 3211601) (lf 130854232637496) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 134154378182736) (lf 1204359)) (node (lf 7046897703) (lf 6420169582758764707864) (lf 7046897703) (lf 7046897703)) (node (lf 114912724033677) (lf 8855401021365870575662) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040712) (lf 8707601867903835865096) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740957888523) (lf 1080971123154092056) (lf 8707908152260916215888) (lf 24740957888523)) (node (lf 93089501971846011145191444) (lf 8265060162915189489688) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 9298167925027583557696) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584161873) (lf 9076536751577721241612) (lf 7584161873) (lf 7584161873))) (node (node (lf 117110136283269) (lf 918841537910636588) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 954848888547295260) (lf 2056347) (lf 2056347)) (node (lf 14564384921) (lf 1130538755527983112) (lf 14564384921) (lf 14564384921)) (node (lf 2072827) (lf 107762072190996) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 112163272884296) (lf 1269899) (lf 1269899)) (node (lf 1026937276495052932) (lf 7084360466799689891884) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101321425) (lf 16846274670) (lf 15101321425) (lf 15101321425)) (node (lf 3457325) (lf 130852890460196) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 7674737348549831868472) (lf 4630618117)) (node (lf 59926403915789) (lf 9297870665461944008728) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 963869282075738164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 130851011411976) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603750411) (lf 107212853280796) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 6346391615862070296604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 1008923970718318664) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880275) (lf 8560172032700990390284) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429659287) (lf 1008913530592428078) (lf 14429659287) (lf 14429659287)) (node (lf 16980123837) (lf 774706002158518302) (lf 16980123837) (lf 16980123837)) (node (lf 2056415) (lf 1130517865209397262) (lf 2056415) (lf 2056415)) (node (lf 925793) (lf 7674737328758622568468) (lf 925793) (lf 925793))) (node (node (lf 10551960982613777399822) (lf 138549404860488) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 954857684640268332) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990891) (lf 1130538759554515012) (lf 1990891) (lf 1990891)) (node (lf 3440961) (lf 9076680879959936892964) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 8560181070686570725444) (lf 1543577607)) (node (lf 1433647) (lf 783709903281045528) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771784) (lf 8265105214304626065460) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 130307497500845) (lf 9002893888271801679880) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14026924169) (lf 1135014318951071772) (lf 14026924169) (lf 14026924169)) (node (lf 1107989973884518550) (lf 9297933718055750565916) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311441748119) (lf 963886874261880910) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 107761669537806) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759285257) (lf 1008905279020490804) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575599) (lf 8855247890182446678046) (lf 12953575599) (lf 12953575599)) (node (lf 8389369933) (lf 1130494776001740822) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 7969741119849947774998) (lf 3547567) (lf 3547567))) (node (node (lf 1581209) (lf 123151745400899) (lf 1581209) (lf 1581209)) (node (lf 99135754491495030974873608) (lf 8855401020266358947884) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443580645) (lf 1130533264412213352) (lf 16443580645) (lf 16443580645)) (node (lf 3424585) (lf 8707691956389057855526) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208417415) (lf 89620398800920) (lf 7969930297422576746566) (lf 11208417415)) (node (lf 1466419) (lf 864774696573861912) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8265060184905422045248) (lf 14430134419) (lf 14430134419)) (node (lf 131957436268774) (lf 9002983960264349253640) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 15944596496403) (lf 963857187447791646) (lf 15944596496403) (lf 15944596496403)) (node (lf 417835) (lf 7822284264148849655836) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 9298239994716249522262) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 6789077440436839301140) (lf 16577880279) (lf 16577880279))) (node (node (lf 119309428007063) (lf 954868679756505152) (lf 119309428007063) (lf 119309428007063)) (node (lf 1613893) (lf 9298077834343338311710) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 1130537658029604902) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 8560181045397803286550) (lf 3391773) (lf 3391773))) (node (node (lf 125906229502117) (lf 1135023667417153620) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132727140365) (lf 8265006131814288850990) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986798663) (lf 7674512142180183867400) (lf 7986798663) (lf 7986798663)) (node (lf 3391829) (lf 114362363281476) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 134154915053656) (lf 1335435)) (node (lf 7046733833) (lf 7526974227183351070744) (lf 7046733833) (lf 7046733833)) (node (lf 8707854109071898132676) (lf 9298239972726016966702) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 7674593206973476683784) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988683) (lf 1135014318682636312) (lf 9003083079038570184784) (lf 11610988683)) (node (lf 101716973740197) (lf 1080947480969461784) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237829) (lf 963882476215304264) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507057856721) (lf 108861046964236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7822230218758660702340) (lf 1008900885470511148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575917) (lf 1134992876326469660) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905638552) (lf 16845471756) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 8389566573) (lf 129752305074196) (lf 8389566573) (lf 8389566573))) (node (node (lf 10478164998020038606868) (lf 13086867528) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 98531217785703672605851654) (lf 8264952087519248678956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764496) (lf 16846340214) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522863) (lf 7305739405685070168100) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10000343173) (lf 3342711) (lf 8781541992974418231352) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 774702703623634968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1712209) (lf 7822338320538517733428) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 7305739390291907379208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961593105863866925062) (lf 107212853329948) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16577405095) (lf 8264852999531353325596) (lf 16577405095) (lf 16577405095)) (node (lf 65426915254343) (lf 1135030259721961544) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 6051198666989325418510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546503) (lf 878307492533633076) (lf 10671546503) (lf 10671546503)) (node (lf 12684992669) (lf 9297933719155262193694) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 1130534357884059662) (lf 1728667) (lf 1728667)) (node (lf 8389533761) (lf 8560226080294565445652) (lf 8389533761) (lf 8389533761))) (node (node (lf 1302685) (lf 954875282128011340) (lf 1302685) (lf 1302685)) (node (lf 57729259986953) (lf 1135001672419442732) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 1130522267014070342) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 8560262117887677497380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 734172511369134104) (lf 7969930296323065118788) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 9297942723055982067736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174948557) (lf 9298167918430513791028) (lf 16174948557) (lf 16174948557)) (node (lf 8855504637150434525356) (lf 8560181037701221892104) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1712269) (lf 864780749256523806) (lf 1712269) (lf 1712269)) (node (lf 3825639449) (lf 8855220867485170778140) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 1080981565829988430) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 7305793436785970806798) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428896601853558792) (lf 1135006070465912884) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 7822284265248361283614) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 1130511268676403222) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 118757322850326) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880251736216) (lf 138551552344142) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 5302231115) (lf 9298239971626505338924) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 6789032397843495747592) (lf 15906676933) (lf 15906676933)) (node (lf 3440973) (lf 8560262118987189125158) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122313) (lf 918817891968114712) (lf 9002947965552190685254) (lf 1122313)) (node (lf 16308936883) (lf 8855301930079440338968) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369477) (lf 963875879145553984) (lf 48933972369477) (lf 48933972369477)) (node (lf 131957436235950) (lf 9076842994153359736840) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46732801187861) (lf 1134996726899245086) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 9298023790048298139676) (lf 1548459) (lf 1548459)) (node (lf 53332287348761) (lf 1130485978969063432) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577798329) (lf 8559964871516177481748) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094446217) (lf 963877535526600768) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734412128261) (lf 8265096195010743402526) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054815) (lf 16845930564) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 91270471270436) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 1135024762163740739) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344237589254090412032012) (lf 1135002771931070510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798375) (lf 82472499068936) (lf 16577798375) (lf 16577798375)) (node (lf 3359063) (lf 130855037943876) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 130855172161606) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 1135030262339436640) (lf 11745419399) (lf 11745419399)) (node (lf 114912724082885) (lf 963865983540903982) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 7969669054559328321544) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778629) (lf 954846689523949592) (lf 8707908146763358076998) (lf 10268778629)) (node (lf 31339638579237) (lf 963853888912949272) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 8265096213702441074752) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 7969660049559096819724) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283283) (lf 810742501865848876) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564827) (lf 1008892084880998428) (lf 1564827) (lf 1564827)) (node (lf 53332287234073) (lf 1130512367248523272) (lf 53332287234073) (lf 53332287234073)) (node (lf 15638143161) (lf 7305649324896429572116) (lf 15638143161) (lf 15638143161))) (node (node (lf 119309428007049) (lf 1080969471201927232) (lf 119309428007049) (lf 119309428007049)) (node (lf 97926681115943859833552900) (lf 9298122870339612098590) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321375) (lf 14496784472) (lf 15101321375) (lf 15101321375)) (node (lf 3490079) (lf 101166076067876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3211625) (lf 7305793459875714990136) (lf 1089541)) (node (lf 11611234443) (lf 9297861658262689251352) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 7896071253637961613364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 101164197019656) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758603405) (lf 810733699330375708) (lf 8781713156148537688168) (lf 13758603405)) (node (lf 134702591025317) (lf 9298113859841822457880) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 117653516173384) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124957392) (lf 134149814779916) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 17044108140551) (lf 1135001672419401772) (lf 17044108140551) (lf 17044108140551)) (node (lf 8389107765) (lf 8265105201110486532124) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 698139315632504846) (lf 1827037) (lf 1827037)) (node (lf 1139548160517701820) (lf 7674674278363839266836) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14832345229) (lf 117653516124227) (lf 14832345229) (lf 14832345229)) (node (lf 1035945575395639430) (lf 864785691690139692) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 9002839860469435924516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 8781587028970692018232) (lf 13221601413)) (node (lf 130303739076749) (lf 8264916047727113371672) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 1008905279020580916) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 8781478916191355863048) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911371) (lf 1008895937198424092) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577454231) (lf 774704902646890524) (lf 16577454231) (lf 16577454231)) (node (lf 65426781003799) (lf 8265096220299510841420) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549875) (lf 6789140487533087719438) (lf 16980549875) (lf 16980549875))) (node (node (lf 1253401) (lf 918841538447507508) (lf 1253401) (lf 1253401)) (node (lf 4362592303) (lf 7084360459103108497438) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 891797948303196180) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 90170020102166) (lf 3260675) (lf 3260675))) (node (node (lf 1843359) (lf 1008918473160097859) (lf 1843359) (lf 1843359)) (node (lf 48933166948361) (lf 1080958476085739564) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 1130538759688732742) (lf 7047258181) (lf 7047258181)) (node (lf 3162439) (lf 101166210285606) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 878296495538143256) (lf 8560262135479863541828) (lf 9597689991)) (node (lf 131403384938639) (lf 7822230218754297856024) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718215763) (lf 963875879145504832) (lf 7718215763) (lf 7718215763)) (node (lf 62129856700463) (lf 8707800026287440527368) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5570224147) (lf 107212987498526) (lf 5570224147) (lf 5570224147)) (node (lf 1581241) (lf 7896017197248293535772) (lf 1581241) (lf 1581241)) (node (lf 9076798002144061571270) (lf 8855401042256591503444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 7969885230639977381902) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 918839888039215168) (lf 10268893333) (lf 10268893333)) (node (lf 581699) (lf 918821190503039006) (lf 581699) (lf 581699)) (node (lf 14832803997) (lf 11141341222) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 8707691947592964833302) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 1008922871206674499) (lf 1400995) (lf 1400995)) (node (lf 44535388921925) (lf 8855247898978539700270) (lf 44535388921925) (lf 44535388921925)) (node (lf 9003074085041038983332) (lf 7231763262812585050120) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457359) (lf 118759604551736) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 127557308317776) (lf 1335429)) (node (lf 2617548809) (lf 1135039060579942512) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871693) (lf 8265096203806836424750) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870068535266164902) (lf 90169080578056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 1008889885857701912) (lf 8560262142076933308496) (lf 13624270987)) (node (lf 64325255864357) (lf 918817892102406168) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 8855401031261475225664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584194665) (lf 6789140486433576091660) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339626117) (lf 878307491996762156) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 8265060165114212745244) (lf 2056371) (lf 2056371)) (node (lf 14564384981) (lf 1130533257969762312) (lf 14564384981) (lf 14564384981)) (node (lf 1108019664322756792) (lf 91269397528596) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1286299) (lf 1135014321366990912) (lf 1286299) (lf 1286299)) (node (lf 1026937276964839618) (lf 7084333445201925619756) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6510288977) (lf 15838961772) (lf 6510288977) (lf 6510288977)) (node (lf 3326247) (lf 118758262374436) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 8707746009480191049784) (lf 4630585349)) (node (lf 1417261) (lf 7084261376612771282968) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 918833285130944564) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478797) (lf 118756383326216) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552966797) (lf 878307490923020316) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759972) (lf 8855446045267516456984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 1008922871206674504) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986896979) (lf 8707691942095406694412) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268893331) (lf 963865988708352046) (lf 10268893331) (lf 10268893331)) (node (lf 12953559221) (lf 9298167905236374257692) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 891797947900542990) (lf 1810587) (lf 1810587)) (node (lf 1024113) (lf 7969876226739257507860) (lf 1024113) (lf 1024113))) (node (node (lf 34636696838159) (lf 123158389325896) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259987013) (lf 8855301941074556616748) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 1130533261996294212) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 8560172045895129923620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 9003074058645175894072) (lf 7231862348606289805445)) (node (lf 1062952877763674252) (lf 7084333434206809341976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192781) (lf 8265096207105371308084) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 7969876220142187741192) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171597) (lf 1080971123422527516) (lf 1171597) (lf 1171597)) (node (lf 1107989974287270038) (lf 7895981168451274506268) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103367511432038939215151126) (lf 8855446073854818779212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 9002749776382260445198) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301641) (lf 963869287243235380) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 7822230222052832739358) (lf 516143) (lf 516143)) (node (lf 6241820749) (lf 1130531059751780372) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 7969732112650693017622) (lf 3449251) (lf 3449251))) (node (node (lf 1581213) (lf 1135019269370642508) (lf 1581213) (lf 1581213)) (node (lf 57729796874249) (lf 8855392013067104190508) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 1071971070926241872) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 118758396592166) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134610055) (lf 864780748853870616) (lf 9003056050843736145988) (lf 10134610055)) (node (lf 1071961176664260750) (lf 9297969744653746339864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 918839882334961728) (lf 16309199059) (lf 16309199059)) (node (lf 7449731119) (lf 8560262102494514708488) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 954852741804097566) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 864776895194464284) (lf 499755) (lf 499755)) (node (lf 9076798002144061472918) (lf 9298239993616737894484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 8781623034677966864398) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 105558351306816) (lf 14563877015) (lf 14563877015)) (node (lf 1630403) (lf 1134993975838048286) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 1130522264866586662) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 8707745990788493377558) (lf 3424537) (lf 3424537))) (node (node (lf 3020201989) (lf 1080980471888609364) (lf 3020201989) (lf 3020201989)) (node (lf 59928820162629) (lf 864786791201767470) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274567) (lf 6789068426640514777096) (lf 7047274567) (lf 7047274567)) (node (lf 3244369) (lf 134152767569976) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 127557845188696) (lf 1335431)) (node (lf 7046750217) (lf 6641530511643681980440) (lf 7046750217) (lf 7046750217)) (node (lf 130306960629957) (lf 9298122879135705120814) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145191) (lf 9002749773083725561864) (lf 16175145191) (lf 16175145191))) (node (node (lf 42333143932939) (lf 1134990677302861848) (lf 8781695128555888640080) (lf 42333143932939)) (node (lf 93091568025198314593337364) (lf 8855355973274968883224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 9298239982621621616704) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192107241) (lf 91268860657676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6641530511650192507012) (lf 107213927071788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150015983770) (lf 963856087936253980) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101272277) (lf 1130481581190922252) (lf 15101272277) (lf 15101272277)) (node (lf 2056435) (lf 114359142055956) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 5235081251) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 7527082324569524437036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305049) (lf 16375832692) (lf 15101305049) (lf 15101305049)) (node (lf 3359023) (lf 134151425392676) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3211639) (lf 7969885253729721565240) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 6420241640352802766872) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100948774286038799349235726) (lf 1008905279020531764) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 134149546344456) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789794827) (lf 918820090991370268) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857885867424645268) (lf 7084261378811794538524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1080981565829988424) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 7969930265536739541004) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671546515) (lf 1135002771931029550) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 7527046288075924013086) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 1130531059349127182) (lf 1826971) (lf 1826971)) (node (lf 925761) (lf 7969885233938512265236) (lf 925761) (lf 925761))) (node (node (lf 86441664369572064459407374) (lf 138546787188803) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120453641) (lf 963864884029227052) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925315) (lf 936857584546742342) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 7969885242734605287460) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 8707755023276515573828) (lf 2617319431)) (node (lf 61026049777679) (lf 7822203197156533583896) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078755400) (lf 8855401024664405458996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127393965) (lf 9076680864566774104072) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1712271) (lf 774706001822973982) (lf 1712271) (lf 1712271)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 1008922871206674510) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547861) (lf 114358739402766) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945329673) (lf 1008913530995081268) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564847) (lf 9297969747952281223198) (lf 1564847) (lf 1564847)) (node (lf 6241755165) (lf 10403102742) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 107762206408726) (lf 3178761) (lf 3178761))) (node (node (lf 1843353) (lf 123158389325902) (lf 1843353) (lf 1843353)) (node (lf 99135754527523827993837576) (lf 9298122878036193493036) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241477) (lf 1130537662458789992) (lf 15638241477) (lf 15638241477)) (node (lf 3457353) (lf 7969876236634862157862) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355901063) (lf 83567716098072) (lf 8560226107782356140102) (lf 13355901063)) (node (lf 7717953587) (lf 7822284261949826400280) (lf 7717953587) (lf 7717953587)) (node (lf 16309182611) (lf 8855355995265201438784) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 8707908112678497615880) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29139004497941) (lf 1008893184392585246) (lf 29139004497941) (lf 29139004497941)) (node (lf 11584834534455200006170) (lf 7896071240443822080028) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 48934106603593) (lf 9298240000213807661152) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 7305586274501646270484) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876937) (lf 954870336271843392) (lf 10268876937) (lf 10268876937)) (node (lf 46734412161093) (lf 1008893184392675358) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338079) (lf 12349300792) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 7969930271034297679894) (lf 3440925) (lf 3440925))) (node (node (lf 125906229436549) (lf 1008923977362178134) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162573) (lf 8855301942174068244526) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 7969660047360073564168) (lf 7986798631) (lf 7986798631)) (node (lf 3424597) (lf 118760409858116) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 129757942218856) (lf 1597579)) (node (lf 7046897673) (lf 702645109988229144) (lf 7046897673) (lf 7046897673)) (node (lf 8117504253868195217548) (lf 864790089333997620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13355938164705535279146) (lf 7969741112153366380552) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 13758472331) (lf 734173611149213724) (lf 9076870055333542608976) (lf 13758472331)) (node (lf 99517816152213) (lf 1134990677303214104) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237781) (lf 1008918473160097864) (lf 121510599237781) (lf 121510599237781)) (node (lf 1085498367919587536) (lf 114358605185036) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7822230220957683957892) (lf 1008900880973979692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 7896161312436369653788) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 828747552983023628) (lf 761939) (lf 761939)) (node (lf 14020088509751603462204) (lf 130851816718356) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10478164998020038606860) (lf 116559171977288) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 98531217821732469624815622) (lf 8855247897879028072492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 891813891691561016) (lf 843877) (lf 843877)) (node (lf 3375413) (lf 7969822192339821985828) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 9002902921859335503928) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 7527046284777389129752) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523156041) (lf 8265060178308352278580) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 7674674271766769500168) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961593105864873598982) (lf 954852741669879836) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16577405079) (lf 8855148809891132719132) (lf 16577405079) (lf 16577405079)) (node (lf 48934106488855) (lf 1135039055815114824) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798484) (lf 81373390077966) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 118208171532423) (lf 98966985834548) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091053) (lf 7084333437505344225310) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 1130494775867523092) (lf 2056395) (lf 2056395)) (node (lf 7584096321) (lf 8707800032884510294036) (lf 7584096321) (lf 7584096321))) (node (node (lf 12953313437) (lf 954875276826345539) (lf 12953313437) (lf 12953313437)) (node (lf 48933703852101) (lf 7822338316140471222316) (lf 48933703852101) (lf 48933703852101)) (node (lf 8929278100447367282850) (lf 1130531063107223622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227973) (lf 8707836070477622345764) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 702645109250031640) (lf 8560226106682844512324) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 7084360455804573614104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079633) (lf 9298239976024551850036) (lf 16175079633) (lf 16175079633)) (node (lf 9298226494919463764140) (lf 8707754990291166740488) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1712265) (lf 864777994370547742) (lf 1712265) (lf 1712265)) (node (lf 4362543129) (lf 9297942725255005323292) (lf 4362543129) (lf 4362543129)) (node (lf 135804116164807) (lf 1080987063388209230) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 7674728318260832927758) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330573011789929414664) (lf 1135014320561684532) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047702584) (lf 7896071241543333707806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980386013) (lf 972862741730230294) (lf 16980386013) (lf 16980386013)) (node (lf 3162383) (lf 130851950936086) (lf 3162383) (lf 3162383))) (node (node (lf 303139) (lf 963886879429279828) (lf 303139) (lf 303139)) (node (lf 15772262603) (lf 7084360467899201519662) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 7305541231908302716936) (lf 15906676901) (lf 15906676901)) (node (lf 3457357) (lf 8707836071577133973542) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1677795335) (lf 918841536568459288) (lf 9076734941847163109446) (lf 1677795335)) (node (lf 1466515) (lf 9298023787849274884120) (lf 1466515) (lf 1466515)) (node (lf 64327135158341) (lf 1008911876090347584) (lf 64327135158341) (lf 64327135158341)) (node (lf 131407344877742) (lf 9003074032256896827400) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83418980840614172431630340) (lf 1134993975838007326) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548443) (lf 918820090991411228) (lf 1548443) (lf 1548443)) (node (lf 48934106505241) (lf 1130494775062216712) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577667257) (lf 6125057704176870785044) (lf 16577667257) (lf 16577667257))) (node (node (lf 119307280490633) (lf 1008911880586788928) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681115943860034904130) (lf 8855392005370522796062) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778319) (lf 13288824902) (lf 778319) (lf 778319)) (node (lf 3359007) (lf 6789149506826970382372) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682161262724) (lf 1135024766928781398) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827885064449117683724) (lf 7822338317239982850094) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257863) (lf 6789077433839769534472) (lf 15638257863) (lf 15638257863)) (node (lf 3424599) (lf 114362497499206) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 134153707094086) (lf 1106053)) (node (lf 15503581351) (lf 1135030259721961539) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323595) (lf 1008901980485697582) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781959) (lf 8559964864919107715080) (lf 16577781959) (lf 16577781959))) (node (node (lf 83572078723204) (lf 963859940656201752) (lf 8781695123058330501190) (lf 83572078723204)) (node (lf 31339638579221) (lf 1008889885857742872) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 8855392024062220468288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211049) (lf 6051207673089068548108) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516071190661) (lf 878300894926897196) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056383) (lf 1080949679992668188) (lf 2056383) (lf 2056383)) (node (lf 12691792317210438467608) (lf 1130517864806744072) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 135256306680024) (lf 7969732111551181389844) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7969822186296669536392) (lf 1080971125838446656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125908377247941) (lf 8855446048566051340318) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038111) (lf 16846094424) (lf 14967038111) (lf 14967038111)) (node (lf 3522847) (lf 107763145932836) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3309929) (lf 7674728341350577111096) (lf 872488965)) (node (lf 15772000427) (lf 6346391613663047041048) (lf 15772000427) (lf 15772000427)) (node (lf 44535523139599) (lf 8265006135112823734324) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943787) (lf 107761266884616) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758734477) (lf 878300893853155356) (lf 13758734477) (lf 13758734477)) (node (lf 103915996881045) (lf 8265105198911463276568) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 123151745400904) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506990739664) (lf 7231952416195958210572) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 47830836387863) (lf 1135014320024813612) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 8855401011470265925660) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 10403037198) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 7969822183543728963604) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386137229) (lf 117660831105096) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575395639430) (lf 7822284272944942678060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876163) (lf 1130517868833275972) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 9076626836764408348708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 9002947957855609290808) (lf 11074183301)) (node (lf 846771849111306380) (lf 8855211858086892765208) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192783) (lf 1080962874132250676) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 9002839845076273135624) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938911367) (lf 1008892084880957468) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577257623) (lf 7527046286976412385308) (lf 16577257623) (lf 16577257623)) (node (lf 65426780905495) (lf 8855392030659290234956) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662549) (lf 7231862345302922264590) (lf 16443662549) (lf 16443662549))) (node (node (lf 13745439023113) (lf 107214463942708) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592287) (lf 810734799177547806) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 1130512368053829652) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 6789140491931134230550) (lf 3293443) (lf 3293443))) (node (node (lf 15101075615) (lf 1008918479804039244) (lf 15101075615) (lf 15101075615)) (node (lf 57729259970569) (lf 1135001672419491884) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 972891879123910736) (lf 7852630117) (lf 7852630117)) (node (lf 3211591) (lf 107763280150566) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 810731499300347928) (lf 8707836088069808390212) (lf 10134560903)) (node (lf 855780147877691534) (lf 7896017195049270280216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933395) (lf 1008911876090298432) (lf 5704933395) (lf 5704933395)) (node (lf 7449960527) (lf 8781587002582412951560) (lf 7449960527) (lf 7449960527))) (node (node (lf 10134659219) (lf 918823944785068062) (lf 10134659219) (lf 10134659219)) (node (lf 1515673) (lf 8264952078723155656732) (lf 1515673) (lf 1515673)) (node (lf 8191327264458147414166) (lf 9298122900026426048596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1684411689229664342) (lf 7969930266636251168782) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 84122774184073) (lf 918839882200670272) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 954849988058873886) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 16845684774) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 7305793441184017317910) (lf 3277079) (lf 3277079))) (node (node (lf 1466531) (lf 1008922877850550356) (lf 1466531) (lf 1466531)) (node (lf 44535388921869) (lf 9297969756748374245422) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892455) (lf 7969633025762309292040) (lf 1892455) (lf 1892455)) (node (lf 3539279) (lf 127555697705016) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 129756331606096) (lf 1597573)) (node (lf 7046750245) (lf 5829873772398985314328) (lf 7046750245) (lf 7046750245)) (node (lf 121510062301381) (lf 8855392014166615818286) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 6789140484234552836104) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 1008913529116033048) (lf 8707836094666878156880) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 7822338305145354944536) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 9298122889031309770816) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722695761) (lf 7305649320498383061004) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525670533) (lf 107213927022636) (lf 117108525670533) (lf 117108525670533)) (node (lf 1400987) (lf 8855355975473992138780) (lf 1400987) (lf 1400987)) (node (lf 15101272279) (lf 1130534357481406472) (lf 15101272279) (lf 15101272279)) (node (lf 135255501242552) (lf 7969741118750436147220) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1302683) (lf 112155286896675) (lf 1302683) (lf 1302683)) (node (lf 954875284410613892) (lf 8264925065921484406828) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12986944728738600517712) (lf 16846258284) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375405) (lf 127554355527716) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 9002893914660080746552) (lf 1409392645)) (node (lf 24741897609229) (lf 7526983234382605828120) (lf 24741897609229) (lf 24741897609229)) (node (lf 43435743043599) (lf 98961281581108) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930637) (lf 127552476479496) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980775231620) (lf 89620667236380) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759956) (lf 9298167903037351002136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 1080980466318344264) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 9002839847275296391180) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 1008901984982138926) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559213) (lf 9298239962830412316700) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 1130512367651176462) (lf 1827027) (lf 1827027)) (node (lf 1024097) (lf 8560172037099036901396) (lf 1024097) (lf 1024097))) (node (node (lf 10551960965571011592206) (lf 131948912115779) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 40136939708425) (lf 9298023798844391161900) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 1130534361507938372) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 8707745998485074772004) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3539325) (lf 7674737355146901635140) (lf 1105927)) (node (lf 8707709974640019669132) (lf 783709902878392344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 8855392017465150701620) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590605) (lf 8560172030501967134728) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14026924173) (lf 1134996726765027356) (lf 14026924173) (lf 14026924173)) (node (lf 1107986675349635222) (lf 8264916049926136627228) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511432038939215052822) (lf 9298167931624653324364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549861) (lf 91268994875406) (lf 16980549861) (lf 16980549861))) (node (node (lf 48929945346057) (lf 1008905279020367907) (lf 48929945346057) (lf 48929945346057)) (node (lf 516127) (lf 7896017198347805163550) (lf 516127) (lf 516127)) (node (lf 8389369941) (lf 1071941933398343700) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 8560027923010472411158) (lf 3482023) (lf 3482023))) (node (node (lf 1843357) (lf 116561319460942) (lf 1843357) (lf 1843357)) (node (lf 57730333745161) (lf 9298113870836938735660) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 1130534362313244752) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 127554489745446) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 864774695835664408) (lf 9076843027138708570180) (lf 11208351879)) (node (lf 1071961176664227982) (lf 864774696171208728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 7822338327135587500096) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 8707836055084459556872) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 954849988058832926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 7527136358968959959068) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 8855446079352376918102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 6051207677487115059220) (lf 2023655) (lf 2023655))) (node (node (lf 101715094462601) (lf 107215269249088) (lf 101715094462601) (lf 101715094462601)) (node (lf 1663171) (lf 8265060166213724373022) (lf 1663171) (lf 1663171)) (node (lf 6510338135) (lf 1130531060959739942) (lf 6510338135) (lf 6510338135)) (node (lf 3490073) (lf 7674737329858134196246) (lf 3490073) (lf 3490073))) (node (node (lf 88255274414894044026257412) (lf 1135023665269669972) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535388872717) (lf 7822284274044454305838) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274535) (lf 7231790284410349322248) (lf 7047274535) (lf 7047274535)) (node (lf 3342675) (lf 135252279214136) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 129756868477016) (lf 1597575)) (node (lf 3825508361) (lf 7084252369413516525592) (lf 3825508361) (lf 3825508361)) (node (lf 121509793800333) (lf 8855446057362144362542) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145189) (lf 91268592222216) (lf 16175145189) (lf 16175145189))) (node (node (lf 42334217805837) (lf 1134996726496591896) (lf 9003056057440805912656) (lf 42334217805837)) (node (lf 93091568025196665124454420) (lf 9298077831044803428376) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470319301) (lf 112155421147208) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107217) (lf 101164465455116) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822122132367603810436) (lf 954857684640227372) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 1008892084881047580) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 698139315498287116) (lf 14564368537) (lf 14564368537)) (node (lf 2056427) (lf 118757188632596) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 10939383880) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 7822230229749414133804) (lf 1630279) (lf 1630279)) (node (lf 15101305041) (lf 16846323828) (lf 15101305041) (lf 15101305041)) (node (lf 3457327) (lf 135250937036836) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8560181064089500958776) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 6641602569237720039448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100949364644900102929465358) (lf 1080962874132201524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 135249057988616) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 43433863667727) (lf 918841536836894748) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416606375) (lf 711654507863588892) (lf 12416606375) (lf 12416606375)) (node (lf 65426915254355) (lf 1135024762163740744) (lf 65426915254355) (lf 65426915254355)) (node (lf 9224480056519836713138) (lf 8560262104693537964044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532435) (lf 864790095440904244) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 8264916051025648255006) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 1130533258372415502) (lf 1728715) (lf 1728715)) (node (lf 794689) (lf 8560181044298291658772) (lf 794689) (lf 794689))) (node (node (lf 10671546511) (lf 138551552344136) (lf 10671546511) (lf 10671546511)) (node (lf 57730333745223) (lf 1008900880974020652) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925283) (lf 1130517868967493702) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 8560181053094384680996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 9002902928456405270596) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 8264925054926368129048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 132506252353741) (lf 9298122882434240004148) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368016167116) (lf 7674737322161552801800) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155209) (lf 810737553727979550) (lf 1155209) (lf 1155209)) (node (lf 4362543157) (lf 7895990175650529263644) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881943) (lf 1080980466318344270) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 118756785979406) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846101) (lf 1080962874132160564) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564831) (lf 864777994706092062) (lf 1564831) (lf 1564831)) (node (lf 8389369885) (lf 828747553654112278) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 108861718052886) (lf 3211529) (lf 3211529))) (node (node (lf 15101075609) (lf 131954482479182) (lf 15101075609) (lf 15101075609)) (node (lf 99135754527527676485861384) (lf 8855446056262632734764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 1130534364192292972) (lf 15638241445) (lf 15638241445)) (node (lf 3375437) (lf 8707745999584586399782) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13356032135) (lf 107212584845336) (lf 8707800060372300988486) (lf 13356032135)) (node (lf 1482931) (lf 7896071238244798824472) (lf 1482931) (lf 1482931)) (node (lf 8929188018558074372242) (lf 9298077853035035983936) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 8781695088973470040072) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46731190542357) (lf 1008913529518686238) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 8265006121918684200988) (lf 1564861) (lf 1564861)) (node (lf 48934106603545) (lf 1130481580922486792) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896681) (lf 7674521155976508391444) (lf 16577896681) (lf 16577896681))) (node (node (lf 12416393365) (lf 963875884313002048) (lf 12416393365) (lf 12416393365)) (node (lf 42336097181701) (lf 1080950779504345118) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376054863) (lf 16845832248) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 8560226081394077073430) (lf 3473693) (lf 3473693))) (node (node (lf 810742502000967812) (lf 1080981565829988419) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928551661581) (lf 9298023799943902789678) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 8559955857719852957704) (lf 6912794663) (lf 6912794663)) (node (lf 3473749) (lf 127556503011396) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335443) (lf 3309923) (lf 130857453863016) (lf 1335443)) (node (lf 1400875) (lf 7895909108658213191704) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 7527136372163099492404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 8560036922513145774088) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988677) (lf 711654507528044572) (lf 8707908156658962727000) (lf 11610988677)) (node (lf 103916265447589) (lf 7896161310237346398232) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 1080976068271767624) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124990184) (lf 118756651761676) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7822230220957885309060) (lf 1008913530458210348) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389140541) (lf 8265096193911231774748) (lf 8389140541) (lf 8389140541)) (node (lf 761931) (lf 1130512367516958732) (lf 761931) (lf 761931)) (node (lf 1139548161054703836) (lf 134150351650836) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663780156267462668) (lf 116553870278723) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 126458200121538) (lf 9297969755648862617644) (lf 126458200121538) (lf 126458200121538)) (node (lf 942181) (lf 1130512370469748792) (lf 942181) (lf 942181)) (node (lf 3391797) (lf 8560118002699601379364) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 7969930289725995352120) (lf 13221568645)) (node (lf 11068532865973856010252) (lf 774702704026288152) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53331750412365) (lf 8855355988668131672116) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639725) (lf 7969822176946659196936) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222795) (lf 954848888547205148) (lf 11745222795) (lf 11745222795)) (node (lf 12013854871) (lf 9297870667660967264284) (lf 12013854871) (lf 12013854871)) (node (lf 65426915254295) (lf 1008918473160114252) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936101522781667380) (lf 6051207674188580175886) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14429708439) (lf 107214463893556) (lf 14429708439) (lf 14429708439)) (node (lf 16980091037) (lf 783713201413275678) (lf 16980091037) (lf 16980091037)) (node (lf 1663131) (lf 10403086356) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 8560262109091584475156) (lf 3162371) (lf 3162371))) (node (node (lf 15100797085) (lf 954875284275494988) (lf 15100797085) (lf 15100797085)) (node (lf 57729796874309) (lf 8265060173910305767468) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 1130533262130511942) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 9002983975657512042532) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617434119) (lf 734173610880778264) (lf 8707800059272789360708) (lf 2617434119)) (node (lf 91277957943849737030778894) (lf 810731500642664472) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131956429430988) (lf 918839882200711232) (lf 131956429430988) (lf 131956429430988)) (node (lf 1957999) (lf 9002902895471056437256) (lf 1957999) (lf 1957999))) (node (node (lf 114358739894408) (lf 878307491057238046) (lf 114358739894408) (lf 114358739894408)) (node (lf 12953526453) (lf 7084360458003596869660) (lf 12953526453) (lf 12953526453)) (node (lf 118211661586583) (lf 1135030259721961550) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 7969876223440722624526) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330573028832560988180) (lf 105564055601216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559225) (lf 8265006123018195828766) (lf 12953559225) (lf 12953559225)) (node (lf 15101304989) (lf 1130531059885998102) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 7305739397988488773654) (lf 3211535) (lf 3211535))) (node (node (lf 319523) (lf 963886874261880899) (lf 319523) (lf 319523)) (node (lf 13758980235) (lf 7527082325669036064814) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 7969624018563054534664) (lf 16443547845) (lf 16443547845)) (node (lf 3539277) (lf 107764488110136) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4899151881) (lf 89620398850072) (lf 8560262136579375169606) (lf 4899151881)) (node (lf 1990835) (lf 918817891968155672) (lf 1990835) (lf 1990835)) (node (lf 64327135158293) (lf 1080969471202017344) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 1135014319085289502) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056381) (lf 85767142047772) (lf 2056381) (lf 2056381)) (node (lf 53332287332425) (lf 10402988040) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443580633) (lf 90169885884436) (lf 16443580633) (lf 16443580633))) (node (node (lf 12416393353) (lf 1008911876090257472) (lf 12416393353) (lf 12416393353)) (node (lf 97926090784102505085681668) (lf 9298113863140357341214) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6375989279) (lf 16845946950) (lf 6375989279) (lf 6375989279)) (node (lf 3408159) (lf 7231871364596804927524) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113556504708) (lf 1080987066810892384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947084) (lf 8265060175009817395246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 7231799291609604079624) (lf 15638257831) (lf 15638257831)) (node (lf 3539287) (lf 118760544075846) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 1138821) (lf 3440987) (lf 135253218738246) (lf 1138821)) (node (lf 1035923583015338118) (lf 1135030264486920288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 1080959575597367342) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 8707538817509052563464) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 963853888912908312) (lf 9003056051943247773766) (lf 1006739467)) (node (lf 64324987412517) (lf 1080947480969412632) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 9298113881832055013440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 6125057699778824273932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235077) (lf 864785697394393132) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466539) (lf 1134992876326420508) (lf 1466539) (lf 1466539)) (node (lf 12691792317210304249880) (lf 1130522262853320712) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 135256306679992) (lf 8707601874500905631764) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 237595) (lf 1135012670153392192) (lf 237595) (lf 237595)) (node (lf 117111747289221) (lf 9298167906335885885470) (lf 117111747289221) (lf 117111747289221)) (node (lf 123160269340830) (lf 15570526312) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260709) (lf 108862657576996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 7969876246530466807864) (lf 1409359877)) (node (lf 11745452171) (lf 6420178589958019465240) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 8855301945472603127860) (lf 61028331806791) (lf 61028331806791)) (node (lf 9224444023324234301610) (lf 108860778528776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 864780749122306076) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 8855401009271242670104) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 131948912164936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 7674674273965792755724) (lf 1990771) (lf 1990771))) (node (node (lf 47830836371475) (lf 864786796906020910) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107757) (lf 9298122869240100470812) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 16845488142) (lf 1810635) (lf 1810635)) (node (lf 974959) (lf 7305793440084505690132) (lf 974959) (lf 974959))) (node (node (lf 8117414155484147122316) (lf 123156241842248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453701) (lf 7896071249239915102252) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876131) (lf 1130522266879852612) (lf 1876131) (lf 1876131)) (node (lf 3473723) (lf 7305793448880598712356) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 8707836081472738623544) (lf 13221666949)) (node (lf 1062952877763674276) (lf 9297933715856727310360) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 1135006070466002996) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091597) (lf 7305793433487435923464) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 783713206178758790) (lf 1008913529384468508) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 855785096216887446) (lf 774704903049543708) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103367511432038939215151174) (lf 8855401037858544992332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662517) (lf 7305649321597894688782) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301653) (lf 954862087988478004) (lf 31337759301653) (lf 31337759301653)) (node (lf 532543) (lf 7527082316872943042590) (lf 532543) (lf 532543)) (node (lf 8389402717) (lf 936833944576983060) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 7231862349700968775702) (lf 3318163) (lf 3318163))) (node (node (lf 1286297) (lf 1080976068271767619) (lf 1286297) (lf 1286297)) (node (lf 57730333810761) (lf 7896161321232462676012) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693637) (lf 1130522267685158992) (lf 7315693637) (lf 7315693637)) (node (lf 3227975) (lf 108862791794726) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 810737553325326360) (lf 9002983993249698086980) (lf 11208302727)) (node (lf 1071961176664260774) (lf 8264952076524132401176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 1080969471201968192) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449960495) (lf 9002947931467330224136) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013707411) (lf 918821190502998046) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 8855247889082935050268) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061571222) (lf 8855446078252865290324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 8560226076996030562318) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893321) (lf 918841539252813888) (lf 10268893321) (lf 10268893321)) (node (lf 680003) (lf 1008893184392626206) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 1130511269750145062) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 7674728322658879438870) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 1080980469741125716) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 864786790799114286) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944167) (lf 5534689829625983565832) (lf 7449944167) (lf 7449944167)) (node (lf 3178833) (lf 129754720993336) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 130855843250256) (lf 1138823)) (node (lf 3825524745) (lf 6346382606463792283672) (lf 3825524745) (lf 3825524745)) (node (lf 130306155323589) (lf 8265105211006091182126) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161865) (lf 8560027915313891016712) (lf 7584161865) (lf 7584161865))) (node (node (lf 1155085) (lf 1080947480969371672) (lf 8781623070961850581072) (lf 1155085)) (node (lf 64324987297813) (lf 7896125281440327368728) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 8855446067257749012544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194641) (lf 8707601870102859120652) (lf 7584194641) (lf 7584194641))) (node (node (lf 117110136348821) (lf 918828892922937388) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 9298077833243826683932) (lf 2056363) (lf 2056363)) (node (lf 123709622509721) (lf 1130537656016338952) (lf 123709622509721) (lf 123709622509721)) (node (lf 134155989614776) (lf 101165002326036) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1269907) (lf 112155286896707) (lf 1269907) (lf 1269907)) (node (lf 1026932878448541828) (lf 9297942734051098345516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101321433) (lf 15973179502) (lf 15101321433) (lf 15101321433)) (node (lf 3391789) (lf 129753378816036) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 9076680890955053170744) (lf 2483134469)) (node (lf 59926403964941) (lf 8264852997332330070040) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197523471) (lf 954862082686779444) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 129751499767816) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 85766739353628) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 9298239960631389061144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1135023662652096584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 7305793435686459179020) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893319) (lf 1008901980485607470) (lf 10268893319) (lf 10268893319)) (node (lf 12953559197) (lf 7084324430306089467934) (lf 12953559197) (lf 12953559197)) (node (lf 1827019) (lf 936833944174329870) (lf 1827019) (lf 1827019)) (node (lf 1024065) (lf 9076680871163843870740) (lf 1024065) (lf 1024065))) (node (node (lf 10551960982613777399830) (lf 131954482479176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933703852103) (lf 918828887084433452) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892515) (lf 1130537660042870852) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 9002893903664964468772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 7969885260326791331908) (lf 1006706695)) (node (lf 1062952877763625100) (lf 7527055291976643887128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396716465226540220488) (lf 9298113875234985246772) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127590573) (lf 8707745983091911983112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171593) (lf 1134992876326379548) (lf 1171593) (lf 1171593)) (node (lf 1107989974287171734) (lf 8855211860285916020764) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311441748167) (lf 9298239989218691383372) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549845) (lf 101164599672846) (lf 16980549845) (lf 16980549845))) (node (node (lf 48932092846103) (lf 1008905283517022260) (lf 48932092846103) (lf 48932092846103)) (node (lf 1581247) (lf 8264952079822667284510) (lf 1581247) (lf 1581247)) (node (lf 6241820701) (lf 1130534358286712852) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 91269531746326) (lf 3514795) (lf 3514795))) (node (node (lf 15101075613) (lf 117658683621454) (lf 15101075613) (lf 15101075613)) (node (lf 99135164195684672269221896) (lf 8265105209906579554348) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 1130531064315183192) (lf 15906709733) (lf 15906709733)) (node (lf 3408201) (lf 8560118003799113007142) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13355835527) (lf 878307490654584856) (lf 9003074065242245660740) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 7527136356769936703512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 7896125303430559924288) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 8781623031379431981064) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 963859941058854942) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 864776895597117468) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 9298167937122211463254) (lf 1777753) (lf 1777753)) (node (lf 2023639) (lf 82473304375316) (lf 2023639) (lf 2023639))) (node (node (lf 119307280507017) (lf 954868685058244672) (lf 119307280507017) (lf 119307280507017)) (node (lf 1728707) (lf 8855355976573503766558) (lf 1728707) (lf 1728707)) (node (lf 6510338127) (lf 1130533259983028262) (lf 6510338127) (lf 6510338127)) (node (lf 3375389) (lf 7969885235038023893014) (lf 3375389) (lf 3375389))) (node (node (lf 99517413499013) (lf 1135023662652096579) (lf 99517413499013) (lf 99517413499013)) (node (lf 59929625501773) (lf 7896071250339426730030) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449927751) (lf 7305577260705321746440) (lf 7449927751) (lf 7449927751)) (node (lf 3375445) (lf 108864805060676) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 130856380121176) (lf 1204363)) (node (lf 7046897701) (lf 702645109585575960) (lf 7046897701) (lf 7046897701)) (node (lf 130305886822541) (lf 9298167915131978907694) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957033582820) (lf 6789149491433807593480) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887797121270128132100) (lf 1134990677303123992) (lf 9076843033735778336848) (lf 9887797121270128132100)) (node (lf 93091568025198314593222676) (lf 1008889885857792024) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117112149942421) (lf 954875276826345544) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074449) (lf 107761535320076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822230220957885309074) (lf 954870334929666092) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575925) (lf 1080949679992717340) (lf 4362575925) (lf 4362575925)) (node (lf 15101272217) (lf 10403020812) (lf 15101272217) (lf 15101272217)) (node (lf 2072701) (lf 127553281785876) (lf 2072701) (lf 2072701))) (node (node (lf 10478164980977407000588) (lf 5235081283) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 47834058006599) (lf 7896017206044386557996) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101272273) (lf 16510050422) (lf 15101272273) (lf 15101272273)) (node (lf 3506479) (lf 7231952429390097743908) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9463472261) (lf 3309943) (lf 8707755016679445807160) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 7084324427007554584600) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364644899552838074382) (lf 1135006070465953844) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873101) (lf 7231952413996934955016) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961593097067773902854) (lf 85767142006812) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416508055) (lf 7895918118056491204636) (lf 12416508055) (lf 12416508055)) (node (lf 48934106587159) (lf 1080987063388209224) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 8707836057283482812428) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 864790088998453300) (lf 14429642899) (lf 14429642899)) (node (lf 16980091061) (lf 8855211861385427648542) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 1071941932995690510) (lf 2056403) (lf 2056403)) (node (lf 8389533793) (lf 7969930269934786052116) (lf 8389533793) (lf 8389533793))) (node (node (lf 8191210140077751713934) (lf 112163272900684) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933166964745) (lf 1080958476085690412) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990851) (lf 972886381565771846) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 9002902910864219226148) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 3506559) (lf 9076689904751377694788) (lf 1543626759)) (node (lf 11142328842320922066958) (lf 8855220865286147522584) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15101206733) (lf 8855446060660679245876) (lf 15101206733) (lf 15101206733)) (node (lf 9298240007368016167084) (lf 7969885227341442498568) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14026907785) (lf 810734798842003486) (lf 14026907785) (lf 14026907785)) (node (lf 35737953542169) (lf 8264925057125391384604) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415303) (lf 1008923970718318670) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443416757) (lf 127552879132686) (lf 16443416757) (lf 16443416757))) (node (node (lf 48932092846089) (lf 1135006073083625524) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819226783) (lf 7527136360068471586846) (lf 12819226783) (lf 12819226783)) (node (lf 15101305045) (lf 1130504671606538262) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 114359276273686) (lf 3326217) (lf 3326217))) (node (node (lf 1843393) (lf 138546787237955) (lf 1843393) (lf 1843393)) (node (lf 1663051) (lf 9298167914032467279916) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 76974940848136) (lf 16443613413) (lf 16443613413)) (node (lf 3391821) (lf 7969930279830390702118) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7305658333200028598407) (lf 918823944382414872) (lf 8781587036667273412678) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 8265006119719660945432) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 954868679756595264) (lf 1744981) (lf 1744981)) (node (lf 131957436268718) (lf 9003056017858387312648) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 46732801155093) (lf 1080950779504255006) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548467) (lf 8855301932278463594524) (lf 1548467) (lf 1548467)) (node (lf 53332287348809) (lf 1130484879457419272) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577798361) (lf 7969669061156398088212) (lf 16577798361) (lf 16577798361))) (node (node (lf 14563877013) (lf 963875879145463872) (lf 14563877013) (lf 14563877013)) (node (lf 55531042086981) (lf 1134993975838097438) (lf 55531042086981) (lf 55531042086981)) (node (lf 778327) (lf 13154607172) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 8707800033984021921814) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682631049378) (lf 1135024764781297750) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 100344827939109294114947140) (lf 954858784151896110) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 9002677715489687502856) (lf 16040927463) (lf 16040927463)) (node (lf 3539285) (lf 129755526299716) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597587) (lf 3342691) (lf 135255500439656) (lf 1597587)) (node (lf 3154485291) (lf 8264843990133075312664) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 864790089736650804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 8707610875103090622472) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472325) (lf 774704902311346204) (lf 8781695132953935151192) (lf 13758472325)) (node (lf 103916265447573) (lf 8265096191712208519192) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 1135019264605519944) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587536) (lf 127552744914956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 1080958476085649452) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 8855392004271011168284) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 1130531059214909452) (lf 680011) (lf 680011)) (node (lf 1139548161054703804) (lf 7231952420594004721684) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10537312397) (lf 116561319460936) (lf 10537312397) (lf 10537312397)) (node (lf 117661100425350) (lf 864785691287486508) (lf 117661100425350) (lf 117661100425350)) (node (lf 106994141370981130044981282) (lf 972878684984377400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 8707691955289546227748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8560226100085774745656) (lf 10000375941)) (node (lf 130303739125925) (lf 7822194189957278826520) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434573) (lf 9298077846437966217268) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307900154029) (lf 8560117987306438590472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 963859940924637212) (lf 11745222791) (lf 11745222791)) (node (lf 16577355943) (lf 6641602571436743295004) (lf 16577355943) (lf 16577355943)) (node (lf 65426781003847) (lf 1080976068271784012) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434676543674628493180980) (lf 82472901722126) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642887) (lf 918833290969448500) (lf 14429642887) (lf 14429642887)) (node (lf 9298023808193998979228) (lf 783713201815928862) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9224371956932425629850) (lf 882786895388696596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 8707836061681529323540) (lf 3195139) (lf 3195139))) (node (node (lf 1302681) (lf 963882476215304259) (lf 1302681) (lf 1302681)) (node (lf 44535120437257) (lf 8855355984270085161004) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 1071965573368102982) (lf 7315726437) (lf 7315726437)) (node (lf 3293509) (lf 9076770951952484466724) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 711652308504789016) (lf 9002947964452679057476) (lf 4764917767)) (node (lf 131403384971431) (lf 7527082313574408159256) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 105558351347776) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 7969930263337716285448) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 89620801454110) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 810733699665920028) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 1135039055815114830) (lf 135804653068487) (lf 135804653068487)) (node (lf 134705544077493) (lf 8560172033800502018062) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573028832560988168) (lf 105557948653632) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115624304824) (lf 8855301933377975222302) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832804045) (lf 11007123492) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 7674674279463350894614) (lf 3244303) (lf 3244303))) (node (node (lf 1351843) (lf 963886881576763476) (lf 1351843) (lf 1351843)) (node (lf 1053954476615417994) (lf 7896017207143898185774) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443547813) (lf 8559919828922833928200) (lf 16443547813) (lf 16443547813)) (node (lf 3359055) (lf 108863999754296) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740205143286557491204) (lf 107212584894488) (lf 8707836089169320017990) (lf 9740205143286557491204)) (node (lf 16308920467) (lf 83568118792216) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 1135012667535769664) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 7231790286609372577804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235091) (lf 783720904101576748) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564851) (lf 954848888547246108) (lf 1564851) (lf 1564851)) (node (lf 53332287332377) (lf 16845438984) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443580601) (lf 6789140490831622602772) (lf 16443580601) (lf 16443580601))) (node (node (lf 14563877001) (lf 1008913531800387648) (lf 14563877001) (lf 14563877001)) (node (lf 97926681079912863791333380) (lf 8265105202209998159902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 13959913552) (lf 778271) (lf 778271)) (node (lf 3440927) (lf 8560036937906308562980) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 1080987063388209219) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 8855355985369596788782) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577847527) (lf 7305586267904576503816) (lf 16577847527) (lf 16577847527)) (node (lf 3211609) (lf 127556637229126) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p32033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xedc16042b386d60aca8a0c1df228144b60f0912ca26f1c4c89b46bf80c21afa3b5c36d0ed50476388811c8d9315f4364474186d21d021cfc073073d442e1b4910aa20f01cc88351098bfa4422076c18f01d91ad638986b4840f078410343df86da0f7a0d3c18b034d07f60ef81fc83f7077c0fd41f783be07da0fcc1df03f10e361b4838c87270da41c946278e2a189a390c7110e411c7e388871e8e3b1c4438e447586de11d20fac1df03e906de0c681b68e4b1c44392438f86d20e3a1c5c369071543de1b490f6882310441c751af860e0c0416451ad88d2138a3adc67d0ce1093e3ad87b68493092417c824e8fff1bbc3854507a2b21ffc28351ab8c0a43c28d4c06921e145460199150a34f01a48d2c60121e10b3e1b584d7059d468e30e8654a34345741cc47cb8bb21f2a858c3532161467e01e80848f171eac3c5519d8072466a41bc067231d04a635484c502511d9e01e914a825304a437288370ecd466e03380848f8729941cb8a608ea71f0c41e8753028a01fa8ccc7c3107a1d4c03f51498c0a45223f8c8450fe145461b085c322a142e685c835aa27f0d8c8cc44a3894644fa1c0c3610701466625d839aa32f187c29f480186d61824400518780ea434a26fc0e1029204a20bcc179230d136e26f84daa2fb01cc8be4493892614fa8cac62b0d75464e2af84aa874317ec1b58075074146460b980848eb720f43ad518f82f6461a890c5d3224146360da8140a243127c89047a390a21e8c1795181885e46048c5c5ef085e0e628c4c6ef059912c60b28084895b12b429284b0a30f00e404251858dde13a21c8c3690721460e1cc918181721d7c3e3517f860e0992882c2f904c91f2e1b491048f7f1f2c3df86e4a2fb17ec883517b8b5a16bc01051058086105c1c744db89b614fa41cc36b0bf24412160c05522c50afe15f82c1062520de3d58838903720fc40d859e8f7f203441b47478e8e1efa8bcc017015945de30e8658a2eb0d840158380a2e71a4c871512186d2448233ac6930ce945c63b8877ca2df08a4189516d834a046a8b5c02b22b145a6408858ca2cf0da42e98390a2cb058c0cf803f2229458e1b185f109720e6a8b0c5d301ba0da40218390a2bf127c08a515d8f721f12412c7cb104a1842339c52f083116c62d88672a2b716c433d4825901a20928acc3610b9211fc1c05123851a03ea275c36b224513a6274852d09d5455e03a90e0a2ab11a427351538d5a17742dd515189020e028a7c5dd093a449233cc3690cf145362f884c50735452e0b783a380ca0212167c60500d20e8a166c2cd05fe0b3a3afc8350ebd20a60028140873b0dac1ce476590521d92159c06f07410abe15982f7055d452626b839ca28f077c02081f4a28b0394089479190561e428a1c21f04b145062f081fca27f125c29f513d86a60b1a89dc0e5028144e62d085a30ce519fe806900f0cfe402a3d4c2f30f6a1ea289bc46b0d6944d608984aa905b20fc416478783c6088c01046bf8bea0e661b183988b97172c0f686bf0f0e20be414882ea26709d41895131808e0452897c1e10c0616ea896c60300ce081a895d11d0fcd44a61e583b11a05449e11082648fe720ec3f9512586d2448e01e83908d6316ec38986b10a7d44860238390a23f0bcc3d688510f450dfe1b0837ea23b20f43e1511b8a5614f420d46af8e261aba88cc3610b860ef41bf46af8d5e14fa88bc6dd0e4144560728114a2270f642a283f88d9306241a480b50361100636c86c90b750fee1fd851d0801444638885610d9e1c92265c4cb221f1d2c3bf47238e46323c3958c908e471ccc3978cf2823b15943914117822e002408e510d83be00ec2ef82a303f51d06023838c8e7f000c3a0873e8ed7188c1ef43a580e60e92270c83b0ed50e961b584e10c0a0e92885c5d3071544262ea8616a20f0dac400510589ae0e8a250c495094214fa881c27d062544062af841ea1ff0dac2fd83a2a1fb09d416450fb802e05021cfc36b073d43e6234853e906308841224761907e1d823a3c747106134de69c8d370a7d43de2f08049071d136640687be873f13641cf50f58bf643c2400c4d9074502360c8808c8ff720a4400477b8ff61dea879c36b073d43c61b583a0a1df18043048266a1c30dac87050ed8aaa15245eb50eb8ae615f45e050e986a20d7a86fd0df0ef510ce21990e78e9a1e02872c5db0cb1438e30e8670a1c318241d050df90a2203a86ec10d0202008286dc0ff020e008286cc22104d5435e2af84a8a1ab0dac1d250d386d618241d247df90a21f7a3b1c8290ec543462ac841aa19f1c4439147b9907e1ee23fcc8510ff11f8e3b888108e9b1d343f1478f908a1e3a3fdc85110811d2e3a587faa19b0cb485e47ff8f7220fc3ff50cb8f3e20ec3b950c98f7220fc41150c78442099a862c5ab0b6219c2861c5a10b4619c2860c74f109509be168830704dd42fe0f181e5062542f6110824aa1770be413350b98f5e1dc64228770a16f0a4c3d7879d908a1e7285ac36d06de14fa859c461099542c613a90aca15f0c7418d8b06a15b08841998312a157061c2aa81988f67117c29f46798bba0e4233bc6770b5219e23a8c7510f651e663a887988f2b20ac3ca479390a21e4a854c4690955210e4228842a14f1eb4427c8510ef51e0e40b87828eef2144427474f8e9e1dda852c3db0831) (ReplayFast.packedGroup 6 0x1b9625e86e48f5720941cc44a5894a0e4a3b0c5a90ca91d7e1f187a68ebb1eac2cdd0c90c2114162c481d886fb15642cc4129a2c612e409442518ab61c72127c5bf0d1a1842094c7c90ff6141205dc7a70edd02e62ab84a8816f3b0405b806721a63e244cb8f8901761f0c05b806721a6166c0948085004600f401b85fd040e09443af803914fe1d743b086fd0e06015c1288f89055e1f144068e8b22a23bfc7d18087090602e4127837c901b0b6461647c59f2e051c78047618ec21f1415c86ff095a20347828fbf1f7a13142418ca8901b12ec0a48ca908fe3c223e2c80d1dfe05247cd475d80ae3e9c7468f0310ca021c8e186ff01723edc3ae84830b921ee41c1475f9e923d1c742842900b6021c1f691bd017104a605b806721a61f0c2cd80bb1f1204a402b8085007a00dc7c384290ebd1d8678081491f511d7e7c68f851f563a22081c10301d91cfe01888508253019c8698085007a00dc7a640b7816e3b02093c35f05ee0b1a05bcf7915fa3e2421480bb0f8620747a180b71946131437c8f94816f3e242cd80bb0f86207457e84291e8603548db91b30f9a1e2c3e3875f0f8a17d40ee805b06c602dc5418121040202c47c18e890e7e053c01881291f1502de3b085f503ba016c1b184bb024e08040588f831d123e2c39f8031016d3a1e2e4838095fb3ec440ecec10f86166c05d8f89132603544cb8f431f0e209c57e8f7906c6015c0ee881d236646dc3e287cd223a0484092878b104208040588f8d1d121cfc8a98023005a3e1477e8e911f261704348861095fb2a0c25d84c51f161bec7ca48659f32051c781480d828e053c78247c390ca20342cd8f891d0e1c0c4328f890b36203405d8ebd1d0e20fc57e91211d72453c7658ec71d860abc0a3828d0f853a1e76491c11f652196406859b01763e24743806721a63df4042918f0dfa008c01e803722ba1c0c15791bf229a015c7468f031f6e3e9c04380e1028e0a34241836110c93df6743806721a6166c7c4919f10893a1e4068fb50e063a1a77dc2f505a13a1e7c4859b101a264c7da80bb01aa3d0c7c383a706c6015c8e28f7b1efa3a1c8a785d32242021c7c091251df60abc23b80e1005a051c146886581f6219440b51c59f1220344c98fb501763d0c7c383a702533e1402b914f22421bdc2fa8f831f263bf47ca814701c204a28e1c3e107da3e9c891c03d2227174c1c740b780ae3a247c28087229e174c89080b71f26449477e8127024a11dc01691229f6b264c8898f88903b17b42fa8fb4901b3e242cd880d103a470601e8069010946fe7cc83a71f2d46e62968598a36b09ec0764827904e3e0a8d0c483192d45767a483a71e8d454e01885eb10a245741cd4fb98a6a106a7d5c03110a217ac8d04f4d9d0a3d347a48f470bd610a402d8031234221423ddc7eb0f75207640e806921fe3eac7d483bd1f71166e2cd8ec09f6320fc7c3459b82fe264c2cd80bb1f12265c6518f871e8612ec7c54e91894a19e24c9c06921e520fe03490fe8b3702040bf859b21fe3e24406cf87075e3e2a2cdcf89101a01a42cd43dd87ba0232137c35304dd20367c490f30b3705fc40640bb9f12019441f8009004600f401b899322a6059c0a081a923723b04214805b236e46d416285fd040e094405d875d0ebe1ee43e383990b3617c47d88e9107da0dfa8dac05b08523a1c7be91b5010e02dc8dec75d0ebe1ee43e391bb86fe166c1cc51b980ca264c87f8f86a2a701944c990ff107e00f47c48f87229b0e9c7c24ec58dfa12ba57ecec7074e3b124c9cf8922a6264c760899788523e1a4c9cec102ce019441f8009028206a48a98f89007a00dc8a680390046264c53f8997038206e462f8afd23760b6c15b8f991d163e5c77f8f9d00b646e28ddcf8700b646dc7438f7d1df63dfc8dcc08710a203c439e87b6a36f016c8d987c70ebe02dc0438e88a29b01948a651b59d0e0fb47be515380ca43ca8a8cf9707da3a2a8a6d0f3108b21147da83bd1f4d3eae1e383bb1f5544ae1f0844ea23317ac1cc51178c024352764cec907623b1a889cf8707623e327d9cec9077a3b12228d12b08a120fe032883e90a30fb488c484587620e9c7d5483f82ce021241ec5d9071d20ee1a982c8906b17dc871482b8d0e094c2158c06901b20347d983b11f71209e7c682111ef1207e3018206903b20747d983a71f5120761dd83af1f4d205e3b18002901b0f1c1d78fb48b97076c2e5441186d21042405c36922a520261b1914c900f1c4488b47b5887a444a0ccc187033106c60c481b083db076c0f6419b830e066a0cec187033906560c38194832f061c0cb437b86c20dea1bec36106f90e0e1b08382836706240d941af831206ba0d6c189035908060ee820087370d8c1cd47ab878245423c2c7b50f091de63da87788edb205c3b647498f561d223abc7ab0ead1d1640687448fb720ac3ed47d390561f4a3e8c83b0fa11e7e41d879e8c37211430d47a5908a1e923a1c8450e851f5e42287d68f4f21443d347eb906a1faa3acc83f0eb11cf641e873c8c37209c30d459f903e167a402c81d0b3d148640585209007201c29047ed901214823d3c8030a411e96402852088cf1fb423342f38f4e0bca3a1c7a505e5000e3a180028e7b1cf400147458e8a000a3a4c749000546ce2fa806108520e628d8c6010739462e02d918a8583)) (q (ReplayFast.packedGroup 6 0xc3417d824b11fe362c68b804b1aee012401e8d5f19fa01ec10c82151b0e1c0c6b9407b807a33f40238d3d1b06054c0248d5f0462062c2998539042a082c03d8d731ac60ae415b8d9709ce354c25e8acb14822f1c07c82df172d01ee01e8cfd0092357c023852b0a7212ac10c82151b0e1bfc6b9404b9a2e362c47f82fb061a092c29e852b0a720dc42e383f50842012c1188d5f0076011467e8d3d00f6360c25483c30902325a03dc0451a7a00ec67e83710046062c295853900f602441bf87c10eae07dc2ef8d93095e120c61c8b0901e607b2048c3c5075a1e246c3407b807633f402282fb061201ec1e28d870e063714156407b808a34f401d8cfd06c2008c0c5837f0f6e1f043ab81ed131a2bec03d809101e107b603f805500a601446bd8d631002354a025c52b0a7a0dc42108d171b160fd447f82fb061a092c025803b008a33f40f684d91ae6086c6c38baf1b8b0f0c37e8d82977743fc6bd44d983da177c93e41ed9a7a0dc429585391b2612bc5dd404b8a5614f41b884211a2e362c1fa85c711fe0bec186824b03da33f402584d919fa357c10a8d728f1343d46bd44d982ea0fd451d807d175d07b66af818b158a008c01c8d3d03da0a240798d7302fa28ea0f6c2fb03160c245c981ed05521e240be84d907064a0c562473d8c0649e410340f181e21cf26dbcdc51b660f246db4dc587660edc6e24bbb89062eea941c0f51475243e2fe820689af135c16548ff85f60c34125890f11fd4a06069826a920306440c680c691ff4a0417d830d049614f40c783030a5606440c68d8b1a2e363c6af8901046210841b4802103c2099c6b188ff04a6031c692528185f60c34125853d031e14ac0c88d8b1a2e4a046af8901083e10841b4802103c2358c2d785a7041a46dc6c349019abe08c40c7819112020fd46bb83690042169c1c7528185f60c34125890f831e0644487527f874e2642487c1f903be16940104901831e06444878911004123fe0c78191120223fc01041ad824a06b2403c561066e201a93ec2a303ed49ee04a819aa4f319bc87852778c6e190c2dd5275887a151404a819b23b64972939c5d90bae129a938c5850dde04f4273526f867a15a492890cf0d86496a936c7150c4614fa935c1e303c20992934c54923e5499e08886d70959499609a813b0041498e2b881870a921e92930c22704d5497e1b4836d083149762a29230a4b7190431a85ba847b1b2c36d85ba846f08f41758236a4b3416c73083ad20e545de34a9176a4af3f747f183c31c4549562b186cf24a1494e30f83dea4a30cf4390524f88c213d424452338ad248ca926c319246d09b628f83e3090d09a6136830104d1492e3238418a49311843d352478a96434a922d1af04cd096605a866b04b1490e23880eca4831494273522da45a211a3ccc2590f3210d22d8c5ab0b6148fe3cb8258a47b176c0fb47978f061e5a91dc1f72473177c2ed8724a46f087c11c52358c66154438d5233867a433a918c3d907f948be3688720a45b1fcc244522b8dc60b3289ec203227948a632286390b75483e19d920ea44f027404c8020a44b1bbc273522384ea0ab2910c6cf242d487e297841ea43b0884063521b8bb20e4290cc535083d485e19d92158ab61c82909c3d907ed484608484aaa41f156c8ff520d8bba0e3a905c20b1f99482610180bf04c91fde3bc87f6836715f405a81b2a40f176c0fd520588d21392901c3d90869480608482aca3ff192486751fd8c96029412551fba1ce10d259ec34b069a2cf28fcc605073947de05a857d0cd610d43f087e50e9a1e943c288550366130c39451f587b231128f9c0f3033147c61838246a3df11a425351ed8602091a8f5c62907ed47a63198b2c88fb11f438d51e78fe6121214ac35104d508b61168294a3cb0a1c11d51e3863e152c04a91e181f206728efc0c104d5477686185f70c2d1e663cc87e4a3b71f6c3ba51d9807602128ebc5df03ed47561ef853ea3a71dc43b451d18956129c8e7c047107947368658296a39701140fa51c98baa07da8e3c1f703ea16840028206a38b01cc879416582ca44ea8e1c5d5237f00ec0fc51bd8fde12328ddc06f234946de34b86169d0f120c74351b38f321482432c06d10c910560218415071d467e02081f889a717842694fbf808a3efa8b6c03f22d9466602285df054e07ea8c5c043071945762f080490725454e0ba8116a2a3010406e514d81ca0a8408c44d380920e42267c4d3099e14fa208c5e1082144fe2cb8518a257174c2084e91808e3a42208c0430821434e1fe87db0fd93efe2ea8fb7854207ea7dac07321e93ece1ed86269f5717ec30b4fa784ea0b2a7c0c06f21e93df60388ca29e9b1824103404f804a013c8cc918a9e9312247a3c7f310053c262ef81fa9e0705fc0424f0184ea0d4c1654ecb8a46139a764c5a121e13b1e19990bc825b04b40764ec180ca05b40424ebd8dae44da746c5d503f11fae3f5912b21ed3a1606a841e994717f42ea820703f642c40fc4c2d8bc207ea57ec301049529fe2f081f8932f00ec0fa442380d243d220ec41d0a4e108a432c263103d126e1aa82ca8927126c249485180be44fa40ec6c30b751fa61f086548fcf0d3c1af444f80620fb422742f38f220bca227c44f0fd21f9c3dc911d2375203613a82a88ff7181c10347c584fa44da3e1c2290b75) (ReplayFast.packedGroup 6 0x148226fc6d724211296368871e88270ccc8f882aa873315540cd43038c96092a150c6530239090e20384130a7d069601f81a522f245b20b4c5c30b3645aa04bc047094902466f08ed704263b32017c18f032200ba03fc00521e101ee03580c680a310bc6d9404f8196008a017c1df00820082012cd8b009e01445cb802f03da008c03a804f00a22e5c01781ed004601b42ed800503f208ac04881fb05460a84038804d05f614ac6c98d7b1a4a009469e8d171aa6021c2178429004e05146c78d7f00fe187434a87550eb21c843f48096805f00bc6c3405180f633f2012c04f0122364c6a98d7b1b0e014410c85eb1abe0e642ed81ed0f9a008c68b8757000a009403f85f5028a34f2048cd87043635ca027c2430bf245cc6c7807b012207b467e8303004620e403a8d7b048605a40368d25085e013a0b4d1090d321bdc6db404f8bde01ec04881ed19fa345c0128023009a0e643e6875700fe02440f6802300f633f4181883900da01d412181690dee013c0a58d5286071be4121c24302d301ec04881ed19fa008c038807300d620e453e8d8f175e01f46928d7b004601ac1818071061a099421784df02d12ebe6c78023009a358c68b8d2504a6021c8c08d7a84870c0c18482430bfa0b42121c09103da008c0028e8d0b9e07ec00a81df061214e45d782a304852ebe1818309059520e66b1820f1ae5090e35a85bb0c72171a0f6c0410485024603d8cfd00f629446af82151ae60ae404885fd03c220e438181ec94a3358c6af820b19f9013e6aa8d291b36367c68d814d009d0dfe0238bae8487176c12181f880f701ec032837e80f701ec181830901aa008c03382c680f705f403d837f00ca354a3a9c42f0ea501ee03d8005006e008a1bfc0d5004501ee1bf80db010a018c033806900f629f437c8533023e14e42768303061a09946bf8d251af6358c6c78d971a5e094c2628c0280f701ec6c3437f81b60c3418185db221a07ec0fc82a10486008c031806704ca29446bb837f21ee192c33b437f8046018c0338d251afe01a4011804d1a2e361c6bd8d631b1e021c1d8837e9aef14ac29c921b0e0612aa528c2430a7a14ac20d802300c601a46bf8d251a2e35dc6bd842914a1438606c84208f1317743c450c981b2008a7a6c18f0322078403a802094a30fb41d38c9482d305a4528450f8a1e0e726e2c57f036136fe30890c90e7d364e6c383b91af534de5dd8d2f885610a46df4d2b80ea3d32604c2b909cd2f1e5f5872f18112eee29e85330a5614e46978d37084e34aa5d7c18f0316457a5cbcd630426361a57dc7010e4129f600980150bee20e240bc81701f5277e407858c931b0b9409889018dde0b2a47fc61d0bee1a4c33848518d861ad241cc5cf061214e430e85bb0dfe1be435a48018d861c823e4c2e105591f0688e84b301e11e2624e838a8ea7016c8c1439b808e4512078c0550735012e30e912e805f08646af4023805e361c68b804b01e235ec2f5802319fa00f401d8d771abe0eac10b820d01b635cc6b18d7f05721cfc15b8d970f6e354c88e805f098a0e6a011c21904360ee41098d5f1ae6358c02282b91a7a365c02a8023056e354c3a9880881e300bc6c380f10f1233f2078c04b005e361c01d8d5f041a03c23c4c21301e343846b1405383de0912028c05300a2358c15b8d528097063c0c880f10042169402545f5843608646b98fb71abd012e025802f1b0e036c67e821b043235cc6af82e103f503c601780f11b0d13662ec840f071d012e0178d87031e0644025802101e3077c0f0807b9abe08346b1404b9afe00bc6c38d170a7a14ac1b48d7708360ef41f68990805f345c29e818f0a56064403d802f00420da41b58d771af6012c6bf841b07da49fa025c07b01e21d9402542c18d32185a0f6cd8306d635ec1b48d770a6614ac29c86ff0df2364c2538d9709c611fc25c89de82f31bf4390402f805e360c0ef8d5f03c2358c38182c080c31b3c390402f8f1201ec078804b0b9e00bc1d786170d3235fa017c4ef03da33f468b81df1abe00bc0f08d6300f6012c2e780610f6e08246b981791aee456437f8d9282f314ac29c86ff072205e4255406183c2358c03085f503be357c88e885122c6354c6cb82bb058308246b941ed83be357c0f0820b1ac503c60c7819122f501ee0258d1700f635dc0f68cfd01e2360c1e184d905811d9634c85c78b9e185a26cc6990b9e136430b44df84a6358a26cc30d060617dc2fe85fb1b1e358c1338d7b00a62404692808706ff094c8c042c180f635dc0f68cfd01e2360c1e18d171afe446c1f68d7f1b0614cc29585990b16326a078c1ed19fa012c16080dd06fe45cc07840918122363a1bfc30d060606440c685f70bfa099c06342c18b9e1a6438186171ae617f41078d6283db01ec02585cf03da360c16086990c2e17dc07842c1809601ec0f68d831aee00e469e8d17031635fc88d83ed06fe35ec1d38afb058203d40bf8a7c86ff0c0c184917d10721c0c16542c18a5614e47628c9683db35dc01c8d3d1a2e14ac29c84ef090212a40f68d7f22360fb41dd8c9683db13bc2e785330a721a6430b85fb0bf235ec6cb84e3075212e465440f19b1e1bdc048c7271b2d01ee024803d008e357c67e8d3d0a6614e410a820b1ae6358c15c82b71b2e354c02887031b06139c25e84df0eca1f241608bba8097))) (q (q (ReplayFast.packedGroup 6 0x4786190854f23c11fa60c3818915710a0e2b084a684671b5c900419d830e0a0c119819c814f158c19c80a70fd14b9e07992e6a6b716148aa535983d22f529abd1d7247a451c53e91cb25e94d568eb923d0e3d05660ac81aea6a71bbc0a0535186624d3e1a79334a69b0cc4030534b808a0912358ce2b1c5a0ed471346058c0a1ac29a4c0f7249d095639486e304a94c8e191871aa2b716ac8ad4293a6460a4a9a3c6ef0a161c22976d11b199a2f5c3188cf2a2374bb4316911aa5db4bb45ea4801867620029a2c33b06254d0e2ed8654a1970c84865930ca683022c1ef5307864203cc9838d2ea67f09f4164533d8e5e2e1a239c4730d694cee2bb857b19ad4ce61b9848ea66f1dc498652e781ee2c72150c33b0541280e9738a02a66b0b8c1af40618ac2018212ac2f104e20952865c0f921954cce32f8c04a663191c38e532f824a0572995c56526554c263679308a65b0cc4390532b8c9a1b3438e481d8aca0474390863b0c9a2072959c5fb0b7548de17b82caa2f31b3c38e42f3815e0a261aa92b284670a2414282f304650a0e18f8282907348dc8bc8838a65314542535327a5a21dca141c76f0eea1e8c3c8828284ab0b240ff825485070bc41418232a64b0584991c76d0f414c861a2835aa63f1adc3834ddb872e376a98ec24504b7176c12d531b8406099215ec2bd04c94c6613d8312a62f010468b531584fa0bbe362913684b700ec0fd425784b60bbc12b53138dde04c48c48d2b25394c462ea8248a61f1b8c386530d8642153c07c8198a61700e408953098a2a1c22616c04918594c1e3b9879f0521432e86582928da71b4c2dd484d8aaa0ca442683988d83092c12380411e111af62bf81ae807f010401f82a88b3b1b042ce86bca60b0c6411a53039c521a447165301800a045297fc337258e1c9297ed11525c14bee15680450555467e0cf919ea5f34b1c38f52f78afe0d340d74dc5869a371297ac55f084214d425752f3807a1072978d2e100760aa2977c11f12014bb63198ccaa5d713ec64452e9827244f2085c10b03e707cc15752e78e5e25ea972c72f12fd4b8e0f181e104cd3a567f38f8304623a52970c2a9259607e296fc2750daa1b1c6bb516f8e2a45ba96ec1390266008296dc32b21d14b662af92ba85631c4c15852d7807e010415752d5866e48ba87cc55f21f14b4e3bf92d189c20572942c35525094b3e4e089c500414b360c590b50ace2712087c6d70ac6043a8cfd2cb233e0aa2965c2a90bbe0ab26cbc2751b2d4b263978bd6a563087c95844cb8af213d4265410f821e4aea117c22f0e854b1e15585db228105663bf84e102b14b1632e92c390ae1ca2960c50106e6121428f83f6a57f00e408a4239a2f208e295ec13d25314aee28590a8a57316140db52b78abe106295ac77309c2056a959c585027a06da958c6631e9938768bc82329c2f085c7e6484d8ef22132704ce171c12085c70e52af8a6e14a425452ab8eea1e4411b51d3a3a60582953c54f2555482e9538f8d241638b2953d2a7042608647bc52ad8a9e0c6c955c0f503314aa6097913ca3db47b41af52a79c16083470a52a581ea493a951c39322ba010c12252a18b5a16cc338528b866607bc94546db86661b6c327871ea52f4a5c3bf50ab865242aa94fc46f0dce1b1c8a444cb88c2132a94ec51109d14a6e1d58e54a53309d4163529789c2057a426c84d0e354a5671987191c5d4a4e67f8d7504363622948c3070489363e2b18d8ea51f181c0368206a51b1c64722429b85360c4a945c03704894a2603387fa9ac719146b1528785b62232859c4f521654a16377813d0595366e2b18d9aa4f709d40f890b10e2649ea941c337246949fe32484a4a4fb42e40ca527b84ea42c41a987151aed49d636b8109055d49763938fe8a4a31b445cb524d8c96092291fc649246548d6323811ca423047c16351f3840a431a8f8c3f52049463608f82caa307148c90f51818e2a089418941f1866607c436a82aaa15b05cc157477b8ef61c6a062c18f04ee42b2061c0c5018545ee92691798f221dd28b9c071040d45b623085eea2d70c1c17c830d0f85458e18382f90555030e0618020a2bf03f401051598a9a1c6a8a4c2790d69450615582ad008a07e24fec9fd140216ea88dc62f177942ee2a8855516153d363648349247d1f0e85f87c306253b360208e8c856309e4189424d849a0ac2743c313217e08942dd4db783e209226d9d0a706b5367e021839285330a641894d9b821e069a6cbc3550625364e3c285ee9b1f0ccc08780ab034d35ee08484ac9aef16ec6b9820505910936183824c9ae71ba437685ba893709d424d4d63866607c411082468beb19b433785ba889f0e9c227451d86a217d20b4c3cd02d109b628e826c9aab0c9493a47c98dae1f2269bc4391a6d354e21e925c835b15e40d64d2f864247ca694c06b2319119e1b384669a4b0c9441c44a5866e12921ccc329073100ce0198e8682cb01940b24d1b864e48d268bc5d503f520261b5914880bf017c40440978bba025a5d7c36b1e9929fe0248a7e972f15a49284a7d8092450241cc55324f5205e2a990b924f51fa608681a68f9309d408787c88f9b153407a832903311d6637486ed24ed1d5e2ac84550b311d5636b84aa8997132c0d7402d810e00b440b46538af204940d745f5a1760d7a2f7c3d90a96) (ReplayFast.packedGroup 6 0x49cc557847723da2f64a0081cb01aa387c62d8b2d022e333c07b80951d0500a630a86f50dee00a45d892ed08ee2ed40eb81d1281614047b14bb58dee1bd437c85d50c2a173c2e9802917624bb465b80db23da2edc3198bb519393ebe38c8e511f5e08548164cb79f7a47b465b81d7223613f49464cb79f7a11dc9ff9413196e14040e88f62a82713fc27e81d1150d4bb65d880290ba6173c30a85d50df21bd437b94131f7a47b49769371195a4ffc673850303a22a82976d1ed24e6438439681d725d943869fd855f21c24ada946cc9d0c662eda710ce211c2608249464e138e32384a710c7191ca238841d491871cb9504e01485d30c2a175437c86f50dee504c0e8940d03ae339aa09cbb10052174c30a85d50df21bd437b81d1281a32b45508503281e0b64a008c4ca81b12b401c8085002200e40e5940102254fee29a8527094d4dc65e5863319892ec601485d30b9e18542ea86f90dea1bdc5d8520582e612b27e0c5812409381e2ab91b9094d2ec670391ed1762075c0e880db01aa3f049b8940127f63f429b8c2d926e22a4c5228a8703d2111c7c453fb987a30d453484470a0642327e8d37118ad3f06823902b20823aac2c583ed19953d8e5508aab09fa2a1a703ce1f17634a547f3802b842a3e3a014c5d30b9e175437c86f5281a00ac5d880291c0e387e06d8bb581aa10725d8c02b281a174c2e785d50dea1bdc0e8862f28124ffc70f8bb5147213e427f8bb327f62ec270fce1f148613dc27e8a4127f628fa750c55f094d387e281850109f62f249fd8bce8057173c30a85d50df200ac0eb873723da446a015d40d0ba6173c2ea86f90dea00aa283c067040d00ae0148e0701b6075c06a8737201a3a847fb83ed0776326a014c0291f5a3e7c7e08737078600ac0ab85068053085410580292056412c7e883c30e6e0b14283814d1ec5381e73d8e4f1c22390439b80350412387c1628e07029e141c1d48e5b28231bbc8c3450788fe141aa06c6f50dee502ca064fbda81e3ef410a8e709f7b1c647de540f8e324122a06c5cf0dee4052a05c71920314c060089300a3db0cb48f65409814a0922a03d0670e324192738ce6d0e3239c28f7c55723dd50160cb94038fc61632a00c32b27820d7a9ffc45727fb15643398598a7f7157c8f7527386621c7a854c5570a1242a28cbd2730caa1c548cb53f9a15645c40d753f79a5e45c4329520184ea0b7c90053f58c8e45e29f9c33124694fc60f48f88a7df17ec1ce46d98c9a1b6439253ed816a47ea9e5c321033101b6036890ea6bb4f2c1e283b91fdd3af618d8ebca6770cec9ae52698ae24cea85dc54721751f2619a87c888e70c84934427f84fe11ca9f5c30d004a18a417d824aa3ef0d348fb53e9a7d2318427f8a6ca7d3140c27e8a72a7cf1bbc27153e59c960ef4735538785563a441544ed59daa4e1c7e553e3864a066a9f0c27502ee05ac15693df85ea0b2a75ec3251d794f76065841ca7b7027c1c8527585d249d2096c0fd02594f66714820b1f914f5e7128fc5041e3f729eacff11c520eb47fd53d38bba0e4a9e8c3450ca54f3e03990d49b3f18242dd4417882e367a9e6ce37075638e29e5cff5075a3ffa9e4d029075a40d2126c24d07194ece9d88e4b276639aa9e3ce2d1c4a0eac7135393a72612ba9e2c5a121a94f0e1928198a7830bfc17a82aa81d303a408a53b583be4ed29dfc5690e494ef690582991b1233fc9ddc2131ac94ea603693a89d7b0ca45d64d9b866a366a081c46d020509e613c8ebca7730f1482c4d97831a365a9dbc31b03354ec69d89063075a41f29dac1e3048d4ece1d58e56a7630ee41e2904ea75f15142a18c6ca75b3f8c71582151f154eae269841c88e3010c20f412d88e204b29d4c7fb1f4d4e9e87b838b0e82177415753a59c52083c7e453a38ba2175415553a18a8e150c643539fa73e29cc27c8c80a73f13fc2788a74a73b15242a2854316110936024824ca73715142a189bc902f0c9440b53999f163f2c1058e2aa72f159420c52e1822a4b829cac56708314e4e87b82aea7230e3c00585baa3e32cbc6928ab284ef027c010410384ee040a8afc5db237d04b613b812c854f43dc1534fcf8a8e15242a28b0e854f12a415384a69d0f0ccc7434f9da3e241027bfd07121160ee472f4f7b8bb20e2a6cfc5d91b3d383e01c915f0109383618d8319063a2b4214ed0df035d0a6614e82989c13383c7bd8e0d041a08647044f7b9c1e086c1088e089c1b38341098f7a9c1f383c7bf8209042a38227bfcfcf041638fa707cf9d1efe083c707424d8666010c023824ca71f4e3c7e18fcd043638529c7d38f1c5a0844711538f8426083c7f2538da1aa16ac23a538b80d601b494c53898a8e151463a538784a6405a9c1d38317714e165fc850314b14e0e2818a46a703405474e82311f153c569be8e2b02a23c529bfcf591c56051478a537d9fc6388c0a98f0ea6f715b426352ab8022001408d46d38d8a1b4a8bcc56122f13e9604a8631255634927d0cfa10e4e3e9241cc0950c6220e29bcc5d70cb14dde0f48efca6eb29fc91e9373a28e10729b8c2d915554dbe8e58f0ea6db008c18951cda39a4c329b5c1171dfd4da609292d30ca54d9e0f48c24a6cb04bc10182cc856b0c4c15a8264a6c70e3c25653618ac612a29afc68b1cc537de35c80f91bed4d7632786cd0e3d)) (q (ReplayFast.packedGroup 6 0x369a74ece9d1a020edc6d14e9d87520f0c6814e8f9d1e369c1de8dc69d2f11dc28c4e8f87820f1c6d24e8b860a0c2c1644e7b9cf60ec41de8da29cf736d41d58da49ce31c5438981df06d217842dd45c58b8a11fc1f5837a9c4336ec6d483ad1a1117062e185c11b5d38462ee90a897630b9c8744b058abe3ee425747478afe0d2c364866b0f064b0a15ec307057916f607a9327254d167622c864b0d4112c605a92b088270cdc2ad922e83d7019401c84b080532ec401441a5872e31fa014c1a50ba61be437b859d1c4238440d28b050052174c2e785d50df21bd437b85bd1cf607ac5d6841318520b6453d86ef191a13cc64392051c160a2c71941eb8baa174c0d286f70dea1be42e78029160a384471085bd1cf607ac3a38c2903d23e141d486ef1f6107ae2e985d50dea382c73881ea9cf708541e18f848e8f1be437a85d527820abc01c8e7b232116f67c593ad202a4064347828b201230a420980d7175a08c474e459da4ae3f747f183a908463f7a0f5c1a5160a174c2e785d50b7a1be437a86f703d640547fb8fe700560ea471790010dde20fa0f5c1eb03d218c411887471d161a3c808859d1fe11d1e92b82151c4a38cc2cec3830e8e1672745ce8b01ae3a5a745c3830f7a20bc2ce80d71d4505ce0b9919c9ce3389423f8e329c23069458280290ba6173c30a85d50df21bd437b9233094a45e499d932b0e3a156c7388e8b1d1e1cec75482d51c213aa661d83730c623fda747ce8f0e76312a747c2d503d23e7c318873b19853a2e745873b17913a2e745873b17793a2e74582d50e762e62745c373089211748124e719ce22e445d28ba9174213f41b99067204e0a2c7d44e719ce230846368af103d23e92738ce710c62307463881e9089a11747c44e719ce20dcc60e8c7103d213f47dd4e71a0ca3eb427e9366834b2c1401485cf0baa1bd45d88e2118d248cc252917926761c7c9958aeb183631845cf8c5d01f207a404a86311e0e06947474e218e662c12708c1e91f463e5c23f8f9a97631cac582c0290ba6173c30a85d50df21bd437b8b051762387c7108e110dee1bd437c85d50c2a173c2e98029160a2ec474594071d521bbc73882db1d5a3d8c27b8faf15422aac06d8e069f5f1bdc37a85cf0ba61be42ea861500522c145d88e8b1c2238848568ea89ec7338c93a8aa69d5b0abc2798173154d39c673884f319153aa67d78fad042a393a745c0290dee1bd437c85d50c2a173c2e98b0517623a2c3978373208a31ca745c6f70dea1be42ea86150b9e174c0148b05176238443978e71a782321493a926714f201f43778c8b09f639c40428e7b80ca019c94c4e219c421bd437c85cf0ba61bdc2ea861500522c1470f8bb09c431bd437c85d3206e3aa2708c6f70dea1be42ea86150b9e174c0148b05176238443978c269c231bdc37a86f90baa18542e785d300522c145d88e111c3f1cbc6334e118dee1bd437c85d50c2a173c2e98029160a2ec470f903b1c423a2c7b18ead05163eec37783c3191639ec7084ead9d5a3e7c1dd83c303d241047208bab01ae09227b1c6f90baa173c2e986f70dea18540148b050e322ec2745cf6305161c647d64e7b895a13ec0b98a789c4312b474582d914f21bbc73d8e2120de05cc7d74e7b895a42840b98fbc9c4312b41e181731c4239ea745d3fb1d5a3a2c8168c730786157c95b8e4501ae108281dc6f50df2174c16a8ea905aa40de37b86f50df2173c2ea86150ba600a45828bb11d5a17e438c902b07520f0c81b91a91c813aa681686f70dea1be42e785d50c2a174c0148b0517623ab41d483c32075387e70f86f70dea1be42ea86150b9e174c0148b0517623aa4822c72d27fe323a81dc6f50df217e481d91a91c89387e37b86f50df2175430a85cf0ba600a45828bb11c3e3aa46424f638e3240aa756d40f208d3aa637b86f50df2173c2e985d50c2a00a4582872f17613a2e8259049205a0eec1e183f5208a391406b8eac9c3f387c1b9872f18e5387e35c9407205a13cc16a86ef19152c1691984a522f24cec38f932b0e3a156c5828c8f18e6309c5d58c67190a0dcc0f484fd1f512c1670f8b05186a32b45db8c9d05aa03e40f480951dfe06947454e1f9c3e0b5439a8c569c3f387c7cd87351d074d6462b4e1f8dde387c7418ea918a613dc62b4ea983d24d6427e8bca9c3f0bd417b83a5230e0b1a5d8c0290ba6173c30a86f90dea1bdc6498cbb1762387c3778cf109ee074c6794e1f8dee1bd437c86150b9e174c0148c93176217547f182d518b60abc0b993ac976332ec557807d05b62ec471e9027208e3aa470f8cce9d530fac1fa903d01ae3aa25d8c50309f614046798cf123de33aa014c5d30b9e18542ea86f90dea1bdc0148bb09d073e5c1d48f98996f38941d48e26976349cc8f68bb1177250040e88c3715122ed60f482d91f052ec65d88bb5275a036c0eb91ed24e6387ca008cb7089a402265bcbd718b233340f484491f112ed68f6927303a22ed4741927303ae072c65b8aad144613f47d28aa321c22a52741d27303d2075c65b940114d532de28184fb0dde33ba5dad38303ae2f5a5d8d1ed24e6075c5ec8cf3176233ac8708ccf088e32dc5da850303a22aba65bc0db281a3e2485681e918b52ed69398bb4976349cc0eb8cf309fa2ec45dac1d1155e01f47154bb183a249cc0eb8cf309fa) (q (ReplayFast.packedGroup 6 0x1a0c65f4169933216ea078c05b08524462043c0010d49019606a824a80670354690400180ca36246bc8065000213bc06d87130e224a4c01985df23320a8c95786e08067000406d84ef0bd600b42948537094e33fc3888d9508fe05a43958cae8003036c0008065252500060008d990df63612000c087058219f42f88065005a14a429b8d850e0200046d48daf0b8218443548823104220b488e805f1ab2077468080f1006611dc25786bb01ae176c38c8daa806712cc0b8913e80031c0433e85f100ca00b426b81dd02e2137c2e1800108ee3d8c1bd8d0f0702208488e8032870319f40168610806717c4019437b88ee170c33e85f109061844410911d19ee00ce07884b3227d000626f85c300ca19f426b817103ba1c042f88363005a14a429b800101ae12bc1bd8d0f19ee166c019437ba2ea167c3e087b6800300b42ed82b70002343c1098d708003170c354861110461ee44168f0707020dec35d80011a15137e032867d09ae05c40ee87010be200b429485371ba634242e486a909be1edc3de911d105e03c4259853b0b3e12bc06b85db1ba21c6435d459f88b6146229dc47709063d8c6a544df8b9200b401991751a9611dc7b144d78dc60e5401685310e2214dc27684d71aba13142cb8cb50e5a32c226bc531005a1b8c29b839509da17c42e18611104620843dc911d00be135c2cb81811d2e3c1a26bc0db19f1021e032930f010e01946c440879af20b0433e85f100ca00b42e184d70cfa17c4032802d04221844410911d00be021c94944d78c22208488e929300be07746ab408783ba021c6a842c180ca362439382c11b210c0e69a8dab00b6170c3d542c18e2a19dc33886031aca0c3c182821319fe034413241dd8076452a06bc0451f6d021e01d80671e05019606980d91a3217540768305061e09ac01687150e260bf40ef808704963a3400680050b76243c03240878baa03b4016869905824424032c5e51b223594693808704a61d4a026c0db19fd00b60168065009a175406b90f71d3a1bdc6d881dd060603b426b87271a19135e03280d721ee0774026802d1d3a0c0c2ea80ed0dee36c41d687271b590c0e18183b3075a3692181cd05074e34020eec06501ae43dc016804d0baa3a7437b8db11a06368c1df8db501da1c9c6e040ed8bee46da06bc04d00ca00b407684d31d3a1bdc2988537025a165c06b851909da1c0c181916503b90c0e0268065005a03b42698e9d05fa1c0c37e830b055a4c5c0ee40d7809a019401680ed09a63a7437e870305fa0c2c0b58177055a4c5c06b91091d4504b629d8529083607b420c40ed81da013402285d503f20294032802d025a03b40268fbf03bb035c8848d6903ba33fc1d68d7883bb340c1078d9c825b03b40268fbf233239c489085f90e11035e29d852901ae29fc20d8699084103b60268065005a14a429b80df185a3b1474e40df85fa14a418585370dae12ac38182ac81af0c3c17e8302809b035c032802d1c4234246dd83b3009a372206bc02d00ca44a406b83b90756077468040d7805a01948948d031b6a0f140268da280cb035c01680db00ca019c182830b09ae04b473d80df1b761bdc16840df81ae00b406d84d71cf6019403380150e2a1c4c0ef80ed0baa037c2dd44d781b6035c0168e7100ce01946be80df81be1206182830b1b1217e416840df8762360206bc03b005a035c2d281fb010a0da406d82fd061604b473d80df0dfa36ec076cda9074e372206bc03b010a0c3c29d82fd061603b406b84df09ae120461644df80760214016853b061e03b406b817f0259035e06b80d1011903b601d830b0a6e077c01080ed01b6135e01d8085005a14a429b812d185a137c269412d825a135c6dc83a71b8d135e1dd83a91b6904b66d18da5075e369a016c02d19fe00ec034808506d60c3c29d81df09ae035c068808d0042167c09689928b3f0c3c17e81f503f6176c12540eda296463c07644d7805a33fc100803b00d2021426b817f1d1d135e0168cff007601a4042836b0e2a14ec18882fd0a6214a4185853703be178461684eb0c5618140848481095644347454481a29e037a016c02d0403367c6c4402d805a084c10091571acd08060ef85e10c5635920eecd05009b104453f402d86d61c5429d83110a620c14294830b03be01343158605005a01cc168402d805a0f1402683c1077a33fc0ef836b061e14ec1858537007607e46c2914b231e03b40109227011a03446c040dfa31e060c156404d805a0f041e285df0bb616842e18361060a0c2c1598ec9009a01cc03a806919f6341c6858d0f19ea17b47568d0d0c32094c02c8d110df60b1a02cc1dd0d52167c3c58200805b367c26b8d0900d23b246cf84d71a1201a401d808506d6077c31581fb1ada00b46e483bb02fe373a016c1dd050202140a18361061e14ec185853701a2035c6998d1f011a01640108e0f01be03b46a5802d229612046e74d9f83be175475444d78786373c26b839f0df60c14185915705a1135e1cf8da1060a0c2c26b820f1ad9135e26b91868c571c54389836b1b3d0006315800110353d8e022914c9e0f170c1e291748823012418782fd08213ab638a830f060a18048dd82650cf5104620884d904953aa638a871306d64aca751c30506160b1a6d8cd111b860eb46d84d6999f635a41d68d669d3b3a746838db9075a) (ReplayFast.packedGroup 6 0x6242308d9327a132562b380a3034d30260e5897e89bf137c3ff49c986d20dbc9b049bd8ad20364490c33d034d1f1e0e588c689bf2724458888d0f8e1bf44d2892109bd2696458888d01de26f226fc7030dfa0da472284df1c6d1f1e4e48369134a39343e38e3f0e0239dc26fc48313ca142c4d584df13e51f1e458888d01de4a1c16c897f12a60cac0e587c7118e1b5c3db49c9916222341b587ff1392248472c49c991622234077836b0dfa1c0c4d28e39137b4a1c16c897f11c6254a4d2c8b1111a248603e89aa91c70cac3e348cb8aca4b52458c1d10ffe03bc0c081c7118e14544f280f91162254a156c6d1066e0ab2458c825105f4b9450348258da2208e19b922290434f341dc83c520451b761b4836f0dba158425747ff8b6e26aa3f5c711031615a485a47c784ea0b7415647c1869e0b1a3deca070c6624723dbc9e501ea22323d5c9bd01ea21ea3c5c1d112c11d762b380ab08411d6e07a94048ea7120c0cb46bf887a25b235dc5b712c11a361b68369249514ce29990c90b31166e39988ca86f716dc1bd81d712c10dee2db859b002a43241bd87110e5e26d22cdc5b7068e1cbc4da855b0826166c2cc893d133e16042c189a511c61a340e688b08d1b153c9fb81d310e91a1e34389c90c662482343c62d0c5e244232ac58109c918ae8008f8704623a62308c72d1315170e1a891268b6f16dc2e146059ffe0f047f745c38b8618141b583a907763fea302c36b06d2170c7f783af1fe117b62c085988bd7033c77245e992ce0dcc4b945b781b616da2f3c5e71ff9170e2db836b06d23ff406d85c28bcf404c1d58ff28b8740241d38ff28b6f170c2db836b06d217267f983ad1ff9171639887351309170e2db83c3076e0da41b58fee8b834ec41db83cd078641422dbce2b06d60da465b459f87520ed4726459b8d9e0a0a29dc39712d914de19690e889bf0e5c4e944d78e621cb450544818b6616b42d285b713fa1cac503428386d20dbc141444f87823962208c9d50e6625b21bdc36d06de0dea1c0c55924bd0dee2ca85910a7d0c0e1e2929a859f007c00a800d003610ec22092ce84030cac5d841dd838223d20b8c7730fe6121a096c5e90782170c3ae41098b4216a432c40dfa6ba4f1a06bc4a9241a12aa031d00b042e3f82019d0cf2466156c0ec402d8ab64cb2000c02d000229fc2088d80805b00047388c2d14fe012418782fd061600b4019860d01ae037c8a7849f21ee0ab40c1808500c6019c03491fd03ba1bec30540df8002037c06b80330c1a05c461640df81ae00b400085e10a5214dc886812c81af134c0004033805a00047388c2d0092134c01980d7021207ac04280670901035e17e830b0dae0ab2019c00109a630b42f080d701be3622016c02d006608046be4033805a35f40ef80010bc218ac3068032809b064c0ec402d8e2a00041b487130bc200b48978e710c0e36443938d98805b33fc01680011ce230b402685f70d123642016c0011ce200b41678d891aca17dc6c884270d7e1fac3e342cf8c1a0004019c03318590b0621484271a7105c636b870e82d3035c8c9412d81ae12aa026c07900670c3c1888305277a4a4a000c16922ae00040b48d9f27763622000c04d087204b4000802d061e0bf40ef80330baa367c6d18d03238605c46de824b07d60b046e08c950192093a160c7150e2617dc4c885ba82e300046cf8da30baa013421c812d005a1c5438981df03da05c468e8dc107da26442dd85f90e4e370a019c03302d1093e2158d2c8067093c6c48cff05820e0401982c106060b3c1c087151baa18042e1804d0e7e1ee4411875b00d200b430885ed06f635ba1c0c36b0e2a1c4c0ef85db0b7618046c8430386d61c5438981df1b5636b42ed86010b750b066bc802d0bce013434385c30c22208c3dc873f058200ca167c06900763c0a127c30319fe36246bc803b060a0c2c1278069059e02148a581830595093e127806906f7077c31585df0c1243543ff85310a6e0adc604424f809a0fac346803b0c520dac21c812d005a1c5438985290a6e077c6c886010b76177c1278d7106f635ac253847f0d4a33121bdcd7100d214a429b918f1a7612bc8d0424f80d217b41088d951aea093c6c281830109093e2e287b9049d0c0e016804d087204b4341865d0c5210e46bc869f07d63272127c823049d01360b482011b0201340b4c0011af9021e8ab8eac809b455c6b282130099000604380011b01021e6bc8001025a00b438a871303be05a404385d50bee16ec0b88d8d07d626420b8c7150e221a4c32a40879af2021c1f583ed02e237440f68d1e82e335e404383ed02e20b060f68d1882e305a46bc808707da0e042f583eb02e219f40168d2708520c0a0b8c001025a0b046e8838103b9021e6c48001025a021c160802d02e236320eec715061e0c1433886770c060992043c1691af200b433e81dd010e07b468f837b1a260e064328d191aca084c0648cfe86f7170c2f5882501e107766bc867d005a07746c4405b80b610a422741dd8bd6170c6df416982d236420b8c68d193905a6000812d1af205a421381dd005a05c41608dd10d0e329a160c7150e224d0a0eec1dd1af207b416083ed1a310b062138001025a00b464a41dd800204b46bc869b02d3109c01687150e26077c2ea81690baa109c38a87110c2619546c6817187d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc47e89cb113227c44fd8cf513b126d61bd8593019626d24dbc1ed038602424dac015004642d417e830f000209124cfc1ed01220dec2c7859325420054006801b0e22483c85a80ad0045256e0f681d3012124e637b86a4924b3f0c1068fe48f17118407a826d0f4d07b695081ed124a15c44da878b0e6a1aec240872d12720cbc0e588d1133e25fc167895a933f21d42818d0a92734a840f689250ae226d43c5873526a21aea43ac4ef0b6e267c27f88748d77120400f800d06d2184443789670d7613bc3ad833d24a2018449c8973023203dc2f48f288eb721bc455836f12fe25cc49c875b24fe025448544818902072c4db478b936a24940f6836b06d2074439a86bb0f161444688c5e90a7641322f4c5e912c126d6396873503da1afc4da93511395342e1b7875c936b07b439a86bf088e1cb49a889b4981336cc9e8493da0163fc41d58ffa924b4a8434a843903da24943089233090212948bc893d0b6e13bc08d85110ae21cd4455893912fe21ba08dc93d0c22046c39a836b06d222ac4b38973127214ec1b980f91e4d266627f875a927b1cd44b049258b6616b433d892506620d4499a4925a5421d742db84ef0d2a10e40f685b30b5a19ec0e58d110ea71cb44cc89cb11a224942b894031a4907b6950845903da4a8434686111a160054006836d06d21d742db84ef127a23442b8854903a20cbc042807d19f2163472486930dfa204495b841d1cce1dc44f8808f0ea524f6950868d0c220744950868d0eba16dc6858015001a0cbc042807d19f21a4c37e8e630e32399a3aec72d1369159e2b8897e83db4a8434686111a1616cc2d6836d06d21d746048567272a106c0f6867a865f1cb444c41ed865e2ec40f680d51f1233e449e81e91219184639a86109a174a8439684390d1a26d422089d88f8f0db41b487c6941716cc2d28d0b0cb11a1e3438a0b124a18c44e54d1d83ae024268cc0af011e0372689c0d904893446110832d01b2092a687c001048d20e619288389a1b18c46aa4d0b8aca195a684c731135d1f1e2b387c69a0f054477b4d058a9225fa2dec31b0b79340e92881d8923b0b8c48e4d01a8064c3229dc9790a76258267cc36b06d233e492c83ab19f70ee47244cf986d60da4826830320e530261b683690d2e1a4c9ca4a0786b20762446d2a701ea474a1b7c01f001a0da41b785610d9e2232500c7db1029279606781e9016d27161cb8430928722649e889fa8fc713fc2c687e3254d1e2e28a85b70f1522964a189051a4a22924dbc5470a8a262c3de89669357254c36449998a8e15144e5497f8b1a1f8c2394953a1be163248ed237269d231e1b4836f0abe12ba45ac34927ed1ede3db89b7088226423ffc32b05ce0d7a3dbc447087a26620aec0f302b91afe35f8966890315242a288b485071b5c28a8d7a83bb191c919409183ba1ffc463800d003e006c00a84810f6e1ef4967828306d20dbc23e891d015a02544d580910ac222364038113095d0246048801f001a0da44f2811506e639fa23ec33b0c921c7a0eec7ff12a6231c0ee897f050622343db82d30da2046c23e49a5867647fa4a9c7ff118e02440ee897f0636003400f801b002a12043db87bd259e154c0cc877309c20a0c44686cf134a27923ffc9c512a60a0c44681cb12fe0b5c3db8b97012228043ff87011e1d28064e282830f6e003419e801f00c204624f9c1e91f05271692887b68f7b1164346c5650d190a0e3db8481003e0054006801b0506254c928833724fe201c4639235123a27942a792cf138a3492141c7ff038e1edc14186cf13ca14444f9846109de1adc1408091118e046c3de89d3a61a1fdc24442838f6e274c4f285150505274e3db8b97118e0c84048828102361ef40cc89c58ee61fcc3db848101220db41b489ab0b6e13bc28889f308c2121c1b989c50c8e11649cb49a5812226ac498c501105f01f40b047b78f6e20ba410c821279238fa480d3d1024a4b4a3aec36d06d2192c3ae48f5843e209605a8f4c8f8f028c20d47b783ba1f1a240c7b7118e120419e925100c22092458c43f246120960e3833d0ad2280404885b30b4a007c00a800d0036046464a81a7259e028448e86590c623c623f3c0a31b351ef61b4836f0aa6153c4e289e50a2a435a3dbca0103ba1ccc4bf411b803e00341b4836f0236044c3678561265114a60d784dfa2e24c3223ec2d7104a254a0eec2e303ba281c19887e683bb274c23e8931012242ac3b7884f0d92077223ec35103a2070444688f50afe0d3417182cf12a602441af82f70662281c2aa93f927ee047c48089f2859f0cac9a741a383a20212048c015001a22c404281a31162223404888c701e6254c3db84df06d60da436b82e71356269441041a39162223404888c701e6254c07787b70dba20ba048cc0919f215a4503831d13a633e42948523259a0f642b389ab059e158c4f283731162223407b89530ad2281c2a084df0c1a16b400a800d003606e40d188f5031215f43de847d0c523b1c1038931010a031c05a809088fb0fdc3ea87db0f4e212423e47bd8b6616941b583690f7a196c829905d0772036c7274cf99162223407785b30b4a0da467c89e501ee254c19a8c95034e03644e280a113560dcc4e99251059e1ef432d905c99f3072c41780ef06de0da467bc6cf095d137e26f88b1002a00340424cf58afa) (ReplayFast.packedGroup 6 0x23462b985490a0625fa463c77d11731dc4956486f90de1dba455c54b2581229616b88748483493c120865291230884448489984424364448c265217a046c122487f8ad248cc5cb87eb26f121ee2ad85810b3245e436790a904ee011c26c4875868a4b4c0d7486f909e1b22431d3ed0d9121162a780f913a5132e09284ca84831fcc3bf423f847e0904189482995461cbc539439b8aae381c2cc852d073612aa413c6ef02624a7240ec3370da24be23fdc5a905c209d42d585a10d7d1fae19d88012676433c31e859a8f8f01bc87947bf8c3a18042cd412f8b0246b2095c12b025e05e214ec573053a163202fc05f098a1efa30fc043082e0e4c2ee87248113187c04483de801b00349c847c3801a3a1a369c00d0da51ef600692dc8f6f003440e47ab801a4b7a061c00d01851e1e00687c28ebb00348b5475b801a49ea3acc00d0eb1012e006804a8ea7003491446bf801a35da2fac00d0be91aee0068d728d0f0034932465b801a436a308c00d24dd17a6006925a8b8b003493b423d801a08f22ddc00d21b916de00692268b6700343c345a5801a44ba200c00d0801166e00685ba80430034010453ba1e216a41ef4451a1ea001488940f187621144078441188223bac21490808823109c2158ee286f70b8487e436f807a0e321b6c7fb059504a602a83b70251081e03385a1040d0dae0008d651ac2082c67f436986d219ac32f8c1086d3300c3308cd884ef11a428484a6832f03d40cb403f801a0d4c1108275216203140c893eb007e00849c5931a849f0c1c17c82a8846f21147c441ed83d208da0bcc00d013609da08dc00d0bb6012a017c00d005e008a048c0091051007e34c871e803703040ec401585be3c02006c01501221cd40064015802a145c1bd400d802a05e44b085b7001a145c048400d82f225840f688ab0b6e00541b5800d06d2006c308801f0b8a144428a89670bd2046c93f890b015a025429d8eae823705e44b081ed003e00542db85150a22046a0f6c1c7002901463f987d8803f05e42e287bd0c21005600a801f038606e41b78090809f03041ab90d8803f005400f850b002a05e41bd809103b227240d080610c21007e00a8179009e144c00f404f82f20dec00fc09103b2161c00f4015802a024402781790e6a25b2027c04f00a2104400a8459012215bc9cd843910ea163440887d70e6a02449cd8875087215bc0bc85e912ce0f641fb875b0c5248ca028c01501221cd4208804f0f7a0054048856f02f21afc35d404f802a05e43088090803f1fac3084015882207b42d985a506da0da41bd85930b2e163c00a90b50e22007c02780cb0d4226d420d865a809f07b4127401f82f21a1c4b6401586f6164c2c78597003e00340e68115082219f41b5801506d2006c2cd804f00a222e4343887f139a03d43de920f1a46350c6a08d47015a016c68a46878e5e27622cdc01f001a04540bc836b10de25cc455896d01ea1d746a184271a8d104600f800d0ea60dec0e685930b2e163c08a86870822166c3d580f50e6627aa3d5c733112110460bc836b0eba1eac85a8d430822351a3d5c17906d635246a28411884e10423aec1ed0eb91a1e00f800d022a05e40f6886f12e622ac34380f50ebb35346a790b48ea705e42e280908dbb03d49e1469b86ae477a1b7c17906de1842343c179130a197c4b64419869e10620bcc17909af0cb49a7448181de06620bcc1cb02f210e40eb809109ae116424088990b6e13bc3a944818d0e075c048817909ae15c41ac84590902072c0e884390dba163440887710fae1a6c431890d122624444bf83d9120a201c48b84a506e647aa36ec1d7012207449a688748d370c94692819910f603bc3d580f30dba2292343c1d70122072c396935111a116b619292a689af075c048935109ad106616e8fa680573f9c0158e2e865f0d343294183904e24941048e1682f30cbc0bc89af03ae1cc4048417983060cbc0eb809102f2159426b417983060cbc34385ad0b6e16cc2d2836d06d2106432b833102f116b62d68cf88d0f060c19780d506da0da420d8a0b083916b60eb8091088211344ea432f8306075c04881ed0b4a007c00a800d27e616b42db868703a21a8c19786fd0e0607e4042940100fa044c463875d08821a6a3aec36b06d24f5234dc9cd117227646fb89448d0f1f1c0c145ad83ae02440c193f30eb9060e0eb80910f6e07b42d685a503061a1c35086168d0f16cc2d293510cb5060e2d985a50306237432c4183a01a1a1c0f686290d36250c67c85b70b4a005400681f91f1202140c180628d0f18a40f686a10c52075c048868724e61bf42db8d08928724344c88631135d23f6118900c91bb07b435148998eba0242346c30f1a1d0b061d883cb1c8d093e12782c11b9a10bc698424f83da0dac6e0824f1b6901460f6836b1a6e2eec0288dca87034f647c441ed83da02440e681ed0122074c4cf92a112b607b404884550702192c34689cb1d7a26dc1bd89fb11ba262c44c89f111fa4a9c3b7884f0a1a250a46ec36906da156420d808f07321dbc427837b0e5e2374437834d0ca614344bc49fb8a260dea4e5c99f2542256c0f6809108aa1a34455872f11a1256e4ad899f83da34724adc95b12ce267c4b6843b12c1267e0f680912542116c1bd836b06d214342898d1092b707b4048837b136e256c4cf850d0a26)) (q (ReplayFast.packedGroup 6 0xbf41af41a38352002c00981a2835306a442c47c183c2077c11887c090bb07840ef8e931bae082c744485983c2078c0f281df14a20c4a41dc0c104c91f067058f8306bb083c7bc41a986ba07440e081a88f673e0c711820b1f851b86005801301091af643380f910b114ce07988ba832b1cbc0ca44bd930e1cac4c044a983c2079441d41a983c2004c00e81e5069e250c0f081e50f8106563998a08801b00340e981cd03ae06540d48195095203cc35e893489530654370428b88b61662006c1d303ae06540d481d3039a075c0e1828b003a002c08984a91176144c00684bd117e13ec45644a983a607340eb81c3051600740058113032a12a44c3896f11b242ac3b7884f0a26003419789748953070c254872f11f112a60e181d30026007439789ed0a2600344fb8141024a3bdc27d89b0801b155c2da85af0b4e16e42c084690b3212a422b800c85170a2c0ca801d0016044c29986e1914e1cbc46645338a6624d40ca86bd8e5e255a299c195261a1dcc27085330d72249449889b08a67169c2dc819508ee1b842a7930d0ee61fcc927876f109e002c0098533130e25d446c850d25ee3d040a680851bed14ce98687710f5e0c8416b90cb05da0d6a145c19503532254397886a832b16bc2d3800b002600740ca84ef0a2e144c2868119072243540d485330516219c0e6859710b203e404284048517065427785170a2614340d48533002616bc86a85a700160e4400e8119051601e40e685970cb21012145c4ef0a66004c2d790d50b4e002c1c885b9003a11d408c855b0e22077c0e6858f0b2e075c0e18659080a035406780b7004614fc1eb84bd030e153c145894b126a235423092ad0af202ea145c54f06424c34446877305ae0a2c3f9924f12e912f645088bf114e12f444d465981ea03dc4504533927621c44d080f703ae070c4ae88df097b0b5c4804405880a12f479883bf1e4d12f61d683b31e5110166f78ded074e37c20d4c1950a26143428b81a9038623aa0d4c9db128e22042778579024a07340eb88bb12de03cc4524195839a1014005801d03a6044c42e88e510ea0c840d4888101e6075c4b784bd011e06543b7884f27a203643d944bd91ca220407982d70a6623944cd85a70016115c1c980db097a3c9478f83c31bd514ce1a2855b0b3216044ed93f70d7a154c49f89b8897b16bc2d3800b0026196422b80db0dfe0e4c4cd90f101bd06a60d484bd0a0213d419092a70ede213c3d980d3132a1b2429989288f67156c2cc8581139e371436480af125614ce1a9926a897b06a42ad80130a66153c07c85af03ae4c34435876f0ee60d1442787770fe61ecc2cc856b0b0206bc0d8888521aa21f425d84bd1e6210ac39447b38ab61c442da80190b22196422b86b707be21dc438853f06e6117c24641a98352153c07c855b0b5e004c0eb930d10d61dbc3b98345109e1fcc3d985991e6e15ac2c081b110fa43542148f328f67196422b86b710ee4ce443841a98ab6004c29987110b6a00640eb81a90b02166432c84570d6e0f7c3d98844835303e40f08f0d03be3c1419081a9002600740a08ef7024a25d416b896090eb007400581d30226239442e840510ea22ea472c55b11dd21d642c81d7114e0b5c2ad85af0b4e002c009847701ee239479288750b32196422b80db0dfe0e4c45690f10b8237ca43ac56b0b0221d409288be91cb1404456485d90ba070c44d485d803a002c0e98113080a070c4a283210ab6217407988e511d623be36784ab0cb246e2472c55b002614cc42e87110b6a00642a792a70ee61fcc47785810b32115c1ef88e511be14fc280837308be121a477c85d03c2077c47784f51e0a3c344b0c20b111925160e1885d05ae075c46c493f8ab61d5c22a8647243d1af639989e689b304c48c44405880a136416981e103ca1bbc164928511aa101426c81cd05a60bd41a0896d0ede213c0f09189023e1af226cc4d9128e101416981e1002600744a581c311aa24fc4a281c90682219c0a0922b099524fe45084d9128e101416988d5127e25b43b7884f069a194c4b0496d914213644a3871103c607944b6831312e60d3c49a4973a55a25824b6c55b002614ca49fc2f5062a0cc449a8345127e1df43b892a712c124fe2bc81e103ca48440d744d98016007492a84d903a6044a36ec3d921a510160e9855b0016007420285990a5a1b744a386cf24aa44d236ec1c311aa1b744a5857903a6219c092834d035e1dfc270801d002605040f081df09ea3d447a5820b02bd10160e188d503a6219c36e894b024a15e400e8013028206242ad8711001616e421c86590b221b3c4a3811908ea118427a8ef71ab603d429f88a107ae0cf491981a70c5210140479247127d1b760e9855b001600742c085990cb21b7436781188dbb07342ad8967128e074c2c0859903c6077c36e833b1a251b7643388a101ea153c48186dd0ee61384498893a8cb3156c2da85a70e3a485c22d84570cb1259e36792ba92c3074c43344d98ab645e43678513095a12ac26c91b892b7002c00e81e503be0aac15486d7022925160c58711067a42fa4a1d3530591249644a895705ae261a48bc43f2405244e4898e011ebe054477a4913922637c40a58f229227051c0a28e3a922309ac0258264921b167c72340c384d64b8c061490ba64e42aa482c28321ee49d246ec2752279) (ReplayFast.packedGroup 6 0xd942a587a70ede1fbc24286b70a2e14344b7894f0fd627e24b7c88f112e483c5cb88611a4a216a4abc517110501461fb80510909253e2bc87bf221e4f4249ac1cd1139249e18d82d7217234ba48cc9ef112e1404483c8cf13de226444b48d7913223b2466c733138d230e96a88d706ce191c9fa871d11da22fe35b8844914f156c2cc489986c20d9c444c54f01ea05c495648818386236a43fc57b11d107160e281cf113920762bf834d0ca613d440e48718ca625dc95688c090d70d9c1b28867111e154c90787a711022182433c1cd03a6216a42ec18906ce0d942908785035d20763bf874b0f7d202e0e9886c839307240ea88a88ffb1ff43c2832e90071ccc4fa47fb839e23023f5c4ef06c20d9c24284870d6e03d45cb88c08f83479c40147bf86ce0d8c09284c88917122c28d848e8f7b067c9a581188f6f17f400f47ab84420bdc13d8247217a010400e428b8a1a0a2a3adc3d912051b0611086c08eb318ec00f47538672028485e46e580de43fa370d3c125311b4e39a8b8a8d7f103c7bd46bd8c96433235dc7310e5632e2343c0c104d1196e32d8687142e03e4540468781e603dc57f465b95be297407a8c2e8cb31aa4372400b801625ba308c00b12ad17d60058898831f002c0c7412b801604aa2f4c00b0f7d171600587ea8b77002c43f45b780161fea01fc00b007d05e600581788b6b002c75445af80161b4a2d3c00b0f79166e00587b68a67002c3d544a980161d6a200c00b0eb10a1e0058752847f002c35f423d801617d20fcc00b0d750796005868683c7002c32d41e1801618420efc00b0bd1068e00585c4832b002c11e417d801616ea0bac00b0b6d0326005880a8043002c200401f8016166a00ec00b0041006611f81f88017002c0d18194802719ac47a400d85b6205a005c0190016004c042817f003a23340d1801f001a25ec06480130032002c0428175117e241c0f288bb126a07a40ef8f8a82eb169c00586cf27ea14549b140c9924e006200fc0130016006400f8085003a23340f2881d001a068c43880c902ea0b5439a894e8193002c00c801d0b6a16bc2d381e103c64fd4323923508b20e4435082f5083a19ec064826482eb05fc7f180db038e230c015c58b1fc1007e00c817d0dc20066015801d119a068c006801f12f621ac00c81a3003a079440e897505b224d200fc01d119a00ac00681a303c2077c905801f05a61bfc3818019172e12a444489a70a022784403828703b1007e00e81e5103a25d416d82d510cd00660ef81e124160074466802b001a246400580190dfe1c0c5cb84a90b160e0422c8699003e02b48bc84a502ea14cc32c44a983c2077c9cc402b803a23340d181d30d7a071c254885d03ca007446688bb05ca077c00e88cd03461f040158647130e229a254c00b03be0784905801d119a16d42d78019015a159432384590e3a1a8437a86ff095219ea48cc1a30d7b241c39a8918803b068c00e86bc924f002c009919091b305240a98df890e30d1c1a6834b11b221c449345b99b661b2200ec1cd003906562dc800d032922ee174881c8b7316d42d785a70b7222ec4c2897a930f0d1c39a898693170b5440b4987929e0b5446149858e6627f2461c8c31232205c4e04963812a45ec69248a7920e229c04a89629303160428687568d7b1af4501497988d2142427346bd8e6a1af24bac1e103be1eca4b7c6d312dd25ce02284ac92df158c2dd92ba92db1a8c30e86a485171604145496784f6490a492c07510ed0126024892492c31b5c384495d8dd209f4165495b8a9e03e424449578ac21b3c8bc86410c6a1c8438282f70c2644dc2cd494b8aa20f642904947867a4efa4a2c5d10b9e1c72151c2a31e11250e01d919a82d344340b4418f831e16dc9f5493b8e6a1cb453d492d985a1072031c0631f1122661a9822104ca080c388833b113216dc0c7931891330cec388835304424fac881889892573c940a28e3c92530d4c183827d122123f647e8e9a8f570b843d5423f800208fa0cbc54f032d167e1db859e86070ef418142bd85fe0af2492c0011ef921de0008ca28ebb155c43b44d985ca136236cc56112cd04be284812e84ef155c13b468d8aca1b62205c3010eb902262058088853f0bf434641a1800235820bac175053e068408b419d864a067215ac35305691afe1a986be92430cd48cf47ab86a61eaa481c18923ed09367bd824c91f306049f0475b85c21d6a14cc001053108ce17482328ebb0c3c3ae48ef84fa1ad2475c3351929239693a8a7f0505233619d88cc91bf029492648d58e224d1225ec5c3019609120cac1950979233632493b4917f25bc27e895c91771cd4398898088eb11d48ea48ad86a60b42452c69504d10036209800c91430b94989489b8636154c0cc442986aa4af200ec42903a60074006895b05ea07840f286ef05912256920859888530b8400640f1885203c2442c461108900760e9800d03c2004c00e81e505c2256c17a82c703860502440c76f1a4921662c084e6850f2164005801d03be070c0df8871111224644a788c3022624b407981870686087c77e8f1d06b60a1c88f487d8aca4cc243bc5810a12166243ac2531f9121c60f081e306ae20ea42cc3170632240a35ec72d130d14ce29986bd1101196677e8e7d04623c62299c6590a66251a0d4c5691241068e1a782e30346))) (q (q (ReplayFast.packedGroup 6 0xd9405d480b83764d443958a048f3306ec405436383761e641b148238fde1fea40ec45923051c9632787248ff7073c1b0836701f2123230fc1d111150d8e0e088f2839f06ec30f81cf13c60d8c3fd888b0a0226a23fdc61f0376071c462479983120d9c1b28906839f06ec30f88c50f32073a3f6c58503ca06da3e0c225044647523ccc61f03761fec0dd861f24aa231230fc7c10f3207443e0885b0f820d8c27f88bd0e6a1cb430f47e58e6a21523e0c7c106c6071c0e587350f9f25c427f886c8f831cb492a87350fd90f464bb84f112e10d8e3e0872d0fca072c3e083630f821cd440e87cf01de1f042b887e524aa25c43df818907a11f3e3e088230f9e2156398898290471f943e0857106c2495492881dd012e1cd44368971126e03dc69f87be903b071c3f247cf8e6a1f063f281bb039625f43fd92550376072c4be81b911e615fc0c4836106ce0d944f1872f140a1ccc5cb89ff0d6e07743e787c0901715ec4e847fb8e5e28123f6c1cb13111f960dd88c50f3206ec462872d119e1cc446493f311664d349ce88bd03a2216c3f2818910b91f9645b81bb118a10f42b7836106ce0d943f687bf0fb603dc1fb88a30c5212923e7c1bb0f9e278c2a589c28f9f150c2a289ba8f7f0d841b383650a86227a3ccc7351151187e454934d119d025e19e85690c3e06a40238097072617644a3460f807a486a275c069278a13aa2f6c2e110450f460dc88da86c71cd44c441cf839625f20ddc1d70375072610f8798838b1fc424541bb8bda202c0dd83d10bda25dc4af84f306c20d9c0e288a9030e153c07a84870fde0d9c1b285770f4d07160dd83d10bda25dc0de881d11b506ee3e783d10bda0d9c1b181bb12be25dc4548577037a072446d886d069a049427d88fb0ca506ee3e781c503aa0d343f287cf0376183c1e88125035e1dfc3a587bf039e21ca3f2c7cf07a21fea0ddc3d10aee15fc46081bb11e11f3e0eb85ed12e222040c383d10bda25dc2bb836506ce1f944b285530f4a1df41a687ce8fcb0f442f689770aee144c4af836306ca070c46d834d110e262436793f5130625ac32f844308621f943a6878510aa194c394886d0dc60b943844887869a0f442f689770aee061c1b383650aaa1e943be87cf8ca6202a307c1cf10b50f4628685ed03ae257c1b38365115e25940e9886d07a210e42248983039a070c454888711b6154c2bf87a70ede3494484920f13121f343ae897087a3075c2f688af12ca074c436895f06c20d9c1b18365039a070c45488db030e154c2bf87a50f9e01f41e783d10a02183c4b889830aae0a2a457c5590b02227622b859891330f6c00f40bba156155405d4887830e0624454885d83822272401c8fb035d1fae2c089788bdb074c42e8887039a1fac0e185ed1006239c459894f113226fc3ae89ba900717b444381cd0ab222bc40188bf0b0214342cc48bf929e277444c8986900722bc2f688870eba253c39789f927ea200a457c5590bda070c0e6889d115e23c4399898511861cbc4bd48af8386156445f45ed8fd622bc2f648bf85161ccc47b48af8aae15644c78501137517b644384ef0bda13bc44387eb119a1cbc45788bf11c2235a45fc64727ea4cac49f93db27f922be4fc84fb136521ce46084fb115d21763f5887310f2156445f8733111e0a2c42e93f50e5e225a47dd10f099122fe3f58879039a216c1b38733111e1cbc44b864727ea104c1288883117e21a2476c6a111d31b0c11e48e189f6200a46bc733135923364c784fb137d221e3f5845708b6233243fd0c524da1692435c39d21e61684002838e90bf0e3c13b485d90ba140427d89dc90bb220c27988868fd721ac42f885d0fd60f84438c5570b3214b436791791c0e473c255486b838610e442f885d0e660d9c1b2845b11ee06242bf806124aa45e419d88c90c52247c2a9809521a5217e0e981c310be21ac21d872f13ad21ae43f886b0faa1dbc438836106ca0fdc1fc8629011e073446b81870312227243fc57f10fd235e1b383650f4a1df446b872f11f5235e6e2872f119e225c4eb8d251a5e02d449189591d8e24ca435c87106ce0d9449a886a90e3154c2a881cd119d21ae1b3836511f623a42a8857b039a1e9c0c3889c90cf0014764485f8e5e26ca42ec1c3068e21c442f88ed0afe06241b38365039a074c45e88830aa61e9c42e876f0292226a42fc1cd03a6217c2bf886b115e1404433485f91c2140442f486b8636061c2a5873306ce0d943d3876f254e21cc435872f123121c63998871039a074c4ab487190e223b44ba857f03120d9c1b285530f4e1dbc6928915241e1cbc4f74871839a152c1b3836106ca235c0c4857f0f4e1fbc24286b7090e1e943be876f068e1fac39981d310e21cbc4b7487186b2226443880f711461bbc170870891af074c46b49879182253c42d48d7913a235c42f498583a6070c447894f11ed25ee44b89f9129e23ea4bac1cd1179255e4ab88c8926b0624483c57f0f4d234e1c6838b000a4f1244fcf47090d1fae3f5872f113e143446981c31269234e1b38365030e154c692876f03861e9c2bb88f0913f144c28b84ef0e66241c44f8957241e070c4694957911e22644f44907839a241a44fc733113e23240de88f6913f483c46981bd113d1fae2bf872f0fd6144c2778957129e14344ee47eb831213bc399836106ce) (ReplayFast.packedGroup 6 0xc6335856f030e15142c6897f101e20443eb8031011b1cc461340318a8a1c5c94f86d125aa129432785250a4e18a49098d530062023c37587df07b215bc11585450b0a16243d58431015e0e54276813508ba023484c909b03de1e9c3548f8908f6172a4bcc0f5184125de0dc893b142a29bc5388a4b0e6219ac53c89770c3e29ca16ec2dd22f125de2b78977146e34943b787df12ea0a224bbd27f14b6246c5364975815e1eaa0fec73118e501163308c7c808307f40228041035125c689c85e8862708841894429885204f49d48288849f00ec01c824f251525be69582b9056e13a2106c20d1f110e4e01e83928f5715bc90146758c3a17dc33a420d9f920834805431384061eac01783128de7081437947ab84fa08143d54299853209124b5c14b1ee5259e2e793108ce7148c33946f38de60b32378c46f0de1259609b89668de31bc4477495f9f163f2c106901283f7168c0fd4959a74a3f824abd0091fe20f0c71446bb8b121aec3968cba92ab1cb466f49518e5a333a4a7cfb509c5252678a937d02ae05546f447618b421d824a3c6ef0ca125063968bf8926f1cb4544493594a613f452649339e6e397c0a28f7286cb047c1b2492f8496176c122463f817618fa491c203027e462248fc86f2619246e2a484fd1a0124663968c74922b1cb46144909879a0f0472449078a060a7247dc7350e5a1cc464948f3990a13fc53c42ad8da223cc15648f78d461a84309828691e74bec88a48f18b4a46ba473c6d50c2a1c3a327c64f094909361c585dd0499238e23484e300e645522f8c2750dde0d4c170918c80bf17c402f48e188d2142c93845478a8e152457c48db8a92150c57848d78a164d6c0ddc50b0dd606ea467c4d3049123366308aeb261a306a464c64922f120f601e883c8e4b0cec3668724918b455c7eb46238c464d02461c13f026e0072460c82722ae13623e1c33903160c4c8c082210cf519462928eca8c7f194431f801e8b6707c43e1429b80020a6a0f2d259060633ec826408d827607942d9808c837711a42d781bb070a3a82098c46f0d6900560988014917f192485e48bd86a6235245bc72d16c122ce3968a30915b1cb43988b8891531cb43988aae8233004400281188f7b062c11087bd01ce2352451c73119c5225e10288ac911f45e4984863b03f1222e16b80f324f9221e0fc870891070cec03046c186761924360847c87f7151427e83730b1a28041fd427b84f60072327c64f0c7a007a440c7350e62322a43cc321033520161b983f8891b1adc24647458e8a201240dc731164902ee389910280b302ec02c40038176000a3a4c0bb0e91201605d88048f9f02ec40d474581761d12111c2230b4d0a7e352862908021f3a062c0f301ea3122061c54d0d724c8a054c357031a192c19982211ac63b1c158829f015208f406280c290e703d49fc486d8aaa34ba434c0ab249921863988bd0904745c423947e58e621cb467847ab850e1eaa331c57d0cc51f3e98f871a8cc7198c05a86c921ce245a3dfc2d903d23e823ccc571087a10661ec83d18d9202d433591fa86cf0cec150838b1ef6177438f43658dde10621b0c4390b19073e36b88e281770d8405d83d10e5a07441b287790176073c44b8473059e25621b0c3610ef20d960e780bb0a92061c1b383650ae214821b0c3d1269a073c05d854906c21cc44f493f31376349448a927f129234bc0e8888286c3073c98683d1017615240c3836106ce0d942b887310f4e1f543cc8955094a4b543148565138e0fdc2c587bf03a203d44474799839e02ec2a4836506ce15c40c387a70faa4c341e8934d06c24fcc3e7858b0f3213fc3f283f70c5212940e888688fcb21e440589408f9f4fcc0e780bb0a920d941b38571030e1e9c3f783610f7e121407a86b708fa1f3c0e888788f9f073c69281d110c10f4641181cf017615240c3836706ca15c439687e50f4e26243b787cf10e625c41e8886c90e7073c2b093f5134a2594692890890db073c05d854906ca0d9c0c387a70fde1dbc1b087bf261a121407780f5126e1adc436833705d2488a3e7c1cf017615241b28367030e1e9c3b7887312e21f3c3df930d01ea24dc405886c90e7073c05d8549100e1b6449b80ef27951f3e05d81cf12e21f3c986880b126d2176383861511de007a42dc5af0e0e185498a801e90ab09f442848238e6a02ea405c511253e129436882e903be1fee37587088f3302ec3cc89dd09ee26723ccc0bb09e213f44d1461fa2f2142c16ec6110c8218d40ddc6eb0dce007a05dc799037602ec4be81cf030e0d841b383650e5e1ccc50289ff05ba270c2a987a70ede1f543f7861f12a2129493f8629123602541ff461f839e154c0dd861f1236269423e85610d6e1fec4f1461f839e154c0dd836106ca02548f183ff13c60d8e314917885bb06ec05d897d0e6627fc3978a050f32073c0c3836706ca4fd42b2864713c64b5438e854f12a21adc3d38822817706ec30f81bb039e061c1b3836513a215ec05d89c30aa60d8c290876f0f0a070447986c91a5e24bc1008950817706ec4e8857b039e061c1b38365017603bc07989510656202c502855506c614840e0876f0f0a23cc1cc8dc50e561b2404780af13fe24bc35e845905ba09d497880dc901706ec40540bb837627442bd80bb140a202e9f9880b13fd02ee0e7818706ce)) (q (ReplayFast.packedGroup 6 0x2cc23c83a906ea10c43a4865d08ce1a7413586a70c261f5e30a840a8d57072c523934d0d5517c64088771040217c46929351144517c65238a0f146a4d342f8474389ae1b0449d46ab930e283a237c46f10a117c69868a3e88bb1cd422e4361966e18cc5c4405f86a644ca005c9a112821624005805f133e1c8c2b9833d00c21cd4479405f801626844a0803100be1cd42b980310a8a17c492a81e10cde184c35193e906c117c62b98545107208b61bc858c801726844a088110016267c39a85890e4648cc5cb86c30d9a1adc19e80610ad24b54388818b00620d4c05381090f0e09c431481890fae1e741a68731184e32145d58c7d063e03dc6a9822d0e85002e4d089410062002c02fc9a7116d002e39a8031134e25ec21e86ef134e203c42785730312204c27087df0eee20442a283d9069a4bdc2f887a5023e245416c800b0cba10c439483950d5613a402f84ef0a1601f44d4400b934e1bbc1a9880f109e204c270872d25ee37142f88c69023e02bc48a850304de49841358205040608a416c807d001626a60b080f70e2d269e0f0866f0c26081413480d30d4523561a9818b0672088405090bd125e02ec143823d23e51ef6114826682030434080827b817a02fc00e40a7814e0cf438883530316028485887bd0351029e1a9818b044217d446a80a7017a02fc13d431380020c4a4d1c35304d24984101817c93432504282499f8e6a1cc45af48b78e6a22da479c7310a8a23cc139858c8be317c497b499d85c23c0201fc2e1007d25060e5894093371e7414b497f8e622cb24a0c72d128225fc9a88abc92ff2504018872d26a20d443ff8b5316ee10f44bf494180621cb41a6894126a20d442a286ef05c64d3c17b82cb023e241c5834941a6a21514396803106a21ffc26b86ef05c64d3c17b82cb023e4bdc3be877100bb34bc6928b9c8063017401889410e5a4d44600494180624d444a049998e5a1cc460c494180620174396894103962b6a4a0c5710e5a00c402e854509ae2e3c9c28941132b3494223940280bb017401881cb12e1264631891e88473349404a8238931f0c9c3198d25012a1dbc3ba884d0f461e448f248d1888e23424c4c43d28050176018935100620704396805d152a2dc44c4872d1982110464f491d823e0d3c377891c931315c466086c9193e213c28189de920f111c483405d8062072c02e4987946a28fc4c28a3880bb00c49a8805c9307140c27f8b650f32328202ec05d130600c24c2c4471235260e39684d70ae2260c55e8b7716720f6421e866b012a34943b787750ee21f7c3ed881108621ed42c683a916d5260e1a581890f322f1458c821f1a4a0c943b7884f0f464bdc138811f069e1bbc17182ca92ff15c4682850316d525c64b88fce92fb34bc5c94971a69a4e724b4cd25157924d63228db690eb403c43a8ed28dbf180c8b941f38dbe04440f949258c5a18c459c42ff86621b44252927f0ffe0b9c17f92c6917f294c52480f9142122ae49a850309fe2fda42acb371a4a2aea40cca1b1a4a28f23d4cb170cd62b622d8c65f167d01760e080308033176c00c405980ba0162152c5b112e10a6e152829a8e4723ec3914745867622fa360d27f0d81199e37488548c372ebc49245b786a616da02cc5f300b11796289887a8b7707842dd403f866600fa2b3c343068a2d02018c7350062147e2478c6b08823172247c447087a317a244c0f327f10de621e897a84e710f42258c7c8247048c639843d18f9048e222844b18d502c6537843d14e100c639a80b100622fa45258b3b12ea15cc2a2873117e6187c5f684ff0b1a20443b887d70fe2159c5698b9724661adc31488ab17cd02c639a80b082430b5c18b835a816300c405888b712f61e6448c40b1806225f41bc8573016207f430f93af18da13fc2c6880f109e1b2463540b180620de44be87310e8a15a419e8b9724664b5403086b70c521e642a283490ae6062463e8969183e31dc0f0923f01ee13fc2f28ba3053a163410f831f02460484407881110321ea442787f104e63714247848901620ddc28f86670c350de6018897d16ae15142b8873116be187c5ac84ff0b1a20443b887f106f22d524beca2b14de1e645384745806214122b3cd25261a159a1bcc61f16b20dcc1bc8b4312fa03dc5cb86b7091d0de693f925123e10dde1bc83770e891d8e91f81d880071d8c001497d956634bc5a14973813a092487b89728b9715142e544ed9a4a34bc5c840318e6a00c4276897b8e5a31fa276c03109da25d24bbc72d15f125d63968bf489db00c44bb891909da20e628187ab8e5a31a238bc72d190d13b69c484ec806306e44bb803115da31ac2a4856f0e2e187c63684ff0b1a25fc4088c1d0ee249fc2d68ba08e2f07f4018c9770a8a00c45f58ad30ade0b7430f8bed09fe26644bf80950acf2f6c93f8b8a85bb1cc45f940318a8a25dc018861f05ba2bc457784ff09d90b7630f85450ace0b745d18c770ae2172e04a899885bb172c27782dd27d1172e2b785450b1a25fc40887710fae34945c884a5100e18a45d2921306e62e7a2b3c545119249fc9f485cb0ace307a2e5c54509db15bc2c6880f05121f7c3358974806300c40f7c73115ed00c64bb854503de15bc018845d1aaa20e404a8629133245e4642445d8e622eaa0f7c73118f900c619d867712ee0184018873111e5) (q (ReplayFast.packedGroup 6 0x31722f8c74915d90f9e1e7805d0016070463743cf80ba0f941e783e7089749fc24743e7879e01741678918879f01741e78b570e5a4d445b843cf879e01741f3844b26a22bb2225c05d079e0f9c1a6832f27ee1df460e877109ae4d3431185f087cf0f9c3968b0e87cf0d3439693f7187d0f962a4897115d90f3e005805d18de1cb49a88cc8832f429c0aec31906860d6a02ec73500b9048e16b815c80bb01740dc826c80bb1cc40cb844b00ba15140058af719162eac2b684f90245065e39886a70676112c02e800b15ee322c27c856d030e15140308c8508c203d41f388110b1a0f3c0cb83ed07ca227a091cd250ee2204409146a78896017447d45cb8ff242ca1e7c76f079e1dca225c1c104d9048e091858c84db002c02e86a704da112c5cb86b7067a15a42a287310396267c197806125aa1df46428c270fe24d22276c0f70481112e0e5888084db002c02e86a7115615c440985cb102a112c2a2826d133e2aec42a934d0ede1dcc1e78b7a84db112c2a28189065e1df43b8826d269a201c2768af684db1fc4225854510a22c7c23087a504da03bc07b85ed15cd21463b88d2507ce2f2a2e5c5711102218419880611146206c4d485ca9027017440984d7133d204e005805d0d4e22ac428844b10260cec26b8af700c20cbc64283e70ef922ce0799326915713e427f8881269a228a428c5711026205640a899f269a15143988abb16f60f9c8b448158a8a1e2e092878a9027135c44046a780161a9c3f247f58e5a2cb2353c8ad024a13e42a286a7087a1e2e1a6829c8d4f1cc44aa429b865218cc10f8238845b0b3c0ec419b887a26aa02ec05d0372017400581cb0336494411689068337002c14d805d0396066c2a2878b24662e5c92a89a70c521adc4098b59165e2d0c59d831f2692087c3fa87910d4d204e27c8545024a0d34197829d0efa10f43c787f11026307c18f934911e62fb2409cb9126922e923c5c00b00ba072c0cd822d916e049427c85451369066e4838b5b134e214202ec29b001601740e0819b091e08b21e7c7f30f1508b6116800b053601740e0819b0ae222ac1e7843d15dd0f3e27c85450b1a204c27088150fa6203c3fc87df15ba0b641e74561a47a131e8e486a4879f2bac577839700fa0f6421883cf02c21c9c1b8837301de131c578845f0ac233da455c4f90a8a1ef4276422d80160a6c02e81c115e62e9c6928771102215c445985450b1a140c631419b8ae215141ba8977120e025419284f903361dc4408822c8f17061c3c5405d85360174282448f866e1b4425282e104ea4b1a02ed35100161cb42b8848f059e13e42a2872d1156163421e844716ee0cbc3be877100ba2c1a455c80f1022213c3b8832f12d22ce2247cb83164e0b3c62a88d119690a6e455854500160a6c23e923f110649fc35b81c10ae24e7c4a0848f0b1a20442a2898315ba0f9c61049838fe21dc423989ac92832bcc611848f1a090de635c93488537002c45581c1120e15c40dc897709f21514116872d06f230a440883e70e2e088e36b8333031a0d54170827524464bec155918103e20a6c0fc822286f313e41bc8d04920f1cb464648ab801626c445584f908fa49fc35b89a50ac2192491984d7120e248e5a18ab3110a2d62483c545024a0d3419789070efa1dc446648ab8c9248cc4d2856124fe045c36085710a8a162406283670a3222ac79f8f2b13660fac49189409157260c45549b38a8a3cfc79583eb0b1926c600585450e5a26c44d984f9039622dc09289b5869a0de414e49b3839632324d8c58909ae07624d4c43d135126be9b88cea818b031457180f71635248e4078811109e1dc449149a988963362491c9a90d92248a4d6d34915e126a65898d2f1881268e113805e93430b8497f42238446126a4b0c2e112c10a4618b81e9260a0bc414846219b2e0b8431090e522c517b636885ec87cf1fc43b884f90a8a118407a819724c60f9c2434987a69a31324bec4f9265d25065ef8d0515a9248e55b8d2f169923ce10f86a6916710f463c485197de208e3cc8c788d570ac411e4611a2f2184409bc6410c6a07e2018c70d05960b2430991728017002c35580310e6a29ba01fc4a9062200fa018c7350d56002c01889191046269c0fe410b8dde0d4c0c5833505c216dc13a929f133a248c8b7801f026e14cc965810b003a0aac113829a9073089c17c8563034e268c05f817c90471cd4018800b0d562bb40fe89190a921b0430f8571174231b427f85ad0f7b1dc4408851f0b191d266978c1c8e8707a43178f8e8d57002c355872d26a22a52355c1c1039600c400582010e5a4d445878b71123a30fc41192f68d4f07a411a46239a5e16b461c45f192fa2b12139c73504e5119e398873514f10dd639a872d1759002e018800b01c7030414440b18c461ef41ef400b801602c407181c58e6a28aa071c0b1001600c41a888b306624cd2058c00b0e6a1cc405888a926a229e2058c7350ae6002c018874301c624ec51b80b10c3e29cc018854506ea28545cb81e10d6e19bc30986a314da4fa44de83730b1a03bc0e2881086eb187c2a28d250ee220449f4858c81c71cb4071843d26a22a6a071d3510ae61cb4018835104021aac2a281cb0be216340c484b31126288c54d80951a4a0f646aa876f0eea1e9c314884f0fbe1f6c97b8dc50f6a24dc02b80e3015e) (ReplayFast.packedGroup 6 0x4cdc55143f985e60a9402b83f914de483c45843ff8c2a191435243f985e60fe43a48a4b0afe29c41ec866b10c610ec53643f985e60a9402b920f07fe483c1fc84638e5e29621fcd20f07f20b4c23d872f04ea07c40e6845b241e118c25b85130dae25cc1c78e06896f2a2455180b306e63fc421d8a9a88c709d40f883330c7207e425b82ef08c512de13a81f10c7207e447b804b0d260b348d7938f0e1a4a2c8a5446384ea118a23dc72f05aa29aa1fcc347039a483c39783f91445119621d886288c71b1c8a4922325f603a21fcc31b06b60fe43d643ff8e5e204a02bc2f3054a18b402b8a6f1162015c537834708b6073450c83ff07de2a321ffc41314be28ec0f6c319117d015e0e1845b00ae28dc515818903da29ec2a88633039a285469280950eea1de442687db07fe29c20f6c1c3145615fc0c4845b0ab6073450a828b1a4a29d43bc83ef14e245b4539405780ae07b43978a4686ef23441ce41ed80ae0734507845b0ab6104c1458a35148207b41f78a3e83db070c512857f0312118498687790bde28f2059cf7b22161a9202bc1cd03da1cbc1a381c31446224c51881870aa6349404a857f0ede1dd43bc884f0eee1f6c97b8dc5023e015c1f885250a46155c5518a9b0bde0f64059846108ca118c554850d09ce1b8c39486690cca10ac1bb43f1815e070c518857f1446154c0c3845b05162aa454d83d90a42118426184c1096e20a439485130cba10ac838918704d107b60e683470386156c209828b03da28344c58a2883db104c1a3845b031215fc0f685531a4a1de44c58a6114ca0f641f7852108c2298a1f7c51310e107b62098a1305aa28742098a130afe06241a3831908b60d4c0f4835b0f5a1ebc3a8884f0eee1f7c3c792f71b8a02bc50d83d908f6197439484c5098610c429083f107de07b223dc6a104d618a410e930487ff1adc1ec857d07fe252c1b8847b1052144c70348b18e5e2a52316c62d11621cbc53748b185e618b447988b1064e18cc10f872f039a08e450a490d87b2240e21d890291e71cbc52548b18e5e28da316c2f303860bcc3168a4714b228c40098a9a8c5b07343168a3b149e22c451648bfa61a0b5485c462d882618b45158a25141a289c5148347043e22f2316c4130c5a292c5198a11149220661a2898a8c5b104c3168a3500262982316c62d062e0d2416a835b0f5a1ebc42787710d922062458c013151518b651b8a151a4a1dbc42786c914e10fe642786c915350bce17984d70c590dde1bb83f88c5b0bcc54888b114862ab431985510396287c04a8d250eea1f6c54b83d90c5a0ff2458d35105e51d8e04a8e1d1a490bce1798a7715220a943b188bf148622c4533872f091e2ab2458c34705aa22c23b1c2a505e629dc3b188bf8d821cbc556476394ee1cbc556848f14ce290c53b8a2f05e62a441528345134e262c50f42f394aa0bcc556872f14ed18b621d8a8485e72a44152876314ee18b493f923f1192299c50f8a9f030e4c343b787790fbe2a5c54283d90cd615ec2f7843b08c210d41798aa48c5b0d0c2478a4314ce087c31688bd8aa602540ce88168ec70a9451787631486004c54b48b391aa0762458c8170c5b06e450f42a58c5a4d4415248518aa618c404a8d2523b622c2152c2a515561ccc53b42a583ae18b41528851148a29e454981cd1442104c53488ab868e262a428c73314de28dc31881cd142a154c69280950eea1f6c4588a70902b154c9db42a58c5a21441528a7914ae0d0c20992170d9e29a455082d5062e0d6c3d78771261a2052428c62d0676156c8678629004a1c8435b81cd04420a9453c8a21082601845348aa105aa432c13888bc854b0a943998a6e8ceb416c84583c31cc10a960e682a50c5918269d985c112190a962ad833b00c2433c39085d7071622ac2ad85c511e6156c2e2833b219e1c8445984491282033c15286750bfa21d442a42a58ab60cec2e288b300c2104c08b90cf10a20a943048875117e3c4a4a8ca1514e603e452d494192ae2bec37e81e50c122562479c59701b6034c33b88b311e617f42fd88550cc23b547fc83a9200523ce06f860910aa198476a901d07823fe2455c55b0b8a0cec03090cf0e42175c11092a3115622cc22488f3019e17d2428c8511ff60eac80548f392ae143437e81e511a318048c38269017e43ca459c73314d922ae06985f49147180444fd15704d121563998a4a90a33fc434486911ff217dc7fa462d90a22ab45488551155618b435384d71486215404a8d250eea1f6c4588a9690ab072c50f485183ae1a9a40ac1cd1441204e0e18a308e93070c51546a78d4e1cac3998a7a8d4f29e43978aae8c470b644598d2e87cb0f9457080f716110f9607980f518710f3e1e7805d07ca188639a81fc87cb07041f244ed8da2188425243e583960f9419883cf00ba13b4398806109ae2dbc5868cc5177e17c619791710b5913b602e800b0e62331a1f2c05d079e0f921f3c0ef039d0f963988950879f0f9c1f283cf24aa1cd49a893ae87cb0f3c1f39251079e06e41e783e70ad20cf439086b70e6a01741f2925526a230745ab8c6d069a13b21f2c735079e017400583e487cf1cd41e7805d039624621f2c1cb18dd0f3e39a805d07ca0f3c02e83e70382112c48c45cb8b961dba1f3c3e709f20f3c02e81c1183a17c43b984e115da03cc16c816100fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e645668235124e4fd408e412d80ae299c50f93f5012f17a454f404181be07740dc805705b6037c1a38b970d6e078437686130b5648cc2eb925503ba025c020833d0ad2096457d812d17322e3459a8bc1062e16e2096c347025a2f845a78013188504b618c86130cfa07a41ad8f8b1f0a3e547c687af025a266a12cc1831fda012c92e423597322e345668bc9068617a20b1c57f083104161a5825881bf037c0b18105059e323a0b1c0df020a323c0e880df020a323c9a68ce718ae0cc455580f71d063f449aa934d05c6072c9b540df820a037c0b181c11751058e06f81c1046a232c0b1423581be06fc06f81c1020a29dc61280df046a06e457a80f306ae030463d865f03d213b434684bb26ed1a360828c7b0cbe472c7c890c3218a01848bc82f9122113b608b888f09773c6c86181f6846b041453b8c2501be06e457a80f30cee21640f48f1b23963e420b1c0df020a31c40dc87f681bf04143b680df03a22ea208ec5531779037e06f876d0286074446584de81bf1db408288b10eda1e840e881050286137c1a9811d05ee26340b18a7d132e07d40fb91c9000a168486a80df18c9058e1a982f7131a32241728c2503d2050c26f81c715ea16ec641866526ee05dc0b192ab1f163d0c16584bb0dda43547c3411d85ca0d4c2bf834d0aca309491d8235109e06bc6e2811f015e0474995895d125218ec11f423585ca07a47c181c715ea0c7c3b7878d261a320c36791110d1a3e4c314863b051a08d40fc9377043a4d940f180bd09d922c60e88b5c8f431db40e887a091273f948e48f828edb1db408293511751223e9739376910f16b46928cc28edb4d443b648598cc24cca3b6cd030ed91e8608287a08edb1db40ec47a190b22fc23b6c105184a0c7c53b833d172e018435b8c8301ee0b640f482970f421db4438c93118c91fde3fb8af490b312c463d484d8022001497048158a361322334c66918e104163998347020a332c2b28bd510b206fc0dc8aab165221343d787710f1e1e742d68ce70d9e205467382db17aa315c079887090b31ccc0828ccb0aca4b543998105199621645ea8c5705aa071c5948347063216ec67390b9261921665038733020a332c2b292d50e662aac1a38bd50632315c16b835b0e662aac16b810519960cf464a80ef17aa1ebc3c7879d10b248ca438d17910b318a4148484d82424b5462b481584ea2682210ca7d247a10822ddc2e52656223a246c5650c76429438e8371091913b607f81e302f20f72082c73317aa16ec594835907c2137c08283470e22262c62b833709d904165ea8b291a4a1dbc4278b85068a194c676810525ee047c377899d1316315a2ddc7330b7606e45c245bb86b20f8426f8733068a0cf42b4818b17aa0c649198b9725aa018408486b718ae339c2dd80f7109a30541a9916f04e22052426c73317aa004c66d481585ae42dc0904813a2fe0b42020c33d0ad248e402047fb8906137c02b8883134a11f42a086b70ff6204c0c381bf11822de45b38b7316fe03e41b983d908c20fe48de48139182204a232c66b07b21192409c18710264c343b78773109e1fcc40a83d90d920fe46074815994a335c1b9846109e61212409cc0b19a632ac4868ce08ff7071c56b8b03162a10ec1ec87fb162a0f462bd83d0900b1fcc245448389be015c0e382e5026e123c241880518962e6404a88150eea1f6c62183f1186520160e382e5026e123c2418553037e1fa44028bc9261a1dbc5e083d907f223045e74805838e0b9409b848f1156120e5668b1d15ca07a416a8f83239629fc8eb8f0f1fba120c7f547ef87b20fe225cc1bf169d10d61ec8553030e03e423083f90f4a1dbc3f788530fc247843948435086e0fb425c84868ff706fc55c413785ca45e409b9308832f065c36444df89be31c43998cca8e93247c65e44df89be1c8a332c0ef01f217b461244df80ae06fc0e38665191e2d7457a87490ff6220c64185f5007e02bc26f8c248ff72bd43888ba90c620c9401282391f4a08740f48c25066e017a3fbc85118f51d2602b8665037e2d74647866997e2198c63d466580ae071c0df83470cca1ccc5c28b290cd2220c67385f5007e02bc62b84df89be3712334cbd51316315c13a88ba8ccb0d1c0e381050e662ca499d888319ce17a462b84a50c7a1b4417285ed02ee221a2f4c31b117d04161a3873317aa2ca460a821f12c622f4314810489d313a432885e9219d04162528c5681fb03f4082801c8c9f145425646398a224a7c36882e90ff6193a316cba9012a2bd2260d1e10fee256a0e4c66b016a07221fcc57524910fc62a583d908762012179c57507b210ec4e2405780ae075c17942a5843e263a02bc2f3054a015c1fc83f114de483c53d8551038628ac0e68a1508b60ffc1a6857f03120d4c01f8a5b14e20f64260865d0cda08f40fc827d05de29cc98680f90ede4fe43bb87a7023e1ca422f84c312ba1ad453a870110b1130601f8a5b06a6436447b80af0dd209f40d882ef0efa4cdc53943f1a41e22c439783f0896f155c255447b82ea09221f8d20f15360f642bd920f039a288c2a981c3146206241a3845b07fe0d4c01f8a6b08f619b411e81f904fa0bbc551930d0ede1de442787770f4e4bdc6e2845f08c2047c1f886b515522574380865088f700fc5358353044209ac47b80af0dd209f40d882ef0efa) (ReplayFast.packedGroup 6 0xf3c1a58b91122a48d40ee86470aca4fd418a8c1f15ba1c7446d8c210cd61adc953876f0ee61e4c3f99143254a02bc1448c228e931cb462d4745872e41c236ec183132e4e3a36dc72d186d1b2e3968a6a8d1b1cb457446698e5a2e72332c72d188d192615089148b97172c95345e981b64bca024c1bf0091011633580448b5b2bbc2208aea8adf23ec2b285e8893713c427b8c6080931cd402481c1093606e450a449b879e06e4465897680931cd40c385490092201c0e092d5094a1594314800b079e29bc2dc857114ea29cc93f8461146e0254538843d0db901260e0893b0c9215bc0e088fb079e11642ce83751d7a0d2c396866b0092110463441bb8d6e1992024c72d0a9201240dd8c8c809315240c684f90b1a203c40887770ee21ca42d693e303321b8c38b808f01de0d5417090fd0dae2c14383849b00920aba332c2e10e0d06ee0dd87e30e2d06ee2c2818d03761c541ed90f88c9307044bd425d83fe0972313c0a50c964eac46f45278666149a2f4d2d511f5040e09981028b730f3c233459d8666138e325845923fa167435282250c2619ea0ddc5850dae142c46b846903761c1409d90f509c515a64c48d248a831ba498a45278dae4802276c4ef0e11137e36b92d889771164052864b125a237a25cc345181106ce1a481b28907102c133446588b24dd221ad23d23921a72210c8931f0618344cb91c7271d10668a3842087e30c8c35c854d07e21184279922c830b1454172818487e31ae48ac436d883a44041c2889886cf006c3914235858e08d21a1c2f71df50b1e16389090ce90b1e1dd83c707923932156c06b21f601ea12cce611efe0ed472a4235a7ca397a109c50109f633820f6c047071d079e736909d04263f6a020cb3503d22d3a00dc0410542006a072c0e5226106769bf88d91dde05346f44195a5d6319206fc36d058d033636d82210c921d1423e89a50d96149c11e86270d3a1a840ca85fd019a09a2053c5ff003d006e00d8041014e1c442fa90b1017e063a053c01b04ea037c0a1804106761b4417085ed25f607c444184a5172e0ab408a863d002207e4383890f0599006e9a8801a81330014089401b814e026402080df0286006c2fa40a78132010406f8143014d026606f814300820674464923f08fa045c1b38099184a31c46418c6525ce14041b98f2b0e020b6478f4099833a010423e86b7247e232406f809915ca30ec6258c33255a03d40f6409980820674464836701be050c91f811708fa0b5c97382350082232491f80df25ce0b5c18b864908fa26942a085230d6e050c0ec83551a5e1dcc3cf829703ce092404c809d0196169c0db423596162c74581850106e63cac3808f1e83db14041b988050ee506760ce81ed191e2fc46128c7116ba06e457a855301be03cc0c3866106964f2c3b787770fbe31ec2bd83d9087e245c21887290f4e02bc25f8289191107b60ce80df068e07b43998ccb18ae2ca42a9892683db06e43998b84833b067406f834d0e66315c60a8cdb0d92213c3d68120833b19a464740df80820a8402b81d10082037c93f804101be1b044648057038e06fc460819d24d20d3411a8bf1184a2bd46388c8318f6322405a81ec846b010406f8057118249a436081bf033a08d461d8be11886119461942358082037c36088c900ae071c3fd8b0b17fa1d24661419d96ba2db43fd8b4e81bf0104150805703a2137a020c48f01be01040e8819d175209640ee93f502ba08d212cc04103a206745d4814309062ef20cec0df0082067412c815d17c2310c00984b884b301040e88c250286120c61d419d833a037c09b8040833b01040df819c83db19ac21a419d83da159406f86470e3a1adc91a82f505ee07743f4815d08b20c7c02081d1131a09646418b5d15ea2fc464486650a9e0d342bf821f03d211841a1819d011e107c63d83d7236604121a1c29718f61e6c3c9810484b30b9422c825905e30b544f941ed808207440e381ed190631c457a862d23c61dd43ed8c6507e231ea0f6c041038e07440a18483068e330c0f68b0a84b329f49b94239817a49820f0c325047104b68b892f6812f036c3514041a6a2025c5d48c2503d229dc16c831f01be01040968af501e605746388d250c5a154c3ba8773260e1e4427082f1047618a48bc88711905025e06f8041012e2e6452189a7159a061c079815d177a154c44d876f03b2030414481e1179e2f243f78bc082bb15943238459265623b438e40978632037c096809714ce2b9416d8347102e0d0c1ad4097825a037c04b82d701be0104096809702ba03040f0811725ce07a420c8efd14fa48f48a391c9132e3c4478c8e7d1e2e37a41fa83c5193507861a9917900c218d4320892905f207e4177891082bb04b40ec409780ae287c9fa8347012d04b606f89a70083010453b8c25025a2bd40798ba903d22fc416c821f063e037c3b18c710aca191c9fa871d19061adc8e6412d80822ea45f881b916ba04760098c7a8083037c020812d171a0d2c08e412d8082037c09682db01be057420c81e104b110662b2864708b24fd438e86a5022e4b9c37f8f0e82bb2f84572834702ba205c1a1c7af18761dc49fa85ad189509661a3812083c31ebc3ce878f03d207848bc862905224c14079821f15ad07863d884e10f5e1dc444392e7163a24c4581412d94aa0d2c096411d9486)) (q (ReplayFast.packedGroup 6 0x203c408884f0ee21b240e2424195a207a457441c5889a2b4a051c1cb01461c5c5cb86b7067a071c2dc846700c206e464a899f01de0d340e28735035107162a182408147072c39a87170146071c0e281dd079e292c5378a710a8a15bc3ad41c58e2e07741e781c70372071238fc6b91e911c5e0e381cb127613e42cf81b9116e0d3409286530efe1d2c1ee856d08820e5c40a829c8b5b11042cf419b8a8a066a2b7c43d079e29ba149ca7100ba31aa051c0a303960a4c26cc1c712750a6623084f105e60e5c393937a8527269c05181cb038e119a0d4c7311909028e39a80a302bf0f3c0e5811903ba1cb414c8c28823315bc04640a381461cb40af40a385020f3c05181430372072c259833d03ba0a845cb92330352267c22e86b70d9e1b3431d80ef0b360c7c08c913b06a607e410282cd05a20b4c138829312f9057e39a84f90372072c45b8125065e1dfc27082d902be01f463441f38b5a07ca222c3770889127626c849d16811b9e642891b184d0cde19b87628da732142788c8a8da30ccc119447988f21ed20d8c8411096213c3a781b11a3221e2126c905049919ce32588df06f20294763444589ee1112327c3532489186e27c878a8bdb15f443143efa7ea0fba232c54f25490b1e27782c68427140c10943798976119204ec54d06f1014e04e805288df1b9c23745b184da2f8214cc14305310f86140861a803b0a0400e410f8502043a16ec28105b901761f0805c879f050c1e7457391fa3e22294c1e9189d127626c85b0891f15cc294444d84da4c345f6444588821d12216c6d317e50cde226844518bd0c961928ba5261a2e42192cd25064a31b407c8c1c83e72b0422c846527e1041e08383870c9d06ae2d7870e81fb0ba419b871101fa17b20c8c1ab085a132200ac6ef002903f613a92a901fa06444d140cd893a07ca00ec61b003a0a641008467019a24ea14cc01d0502186c14c83cf066608848fe856e85330074140861b079e0ccc110835125b602949f58298803b00741e782810c36080424746098e6a29d22f4c23d04ea0b842db823f034614162058fb2803b232c140861b0402007449d42b18e6a1c5a00ec2b10a0a1cd4140861b003a08043f388eb01de4a0c45b810b0e2e241c9d0834d0f610ac615888fb0b83072c282c2810c360074100850485630a0430d83370da20ac4465871f172e18a41e785c1152629145108d55153117061e7873b14de28dc50a8d0d14e10ac619b8bb0826b05e420e4111a14a19c2054cfdf1c4e086c7ff401d8502186c00e8201022202a436083cf1275044600e82810c360ac4140861b040216e200ec2e1026a201c140861b038224ec1e780c10dae0d5c088801c8b3f1cd43d54135838204d41e7848f891e24ea09ac2810c36167c09a81b908b203042c482e10b820d5c339826b0cda1e8420081f900521a92155c27500be000415545c18daa1b1c11e859c826b1164060929f026a167404f866f01ba068c2f4459f9196070447d444f8e6a25da1eec73512f507ce53f849f055d040e9d986090b82167c227401d818209d408192e907ba0072088c55f070e04440f98805104e12bc2358910904f0e1c08892d725e91fd61d9907c8ce70c1c17c91630fea4b1c53f86728fdb149490c413b8dfa0aba09ac0c106ae4ae409d81350fda0f760bc83dc900b0c1c17c92fa8ff73a3415747f7a74645023fad2fb25f91aae66a80f5162d19ce33981b6809f0d5c0c682211ac60ccc355804e8fc700ec8a84325864a15240cc42b181820d5c0c682210666013c05282b11121014e110833300a50f7611383dc8c370b3c30d479d9a0e380a3b6c7c903b1186e30d879d089624ea30dc79d021e09b402487350eda186c1e7476d8b1207643b68349079e23ac07792830e2e4e843d8c6530efe13843be87f109961b8c259858912fa493c16986b70f431464384476d8eda0f3a3cec8fb00921624681479b8e5a2aa239bc97f0e6e1fd23c7c72d15351e362b986c90882254a26cc66b09b1043e167810e8b3b1a8435185478c26068a26cc66116e9043e02484d9021e151c39a8b5b18de15cc48383fb866e1b4493f9251100e1c7c5d38af3190218a41fd8c628a8f043c450800a821f043c39a88cb120d137e2208c62821f1e3426c826d0e6a043c941854712f616744bb86c91d7a1df43b8819901de137c38b92a70e5a228453d410f8e6a043c94187170f1e13f4396928318d11e3e941810f12f61b24427880f274215cc2c684410f551e3626c80490edb4a0c45b461b8b12186a26cc88111f615bc26c800a8ec731f42208c668da71b2463e461b8fce0762252c5490a862c7a136c26d05ba1cd40e88bda85bb0b740e8826c85bb1cb4252861b24fe0b72252c4a5100e186a252c0490eda1d8c252861b8e6a2fd2252c573066e1b4439084a50aca18a4369873517da2b4c5f483fb17cd0b7639a82dc87f7025422383fa89b31444368833705d209d441386ef09b24bec155861b0e151db60e3826c8ec71cd459d426d8eda09b43968be484db09b43b6876327e61cc45f1426d8ec60d643b68a49009209b45ee476d859e1db439a8a4a8edb0f3c465873512e9189e22c862689030c942404049837e070402487638e6a2f6c52583cf119625d2324ca6900ba30f2024c1c100921cd404681bf0382012439a8a5b079e1924024873514b6) (ReplayFast.packedGroup 6 0x1e8c3718271051204f41aa80af04ba0b42083c05d01fa03fc2dc932b08ce043c0dc833d172e267c030859b0352150c27f8107040a0d4c37586c3069a04dc08f86f305a21c0418384e904cd04de19b829c820f1cc415840ff80ba03f409b81c703de043c0df899f02be03fc39881ac81ff4cac367917900c21b6408382f705ea0be407f827b08de24420d6c05d038e07bc2b88281066e12120afc731085a1df43b8930d0b7606a209bc05d01fa057c44181c703de07f414082730ae204da0afc05d038e07bc0fe80fd08ba06fc4cf857103120576692877110221dd43ed8779012a1514139858d0e6231f40ae8d5506c606a20aec1dd18f904de3988484821f0174024888081fb23ec02ec73501fa01240af810f026e057402e86c102ba06b430f880b18422b7460e8b910ae207cc60d41ad8ae2308c1fd8c6e826f043c14181ad0039043e07e8049021e057402e88c101fa043c0af80490ae22bcc0c3815d18de1b045d38095026e32048f187750ef21f6c63c844d03bb11e42f7410f835a01240878906835b0124460890682bf03f402481dd035a057c26c41dd82ba071c02ec00b00b906b60248907038e043e00583dd050212ec1ba85ad0e8903f639a80fd035a002c2c4810f12ea07741eb410f81fa06b40058589064a043c1ebd23510fa076417b86ef027a4a141a1870112dd043e192844f035a24ec024810f050611cc3b984e101fa002c25d837501e61d1416c858b02c201f42cf43258092043c07e81ad001612ec0ee8375037222dc00983dc83e713f40f941ad914203f6024810f01fa11641bc84bb0e6a01246118ba718f207a426f8f8881fb1cd40248bef18de03f44118b5a81fb01241e781bf0c11017653a805d18dd028e9a8847c80931cc419280fd03820d443ff81d10092028c0d683e10c9211f41508446835b028c02480fd038207440d6934d11521cdc22588ac835b12940d69351115222b4148c34d27ed06b69a8873681fb1cc402488fb014606b407e801d0b72119c24682a108e603cc22e87750ee61e443cf83d722f218a41f182d705210f8e02480fd014606b400e848d08ce15b422243d78e6a028c02480fd003a045c0d6848d08ce11cc3b7884f11f616e4150845d0ada13e468280f30aca15240c3832503520cbc2308b5f0f4e03041eb8c7d083210940f48eb881fb012447d832507c603f4246c735184d0f8e02488fb07c616ec39a804907c623ec44191790c52117405181ad03fa355463e43e3814601240d681bf133e1cd447d834d05ca0f8a242c6e718cd06b639a8af683230ca4092818708c203d495393f90ede213c3fc83f9032206b2226c5490ad1111e534898716a217c45cd43e18e622b9a192c32526a2111c1f08049089a11f63988748889b012405187370a92111c4548999064a22d40e088ac889713e409285490c45111e0e883258e621cd419283e10092028c2b68a79184e2bdc222c4f9066e3412192c7350e620c921f1c549030e15b425981a90da61184986848f110a03e43b787730ee2047c35b87a70fe62044243858d08720f8c31085652656123439081f9087b0bdc9ef432580922fcc0518af7064a31f40df8b5f0f321b24310877d0b7604643b8930d03510c9602488fa85632fcc63e878d18cd0a4e19684e2809301240e885c100924d4402484d700920744051856d056211641e7829303360bcc49b84f703e50ac61928549056201240e0843d0e5a2d4c623861b088230da21ec54909f215b46978d050ede213c396832f16ee11045b5432581460ac41e7837904823e243968b1908822c1a158c04903a2028c0cd82f30f1e1b2c15881e906f20b72179c72d148d0b763c78f89088224da158c6cb052610f43968a4703d235547c48629098d0a66200893885271cb454a42418e5a09020cdc72d144501260cd844b0e6a01220e2c6130d4501260e280a3033601249fa83cf142a29bc4648a3722f218a46aa829284db254439d897883e715244ca41c5809204dc0cd4049833607142b286470e3a0a8422c80a302ba4cac0fb81f30d6e236c24d829908c2211460d826d0092307c3c68922853330845d28c6118ee11049f841f383e62b720e2c0a311b6066c2b6849b038a0a64360847d0d6e147c2c6880f10221f7c3b887f1119a113416e8c770cd60ac216ec461261a12141b98c1c856331dc1798c6c8533126c2b687bd0649071624d80a311b615b45768af115d6111c2c6880f0fbe1fe414c8aee8337066c00e81c505071cd448a41c58ada028c227819b127613e468281c50b3d066e39a844503360a0c93a852714fd066e15884f10b3e11140cd84590146113c0df88b70a9212cc1ee878d072e110416e83771ff511160cd891509760dd42cf8745038b11041ee419b8146113c0df88b70a9215b448c819b120a0ac427884451a4a0dd42cf84470b1a0f7401f81c4888b1dc440880a3089e15242b684f10e9d066e3ad80a3089e06fc45b89150ebe0ac428a87630a9215b40cd822107ba10f42c6880f0fbe1114069859f05e619741a9826a888b0f7425984450b3d066e4ba819b07b91d7e2a481870ada13c4230930d01f21dbc3b987710fe62044243875f0b191d8e051844f0a9215b41ba8d250ee220443a7875b89ee167a3a7c58d088e167a3a2c45906f24fc239dc0f301ee2bc238bc1a30d4115be0d19182838b))) (q (q (ReplayFast.packedGroup 6 0x74c53482ff15ce0bcc61383450af20494329877d0efe1dc43a586091736349461e84570b3231142968c350e5e0e5c27d8c5b09921b3c28d848123251826441872f18b5002e00592e6832b002c0ca45f18016216200dc00b0035015e00580568b8b002c3164129801604a2078c00b01e117060058fd08b77002c74145b980161fa22d6c00b145d167e0058a428b37002c5c6458d801629522c5c00b182d16260058cf28aeb002c666457180162caa2b6c00b1979114e00584528ad3002c5bc456580162a7a2aec00b190515260058ce88a8b002c5e745438016335a294c00b1961149e0058b7e8a3f002c591450b80163222281c00b19d913fe0058cee89fb002c5b344f980162ae227bc00b16d913c60058b4e89cb002c5ae44e380162e1226fc00b14ed13660058c90899b002c63844c780163192260c00b129912960058b988937002c61d448f8016299a246c00b189512160058c5088fb002c61244798016315a239c00b18b111be0058aaa88cf002c50f445d80162ab2227c00b150911360058bd68897002c59a444780162f02222c00b177911060058ba88867002c5ea442d80162b32212c00b15e910660058b028817002c57243fb801633721f8c00b19b50fa60058c7a87c7002c5fe43e1801630521eec00b18090f5e0058bf0879f002c665437580162ca21b3c00b19cd0d8e0058a96867b002c5b943378016310a192c00b170d0c7e0058cb88627002c61942ff8016073462b42f38016075c62b42dd8e663182158c4f511190a5e7948f3907563cc20d2ce1f1975028e3148645004a028a087c00b1922043c0d2850d191906960058c91052e31a40d2800b192215e4087851714f604943fe800b09de324426484610a26321a087c00b05062d84648834d021e323463f857518d20e5c0e681d315f229ec32982b1024a1dfc3a581f309921334643851b0dc64fdc4b08c28856331a427784fb191a043e0058c910b0231a40e681d315f229ec08782b1190e140407a82dd18ea0dcc795930105e6445407484e52356139a179cc69190e31d41b98501007201f472542dd801622bc64842c78ab22272158c00b19221d740058c91021e09dc2348557039a2be40e18b610b02115c22d80d901a631d463f8c930cc621445fa8bad04424fac8cb824903fa177c86c887f04c9043e0058c91039a2be42c0810f190e155c234828b19260ac422b80d918ea43dc63f8851175a4fac8cb82488563002c0878c870eba3242087c00b18d232442c081d314f614040878599001611dc2698c691922074c53d850101b21afc9c0824917590a7611e840b04d50a0e00581c31921043e0058c910ab2155c8ae83710aba2be463a838d2316442c7bd803d04922eb4087809508b63ad46ee83cb0505043e0058c910aba2be42ac8c75175a043c04a8eb6852f070c5b04283a0b2462c759427396c21cac5af425d991a1cac64542478e261c5400f4241863642e495642358ab617120fec2f515f907ce2ba846109e60e5c264411d801607bc00d8c910e56002c0f78af5191206fc647811d0016006c648855503e503fe23086b901f2061c27780ff098107ce0058bf116ba31ec25d8c7107b2240c632411d83de06fc0058b5d17e204745d441ef801606a433e81d306cd06a600581d3003606a43978cf3199a0b940eec00b0036316425d837905e22f5a0d4c00b03a6006c3978c590016006c0df8b8719de337416a82e5197206a41cb8c1706ee3f7a0d6c6cf23a245e20d4c5790d920f641cb843b016a10ca0cdc00b2679057e00592c882bb08d4163815d0cea0efc831415d87964ee209ec00b26ce2ea2020c00b008104de159889e82331ba4477410f99262eb43188c7481ff002c2a6846109de1c7c63283e907e10236330866b19bd0116022808c81fb068c00f86150d3d038e05286bc804300843e240bb8e662dea05bcafb0599028e1108353017608f411083530176431c1028313050e091a046cbf30cbe2faa02ec221065a43349f5863e805745c4436401d819e02da005c00b00ba00ac046801d014501262089008805700ac9a8805c8057002c024805d03961cdc2a4808d11521bbc1a782e3269e0bdc165811f0c46140c35d400b80ba074400e804900164fcc01586db01c6110433240e380ba01240e8800b27e6007401586cb01c6140c36d40e3809201740e8800b08b200741bc8f8927e612ec01586690d96072c34690090a16045c07180f51e25038e3968528805701740e8801d0092002c1bc84bb27e6116407185490dde0d3c171934f05ee0b2c08f80fd05b200ac31140fd85e607a416e40e380ba074400e804900160de425d93f308b2072c0cd824105b23e242c582e31f36142c08b8eff0e5a03dc590404980ba012407187e506624d34046801d01fe03f41e781cb0aca206c062872108e61adc3b9879f05422184083c31f03d20b6414b40ff8e62314a07ec731154d038e02e804903a2038c9f9934d079e15c417f8a9d151e29940e58a1d130a2a0a071c04900ba07443cd83cf003a12ec07e80e305c60de45da40fd8e5a2f4a071c72d18a902360e8805d8e6a017407e80e3011a49440f78187021e04642dc863908ba07f42b8815c81c703fc2c4810703b203f4087805d01fe16e4233810703de11cc398876f030e0a8422e80e30f261ddc2b8831f17e60d2c022821f0e52) (ReplayFast.packedGroup 6 0x1adc078847309e2102c2aa877b25ed03c600d80f108ce11742d685550afe0d340d8932281e31efc078426380ae03c43df812c80b70d4c0e5820103a214dc1af81c103ae0bdc19882cb023e016c02b875f01e2098c096c4f10816126c0968d2484c72ed402b40f1889a10b422584a521d60d34244405b86a60d7c17b82c9040a14dc10087430cda216c0e881d706a60d7c17b82cb05920814100873f0e8a14dc13187430cda0de43b181cb022e116417e82fb24f2016c38686930c2a03c420e80d50656252422740f1a24a19e404f80dc80b7045c22c867d0dfa146426a84d10d4a018c4b2824302f2016c7f28fdf01e23b3a02dc3ed042e3b5c7ff8ff500b63a7a1f6cf85046e3a241f68f8c8ec71c2442e84d10a3109fe098827f02811d0e1af833103ae07443a1875fa3ae47243834743a1c61d0c2198bb50eb711cc39582f28e87123c22e859f0e8611ba3acc4e708dd1d3e239862f05e510ce226872b08651d267f38f8f042e406a3a2c35324111cfe12f91ae88a70d4c40942eb8b161b243c0884f0f2a1eb499082eb02090fb61f6873f0f76114a39dc74510bd09b6136873b15b91d1613b8047215119d617980f30ce91cde39b8f271e6a0f0479947378e6e3cf41d48f2c8e6f0ed41d58f2a8e6b1cd439b9097074e41b239bc3b10756418239ad07b20ae0ef48444731a10e41e41de90548e5b1cb47b790330296395a396c72d1eba053471c472d829e055c6ff471f868e0d2c1eb47178c261854123471381ea1232326c64d0eb11bce0af8440890312042b842d585aa123a375c5810a1a229a120c34706360b6c25c82410676154c493841300c22d2a373c2db048115e66318aeb0af204949fc46db9ebe38ec0a6903c8db31ccc17946d386062c5a365c65f076239aa32fc2590ace0f1c1d78e588acf0f2c1e487f484b309647bf83cd076e41ca181c56706360d6c3d687af109e1dc49568b7b181a1b2466a42c18122452a0f2c65f03ca0c0c16046c19eea3dc41d38f688d7b40ac82083ed1d551aee267938c8d1b1cbc5c446638cc6317a32fc1e50cbe0efc1d38e588cbf39341d99050879f02d48fd81b28043008400f430d861a1f020f9c3cf035a075c63941ad835a0f3c35e8b6f0d821aec02b83cf0a1a144c6638cc5118e4f420d6c3cf0d96327465f857b068e1aec02b81f3198e06b466285010d1a2c3407a92ad0ede1dcc42784e10d9206bc5ff811f0dde267432f82f28d1b07341e741ad997e0f3c0f98cc708d2155c0d6868c83e732742bd86bb00ae0f3c09293d1072e13ec3bf872f0e96333c0f984c90ab6331422f81ac8d97070c5b746c1839a2c3235ec1c3079d1aee0e983ce8d630c6c445468d8e5e333a33ac2f301ee2c7a334c01b0b1117260ba896689cf1cac22e43458e5e11021a0c1c1003619f4391432b865632dc715432b8b920f0c1db8fee85cf1ac41738ffd079a3ffa173c3b70772404a0eac1c300360c7c39c81c1098d073e7bd88ce80a311841ec80508323006c22641238246139c59b412383222f4421981890af219a421681cf17560d140ea8a45024a4f44091877d05e61dc420992ad17b22f2c2aa93f90aae1b5c07784ab08be14b43d2859908ae2efc1ec8bc283ab074c21941cf8866073c0ea8a44839f10cc334812305e60cac17381cf06820d7a0e7c4330cd2048c179841317b22f44092842d0af24fe417f80ef039e2f2a332c4f50cc906465e8843309de145c2898a451796139c59b8191085a19a60e68432832315e421981930a9e048c179841317b206445e144e7838610ca091c42d024613bc286851317a22f2c092854f0c45048e216812317964c343b7884f09ce0cbc5e844e7a61a1dbc2c08669023e1bbc273845f0cea2f6435c868c8ceb1604986876f0cd2047c37784e708be19448c286750d6e1a364228501176d19d638289451f5519a642792f6824710b4079812317a20d342bf866927f221ec5ec4669823e1bbc3f54123824a15e421680f3069a0cbc9fc877f17b213849a68bab024613ec5db4661865e2eca32fc2d9105d194e22d8baa885b0a2c55881c308590a2e216828b03a6283a308c57f069a4a5c0d7428b8516194c560428b85161ccc567428b8516194c560842d0a1a144c5658ac315922b1c092865f27a10a2e3298ac105162b2430886608517050c3348653158210b4145855b0cc119a63298ac1141e10b456584f50cc2104c55f866585ae03dc48046618e5e2b4232fd10f03e5194e0eb842c8c9319243ce815702aa379a324cdfb1ec2054c7784111a1c60442322cac50c5e2c3a31fc925166618bc5b8436186c22dba31ccacf13222c32185c30b00020aa207fc51501fe1572316c4590e2d04d60d181348c43174c2ec86a487e342ac1f8461f838e047230dc2f725211826052841d09a65022290c72f0ae90fc644d857487c30f8436483f08a3715d42a48373063d1206397842488f30f5c36483e880a3152c02842f388f20bcc0e18b5085ff15e4092887285e70bfc57382f3184e0d1423c81d314d2120428d8c530ca61df43b892ad0a26313228dc4790a1a120623c81d314d20bcc61382ff15ce06242408c4d0a9e4ab43b78779109e4f4462985810afe4bdc08f86ef09ce194422f85990a42115c8fa8c3c890311e42408c530eba115c23484790aae0bcc613872f035a316a240c4790aae)) (q (ReplayFast.packedGroup 6 0x9ba179c31703ae01c41b341d5882601c41794021882601c4179802100e210d40ea4021828649542f2841322f21b3c2898317086a318c0308b55069a4fdc2a98c5d08ae4cac31d839b03f200841a185fd0e0910d62f280710e66070c1ff8b6885e70bcc3998c1a87ff1ccc39783ff005601c418f43ff839a0c5c399872f07fe0c6c16d8435097232d221ad221241e104c65982f30833199465643ff85b61ccc1ff8319097232d40388cb287ff2edc0388bb887df13d407a92b5254d0f863f7876e86cb155c289827f0ea907560ea8c6684ff14948dc42518b022252051c55b0e22077c0ae81030b220e742d585a90145077e1c58f7b06c9028e879800f002211d2038c2510c8218d40fc801b0ab60b040e983e10146184c37e870303be1c8413e82f505920b2c038827e8147006c22d80a30d450a5e25e8296816f0d0c05b43e184a2006c22d855b014616642968667038a077a160c1c30035094600d80a30d3a1a842ad8251219e1bfc37e86f505ee0bd417c92810061028e051801a81f30b6c16c847c8017002c233848f01f21592005c00b0e26102a051c0a307c2156c20c864107fe135432381d300ae07340eb85990b061bac907841307de46c41c5811709a20b04191865a85831cdc7778317058210d2268c09107450b0616084d1024a1df463188b91951135620983ff0146074c0e683ef07c21bac8d8818f0cb6045c20c920f247a3c5c77e82191bd110661f083ff0d490f86349825107c21bfc051855b219e0bd417b86f50061028e05186930dfa0942051c5130a2e13bc1ff86eb241e104c2ad841910fa2e5c128802d0e42015c08b86410c6a0c5491e91b101460c5c32d81c309aa10d408f855303f20664383877305a64b4226ac51700ae144c277920f0826070c21a855303321dbc3b9884f09c2134477c8eed0432056a268c2c1024a1984631881918610b065a28b5511562cc2051c513083221f41288f7b0a2e0ffc37581e503860b0428b8513083221f41288f7b07fe070c209920f247a08dc31a8641172e045c02b86eb127a12f406280a3024a07e439a84c50e620a3c5a3843b169112f625e8f35074e3cb225ec3b10979028e0518f751ece0eac7b644bd877a3c9a237c3f507e63ca221acc5d192e30ac5b18665193110661ff86c30d9a1c04907841312da169436e43ff88b6006a191c3230c0a179a1f6c62511e10f9e128801a87c31b3447443758c261bb433782050c150d9e6338b9f18be214462e431788320c5c0e98a16862f10641ba8367156a0d340a183e1160e10642098adf062e0b5c09084b90f5a2c0442786eb0bca143497b80db022e047c0ce43e188321cbc1bac1d715d50d9e0e1841886cb1b34128435f871e38441c643518e5e0c7a19ec67f06631a44347901a86470e542f383a9076a3fd2138c55503d203cc43693070ee609c43cf82cb020e047c35b84ed0c450c8698690c101850c7619b81e9088d0afe03791168573074c02b42958b8a1332148cf8f0e323e4a142c31d064e1102131c26308fa0c6c2054263862e0c8421242598442034c06c88a503fa0992117c3ff047a23da015c01b00560704391402b845e19a400d82f309c61c8c02d81d103960f84237802b06e908be00d87230cd207440e0846f0396138c1ba822f0efa1dc43e690ab07ce0d9a117c32f25ee0d94281422b8af60fa20d8c8a32351063e12c865f0ace1b2c72b40bda1de43c2051c6c1077a0ec47b2405b83ae00ba020c2470f0d00be02d86e30402028c0e581c10dd21bb437781d109ae00bc278848f090a12942bf834d024a0cbc0968783258a18b2017c0a300b61bbc376934f05f21d1486a82e309ae07440e581c1017a00bc100818f0456112c02085ad067a149c07981b11f320e5c27e422b8afe1bbc371822b00ae167c1bc89f284570d342aa80f310da4fdc3b785450a86213c3bb81b103d23714394842f1f31063e17184d70dde1b8c27c842d08ce147c2bf834d03d20494197878310ae1ca432e851d086a0b147a240a3839600bc00d805b04021bbc0e881c10eb21cac1ba84e305e6028c28140bd840207440e0805d05a6072c017805b0dc61ba437686ef0afe02f42478485024a0cbc1a6878310ae1ca4395865d0a6e1704252862d025902f62bf835105a6072c0e085b903a20b64233835f069a155419181d1065a167c05e88530ee2210c1cc90ab051a0a14117871a817b0d3402b87290e561974316846e81471554148405d89e20b642d6402f8036072c2b8820108e6016c0e8845d01e60b640c7802f00ba113417181b080bb016c1a8832d0442170c86380cb017a17fc866892f00ba028c8d1402f8002080c15c802f036211341968221057d06c6115936e831f080400d847303a2117416c805b03620ae40c78bb50899063e02d82b904060cb4110818f1aea0afa0d8c01b036211341968221097906c6100801b08e6072c2b881d108ba03cc11582e3036103c62ad801a80b70b8c10081d70036016c3ad805b03ae006c0e881c1040203c429b875906a6098c2c485bb09c617042aa886d260e1dbc138884f0596047c97b426381e61cac0d8c44d05b24dbc5da40f180b6075c0e583750396075c00d872b0ae1016e0eb801b03a2070402d864f040a080c1a981cb040214dc1af843505ee0c5417c82cb052a047c06980cf0d4218a4131862d04fe) (q (ReplayFast.packedGroup 6 0x3cdc77a814d1be108d6078801b06764cec44192170542433c0e1823527a6105c1c9829d254508d600d833b01e208d457d92170dfe09040aec15d0041090600d86eb241e07344418413242e074c08b833b01e208d457d86ff052a461c06785f50cee09047898f171e163aec4158f1a8483006c20981d3067603c411a8afb03ae433c12d81c3242e1bfc15080570dd6220c0e6920f0cea063c1f280c512be083427a8241087e2c4214ac323004108d600d8413110607340e981170542015c078833b219e1bac90b933b046a483c14a86f50dfa17f44a4825b01aa46bc1224295839a0a549e9841707264a8c0e1829d800e001490e80dc852b0a548c38993271d0a560a18117052a008214bc44900410a5614b83e50cea112449e428b828e053c0a58df284e30fcc7ce426d9cbe053c7004001800243dc269840321f1098e00a88a080bb19f400d805d0e4508fe1dc8020836f06dc145423b89f600820f2c397004106de1a4848880bb19f41a0801b03a2139c02d934f059e0b8c19684330cee17c47f482d900ba16c447a8336831f050c136416181e603d45ca40c19c723d740a28f2080fb29fc9c3404f81820a240df81c3068200ac027845900ae0ddc01080d901b606e40e0801b090201f40b0800d0e5e142c1f482951bb5003626c844d0aea0d1c006416183860d04015804f004206fc22c80570036070403e81b909020ddc06c80db01820d5c0c690d90952096434b869501f2092487b8103104213bc28c82b70e0206dc2968523095e03bc0b087690ee20fc4855810e82670b849c3411b80120044042404f81820d5c09981b7031e070c1a0802b03ca013c08d42138daa1b1c14e415f85c214cc157411b8a5a057c06e866d05c214cc94c827511ba257411f861511ce1a9408d918f055d07960e18341005603040c780dd06ae04cc0db852d037206fc0e0801b03ca043c285842509be11f443687730fe602742ae8271045e265c09e801c83cb0d5c06081c3068200ac0e081bf037204cc0db8263031e0374296872f00f2006c239845d09fe15c416b82b10a9209c4117899713ca11320c7c1b9037e07040e1801b011e063c0f28213056a08ec23983470d610ad600d848084771cbc109c3570182070c1a081c1037e06e409981b70ad603540c782130036023c01581e50a6214b40c6810f0a16109423e83990eea1dcc3c8879f0fe602742ae823b045e09c636281188477109423e80f30036043c131808f067e451c1a2813d056a041c10e86b70476384c11bc07d0041084e00d808f005607840f284810426043c1f4847d0aaa0e643b7877712ba08bc8a38345027a09c47c48ec3260e1b8c21582ed0e51084e01581e100361cbc0ee857512ba0d1c40b822f03210796189845c83c303e416a84de831f03541ab80c1026606dc29681c3068200ac027815f0cda0b8494c8f01230e07e430a862103a9057e13586a3060e0be43098615053a1b1c8a486f90fed04d60c780208267084c8e281c3068200ac1ba80c105ba169c3f18021057a04cc09c81b9037e070400d835705e61a1c41d866d043a08842d7848105760bbc1bd801f0c2a0e242f1870503ca04d411b8629231e015c09e829702be03cc0f0849a857707e415d861503050bce15e82b7058a0bbc42d85a305390b760e18341005603041ab8239044e19b43378265056e0b1442d42838c420e42109c1330272070c8e28021037206fc060821301ba45940bc82dd23160bca109c1c3004206e40df81c100f207ac16e800b04c6006c240831708e60a0c22e854905ae084c4464317823e0c4c07c821312150c4e39784de85e7002c20242dd86ae03041a0802b04ea0b7417c869b04ca19b41708533055e1f8c1628139031a21dc38342dd86ae06348b782e10a66488a15cc6bd1d4a0fac75341d583ca00820d7c103004106961b98020805f211c07b879f020d008601781a503aa2d5426381af057231a42098021119a1dbc42792f7023e0b74536832f05e6318c22b86ef0a1a094216ec1a5005e074c2634021834a00bc263802103a629b215cc02f034a07545aa834d0afe131c0d783170e56319c22d81d3057229b463186ef0a1a09443ae811f10e6318215cc4b3035e0c5c2aa81a5005e131c22d81d314da15e49fb82ff01de306c1b28c6083ab069401781c3098d00be0eb81d1089e0b3c18981af062e006c18f886d0ede213c2aa834f05c60704017934f09fa2cf417b93f725ee4bbc29441af839606940e684c6835b11a48cb41a58e66069403881d5035a15fc0ea82b90b020b740d2845b068e1cbc3ae8a890a1a32bc2cc81cd062e42bc953876f109e06bc08f894685730b7415c872f07fe2a2215cc1d5035b070c3978b6a834b0ae40ea81a508ae06b20d2c1d506b2069416e86eb0826070c5438cb3186a2da4010841885bb074c0ea42b986b21ccc0d241d580360d420d6c2b900e20d6401081d5039a1ccc0e182dd035a2da43328cb2835b0d642c081d300ae00842868071062e1ccc0e182dd030e2da40d692ad0afe1dbc3bc8ca7109e17bc97b845f023e489216ec07105ba32b2179c1c305e6075c63042f380e20bcc0eb8c6718ba2d543318be685e7104c17981d718350bce18b854f0ab64c343b78773109e1fcc17992170e4a0cec11a880103ae1adc5aa93491b8a4bdc63180af023e1bb4102850d09d2) (ReplayFast.packedGroup 6 0x7dc0eb82910db2015c15080710e660a345224291946e296c146c1e90005097639783fa82b303bc0ac41db8b0214349f341a1826a075428983908303180c351414d90620bd486c40fb9dce0eec76d40939cba0e247334035806e00ec30d401d81264fbc049801d000603ec0a685fb21e200148b38e250b9a00d48ab8e151f6a37e471781db0df238d40c086ff1c65060623f85f30d52196441987b9105a1f3c8ca8382829b17ec878800522ce455c1df820b1f8903ee04980fb1f6a1be423486510fd61bfc25584a7057a116419540fb803a024c09485d30b6a03ec1d98cfd03020534021841507420e441c78469081214fc26d85850eba3ed416982bd0d4246ec37f9179252a0fec1928343269e114c175810e83034fbc04940fb81f6024a0a6c129029a1d742c0837d2215053615e80dd23761a8207dc3a10701007604985fb01f604a43e5801c825304a41d983171c4904a671483bf1fe103ee2fd876481db02243b0409381260ebc02a83931c4a174c37c8e3501da1c9c718409380aa389c37c9007077e3fbc2e980ed0e4e400a02ac0551c520ebc7fd4055874e0ecc713401d85660372001c0031f16007470580551e8605340498f9502523e1c03a8f8322ae0d72049c0751f06007470580031f16083c7bc83af28223e1a03ac01d1c16000c7c583751f1a1be40018f95003a382c7c583751f1a0efc7c285d307663e2407687271f21015602a8f8d003a382c0018f8b075e3ed47c34055803a382c00183751f1500760018f8b003a3e1c1d38054804f160487c401d80aa000c7c5836708463e32001c0031f1a00740498f85004e3e241d483731f0e382c28a851109d5009e00e80031f1a009c7c3823f00e9009e6af80931f0a009c201840d0342133c8c38003241605fc00e4093803a000c7c683bd00e9009e00e802700eb05fc7054027803a000c7c6823f077a3e1c7c280270a22234a013c515003b0074001920b00063e3400e8e0b047e455c7c3401d80063e3406d8f89076a0ea47c291c11f0d000e03a8f870006382c04980271f120e247c283610a120072049c0031c16036c04940e188b2015a049c7030006382c03a8f871f120e247c2914f1f26448477e80931f060abc146817f091d024e0018e0b00ea3e1c3818f83004e3e241c48f8522421d9c77e81471e85015606d8f88804f000c06d8e0a800701d47c3839b1f0a448477e800302a21c0c7c140038dfa000c12e833b1f1201d47c3839b1f0a015c207801b05221172001c33b1f1201d47c3839b1f0a44ac001840f04923e3c890818104ba1bf47c18efd1f260abc14684a5003611643a7400380ea3e1c19d8f8907363e148908efd02d63d0c07081811f060974013912b1d120154885878908ee126424893931f26071c14684c10816126c07d80930005097612e833b80ea0eac7c3419f833e4c0203ac0750846382c19d8f89076e3e142e9850d0a2643fc20cc00507210cee2cb807484bb165c7c44075a2fa1c0c37b8f95057a1c9c7c882cd00ea1cf2122c6fd0fed08867a78f5b04a63afa029c25d0e660cea00cc27506664fac11080531d8e0d4c00c82448827238c87844058c42430a1ffce6107e6377a082c21f03661e5c08243cf8f021e0c3c2874d10ae0f3c39443fd9bb2085c6ef40a78e1e1c3405386a287d70c5c71e40bb8ad20fac05d83fd16b201c43978b7c87fb075c2b443eb83ae2d621f0c72f0ab909563bb879304aa1e8a14dc441099a0a6c1eb43d5812a18cc1fe43d383fa43621e7c3d9129612fc21b43cd81720f3425b40a78d5a029a1e6c5ff01910c06180931d03f9016630c8058879700f41af40d78aae035a1e4c3a9072e417a1e3c57327020e9c31543c592be08341b383171fe90f0e7e58fc707263f12010c3d300410f061ea8020877f0f0c01043bd878a00821ddc3c100410ee62218020876f0efc01043b5877a00821d9c3c900410ec62798020875f0edc01043ad876a00821d5c3b300410ea61d88020874f0ebc010439b875a00821cbc3ab00410e4e1d4802087130e9c0104375879a00821b9c3cb00410d9e1e38020854b061c15241c98afa0722099c275026505b60b684d086b315f41e742938ca61102071c0e30525063e0c78950839f462c0e741ef86b207ba1b2c0db00390c2e17e830a86c3174c89243578826006a0e4c34b03910d460c3898e8163022c05843459e7611bc740433b8e5e33c2196c72f18250cae2e981ec8133004404c432382364c2a18fc09122890b9e010832b22160b9a18bc3bb00410c3624782f10b3d0bce09f80bf0406114a177c43b00410bb613686da85bb4554234894e85ab140401042bd80ba00aa15dc63f06c10a8e21284d9099a0fa4285855d21760f841cc429d89b213941cc917108f10a2e19c824a846b0a7414586488207051c6fc4089846a036c04440a384f609a2044c01b046a165c19d80610112006c11a8457039a074c02b8413022e2522044c0f106761c8400d82350b2203c400d82350676115c0518711061a040c29f90cf0c7a02241ef8245000e0a8a081c23501b24faa051c23500360aec22b81d300ae14e401081cd1106104c0ef86ff22a6028c08184dd03390aee00d859704690ac63448fe8853b19244958149029a37aa136c26d02ae25aa120c933048205240a98e00852b12740928368802f005c00880c68483))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc066809f0032026c028800d85d22414126800d27ad014621c81d101360ccc8ab82df04ea097426a80e104c601440d740e184ea4fac34c85fd0e2e07f48b9895d0b65014616f817724461adc27785150dfa1a74314872f0aea152428d805109fd006606c8019013f033406d80d301b2116c0e884590cfa027c079825922ae0382079c1c708b60744450811c81c30f4c0a6869921ee06ba066c0d901b61a5434b80cd066624d4763824b22b608942d282e9271d033622c80d90d2a092487b845b03a219f404f84e722ae46943008259000a07ec33d409f838e0ad400d851103520fa426684d908fa142c2bd80fe81370f5c04bc3e9099a058c2724075881a003600681a50a4100363978548801707040df800b00ae01d404b82bd00e206e415a872f0019002e027800a80971cbc23982d708b9002e04b8075057a01c40dc8e0d056a1c7c0df800b05a60b8424c835b06f21ebc0018771091e07a48768d2e80170af400580970a8223841aa804b27de026a025c4590b3a1a94200864300960dec36e409b812e01d400582bd08b2157c2a083550c2a184c2a3801f06da429404d809f1d9a169c066872f03b903360668fa725324a241ea4075812e0af4038800b0a8223841aa850b09b211042bb828503720ad403a81870aaa11f436b82e1009e1c7c1eb821f01c211641f4866b04aa21042ce829f03ca46c42a3838281c30a6c15a40758502025c15e8441037e038402781e106f204f403a836281c30af403884d9056a025c22084cd009e1c7c15283d6812f06fc15e807100162384111804f03721c7c15a8187012e015c070850b08fa13641eb84cd0aee42ec436876f0ef21ddc1f4866b12961ca425a84c30c45038615a871f00e2126406fc0f307e21dc43d78120812f088c25d400b80160d04015400b838206fc0dc809700160b0406f855d08fa1ae426f82b5261a0c843b986290fe6119416a850b09160a24207837127ba103206fc72f0581025e1708355058206fc0e0804f085206e415a80df027206d404b837b0dc6047c194872f0aba08ac26f85cb0a15025e695890f103e025c07084590a320e6a070c0dd03aa105c25e40df837e013c214827503720d540c692991f4e037c4ae91870c0e4a240029301061616cc07086f50ff5038628c8135046a0382214c35508510e6e9d381ae858307040dc82b505821524027858b069613640df86e708b9056e27a854f01ea11842bb8125065e1df43bf87f109c21d2c243815b07361322275c47309d31cbc23e409d88fa157427284df065e1df403887f1013a1362273c69709c7036c0d744dd9fe621ac7fe44d5a1ee4e1a267c1f905a1123e24781e90b3d007670a8003241608247118703003a38aa263ca7f239207dc0fa8867097d041e07b86b905aa4c9408344998e5e11ca23fc47f0931130671b9023047e40a225fce251c4e0e5c71644bd8d3e0cf401544b9897212f48418389212112f61da839720e912e683490530752417225bd025207a0efc71d449d893a3fc2046ce631cce399438c808c89673fdc8008393202912be8018ff90726405a254cfdd1fbe0e4c7f144a7894e416472483af2099129e25383bf073641c2253ce550726397a24cc49920b90e061c08ffc893b38a41cd8ffa893341d41cd8e628923455c70d448188fe1a0c7fc83b71c6111fe23f83890756393a23fd053076e396a23cc3891ffd11de640810f0d72308a15fc6a3057e0752216c1ed09461684215800f21e1065e0cb86d318f9065e181842d1576065c56c44759bea0ea46f7446f9eea0edc7b4413b8e0604ea233c7330d1909be8fc91b1238a09ba049c09320f2399c1cd905e88bf0ed41de8e66889f42441db8e7288930ed41de8e628887110c22483ad047e39b2224ce5b06ea41fa221ce73213a0ebc84142b98572410221fc43b1cda393c1dd8e72887710ec832837520d110ee1de83bf213910de0f98cdf0c662f0a21ac3b70766419215cce41076e40aa049c09320aa0eac7284093876e024a138c6bd04e20ae2219ce4320860eac81c442b8b460e141ef43ff87720a5c63543f38c7210b43188644851f2c840798161989e03d4574415382c210b2059c143022e0f947bd836f07161684215828f02a602cc33a4153852e4d7c0a98145047e1a2c8469075220e3dda147c42b071617741b7918b1ef6178488583e50286045c1ff8153028a05441f980b30cea0a5c84881430016075c0c785930e3a3e2484a828f0e322ba42de8c4e87e73ad484e83f3211510ae0a1800b0b2e0e2c2d0838d000a0dbc87882e687ff0ffc739415382a60efc1ba83b31e52442c79c442582ba47641e2412982523fcc80483b71c551086377837a882b0b8436b9346881f07640698288881b15740d284cc87ab01549d641ef918207ba15ac3d50569102e37c86ff0c2a04c411e4409a07e40941cb903087ab0d3c3ff840b09ae10b4171805b03a2119c16c836383d21082193c5531a4a476c1ea419983ae038e204845d01c60d8c20682cf039607042d684670aaa167c19386c90efa1dc40cc800b091e167c02b81e926ae000a206c05b0b19102602b93f30579038e15e80e300ad0a4620482910d4d10260eb802a874300943478d7e8707401438c9000870338ac1cd8ff286fb0ebc1c98e2486bb1ccc538433b85ea4412148c01b00ae0d5c03882a12656) (ReplayFast.packedGroup 6 0x37a020c61500820cd402e402f80b6006c06180cd0de602fc10280130c520064274923d05e207a40178f890a82068c0a640cd80b6002c45940c380b6004c314801905c213a4066822f11aa150415a832107c100be26f844108fa157406186b9005d02fe0b182e1017e19bc0bb805b0d26187407582f324f205ec38086f1050e033691e801b019905ee1708019230a04d412d8ec1007a0f120bbc163017e187434980eb0cde0b941a9801900160ddc0bb85190a82007c31081d502da033c22941778e0a04d42eb816d003e09f426740eb80321bec0fc86210bb60f1205fc163003202fc37c86a2817f05ec1a98267060e058c172801905a202fc35183530dfe1bc40bb40bf84d202fc133830700160504075817d0dfe1ad40bb417d80321a8a0bdc0190389058e0b186ed0cde193a0b1c35302d6058c0bbc6150d26120a0b1c35302d600640b186a282d71ba499f4163847a176c0c140fd803611cc146819080ab1cbc0094051a37e457c2d085a30cf612f2026c0551c560eac7fe402b9c5240241ba805527de402a010c6150c26151c11e850501f9007617086e90d8e4a7c2a087a08027007400982b500360fec08781c708ba0b6c00d87c90a92071c22e800b064a008427f810b05d50086005801b064a13d467a89010aea03bc475401d80360fec0058325003a162c33588f5057a113425d857505de014200ec013056a006c2398723003223540c8801583d2158400140138016064c0ec801b021e07bc00d810f00160c941fd80210322004c399858b0056013400d827505be4aa400e835307f616dc00a88e521aa13fc2a481e507623fec7fe82ef02fe05ac2ba80a912ba18542f4404d8016013202ec00b03b1008600d83fb0042117415e8019066609d400d810f0636002c19282e1007e07c42c586c90e8e1df43718771254e15242a086d711ee488c1f680ef23fa0fc2010c3330036043c13a831b00160c941fd834700ba00ac01f858b016a1b243358781109e20943ca87d30f5a2284119821d04ae0d6c27f854923fa084410781e50762146c010414d87d20bbc266413982f604ea090c4a904120f0a08ec0d506d904369ba80028203481c68b86a48157192c43480ab125903fe1ba8ffe81e71c54187831105fa0b8429982aa81c3118427a8888817b1ccc63a40a787660e9c18b8e46812f25b4053407587b2072200cc45b012e0ad405e80750036116400c84390de6037e39780de812f01d43978459037202f422d8439012e00741eb40df87d201dc26640bd88b6012c167845908b603cc07f80bd01c2087c03a843901be0d2c1a840ff801613da079c45903a2015c05e80e1043e01d422d843906920b3c06f835110da21bc2b640e1817a01d422d8459087200741ee83e307b20c9c02540bd88b6116400c8439088a111c1ec804f07a200742cd407787b20c9a03ac45b0036116421c800b003a0144192404f8382112a025c1cb0569007600e805b08b6006c22c807508b2016c00e804b11820ddc02786972216116c7fc8fef00ee0fa40f2850a80ef116c00d80d31da210bc12e404f88b6116400d801900b6007402588c105ca0ddc37980bd0d7e01dc02740bd9fba3fd406d821b097d01de1b790f723161d24001821504620ff2027c6bf21ee462c74a404b80b6116c00d80190de619f422d845900360064027805b003a01dc05e831900ae10e4397857507f6152428d83250a96012c34e862924261f743a882db2641012e22d801b08b2013c02d801d00ee19f400c80bd0e5e152402b83fb0aea0c9467a84ff0dde0bcc28d866d234a012c1708237019a4764263404b8cfa116c22c801b0032013c02d801d00ee02f4383870d0a661e2402580db098102f621c829307d2133426c840d0aba13942a8863307b20fdc0c487d50fb60fe4424850b0186346c37781bb08f901de22c8057003a016c00c845b003619f421c860d046e01dc14983e9099a1364206855d0aa218cc1ec83f705aa1f643e883c080ef116c02d8019003608dc16d80772392033203bc35305c2388c3098697003203448e1826b0426458a00ec0db003a01dc05e866f0cda145417281aa817b007403b80d306a608e4134826b0406081411481e3030a0b9428a85af058a1c2a03bc0d306a61a5c134826b040a15043eb401d803a016c027845b03b10076069801d06a61d1405e805b04d61a5c06d845b0032006c22c80d9038e366c02b807721ee0336275828d0de501de11b84be803b036422c822704520f7c18782f90ac6062c027845b034e20e40be8101021a097c06d801d04de161c24984a309cd007617988c309b601da00cc0d9019a092426b801d08b6006407f80f3121e001407040f388b6135c066801901fe0364079801c81ff013c3a981d881e71a74301867b0016089414581d881c3345c17080e0819b034c34a80cd06a64362066c45908b6135c00d84390016026c0cd872f00a1007606d801c813f08940fc91ae80a315d41fd81630b15007604f81cb04b2116c00d8051013e028422c801900ae08dc0698e151bc20ce41b582531c62007434a869721ee092c0fe84bf060e18043e1409f88b2006412c845b003610e404f800b019a08b406fc00b09360cdc0b184f0819b135c00582b500ae1c7c06f809a813f135c22d8259003601462c5872f07ad006622d81d10036116421c80d901b6)) (q (ReplayFast.packedGroup 6 0x4da020c1d7001500fe00581d7038600fc1ae80570cfa1ccc51584b10d4e0a8451b403f8016075c42a403b807600fc73483b51cf100fe1de83b7212d00ee8368e5306e6418201ac1c3001500c6132826b21861692017c00b0eae11542b74021839a002a00ecf671eda0e5c7ba401b9e5a3da40a49062802b165c005401388ce09ca006c38100260df47f7400b80160af2001c003001a1eca009c38106fa0efc713400d8412085470a400b80420154010800b001a076400a801d0026053404d40138032192c0558d8f0c11003600c8013001a03740478015005e010401082750da2006c313800b038e16e402a82a2801b005401780410042007413a86d105d2006c31381f10716004c00c82bf0f8e01b400680c2805f0074450401380420074018802f00261bbc00e8015003200ec47b912d00620084005801b00aa00fc08f8035011e028414e82b4806b0d0c18082d1006a040430d403f802a00c425d8021003200ec02a84cd07d20f6400584e5003a0f5c47b865d029a0d62009c015006212ec02b8019007623dc32e801d00421c7c009800b00aa13941eb850b099a0fa40c4857f024a02d41e781b2807700c400a801d0b56141c01f803b11421ba413e813100321a8c37f811b02d60b3417a813f02ea0c0201dc5410062008400e861f007500fe00e915a807700c4010800b007e0274285403180620054170824f003a09d40f88333003200ec04081670096141c40f85ab11ed012e00a82e104ea07c404f8333059a1bb4374828700c900ee00a8021010a019c034809f23fa01540614031802a0b84127801d114202141d180672311005600e8019002a0b84018803b009634ac027806300ba02a41d483ab1c59013e37788a105c209d400c8613121e01b42839173082a037421e89211099012e17082752312060c21082f5101a091403e81eb025100ee45082e100964624027938f00760e8a018c015003a0b8400c80310096013c028938e809f29fc1708275238604a412286f705ea0dea025ca7f1a56012c0ea8e8d000a243a025c207237d00c600e80190006012c10b8215009e00c4716805d8302141a018c01d009e34ac001804b042a005400c8031121e01b47148e27009a03741c4813b0dee1bf447c819f093e3892027c0030096082410a801505c2060c70a8031803a000c00a82e104ea002c309883f0a0e013c37e86f50062017417a813280bb00541708120809f0abc0b286e08097005400e82e100323f8402587b31c4634ac1d58fde8097012c00a82e100323f8403c804f01060a0c7ee8317076a3f8c09c8fe4809f0054010801d05c21c7c00581d900aa0cd427284df0a1620342bf812502b1012e00a8021001623943b640418042007430f4015807e008400c8441002a11f201fc02100a900be450861e80430b3c26b81d10032008435086a3005e013c020801d003600fc02e858b0b620d342bf84890095017600c80210d4618540fb803f0082017400c80210d4618540fb80fd03a21a84017804f007e0104252857f039606da02ec003020a0c72027c01900ae192c2a3929f091e0432020c91d005d00fe00584f100320084351861503ee0a34027402f804200bc0e880e300321a8c30a8041024a006401086a30c2a00fc020c00b09ae0b3c0fb804f051a13c201fc02103a2038c11b802f0476006435186a10016135c9a782cf03960c5430882b500820b641f7812d091a15042a3402f80321a8c30a84d7059e07dc2a2828d090900860e8802101c60074005834f09ae4d3c17182cf039600bc01f8127063e1b7437b84d1129101060e880e3003a006c226804f0b3612942bf81b6807f0d3c9a782e3005e1bb40e582cf09ae074400c881f0a0e4a3c162800f000a026406e8235053202b2017c2f7087a1b7c1644021803a0d3c9a782e30dde0bdc21e82c9027e207a00ec02f003a0744071401d802600bc189803f0032007402086a505ca0d4c00c80210dfa04644ae812b0fd9010601f801905ca071c339805d0cda0d4c00d80410e2e185401081f90e1209f4363895d26ca1cfc19f812b26d900fe009803f06ee1cbc061c0190a160fa40a680bf83ca3fea02fc019004205e43f68118807f017400c802f0cda19bc02086151182007c02b84df04fa4a7c25d937508160c32017c00b028600fc017820102160762017c0410c2a016c07c8013028600bc23e823700ba08f42a0855d020e0334220405d80320074350404180320074352403f80b60154020805d007e16dc00c801d00b6004c00584e50a1611041a6832f0efa1dc402f82b505fe34941cc855d099a023c2a0836c80bf016c00c801d001613941a6803f04ea0b840c587c9066a157415587f7099612f4371873e80bb016c009800b005e1394285847d069a15fc0928489056a235402e801914fa07d44cb91c9000a43cc0ea405d80b6235409e80028083010400e805d0cda006c02d853309d5010600e805d0cda19bc2d7805b0026010407b83e080bb00643504041850203e4005805509ca142c0ca834d26d1007600e88c1005e016c285800b09ca0d342bf80c3017e080c102835300320fa486a81e51ff60bbc26681a30a8225742ae811f08c20ec4401402f80b6015200ec0bf040a016c00983530c52009400c801b019a1bcc0178275003a03cc0d180410d46097c02f8055066a13341f482b505de) (ReplayFast.packedGroup 6 0x640198029004a0154878839d001e056423492530e2214fa014c05d006600a2008c04b00324774025809d0032018c04e8011071600c40398015026d01ce025801100323eaa025c01500950176019901a809701cc8ab80b900960274008838b01b2006480d8e9f1fea023c02e8fcd20260fd430080d1014204cc80e81b1007e094c16a8bfa81730274008838b00320154087808fa352005402e4073802202741c5810e80970274008838b00620064039862900aa012c04e8019234602248bb407380e6036c00a843e80e71a2c01840298d0a4082008c0310032430c01480330b420044025c68520421afc7fc83bd072e38c48d49002802300c400c90c3005200cc008804b2146175c039407782364afa039c0150e09012e393901e80671a04345901c805301042e785d107ce069c0184011813a00440148015006500a60088029021d004600c85a12352202487883a50042004400280a1022a067401f403386de0b9a018c09d0032012c019803121860e2a018c08f01a60204019804b01b2027400c80730bba12541c78007000a1dac01184a124da1abc182830f006219da039c019014200fc0108015013a00cc87b8139009607cc06c843907ce01cc86180fc80e70924091938104763364592807719e100ce00a804b003200cc8ee84e28067012c00c86770032012c050803f013a008401a91b1234e455c8dd8395027201cc32e804101b210e419d8033217a02e48ee843e817307cc1f9843705760f642be84310fc21dc4956889b135e03bc05c41398096027400c8138821f0054271407380e6012c04e801921860e2c087813980aa438a087c09d00e643dc00c804100422bdc0f98c7d07b2036421c824922f20a4c193810e80e7006402580db002a01cc8ee81ae80e7010400c8c7d013a07cc1ec804b0cba10e401a8b5f0bda2fcc0108af701a615f406c839522ae1804218833b21c61f8485e87711a4a0a4a025c0db002a012c02e80db002a04e4025809d00e605fc04e804b0272005406d807301ff065c1d780fe832f389c1d68e2c80e743c40078005071e0e3421580728273005400c809d00aa16a42d0804b0082036409c91570c0e020406d808f035e110c1c5838f21ee03b4003800504920f7c011819700a610dc0f2862b0245065e38884a10e3904e606d80190096028401f809d0b52168406c8081006a01741c581ed071e001c00283df004604e407e836b094104e6048819c80eb1cbc60c404b8082006402585fb0bf217f400a808101b6028401a802101a600fc13480751daa08ec13482371c6201141b487a905b60b741814075980e01d411b8de51cde10bc72b407585aa08ec60680ed1821012e00c804101b2027402580630c2e174c4b380290ba20f9c03a80150102028401a8021027200fc16981a927de0b740cb41a983e606a40d540758082027400c81f3087200d45af8c7d17e601d414941ad97e6301c5a08c1119ea30320d5c7a9095d0436234810c8097012c00c86170ba6005406d800c83530d1c397881717b101ce05481a91b12361c7169013075e01cc7ff41a981520dc40d48cff1c5633f41d68e2700e743c44358073017e136c8aa41a981520dd411f8d831b0a13747fe80bf09b6104a0d3c7330e56043a0d0ccf117122404087419ba34a1a8a0cac0ab0245064e240849c8307060c0c983b50712421a0c9d055075241aa0c8cff11fea0ea47f7417b82f63ce20c6c3a91ed106267008dfd076a38120c3ce7708be39420c2cffb072e3fc20c1d095079241e20c0c675052e0f920bfd0131c5608fc7fe405d80ba3fd480983bf1c5905ee79883971e5105d602b8d290481053611d8411029901fe03f804f10d501fe885838b06de0e342d0807f0269053611d81e520e104be0ba812e82630534098417780fa106c297809a82cf059c01a84d0814f129c05384a702ee392c1c48e5682ef129c1d583b7209d05d60bb836702e905de0bb83a7062e41420bbc17720b502f639580bc82f302fc0664177872641ca0bac12f075a0eec8264159817e05620b1c0bf02c502e623480b882d712dc0b583b707d505ae71b83b3204d058e03e809a82b302a40d6414d829a0e9c18b8fee829b3fec1c98ff0827f04fc0a6908f075a41da0a6c3670752420209fd09f210a0e9c849413da01e40741b39016827317440148708826f12bc34084b282673b5c1dd8ed082633ff480483891fe504be0979059209e0ea4831412f825e41c41cb908a825f0e241da907c80170b1c005412d879a002a095c1a10015049e1e5800a82433f04005411f8caa002a06bc0d7001502e605c800a804f009c005410d83b6002a085c98100150426868800a820f4854005410584fe002a080c35f001503f639d800a81f3094400540f383be002a076c12f001503ae49f800a81c709dc00540df9c0e002a016c02d001503363ab800a8187143c00540bf8b02002a05ac509001502b6289800a8157143400540a98aae002a050c1d30015027e0de800a813b115c005409b8b32002a047c5950015020e2c9800a81031644005407d8ab2002a036c517001501961ff81f305de31f2031c0550b8d00fe01f829080bb01747f983bd1c5501761ba83bb1c4901560768108807f002c0eb800b00ae115c01f800b0cfa1a9c39986eb14e20ddc53a83b9017d01462c7800a809f1d74005404b8bf6))) (q (q (ReplayFast.packedGroup 6 0x448918035002e00640b2883f014200f48cd83610082033c03880210b3a0c8c13c86e30df2007c76a887504420e9c011814f1fbd008e011872f14e21d1c515402394621d1c54d401f801e0044050803d2336033c13480710082007c2318a4a803f0044067807100820044050800f007a466c1348017107e008c11d801e804700340248bc68033003c00883612246003400c852d2326008c01586c50a8e1a82015c011001e0d8489180190a5a464c050803f004600ac00b883f007a466c0068041019e1b3c029823b029a3b540d38c068057003c00880a1007a466c06782688047006400780112246008c34980d51039008e2fb800f0022448c00c852f00fa00348718e848033003c008800b2245005e00880bf001e005c006804f00220284007803d0042008c1c880e50b420062011c46901d100668d4811e802f002c0934011801e003400880dd008600ac00b839122ce168409a839d017e002a00bc0310046006400b800f001a004406e87cb22f200c4050813522ae46c41bb833d0d3e00fc11d8ed500e90066006800f0022037401887cb008200648d893ef06ee04f434f8044805701fc8898134802f00c400b8023a7de006200fc32d17dd0066006804d0055005e006800f0022037401887cb006a04d403f91b106ee029419e869f06d2048c6088cd911ea2e02008c00f001a004403f81630f8d0046007800d026a174c00c80cb006a01040508023006600441c880470122005c075801f005e0ec4414402f94ea1cbc554401f85aa08ec640801b8e5e339200bc0190142003401f82d50476090466883b919c50046006800f014200d400c80230066010400880170112192c0254017806a00e400b80a1004200640068023001e00cc01b83870152006c235827902261b14255401b801a003c05080350032008c0198037019604d400d802f0022015400785d3003e151c2fe86570686018202ac0110142010401a8019001a008c00780330c6e18ec0254011806a003400780a10032008c01980cb0152004201cc0a1006a032c00c800d026a008c0078033003600dc017838704f600e40738897001a01040658135001e028401a8019004600cc1c3827b003600dc017803901ce3a4489b836d0c9a068c025c03f0476014a01cc46d236900be054800f0ba601ac89d8141055a11b425580390bfa185c2a0802e80731bfc32740378152032c0068135001e028401a8019004600cc00d85f9006e01ac89d8141055a0d4c162846d04ce12ac11480c8806f003400c8135006e1be417683a70e5900de050800f001a00d400c8023006600dc24b8e91026a032c00d803f0d4217e408c81a2806f003400780a1006a00640118033026a1bd40829192806704d42e98057071e0cac004809102ea0ecc1d38def029237fa011c00f001a04d42e980cb006a02fc01980a901da048423485f900d6091c011853f011601ec01b838705860b140584037817e02a4234853f0116230a019c00d026a02fc007800b2215006600c8e2a80630034027401b801a006c34991830199006e2fb807d001a20d420f83db0ce1006600d801900de46ec87a817c803700347fe83ab201100660508237007d00468c1809a801f003c0188019001a006c06784230021003e0188033006e17ec01c82b3001d00e60188423006f00cc00c800d014e033c77083931db500ce0188019001a0c5c1d98033014e3e046f14033874e0c5c0188019019e108c76c4031803200340ae803100660c5c1b380cf1dbd00ce018800d02ba006406780fa806300340ae80190bd600340ae8019019e3ba41da8edc8033006400dc00d0251003e007800d014200fc0ae80a70bf6008406e801b00620bb437c86ff01f2435406f9300806317ec9e7804f22c9006e007800d014200fc0ae80a71f6a090200cc0a1003207fc006801b025e01a4212401b801a108c0984019815e006400d8031062e3f12018c00d1f91006e006801b22ae029a00dc03106ce0c5c007800d0142019c4a1803f02e6006c2fe919b0c2e171c48780370b46174420e815f095a00840c08f1080373cb400d8155056e40a2018c00f001a00c4050803f05aa00cc8ab812e806702844a18067001e00342fe919b0c2e171c08d890f00b600dc01c85d10b9215cc25683e7174a2f2c39c8bcc8063003c006815d014e03748c380a10062013c01f816b04da05540ab91651be100660068019118a006401983b50096455c7ec404b803200cc1db8423092100ce00c91571fa500c615b86f901f100660068130801f003400780d5003204c2008cedd1dc60e24772400f8062028402b8011001a029c00793ee806300340bb8179001a035405393ef00210066006801102ee006406e80a100ae003c41f40198142015c008800d019e029c00786e480230034097815d00d2066a007c019001a003c01880330df20042019c00d006500c62fd82d30e120e94211802105a6050c01882348067108c0b54031a60243c200cc00d0dea00467da80f8801f003402793ee801b027400880150102003c006845121ea4fbc07186f511c500360078019014200fc01a80db002a004404e800d0656444c0ce810d0121003e06d8015001e03fc0bf400f8042028406d8081002a0044054809d22ae00c48d88087234a11a4007800501ae1dac04c853f054e2942018c081002a00440548031013a) (ReplayFast.packedGroup 6 0x1ec0398f64805f3c8c78f83891e41009e03680ad06ae2e5c08b40258006018c006400380da02b401980150006015c1b7910b274e1d0400b802f0166027c037401180aa37fa003c05b1ee20dcc7b64003800e000c00a80ad09a60a0c3518043007a03744328e08800f00cc0568007224a176400840198662012c01c40078066005400180ad00da001c1ab8027003201941c84019808e01840174007815a01b40248033002a000c036803500de00bc01f4003806a02b48b3800500124484269813b06c21bf400a803306e20104055806f00be244c0428021000e0f9c000847b0d1e0064350886500050066009805300ea049400c8ef2800f02b40198015224200841b0806f00be244c47f8007004a01ac1d5815102963bca035c1031bd10096489806b018210cc1588deb084e1aaa003c0ad00ce459c0038005010a031c1b0806f09a61bdc0418051004a0202042c0ad06c200548b0405f815a459c02180050012001c1b086fd002a01b4042806701ba031c02f803e810b005405691670086020c20f806d06c201bc002800709a61bdc028802501ba00fc06380818e2e151c29f86b300060984165407f8d4e04940094025815a134c036830905f60dfc154806d06fe062c0568015004a18a403f86a5074200fc33a8d3c80ff14f4295916708e2442a03ecded076a37d203dc3b507123dc2037c0ab00da0244056916700dd01d633a80750c5e054a03ac161050203dc1474073831a0072038c07d0c020442017c02f002d01be00a806080d7244c1d580c0805f00bc489814502a20eac7ae40559c0a0ea4700402f802e015448981471c0a0ea46ff4017805e005c79a83ab1e71005e017801706e63cc2033c4071ef5018605680610ece02ac050839f006a0244141812b00cb486c008406180c2018e0b7803501561342018c03102f501861cf81d480bb062423783bd06e63d9a02dc3ab047e3dd202ace3b1c720ea471f404f809e1022026d1b10d450036006804d0939008e006802303220e241da8ffe809f013c1c483b52069013e81483a9204501360268389076e389a026ce2507563fba025c00d0d16402a024c021022d000600080459c5e00e41d5900080730034806402783321a9a000c00106e2009c21f8015004e0004224844e804f4fbc055800a8003000480d8039008a00040258d8b27de43d40029167004e100c0274039a2ae0114000803920d23f5402493ef0bf6042c30b40498baa082c7d640458002012c01c8d8b008a41a42fd8fb5001a417421a80c30092015a022c86b017e01140808007000a43c429d85a10716128407e404b9ba236ac2e985b4809341747b5843502961c0c15c4001800200e6727800b006702ac01c4001800200ca022c42d0e8100061ba860d008a00048c381e680030dd41b98045211a362c05f800104323eea022c373002a00e405a84d304323e2201cc0ad006f43cc1ce85a1083100ce1b9860d0876005482e403180620ea41da8f2680633cd41c48f2c805f11d46f84029802a00f41b09125243616848d4802880570e44014c6a50021008e00681852015005e11f83a91be10046861800b0142010401a8021010600fc00b80d50022002c00685d30ba225140c9847f015a02ac049801300a61c64675815b1659004600b80d5014200fc861800d005207542ee83e7004600ac1d583a91cea39cc73b8427002100ae00682371c51008e0068023046e3952011ce2706e63ffa00bd0c3001a005c20e838506e2174c2ee85e10c120f9c01480a1007e0084020800b0156065400fc62b00a600660f28b1719aa038463e4017814200fc005808300420104861800d015a02ac00b82490032174c4a28703003e064c1b2811b257e04ec05e800d052e0d1447e8152803f092400580a1007e010400681f3032a09c42b982db00c90066124800b015a003401481f3032a15cc00782ef162d005e050803f006a0104861800d21ee17542ef81d5097200a40c183e7019e250c0f98269035a21d417780118e32337a007c00d0c5615cc04a838907520eac6ef836f1d61002e006800f002200f400c800b21ee0e3c41e80d50d4a101400f400b80220034007803d0142005c06a800b2306486c2ec852d004605a48cd8993005600bc00c8011002e264c01883a71ffd00c6006820c805f00341d683671ff500ae00c895e804700d4005852d001a004406a91830046003c008803d2436008400b80a1023602140b38067005e00ac166402f8022005c4c98019001e00f4006813f0d46028c1b4829504763d62015c61d0bfe04b433d88dd0131008e007800d0022035400591830bb2028400c803f012e00340058011014200fc06a918301d6003c01e921b0bb214b402081692336006400680110142005c4c9802b0e5e29d40118a708057004400b8993003202840068aa91536008e0f2895f041a0d9c7ff401f8022005c4c98019001a0cf412483c70245006600880190bee003c891801f001a438c1b090c50239007e03e800d0d26026c06a91828033003c0088017014200f48cd801f004600ac1348019182201043998bee80330044050800f007a466c01a80170032059400f8023005609a401f883f001a08ec0a68b3f024a3d62015c0cf0021008e00880cf0022028400f803f001e005c00c803d23360d8476a823b023601040108053100e4c2a00fc00d001e)) (q (ReplayFast.packedGroup 5 0x3c400a86fb0e0602ac05686750062461c05b40138d0a06148d3900e801f37c4003c18f0e6619d2000c035000e02ac4c9800100da02ac00380ad001e486c0208011002a000c381803900b9004600a80030e060182007c0ab000a43ca003c001001e0054001870303aa02b490d8035002a000c38180ab00da024400382e30071001e0038010801f0004056860f008200d40018703002a02ac036816d00720072000c0ad001e00a40018703004a00040078019002a1c040558183097200d438c816d171233c4092801c801f00940018703000200540ea800f015a134c1b8801500061c0c02080210032182400980430055004e0ca80ab015a007a007c0ad002a000c38181d509a601148c58021039e00640ca83f3001e07ca000c0ab132602ac01280ad003600dc000868f002a000c3808703005e0dcc0c38719002a000c38180ab073e004c02e402f80021a3c00a80030e021c0c055839f00ba004c38c906b076e061a009ccf1024a010401a801280370004012801500061c0438182d3015602b42778033003600ec01e905b212a1c64025802e807b0ef4345905f0e3201040108035034233ac07a8b2c807739840c38e490d161c64017c1f3034a33aa00dc0030df60054381803b000202ac8c3870100da02b420e8071073e43cc02e819f001a39840c38e19011a39942df8058801b051479c83bd1e51000e00a8003005e02ac9f7806d006a006c268800c803700bc37b86fd0036000c01e8109083a14d41ed85cf059a04643db403d81aa02ac01793ef00060032017c0ab000600bc0ea9187271d00be001802f00d2008a017c003015643cc011402580da00fa00dc02f0156006c8c38025271d00be055802e807301fc029402fa7de006a012c01b0156264a00dc003004a006c00a8f571eaa0e247a9401b807a1bdc00a802500da015c0238021003600d401c82cd000602ac006806d015a250c41b813b018a0b6c01740398dee1bf400180ad024a012405d802701c21cbc55e401b815600e4023803d0dee1bf401280ad087a041c00d81a50e5e332201cc06d00ae0494023803d0dee1bf4012843d020e00d405680bb034a00e2024c049098a408c0a38f26809340bc0a38f2e808f008401a803d0dee1bf4012806d00ae010405684ef0092049405d8ab3087a03d4083804716c1012601e86f70dfa00940368057008202ac05684ef15e631bc64082cd087a069407a8107191a1f343b987f3091611dc911899d2602243a01ec015004a000c01e801c808f049405d8ab316ae11842a687cd034a05c201cc72f16e1007601c801c807b000c00a8021009e07540368057015a051c03b80308073) (q (ReplayFast.packedGroup 3 0x64423c900a800f0054002800707520612003c0030e06001400a8191076a3fea002c0ad00061c0c00a8001000a134c35186a5082e0374432920a800b183c3524001802a000c380870300da02b401280010e2203c457d802d06ae0f9c0138b9705f6003407980072436001400485d9224a019c00b80510d76090a006c0030e0200045cb802706ae009400a8703015602b4006800f1326008a007c00f00fa4c0c33a400f876e0dcc7fa400d800600043808027004a0054381800f00f200340ea839f00b9003e000802500061c045cb802706ae00b400a870300da02b400780110026402a008c01100061c045cb802706ae) (ReplayFast.packedGroup 0 0x2c00180150e0602ac000804d000a00540018703000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32033 : (runProg 6 (evenMask 217) (s32033,get4 s32033 0) p32033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h20 h24 h27 h63 h64 h72 h80 h88 h91 h100 h103 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32033 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R (R Z7655 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R Z962 u27 27),Z4696,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1950,Z5557,Z1950,Z1950⟩,⟨(R u113 Z2613 113),Z6771,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4094,Z7778,(R u72 Z172 72)⟩,⟨Z1307,(R Z5014 u100 100),Z1307,Z1307⟩,⟨Z2151,Z5732,Z2151,Z2151⟩,⟨(R u64 Z2842 64),Z6909,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z492,Z4316,Z492,Z492⟩,⟨(R u93 Z1490 93),(R Z5151 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2257,Z5992,Z2257,Z2257⟩,⟨(R u124 Z3094 124),Z7205,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u80 Z610 80),Z4538,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1736,Z5299,Z1736,Z1736⟩,⟨(R u109 Z2409 109),(R (R Z6464 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3464,Z7498,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R (R Z7678 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),Z4917,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,Z5601,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6815,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4138,Z7824,(R u72 Z287 72)⟩,⟨Z1347,Z5038,Z1347,Z1347⟩,⟨Z2179,(R (R Z5761 u100 100) u103 103),Z2179,Z2179⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z6977 u24 24) u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z513,Z4356,Z513,Z513⟩,⟨(R u29 Z1506 29),Z5176,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6084,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3207 u128 128),Z7239,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4566 u100 100),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5455,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2506 113),Z6512,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3569,Z7518,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,Z7707,(R u65 Z67 65)⟩,⟨Z1139,Z4960,Z1139,Z1139⟩,⟨Z2035,(R Z5626 u103 103),Z2035,Z2035⟩,⟨Z2771,Z6834,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z334 72),Z4167,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1404 91),Z5091,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2204,(R Z5794 u103 103),Z2204,Z2204⟩,⟨(R Z2972 u60 60),(R (R Z7083 u24 24) u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z560,Z4435,Z560,Z560⟩,⟨Z1553,Z5231,Z1553,Z1553⟩,⟨Z2329,Z6194,Z2329,Z2329⟩,⟨Z3320,Z7275,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4602,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1832,(R Z5483 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2524 49),Z6588,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3641,Z7558,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4063,Z7746,(R u1 Z104 1)⟩,⟨Z1191,(R Z4983 u103 103),Z1191,Z1191⟩,⟨(R u45 Z2084 45),(R Z5710 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z2796 63),Z6857,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4215 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5118,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2235,Z5838,Z2235,Z2235⟩,⟨Z2997,Z7137,Z2997,Z2997⟩⟩,⟨⟨(R Z591 u16 16),(R Z4516 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5266,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2361 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3413,Z7346,Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4654,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1924,Z5516,Z1924,Z1924⟩,⟨(R u113 Z2558 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3682,(R (R Z7635 u24 24) u88 88),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R (R Z7660 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u20 Z991 20),Z4714,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1957,(R Z5564 u103 103),Z1957,Z1957⟩,⟨(R u113 Z2617 113),Z6793,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4102,Z7785,(R u65 Z227 65)⟩,⟨Z1321,(R Z5019 u100 100),Z1321,Z1321⟩,⟨Z2159,Z5738,Z2159,Z2159⟩,⟨(R u64 Z2848 64),(R (R Z6947 u24 24) u88 88),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z501,Z4327,Z501,Z501⟩,⟨(R u93 Z1494 93),Z5158,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2269,Z6008,Z2269,Z2269⟩,⟨(R (R u124 Z3101 124) u128 128),Z7212,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4547,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1758,Z5308,Z1758,Z1758⟩,⟨Z2435,(R (R Z6472 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3495,(R (R Z7504 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z7691,(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z4924,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1984,Z5606,Z1984,Z1984⟩,⟨Z2734,(R (R Z6821 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z292,Z4147,Z292,Z292⟩,⟨Z1354,Z5045,Z1354,Z1354⟩,⟨Z2184,(R Z5768 u100 100),Z2184,Z2184⟩,⟨(R u49 Z2895 49),Z6985,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z536 u27 27),(R Z4382 u100 100),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1510 29),Z5183,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2316 109),Z6126,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7249,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z724,(R Z4571 u100 100),Z724,Z724⟩,⟨Z1820,Z5459,Z1820,Z1820⟩,⟨(R u113 Z2511 113),Z6548,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3596,Z7524,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,Z7715,(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),Z4966,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2042,Z5632,Z2042,Z2042⟩,⟨Z2775,Z6840,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z380 72),Z4175,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1408 91),Z5095,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2211,Z5805,Z2211,Z2211⟩,⟨Z2978,Z7089,Z2978,Z2978⟩⟩,⟨⟨Z569,Z4443,Z569,Z569⟩,⟨(R u29 Z1567 29),(R Z5239 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2333 45),Z6204,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3327,Z7311,Z3327,Z3327⟩⟩,⟨⟨(R u80 Z816 80),Z4608,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1836,Z5489,Z1836,Z1836⟩,⟨(R u49 Z2530 49),Z6608,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3647,(R (R Z7570 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,Z7754,(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),Z4987,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5715 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 Z2804 63),Z6861,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4223 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1455 124),Z5125,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2239,Z5845,Z2239,Z2239⟩,⟨(R u124 (R u91 Z3029 91) 124),Z7152,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4521 u103 103),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5273 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2365 109),Z6416,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3433,Z7356,Z3433,Z3433⟩⟩,⟨⟨(R u20 Z894 20),Z4659,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1934,Z5533,Z1934,Z1934⟩,⟨(R u49 Z2577 49),(R (R Z6752 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3690,(R (R Z7639 u24 24) u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R (R Z7664 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u20 Z998 20),Z4907,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1963,Z5573,Z1963,Z1963⟩,⟨(R Z2649 u60 60),Z6801,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z255,Z4108,Z7803,Z255⟩,⟨Z1328,Z5024,Z1328,Z1328⟩,⟨Z2164,Z5745,Z2164,Z2164⟩,⟨(R u64 Z2857 64),Z6957,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z505,Z4336,Z505,Z505⟩,⟨(R u93 Z1498 93),(R Z5165 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 Z2278 124),Z6024,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7228 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4556 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1762 u100 100),Z5432,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u80 Z2470 80),(R (R Z6480 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3531,(R (R Z7508 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,Z7697,(R u1 Z42 1)⟩,⟨Z1114,Z4935,Z1114,Z1114⟩,⟨Z1998,(R Z5611 u100 100),Z1998,Z1998⟩,⟨Z2750,(R (R Z6825 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z314,(R Z4152 u100 100),Z314,Z314⟩,⟨Z1358,Z5058,Z1358,Z1358⟩,⟨Z2188,(R Z5774 u100 100),Z2188,Z2188⟩,⟨(R u113 Z2933 113),Z6995,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u91 Z548 91),Z4404,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1530 93),(R Z5212 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2320 109),Z6140,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7257,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4582 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1824,(R Z5466 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2515 113),Z6564,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3616,Z7529,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,Z7735,(R u1 Z90 1)⟩,⟨Z1148,(R Z4971 u103 103),Z1148,Z1148⟩,⟨(R Z2055 u8 8),Z5638,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2779,Z6845,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z386 72),Z4184,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1412 91),Z5100,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2219,(R Z5817 u103 103),Z2219,Z2219⟩,⟨(R u124 Z2985 124),(R (R Z7108 u24 24) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z579,Z4451,Z579,Z579⟩,⟨(R u93 Z1581 93),Z5243,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2337 45),Z6244,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,Z7325,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4631 u103 103),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1841,Z5495,Z1841,Z1841⟩,⟨(R u113 Z2550 113),Z6656,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3654,Z7583,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4082 u100 100),Z7769,(R u65 Z128 65)⟩,⟨Z1254,(R Z5004 u103 103),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5720,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6866,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z460,Z4231,Z460,Z460⟩,⟨(R u29 Z1477 29),Z5141,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,Z5858,Z2243,Z2243⟩,⟨(R u91 Z3041 91),Z7177,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z601,Z4527,Z601,Z601⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6440,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3452,Z7364,Z3452,Z3452⟩⟩,⟨⟨Z927,Z4668,Z927,Z927⟩,⟨Z1939,Z5537,Z1939,Z1939⟩,⟨(R u49 Z2589 49),Z6756,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3708,(R (R Z7644 u24 24) u88 88),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R (R Z7670 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u20 Z1005 20),Z4912,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1971,Z5582,Z1971,Z1971⟩,⟨(R u49 Z2682 49),Z6810,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z276 72),Z4116,Z7812,(R u72 Z276 72)⟩,⟨Z1335,(R Z5032 u103 103),Z1335,Z1335⟩,⟨Z2173,(R Z5755 u100 100),Z2173,Z2173⟩,⟨Z2878,(R (R Z6973 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z509,Z4350,Z509,Z509⟩,⟨(R u29 Z1502 29),(R Z5170 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2290 u100 100),(R (R Z6056 u24 24) u88 88),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u64 Z3169 64),(R (R Z7233 u24 24) u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4560 u100 100) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1788,Z5438,Z1788,Z1788⟩,⟨(R Z2482 u128 128),(R (R Z6488 u24 24) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3543,Z7513,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3857,Z7701,(R u65 Z63 65)⟩,⟨(R Z1119 u24 24),(R Z4956 u100 100),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2030,Z5618,Z2030,Z2030⟩,⟨Z2764,Z6830,Z2764,Z2764⟩⟩,⟨⟨(R Z323 u8 8),(R Z4160 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1395 91),Z5068,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2197,(R Z5781 u100 100),Z2197,Z2197⟩,⟨Z2965,Z7039,Z2965,Z2965⟩⟩,⟨⟨(R u91 Z555 91),Z4428,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1534 93),Z5220,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),Z6156,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3279 64),Z7266,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4594,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1828,(R Z5471 u100 100),Z1828,Z1828⟩,⟨(R u113 Z2519 113),Z6576,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3633,Z7546,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4050,Z7741,(R u1 Z100 1)⟩,⟨(R Z1172 u24 24),Z4977,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u72 Z2072 72),Z5645,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2783,Z6850,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4210,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u20 Z1427 20),Z5111,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2224,(R Z5824 u103 103),Z2224,Z2224⟩,⟨Z2989,Z7128,Z2989,Z2989⟩⟩,⟨⟨(R Z586 u16 16),Z4463,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1606,Z5261,Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z6256,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3373,(R (R Z7336 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z826 80),(R Z4644 u103 103),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u45 Z1873 45),Z5504,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2554 113),Z6720,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3674,Z7612,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z141,Z4087,Z7773,Z141⟩,⟨(R u93 Z1287 93),Z5008,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2138,(R Z5726 u103 103),Z2138,Z2138⟩,⟨(R (R Z2838 u103 103) u127 127),Z6872,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z478,Z4246,Z478,Z478⟩,⟨(R u93 Z1486 93),Z5146,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2249,Z5968,Z2249,Z2249⟩,⟨(R u124 Z3087 124),Z7182,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z605,Z4532,Z605,Z605⟩,⟨Z1730,Z5293,Z1730,Z1730⟩,⟨(R u45 Z2395 45),(R (R Z6456 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3458,(R (R Z7489 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R Z932 u84 84),Z4687,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1946,(R Z5549 u100 100),Z1946,Z1946⟩,⟨(R u113 Z2603 113),(R (R Z6767 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3716,(R (R Z7648 u24 24) u88 88),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R (R Z7656 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u91 Z979 91),Z4702,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1951,(R Z5560 u103 103),Z1951,Z1951⟩,⟨(R u113 Z2614 113),Z6772,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4095,Z7782,(R u72 Z178 72)⟩,⟨Z1309,(R Z5015 u100 100),Z1309,Z1309⟩,⟨Z2156,Z5733,Z2156,Z2156⟩,⟨Z2843,Z6910,Z2843,Z2843⟩⟩,⟨⟨Z495,Z4318,Z495,Z495⟩,⟨(R u93 Z1491 93),(R Z5152 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2260,Z5996,Z2260,Z2260⟩,⟨(R u124 Z3098 124),Z7206,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z611,Z4539,Z611,Z611⟩,⟨Z1737,Z5301,Z1737,Z1737⟩,⟨(R u109 Z2412 109),(R (R Z6466 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3465,(R (R Z7501 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z7688,Z35⟩,⟨(R u93 Z1076 93),Z4919,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,Z5602,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4139,Z7833,(R u72 Z288 72)⟩,⟨Z1348,Z5040,Z1348,Z1348⟩,⟨Z2180,(R (R Z5762 u100 100) u103 103),Z2180,Z2180⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z6979 u24 24) u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z517,Z4363,Z517,Z517⟩,⟨(R u29 Z1507 29),Z5178,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),Z6102,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3208 u128 128),Z7240,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4567 u100 100),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1815 u100 100),(R Z5456 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,Z7519,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,Z7708,(R u65 Z68 65)⟩,⟨Z1140,Z4961,Z1140,Z1140⟩,⟨Z2036,(R Z5627 u103 103),Z2036,Z2036⟩,⟨Z2772,Z6835,Z2772,Z2772⟩⟩,⟨⟨Z340,Z4170,Z340,Z340⟩,⟨(R u91 Z1405 91),(R Z5092 u100 100),(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2205,Z5797,Z2205,Z2205⟩,⟨(R u124 Z2973 124),Z7084,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z565,Z4436,Z565,Z565⟩,⟨(R u29 Z1555 29),Z5236,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2330 45),Z6198,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3323,(R (R Z7308 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4603,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1833,(R Z5484 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z6596,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3642,(R (R Z7567 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,Z7748,(R u65 Z115 65)⟩,⟨Z1193,Z4984,Z1193,Z1193⟩,⟨(R u45 Z2089 45),(R Z5711 u100 100),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2797,Z6858,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z421 1),(R Z4216 u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5121,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2236,Z5839,Z2236,Z2236⟩,⟨Z2999,Z7138,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z592 80),Z4518,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5268 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2362 109),(R (R Z6402 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3417,Z7348,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4655,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1925,Z5517,Z1925,Z1925⟩,⟨Z2574,Z6738,Z2574,Z2574⟩,⟨Z3684,(R (R Z7636 u24 24) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R (R Z7661 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u20 Z992 20),Z4716,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1960,Z5567,Z1960,Z1960⟩,⟨Z2626,(R (R Z6794 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),Z4103,Z7797,(R u65 Z233 65)⟩,⟨Z1322,(R Z5021 u103 103),Z1322,Z1322⟩,⟨Z2160,Z5739,Z2160,Z2160⟩,⟨(R u64 Z2851 64),Z6948,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z502,Z4328,Z502,Z502⟩,⟨(R u93 Z1495 93),Z5160,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2271 124),Z6012,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3102 124),(R (R Z7215 u24 24) u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4548,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1759 u100 100),Z5420,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u64 Z2452 64),(R (R Z6474 u24 24) u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3506,(R (R Z7505 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7692,(R u1 Z39 1)⟩,⟨Z1095,Z4926,Z1095,Z1095⟩,⟨Z1987,(R Z5608 u100 100),Z1987,Z1987⟩,⟨Z2742,(R (R Z6822 u24 24) u88 88),Z2742,Z2742⟩⟩,⟨⟨Z293,Z4148,Z293,Z293⟩,⟨Z1355,Z5047,Z1355,Z1355⟩,⟨Z2185,(R Z5769 u100 100),Z2185,Z2185⟩,⟨(R u49 Z2907 49),Z6987,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u91 Z541 91),Z4398,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1527 93),Z5185,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),Z6134,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7250,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨Z741,(R Z4572 u100 100),Z741,Z741⟩,⟨Z1821,Z5460,Z1821,Z1821⟩,⟨(R u113 Z2512 113),Z6552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3613,Z7525,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z7724,Z87⟩,⟨(R Z1145 u88 88),Z4968,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2044,Z5633,Z2044,Z2044⟩,⟨Z2776,Z6841,Z2776,Z2776⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4176,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1409 91),Z5096,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2212,Z5807,Z2212,Z2212⟩,⟨Z2979,Z7092,Z2979,Z2979⟩⟩,⟨⟨Z573,Z4446,Z573,Z573⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5240,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2334 45),Z6212,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3333,Z7313,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4616,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1837,Z5490,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z6614,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3649,(R (R Z7571 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4078,Z7756,(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),Z4989,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5717 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z2807 63),Z6863,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4226,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),(R Z5138 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2240,Z5848,Z2240,Z2240⟩,⟨(R u124 Z3033 124),Z7154,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z598 80),(R Z4523 u103 103),(R u80 Z598 80),(R u80 Z598 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5275 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,Z6424,Z2382,Z2382⟩,⟨Z3434,Z7357,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z895 20),Z4660,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1936,(R Z5534 u103 103),Z1936,Z1936⟩,⟨(R u49 Z2578 49),Z6753,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3691,(R (R Z7640 u24 24) u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R (R Z7667 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u20 Z999 20),Z4908,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1967,Z5575,Z1967,Z1967⟩,⟨(R u124 Z2659 124),Z6803,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z256,Z4113,Z7804,Z256⟩,⟨Z1330,Z5025,Z1330,Z1330⟩,⟨Z2166,Z5748,Z2166,Z2166⟩,⟨Z2867,(R (R Z6959 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z506,(R Z4340 u103 103),Z506,Z506⟩,⟨(R u93 Z1499 93),(R Z5166 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 Z2280 124),Z6032,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7230 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z671,(R (R Z4557 u100 100) u103 103),Z671,Z671⟩,⟨Z1763,Z5434,Z1763,Z1763⟩,⟨(R u80 Z2474 80),(R (R Z6482 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3536,(R (R Z7509 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3852,Z7698,(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),Z4952,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1999,(R Z5612 u100 100),Z1999,Z1999⟩,⟨Z2754,(R (R Z6826 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z315,Z4155,Z315,Z315⟩,⟨Z1359,Z5062,Z1359,Z1359⟩,⟨Z2189,(R Z5775 u100 100),Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z7009,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u91 Z550 91),Z4415,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1531 93),Z5213,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z6148,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7258,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨Z750,(R Z4583 u100 100),Z750,Z750⟩,⟨Z1825,(R Z5467 u100 100),Z1825,Z1825⟩,⟨(R u113 Z2516 113),Z6570,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3619,Z7532,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,Z7736,(R u1 Z91 1)⟩,⟨Z1167,Z4972,Z1167,Z1167⟩,⟨(R Z2056 u8 8),Z5639,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2780,Z6846,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4195,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1413,Z5104,Z1413,Z1413⟩,⟨Z2220,(R Z5818 u103 103),Z2220,Z2220⟩,⟨(R u124 Z2986 124),(R (R Z7110 u24 24) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z580,Z4452,Z580,Z580⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5245,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u45 Z2338 45),(R (R Z6246 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3351,(R (R Z7333 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4632 u103 103),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1842,Z5497,Z1842,Z1842⟩,⟨(R u113 Z2551 113),Z6664,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3656,Z7590,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4083 u100 100),Z7770,(R u65 Z129 65)⟩,⟨(R u29 Z1261 29),Z5005,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2128 109),Z5721,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2835 u127 127),Z6869,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z471,Z4235,Z471,Z471⟩,⟨(R (R u29 Z1483 29) u61 61),Z5142,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2244,Z5864,Z2244,Z2244⟩,⟨(R u91 Z3045 91),Z7179,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u80 Z602 80),Z4528,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1723,(R Z5287 u103 103),Z1723,Z1723⟩,⟨(R u45 Z2386 45),(R (R Z6450 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3454,Z7370,Z3454,Z3454⟩⟩,⟨⟨Z929,Z4676,Z929,Z929⟩,⟨Z1940,Z5538,Z1940,Z1940⟩,⟨(R u49 Z2590 49),Z6757,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3710,(R (R Z7645 u24 24) u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R (R Z7673 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u20 Z1009 20),(R Z4913 u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1972,(R Z5598 u100 100),Z1972,Z1972⟩,⟨(R Z2705 u61 61),Z6811,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u72 Z277 72),Z4122,Z7813,(R u72 Z277 72)⟩,⟨Z1341,(R Z5034 u103 103),Z1341,Z1341⟩,⟨Z2175,(R Z5756 u100 100),Z2175,Z2175⟩,⟨(R Z2887 u128 128),(R (R Z6974 u24 24) u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z510,Z4351,Z510,Z510⟩,⟨(R u29 Z1503 29),Z5172,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2298 45),Z6058,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3183 u61 61),(R (R Z7234 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4562 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1789,Z5439,Z1789,Z1789⟩,⟨(R u49 Z2490 49),Z6498,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3563,Z7515,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7702,(R u65 Z64 65)⟩,⟨Z1120,Z4957,Z1120,Z1120⟩,⟨Z2031,Z5620,Z2031,Z2031⟩,⟨Z2768,Z6831,Z2768,Z2768⟩⟩,⟨⟨(R Z325 u8 8),Z4162,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u91 Z1396 91),Z5069,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2198,(R Z5784 u100 100),Z2198,Z2198⟩,⟨(R Z2967 u60 60),(R (R Z7041 u24 24) u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z556,(R Z4430 u100 100),Z556,Z556⟩,⟨(R u93 Z1535 93),Z5224,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z6184,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3284 64),Z7267,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4595,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1829,Z5474,Z1829,Z1829⟩,⟨(R u113 Z2521 113),Z6580,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3635,Z7547,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4051,Z7742,(R u1 Z101 1)⟩,⟨(R Z1173 u24 24),Z4980,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u72 Z2076 72),Z5648,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2785,Z6851,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4211,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u20 Z1430 20),Z5113,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2229,(R Z5828 u103 103),Z2229,Z2229⟩,⟨Z2990,Z7129,Z2990,Z2990⟩⟩,⟨⟨(R Z587 u16 16),Z4464,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5262,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2358 109),Z6266,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3382,(R (R Z7339 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4650,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1905 109),Z5510,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2555 113),Z6722,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3675,Z7613,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4088,Z7774,(R u20 Z149 20)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5010,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2144,(R Z5727 u103 103),Z2144,Z2144⟩,⟨(R (R Z2839 u103 103) u127 127),Z6875,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z483,Z4247,Z483,Z483⟩,⟨(R u93 Z1487 93),(R Z5148 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2251,Z5980,Z2251,Z2251⟩,⟨(R u124 Z3088 124),Z7202,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z606,Z4534,Z606,Z606⟩,⟨Z1733,Z5294,Z1733,Z1733⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6458 u24 24) u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3460,Z7490,Z3460,Z3460⟩⟩,⟨⟨(R Z933 u84 84),Z4688,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1947,Z5552,Z1947,Z1947⟩,⟨(R u113 Z2604 113),Z6768,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3719,(R (R Z7652 u24 24) u88 88),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R (R Z7657 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z4703,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1953,(R Z5561 u103 103),Z1953,Z1953⟩,⟨(R u113 Z2615 113),Z6773,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4098,Z7783,(R (R Z191 u84 84) u100 100)⟩,⟨Z1310,(R Z5016 u100 100),Z1310,Z1310⟩,⟨Z2157,Z5734,Z2157,Z2157⟩,⟨(R u64 Z2845 64),Z6918,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z499,Z4320,Z499,Z499⟩,⟨(R u93 Z1492 93),(R Z5153 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2267 u60 60),Z6000,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7208,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z615,Z4540,Z615,Z615⟩,⟨Z1755,Z5303,Z1755,Z1755⟩,⟨(R u109 Z2421 109),(R (R Z6468 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3467,(R (R Z7502 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,Z7689,(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z4922,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1981,Z5603,Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4140,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1350,Z5042,Z1350,Z1350⟩,⟨Z2182,(R (R Z5763 u100 100) u103 103),Z2182,Z2182⟩,⟨(R (R Z2892 u88 88) u128 128),Z6982,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z519,Z4364,Z519,Z519⟩,⟨(R u29 Z1508 29),Z5179,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,Z7241,Z3209,Z3209⟩⟩,⟨⟨Z714,(R Z4568 u100 100),Z714,Z714⟩,⟨(R Z1817 u103 103),Z5457,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2509 113),Z6540,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,Z7520,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,Z7709,(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),Z4962,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2038,(R Z5628 u103 103),Z2038,Z2038⟩,⟨Z2773,Z6836,Z2773,Z2773⟩⟩,⟨⟨Z343,Z4171,Z343,Z343⟩,⟨(R u91 Z1406 91),Z5093,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2209,Z5798,Z2209,Z2209⟩,⟨(R u124 Z2975 124),Z7085,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z567,(R Z4440 u103 103),Z567,Z567⟩,⟨(R u29 Z1556 29),(R Z5237 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2331 45),Z6200,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,Z7309,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z813 80),Z4604,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1834,(R Z5486 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2527 49),Z6602,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3644,(R (R Z7568 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4069,Z7749,(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),Z4985,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2090 45),(R Z5712 u100 100),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u63 Z2801 63),Z6859,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4218,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5122,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨Z2237,Z5841,Z2237,Z2237⟩,⟨(R (R Z3023 u27 27) u60 60),Z7145,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z593,Z4519,Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5270 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3427,Z7353,Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4656,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1928,Z5519,Z1928,Z1928⟩,⟨Z2575,Z6741,Z2575,Z2575⟩,⟨Z3688,(R (R Z7637 u24 24) u88 88),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7662 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u20 Z993 20),Z4904,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1961,Z5568,Z1961,Z1961⟩,⟨Z2628,Z6795,Z2628,Z2628⟩⟩,⟨⟨Z244,Z4104,Z7798,Z244⟩,⟨Z1323,Z5022,Z1323,Z1323⟩,⟨Z2161,Z5741,Z2161,Z2161⟩,⟨Z2852,Z6950,Z2852,Z2852⟩⟩,⟨⟨Z503,(R Z4332 u100 100),Z503,Z503⟩,⟨(R u93 Z1496 93),Z5161,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2274 124),Z6016,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7220,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4553 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1760 u100 100),Z5426,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2457 u16 16),(R (R Z6476 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3527,(R (R Z7506 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,Z7694,(R u1 Z40 1)⟩,⟨Z1101,Z4928,Z1101,Z1101⟩,⟨Z1990,(R (R Z5609 u100 100) u103 103),Z1990,Z1990⟩,⟨Z2748,(R (R Z6823 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨Z298,(R Z4150 u100 100),Z298,Z298⟩,⟨Z1356,Z5049,Z1356,Z1356⟩,⟨Z2186,(R Z5770 u100 100),Z2186,Z2186⟩,⟨(R u113 Z2921 113),Z6989,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4402,Z542,Z542⟩,⟨(R u93 Z1528 93),Z5188,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z6136,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7251,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4575 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1822,Z5462,Z1822,Z1822⟩,⟨(R u113 Z2513 113),Z6556,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,Z7526,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7733,Z88⟩,⟨Z1146,(R Z4969 u100 100),Z1146,Z1146⟩,⟨Z2047,Z5634,Z2047,Z2047⟩,⟨Z2777,Z6842,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z383 72),Z4182,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1410 91),Z5097,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2214,Z5809,Z2214,Z2214⟩,⟨(R u124 Z2983 124),(R (R Z7095 u24 24) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z574,Z4449,Z574,Z574⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5241,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2335 45),Z6218,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3335,Z7314,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4624 u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1838,Z5492,Z1838,Z1838⟩,⟨(R u49 Z2532 49),Z6616,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,(R (R Z7572 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,Z7757,(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),(R Z5002 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),Z5718,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,Z6864,Z2817,Z2817⟩⟩,⟨⟨Z455,Z4227,Z455,Z455⟩,⟨(R u29 Z1473 29),Z5139,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z5853,Z2241,Z2241⟩,⟨(R u124 (R u91 Z3034 91) 124),Z7174,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z599,(R Z4524 u103 103),Z599,Z599⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5280,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2383 45),Z6428,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3437,Z7362,Z3437,Z3437⟩⟩,⟨⟨Z908,Z4666,Z908,Z908⟩,⟨Z1937,Z5535,Z1937,Z1937⟩,⟨(R u49 Z2579 49),Z6754,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3706,(R (R Z7641 u24 24) u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R (R Z7668 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u20 Z1003 20),Z4910,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1968,Z5577,Z1968,Z1968⟩,⟨(R u124 Z2665 124),(R (R Z6806 u24 24) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z267,Z4114,Z7805,Z267⟩,⟨Z1332,Z5027,Z1332,Z1332⟩,⟨Z2170,(R (R Z5753 u100 100) u103 103),Z2170,Z2170⟩,⟨Z2869,(R (R Z6971 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z507,Z4343,Z507,Z507⟩,⟨Z1500,(R Z5167 u103 103),Z1500,Z1500⟩,⟨(R u124 Z2284 124),Z6034,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7231 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4558 u100 100) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1765,Z5436,Z1765,Z1765⟩,⟨(R u80 Z2476 80),(R (R Z6484 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3540,(R (R Z7510 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7699,(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),Z4953,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2001,(R Z5613 u100 100),Z2001,Z2001⟩,⟨Z2762,(R (R Z6827 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z320,Z4156,Z320,Z320⟩,⟨(R u91 Z1388 91),(R Z5063 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2192,(R Z5777 u100 100),Z2192,Z2192⟩,⟨Z2942,Z7016,Z2942,Z2942⟩⟩,⟨⟨Z551,Z4426,Z551,Z551⟩,⟨(R u93 Z1532 93),Z5217,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z6152,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7259,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4584 u100 100),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1826,(R Z5468 u100 100),Z1826,Z1826⟩,⟨(R u113 Z2517 113),Z6572,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,Z7533,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,Z7738,(R u1 Z92 1)⟩,⟨(R Z1170 u24 24),Z4974,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2070,Z5641,Z2070,Z2070⟩,⟨Z2781,Z6848,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4202,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u20 Z1424 20),Z5109,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2222,(R Z5819 u103 103),Z2222,Z2222⟩,⟨(R u124 Z2987 124),(R (R Z7111 u24 24) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z581,Z4455,Z581,Z581⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5258 u100 100),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u45 Z2339 45),Z6250,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3352,(R (R Z7334 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z822 80),(R Z4636 u103 103),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1844,Z5499,Z1844,Z1844⟩,⟨(R u113 Z2552 113),Z6676,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3671,Z7592,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4084 u100 100),Z7771,(R u65 Z130 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5006,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2133,Z5723,Z2133,Z2133⟩,⟨(R Z2836 u103 103),Z6870,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z472,Z4236,Z472,Z472⟩,⟨(R u93 Z1484 93),Z5143,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2246,Z5960,Z2246,Z2246⟩,⟨(R u124 Z3080 124),Z7180,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 Z603 80),Z4530,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1725,(R Z5288 u103 103),Z1725,Z1725⟩,⟨(R u45 Z2393 45),(R (R Z6452 u24 24) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3455,Z7371,Z3455,Z3455⟩⟩,⟨⟨(R Z930 u84 84),Z4679,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1943,Z5540,Z1943,Z1943⟩,⟨(R u49 Z2591 49),Z6758,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3712,(R (R Z7646 u24 24) u88 88),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3773,(R (R Z7674 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z1042,Z4915,Z1042,Z1042⟩,⟨Z1973,Z5599,Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z6812,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4123,Z7818,(R u72 Z285 72)⟩,⟨Z1344,Z5036,Z1344,Z1344⟩,⟨Z2176,(R Z5757 u100 100),Z2176,Z2176⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6975 u24 24) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z511,Z4352,Z511,Z511⟩,⟨(R u29 Z1504 29),Z5173,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2299 45),Z6068,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3205 u128 128),(R (R Z7235 u24 24) u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z696,(R Z4563 u100 100),Z696,Z696⟩,⟨(R (R Z1812 u100 100) u103 103),Z5441,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2492 49),Z6500,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3564,Z7516,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7705,(R u65 Z65 65)⟩,⟨(R Z1121 u24 24),(R Z4958 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2032,Z5621,Z2032,Z2032⟩,⟨Z2769,Z6832,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z329 72),Z4163,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u91 Z1400 91),Z5071,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2199,(R Z5791 u103 103),Z2199,Z2199⟩,⟨(R Z2969 u60 60),Z7054,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4432 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1536 93),(R Z5225 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2326 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,Z7272,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z807 80),Z4596,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1830,Z5476,Z1830,Z1830⟩,⟨Z2522,Z6584,Z2522,Z2522⟩,⟨Z3637,Z7549,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,Z7743,(R u1 Z102 1)⟩,⟨Z1174,(R Z4981 u100 100),Z1174,Z1174⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5708 u100 100),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2787,Z6853,Z2787,Z2787⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4212,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1440 91),Z5116,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2230,(R Z5830 u103 103),Z2230,Z2230⟩,⟨Z2991,Z7130,Z2991,Z2991⟩⟩,⟨⟨(R Z588 u16 16),(R Z4514 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u80 Z1644 80),Z5263,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2359 109),Z6272,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3384,Z7344,Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4651,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1906 109),Z5512,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2556 113),Z6724,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3679,(R (R Z7633 u24 24) u88 88),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4090 u103 103),Z7776,(R u20 Z161 20)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5012 u100 100),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2146,(R Z5728 u103 103),Z2146,Z2146⟩,⟨Z2840,(R (R Z6905 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z488,Z4248,Z488,Z488⟩,⟨(R u93 Z1488 93),(R (R Z5149 u100 100) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2253,(R (R Z5982 u24 24) u88 88),Z2253,Z2253⟩,⟨(R u124 Z3092 124),(R (R Z7203 u24 24) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u80 Z608 80),Z4535,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1734,Z5296,Z1734,Z1734⟩,⟨(R u45 Z2397 45),(R (R Z6460 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3462,Z7491,Z3462,Z3462⟩⟩,⟨⟨Z934,Z4694,Z934,Z934⟩,⟨Z1948,Z5554,Z1948,Z1948⟩,⟨(R u113 Z2605 113),Z6769,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3724,(R (R Z7653 u24 24) u88 88),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R (R Z7658 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R Z985 u84 84),Z4704,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1956,(R Z5562 u103 103),Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z6774,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4099,Z7784,(R u1 Z195 1)⟩,⟨Z1316,(R Z5017 u100 100),Z1316,Z1316⟩,⟨Z2158,Z5736,Z2158,Z2158⟩,⟨Z2846,Z6946,Z2846,Z2846⟩⟩,⟨⟨Z500,Z4326,Z500,Z500⟩,⟨(R u93 Z1493 93),(R Z5155 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2268 u60 60),Z6004,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7210,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4546,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1756,Z5305,Z1756,Z1756⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6470 u24 24) u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3493,(R (R Z7503 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,Z7690,(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),Z4923,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,Z5604,Z1983,Z1983⟩,⟨Z2731,(R (R Z6820 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z290,Z4146,Z290,Z290⟩,⟨Z1353,Z5043,Z1353,Z1353⟩,⟨Z2183,(R (R Z5764 u100 100) u103 103),Z2183,Z2183⟩,⟨Z2893,Z6984,Z2893,Z2893⟩⟩,⟨⟨Z525,Z4378,Z525,Z525⟩,⟨(R u29 Z1509 29),Z5181,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7248,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z722,(R Z4570 u100 100),Z722,Z722⟩,⟨Z1819,Z5458,Z1819,Z1819⟩,⟨(R u113 Z2510 113),Z6544,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3594,Z7522,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,Z7713,(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),Z4964,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,(R Z5630 u103 103),Z2041,Z2041⟩,⟨Z2774,Z6839,Z2774,Z2774⟩⟩,⟨⟨(R Z352 u103 103),Z4172,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1407 91),(R Z5094 u103 103),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2210,Z5803,Z2210,Z2210⟩,⟨(R u124 Z2976 124),Z7086,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z568,Z4442,Z568,Z568⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5238,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2332 45),Z6202,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3326,Z7310,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4607,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1835,Z5488,Z1835,Z1835⟩,⟨(R u49 Z2528 49),Z6604,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3645,(R (R Z7569 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,Z7751,(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),Z4986,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2107,(R Z5713 u100 100),Z2107,Z2107⟩,⟨(R u63 Z2802 63),Z6860,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4219,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1452 124),Z5123,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2238,Z5843,Z2238,Z2238⟩,⟨(R u124 Z3028 124),Z7146,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z596 80),Z4520,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5272 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2364 109),Z6412,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3430,Z7354,Z3430,Z3430⟩⟩,⟨⟨Z883,Z4658,Z883,Z883⟩,⟨Z1931,(R Z5532 u100 100),Z1931,Z1931⟩,⟨(R u49 Z2576 49),Z6748,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3689,(R (R Z7638 u24 24) u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R (R Z7663 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u20 Z997 20),Z4906,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1962,Z5572,Z1962,Z1962⟩,⟨(R u20 Z2647 20),Z6800,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z247,Z4107,Z7799,Z247⟩,⟨Z1327,Z5023,Z1327,Z1327⟩,⟨Z2162,Z5743,Z2162,Z2162⟩,⟨(R u64 Z2854 64),Z6954,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z504,Z4334,Z504,Z504⟩,⟨(R u93 Z1497 93),Z5163,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2275,Z6020,Z2275,Z2275⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7227 u24 24) u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4555 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1761 u100 100),Z5429,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u80 Z2468 80),(R (R Z6478 u24 24) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3528,(R (R Z7507 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,Z7695,(R u1 Z41 1)⟩,⟨Z1105,Z4932,Z1105,Z1105⟩,⟨Z1996,(R Z5610 u100 100),Z1996,Z1996⟩,⟨Z2749,(R (R Z6824 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨Z300,(R Z4151 u100 100),Z300,Z300⟩,⟨Z1357,Z5052,Z1357,Z1357⟩,⟨Z2187,(R Z5772 u100 100),Z2187,Z2187⟩,⟨(R u113 Z2927 113),Z6992,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u91 Z546 91),Z4403,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1529 93),Z5211,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2319 109),Z6138,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7255,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4576 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1823,(R Z5464 u100 100),Z1823,Z1823⟩,⟨(R u113 Z2514 113),Z6560,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,Z7528,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,Z7734,(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z4970,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2053 u8 8),Z5636,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2778,Z6843,Z2778,Z2778⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4183,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1411 91),Z5098,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2217,Z5812,Z2217,Z2217⟩,⟨(R u124 Z2984 124),(R (R Z7107 u24 24) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z575,Z4450,Z575,Z575⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5242,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u45 Z2336 45),Z6220,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3337,(R (R Z7320 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z819 80),(R Z4626 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1840,Z5494,Z1840,Z1840⟩,⟨(R u113 Z2549 113),Z6632,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3653,Z7582,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,Z7760,(R u65 Z127 65)⟩,⟨Z1200,Z5003,Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z5719,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,Z6865,Z2820,Z2820⟩⟩,⟨⟨Z459,Z4230,Z459,Z459⟩,⟨(R u29 Z1474 29),(R Z5140 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,Z5855,Z2242,Z2242⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z7176 u24 24) u88 88),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z600,Z4526,Z600,Z600⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5281,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2384 45),Z6432,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3451,Z7363,Z3451,Z3451⟩⟩,⟨⟨Z926,Z4667,Z926,Z926⟩,⟨Z1938,Z5536,Z1938,Z1938⟩,⟨(R u49 Z2587 49),Z6755,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3707,(R (R Z7643 u24 24) u88 88),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R Z7669 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u20 Z1004 20),(R Z4911 u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1969,Z5579,Z1969,Z1969⟩,⟨(R (R Z2677 u84 84) u100 100),Z6807,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R Z270 u8 8),Z4115,Z7806,(R Z270 u8 8)⟩,⟨Z1333,(R Z5031 u103 103),Z1333,Z1333⟩,⟨Z2171,(R Z5754 u100 100),Z2171,Z2171⟩,⟨Z2872,(R (R Z6972 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z508,Z4344,Z508,Z508⟩,⟨(R u29 Z1501 29),(R Z5168 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2287 124),(R (R Z6054 u24 24) u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3158,(R (R Z7232 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4559 u100 100) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1770,Z5437,Z1770,Z1770⟩,⟨(R u80 Z2479 80),(R (R Z6486 u24 24) u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3542,Z7512,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3856,Z7700,(R u65 Z62 65)⟩,⟨(R Z1118 u24 24),Z4955,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2003,(R Z5615 u100 100),Z2003,Z2003⟩,⟨Z2763,Z6829,Z2763,Z2763⟩⟩,⟨⟨(R Z322 u8 8),(R Z4159 u103 103),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1394 91),Z5067,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2193,(R Z5779 u100 100),Z2193,Z2193⟩,⟨Z2946,Z7017,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z554 91),Z4427,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1533 93),Z5218,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2323 109),Z6154,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3278 64),Z7265,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z776,(R Z4592 u103 103),Z776,Z776⟩,⟨Z1827,(R Z5469 u100 100),Z1827,Z1827⟩,⟨(R u113 Z2518 113),Z6574,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,Z7536,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,Z7739,(R u1 Z99 1)⟩,⟨(R Z1171 u24 24),Z4975,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u72 Z2071 72),Z5643,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2782,Z6849,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z392 72),Z4203,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1425,Z5110,Z1425,Z1425⟩,⟨Z2223,(R Z5823 u103 103),Z2223,Z2223⟩,⟨(R u124 Z2988 124),(R (R Z7112 u24 24) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z585,Z4462,Z585,Z585⟩,⟨(R u93 Z1593 93),Z5259,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2356 109),Z6252,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3359,(R (R Z7335 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4643 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨(R u113 Z2553 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3672,Z7605,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z139,Z4086,Z7772,Z139⟩,⟨(R u93 Z1286 93),Z5007,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R Z5725 u103 103),Z2136,Z2136⟩,⟨(R (R Z2837 u103 103) u127 127),Z6871,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z475,Z4239,Z475,Z475⟩,⟨(R u93 Z1485 93),Z5144,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2247,Z5964,Z2247,Z2247⟩,⟨(R u124 Z3086 124),Z7181,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 Z604 80),Z4531,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1729,(R Z5290 u103 103),Z1729,Z1729⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6454 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3456,Z7372,Z3456,Z3456⟩⟩,⟨⟨(R Z931 u84 84),Z4686,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1945,(R Z5544 u100 100),Z1945,Z1945⟩,⟨(R u113 Z2602 113),Z6761,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3715,(R (R Z7647 u24 24) u88 88),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3774,(R (R Z7676 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),Z4916,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,(R Z5600 u103 103),Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z6813,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4131,Z7819,(R u72 Z286 72)⟩,⟨Z1345,Z5037,Z1345,Z1345⟩,⟨Z2177,(R Z5759 u100 100),Z2177,Z2177⟩,⟨(R Z2889 u88 88),(R (R Z6976 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z512,Z4355,Z512,Z512⟩,⟨(R u29 Z1505 29),Z5174,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3206 u128 128),Z7238,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4564 u100 100),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5454 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2505 49),Z6506,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,Z7517,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7706,(R u65 Z66 65)⟩,⟨Z1128,Z4959,Z1128,Z1128⟩,⟨Z2033,Z5623,Z2033,Z2033⟩,⟨Z2770,Z6833,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z332 72),Z4166,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1401 91),Z5089,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2203,(R Z5792 u103 103),Z2203,Z2203⟩,⟨Z2971,(R (R Z7056 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u91 Z558 91),Z4434,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1552,(R Z5227 u103 103),Z1552,Z1552⟩,⟨(R u109 Z2328 109),Z6193,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,Z7273,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4599,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1831,Z5477,Z1831,Z1831⟩,⟨(R u49 Z2523 49),Z6586,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3639,Z7550,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,Z7745,(R u1 Z103 1)⟩,⟨Z1187,Z4982,Z1187,Z1187⟩,⟨Z2083,(R (R Z5709 u100 100) u103 103),Z2083,Z2083⟩,⟨(R u63 Z2795 63),Z6856,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z406,(R Z4214 u100 100),Z406,Z406⟩,⟨(R u91 Z1442 91),(R Z5117 u100 100),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2232,(R Z5833 u103 103),Z2232,Z2232⟩,⟨Z2992,Z7131,Z2992,Z2992⟩⟩,⟨⟨(R Z590 u16 16),(R Z4515 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5264,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2360 109),(R (R Z6354 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3385,Z7345,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4652,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1920 u103 103),Z5515,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2557 113),Z6725,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3680,(R (R Z7634 u24 24) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4092 u103 103),Z7777,(R Z163 u8 8)⟩,⟨(R u93 Z1299 93),(R (R Z5013 u100 100) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,(R Z5730 u103 103),Z2150,Z2150⟩,⟨Z2841,Z6907,Z2841,Z2841⟩⟩,⟨⟨Z489,Z4314,Z489,Z489⟩,⟨(R u93 Z1489 93),(R Z5150 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2255,(R (R Z5984 u24 24) u88 88),Z2255,Z2255⟩,⟨(R u124 Z3093 124),Z7204,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 Z609 80),Z4536,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1735,Z5298,Z1735,Z1735⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6462 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3463,Z7495,Z3463,Z3463⟩⟩,⟨⟨Z936,Z4695,Z936,Z936⟩,⟨Z1949,Z5555,Z1949,Z1949⟩,⟨(R u113 Z2612 113),Z6770,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3726,(R (R Z7654 u24 24) u88 88),Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32033 ok32033)
