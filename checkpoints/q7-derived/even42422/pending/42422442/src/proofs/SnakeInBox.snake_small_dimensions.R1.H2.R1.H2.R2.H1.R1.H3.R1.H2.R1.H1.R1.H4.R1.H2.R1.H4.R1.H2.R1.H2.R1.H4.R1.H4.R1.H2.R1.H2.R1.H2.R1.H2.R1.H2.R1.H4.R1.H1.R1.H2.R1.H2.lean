import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s36128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 1153051256911921172) (lf 57349)) (node (lf 8412526040113757855906) (lf 918833290969448500) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 9371909852132142661672) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 1130537660042870852) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454789) (lf 3391821) (lf 1098968476817080356) (lf 92918464454789)) (node (lf 11611234443) (lf 1080987068958376032) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 9298059828740921819182) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943819) (lf 738665111048454152) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171591) (lf 3506559) (lf 1153029269094957112) (lf 1171591)) (node (lf 3691421747) (lf 9371756716550672252944) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 9371954901322555981888) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584194665) (lf 1153002877862707212) (lf 7584194665) (lf 7584194665))) (node (node (lf 5972877321) (lf 1135014318951071772) (lf 1099005860212703302) (lf 5972877321)) (node (lf 3825655861) (lf 9297969746852769595420) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 1130485979774369812) (lf 761939) (lf 761939)) (node (lf 7986815033) (lf 882783597659455502) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1335443) (lf 3277077) (lf 882787995705966614) (lf 1335443)) (node (lf 100617059360903) (lf 1008906383028650038) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744825) (lf 9297969755648862617644) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 138004682096720) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3318163) (lf 8707908128071660404772) (lf 13624270987)) (node (lf 130304812884109) (lf 7379400270195359711248) (lf 130304812884109) (lf 130304812884109)) (node (lf 118760746287240) (lf 8265006135112823734324) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507057873101) (lf 828737102924939272) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 139273) (lf 864780748316999696) (lf 9076770962947600744504) (lf 139273)) (node (lf 93091568025198314593337364) (lf 7527172381168909221904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832836757) (lf 8855446079352376918102) (lf 14832836757) (lf 14832836757)) (node (lf 16443662515) (lf 882782498147827724) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946329101) (lf 1008913530189774888) (lf 140753058463824) (lf 1946329101)) (node (lf 106115288719529) (lf 8855337961075482624028) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 137998776188950) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 8560262105793049591822) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 747687703466000420) (lf 13221568645)) (node (lf 57728185999399) (lf 1080969471201927232) (lf 57728185999399) (lf 57728185999399)) (node (lf 55530505183301) (lf 8855337969871575646252) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040927463) (lf 1130537662727225452) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 3195245) (lf 882796791127900198) (lf 95117487743109)) (node (lf 131403384938639) (lf 8855193839290336739344) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 8855301946572114755638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007367613317292) (lf 74772159971336) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161207443) (lf 1134986279256350736) (lf 140750642266180) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 9298167898639304491024) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 137997836746760) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443547829) (lf 9002983962463372509196) (lf 16443547829) (lf 16443547829))) (node (node (lf 237585) (lf 918828887084392492) (lf 9076870070726705397868) (lf 237585)) (node (lf 2056381) (lf 6420241649148895789096) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 1130537657895387172) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 9002749779680795328532) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3522875) (lf 9076626836764408348708) (lf 2617434119)) (node (lf 128105521160359) (lf 1144024267454660680) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736550504451858498) (lf 8855247898978539700270) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 128108608430249) (lf 7231790284410349322248) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961448974183116652550) (lf 3424633) (lf 1107976775717748774) (lf 9961448974183116652550)) (node (lf 4362444841) (lf 7084333429808762830864) (lf 4362444841) (lf 4362444841)) (node (lf 1654926) (lf 7896107289032050409536) (lf 1654926) (lf 1654926)) (node (lf 140203907735727) (lf 1153040260990173192) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282159251) (lf 864780749122306076) (lf 9076861041537218084932) (lf 12282159251)) (node (lf 101717107957911) (lf 7895981168451274506268) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 1130531059214909452) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 8707601871202370748430) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1400995) (lf 864786790463569966) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 9371765736944066543656) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 138001057972280) (lf 1892581) (lf 1892581)) (node (lf 141304359002305) (lf 8707745989688981749780) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 7231862349700968775702) (lf 1106053)) (node (lf 1368103) (lf 1008905283517022260) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 138003205521478) (lf 7047258149) (lf 7047258149))) (node (node (lf 756683911430455428) (lf 3211601) (lf 1044925280483409956) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 1144037461594194016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 8265105211006091182126) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930667) (lf 9002749773083725561864) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361898509) (lf 702640711203520528) (lf 1062950674377523256) (lf 44531361898509)) (node (lf 16308936883) (lf 7896026197850478526480) (lf 16308936883) (lf 16308936883)) (node (lf 1990867) (lf 9298077857433082495048) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 6789140486433576091660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 729109) (lf 774711505823563816) (lf 1108015258624950342) (lf 729109)) (node (lf 3825655849) (lf 8264961085922410414108) (lf 3825655849) (lf 3825655849)) (node (lf 680011) (lf 1130511268542185492) (lf 680011) (lf 680011)) (node (lf 7852466233) (lf 9002893891570336563214) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 872488965) (lf 3391773) (lf 82468741365782) (lf 872488965)) (node (lf 8486285992611741450374) (lf 1135007172595253302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151800) (lf 8264961094718503436332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 1130531064315183192) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3514795) (lf 1153049058962374692) (lf 42333143965709)) (node (lf 1062952877763674252) (lf 8855139796094808195088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679563) (lf 8265042163909842763828) (lf 1679563) (lf 1679563)) (node (lf 132507057823949) (lf 8707691939896383438856) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 79724190736521) (lf 900827137522073616) (lf 9076861034940148318264) (lf 79724190736521)) (node (lf 134702591025331) (lf 9298059812248247402512) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443482309) (lf 9298240000213807661152) (lf 16443482309) (lf 16443482309)) (node (lf 9224480056519836713138) (lf 76971183226892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121508719730829) (lf 1135014319756378152) (lf 1099009158747635792) (lf 121508719730829)) (node (lf 105565532897448) (lf 8855355975473992138780) (lf 105565532897448) (lf 105565532897448)) (node (lf 6241755165) (lf 1130537656955863062) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347516) (lf 9076861011850404134926) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074183301) (lf 3244337) (lf 8781397866791225835556) (lf 11074183301)) (node (lf 7046766629) (lf 1144019869408149568) (lf 7046766629) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 1130538762373087342) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 3162479) (lf 8707745999584586399782) (lf 112711552868493)) (node (lf 1071961176664260750) (lf 6641602564839673528336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 9298059833138968330294) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324271) (lf 1098953083654291464) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3556941829) (lf 1144003925214478352) (lf 1071964470836330564) (lf 3556941829)) (node (lf 9002857885867424645268) (lf 9372080975723843518480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 1130534357481406472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896983) (lf 1153051256375050252) (lf 7986896983) (lf 7986896983))) (node (node (lf 6509797393) (lf 1008900880973979692) (lf 6509797393) (lf 6509797393)) (node (lf 1466539) (lf 7527046293573482151976) (lf 1466539) (lf 1466539)) (node (lf 6510321745) (lf 1130511269750145062) (lf 6510321745) (lf 6510321745)) (node (lf 14093884496544365527102) (lf 7231952420594004721684) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 7969876235535350530084) (lf 10134560903)) (node (lf 128104447385737) (lf 1008918473160097859) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736550504384708614) (lf 8264961095818015064110) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789159081) (lf 8707529810309797806088) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1215997189231337478) (lf 3219847) (lf 9003056034351061729318) (lf 1215997189231337478)) (node (lf 7583834157) (lf 8264925050528321617936) (lf 7583834157) (lf 7583834157)) (node (lf 62127843418185) (lf 9371846814931498893376) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 1153049057083326472) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642887) (lf 900805692213452828) (lf 129749620490310) (lf 14429642887)) (node (lf 135802102669463) (lf 9371720694350722990108) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 1130538755796418572) (lf 5973401673) (lf 5973401673)) (node (lf 140204310192311) (lf 1153011674090078222) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274414894044227608610) (lf 963865983540813870) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559197) (lf 8855301938875533361192) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 1130534360702631992) (lf 1876131) (lf 1876131)) (node (lf 141304224686305) (lf 1098959680724058132) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 9076536757075279380502) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1080962874132160564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564855) (lf 8855220876281263800364) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 138005084799046) (lf 7852564549) (lf 7852564549))) (node (node (lf 900812294115631238) (lf 3408215) (lf 1107975676206120996) (lf 900812294115631238)) (node (lf 7315234853) (lf 1135039055815114819) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874249) (lf 9298167915131978907694) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930564993069) (lf 747672309632122888) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 139279) (lf 774698305241579536) (lf 972878680488017976) (lf 139279)) (node (lf 1482805) (lf 9371765723749927010320) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 9372026963314640552008) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731837160) (lf 9002749775282748817420) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 729097) (lf 864783498371137576) (lf 1071975465952673872) (lf 729097)) (node (lf 4362543157) (lf 7527136358968959959068) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130531059751780372) (lf 1810643) (lf 1810643)) (node (lf 1693418338862694456) (lf 1098956382189174798) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 1062931982679932950) (lf 2483134469)) (node (lf 2751782949) (lf 918839882200670272) (lf 2751782949) (lf 2751782949)) (node (lf 565315) (lf 7527136367765052981292) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1130538760896692312) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017453136398098436) (lf 3342691) (lf 1153055656032239652) (lf 81000834017453136398098436)) (node (lf 7449468967) (lf 6420223621556246741008) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 9371864822732938641460) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 882780299124572168) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731948680) (lf 963859940119330832) (lf 1153056756886061112) (lf 9731948680)) (node (lf 134702859493557) (lf 8855355968876922372112) (lf 134702859493557) (lf 134702859493557)) (node (lf 990910679371776148) (lf 1130480481410842632) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8389566517) (lf 972854491232206860) (lf 8389566517) (lf 8389566517))) (node (node (lf 120958896808076) (lf 810742501865848876) (lf 9076861052532334362712) (lf 120958896808076)) (node (lf 516147) (lf 8855401011470265925660) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 1130504672546062372) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 8707538824106122330132) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1105927) (lf 3424565) (lf 7231952429390097743908) (lf 1105927)) (node (lf 3825541129) (lf 918844280247222339) (lf 3825541129) (lf 3825541129)) (node (lf 112713432342661) (lf 8855446056262632734764) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584161895) (lf 140754334695542) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552966797) (lf 3441009) (lf 1044926379994955814) (lf 112711552966797)) (node (lf 3154485265) (lf 7527046280379342618640) (lf 3154485265) (lf 3154485265)) (node (lf 130306960629901) (lf 8265105215404137693238) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503584177088541540398) (lf 1044909887320621064) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 12147925139) (lf 774708756574732316) (lf 8560262135479863541828) (lf 12147925139)) (node (lf 65424767508503) (lf 8264898035527627112476) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 1130481581190922252) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800631) (lf 6051207674188580175886) (lf 8523800631) (lf 8523800631))) (node (node (lf 794689) (lf 1135001675037114412) (lf 794689) (lf 794689)) (node (lf 1548349) (lf 7084333443002902364200) (lf 1548349) (lf 1548349)) (node (lf 15101296856) (lf 1130531060959739942) (lf 15101296856) (lf 15101296856)) (node (lf 140204310388927) (lf 8560117993903508357140) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 9002893903664964468772) (lf 11208417415)) (node (lf 1044928033423917192) (lf 1135019267223158860) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 7527136368864564609070) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110232232) (lf 675614715594063880) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956871) (lf 3441021) (lf 1153052357631524902) (lf 9731956871)) (node (lf 7583637521) (lf 6715425569931664982032) (lf 7583637521) (lf 7583637521)) (node (lf 62127843418129) (lf 9298077853035035983936) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1153055654153191432) (lf 1974385) (lf 1974385))) (node (node (lf 188437) (lf 963859940924637212) (lf 17180524614) (lf 188437)) (node (lf 7010591510958326464662) (lf 8264925057125391384604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794713) (lf 1130504671069667342) (lf 794713) (lf 794713)) (node (lf 1144050111280234678) (lf 7231952417295469838350) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 99517413531813) (lf 1080959579020197934) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 8265042157312772997160) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 138001863196740) (lf 1892515) (lf 1892515)) (node (lf 1157564759124345056) (lf 1071938082557263892) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 828744800177422358) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 864791188510081078) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 2089151) (lf 7379508371979579588652) (lf 2089151) (lf 2089151)) (node (lf 16443580645) (lf 127550328799259) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3539287) (lf 8781623046772594769956) (lf 9597722763)) (node (lf 130303739125901) (lf 6420169578360718196752) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 8855256909476329340980) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722466349) (lf 8707610875103090622472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361882121) (lf 878297594512916496) (lf 1098979471933440056) (lf 44531361882121)) (node (lf 64325255864341) (lf 8265006115321614434320) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443400389) (lf 8855446073854818779212) (lf 16443400389) (lf 16443400389)) (node (lf 1990771) (lf 828739302619283468) (lf 1990771) (lf 1990771))) (node (node (lf 237595) (lf 918826693899681832) (lf 1062977062656868432) (lf 237595)) (node (lf 532537) (lf 9298023790048298139676) (lf 532537) (lf 532537)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 1062927584633421838) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 9076861016248450646038) (lf 4630814725)) (node (lf 3825541159) (lf 1008911880586788928) (lf 3825541159) (lf 3825541159)) (node (lf 1614019) (lf 9298023798844391161900) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1130537662458789992) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 3309929) (lf 8560118003799113007142) (lf 95118293049483)) (node (lf 96218744414351) (lf 7379454313390888255504) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 7379562420672666271798) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 8781532959386884407304) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 1062957271447289924) (lf 10134659219)) (node (lf 103915996881045) (lf 8855401004873196158992) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854576788) (lf 1130494775062216712) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16443662517) (lf 1098955282677628940) (lf 16443662517) (lf 16443662517))) (node (node (lf 1228942) (lf 878307491996762156) (lf 9076861061328427384936) (lf 1228942)) (node (lf 94905178124558540946620442) (lf 9298167905236374257692) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810589) (lf 1130522264732368932) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131196) (lf 738671708118220820) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 8560118002699601379364) (lf 4764803079)) (node (lf 101716168335525) (lf 963880284506996808) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758931077) (lf 9372080991117006307372) (lf 13758931077) (lf 13758931077)) (node (lf 7047028777) (lf 8559919828922833928200) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046286980976582794) (lf 3195253) (lf 972868784883367974) (lf 7527046286980976582794)) (node (lf 7583686697) (lf 9297933711458680799248) (lf 7583686697) (lf 7583686697)) (node (lf 8707854107422429315212) (lf 9298167919530025418806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 1107960283043332104) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147925125) (lf 878297595318222876) (lf 8707908145663846449220) (lf 12147925125)) (node (lf 93696104730989123407855638) (lf 6715389547731715719196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135254427492562) (lf 1130504670935449612) (lf 135254427492562) (lf 135254427492562)) (node (lf 69826975260727) (lf 738668408912248846) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 352291) (lf 810743601377476654) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 7379508369780556333096) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 1130538757541249062) (lf 843877) (lf 843877)) (node (lf 1153061709118554302) (lf 9076626827968315326484) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 972867685371658276) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 1135024764781297750) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 9298023799943902789678) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261412394) (lf 6125057697579801018376) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11745222795) (lf 3383707) (lf 7969876246530466807864) (lf 11745222795)) (node (lf 11216124825265393434640) (lf 7896017190651223769104) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 62128917192721) (lf 9298122889031309770816) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 666609716033650700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 188425) (lf 1008913529384468508) (lf 1098997064119550022) (lf 188425)) (node (lf 9076653869361651826838) (lf 7379508363183486566428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 1130531059349127182) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913385) (lf 9002839848374808018958) (lf 7986913385) (lf 7986913385))) (node (node (lf 125906229469349) (lf 1144021519413788718) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 8855355982071061905448) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1130522266879852612) (lf 1990851) (lf 1990851)) (node (lf 1157563658807279808) (lf 9002983966861419020308) (lf 1157563658807279808) (lf 1157563658807279808)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 9076897043945958047764) (lf 90117)) (node (lf 8412490009117514285188) (lf 918841538447507508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341879) (lf 8855446054063609479208) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 1130538759554515012) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499205) (lf 3457357) (lf 1107975676206039076) (lf 110510650499205)) (node (lf 15772000427) (lf 1135030262339436640) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 9371846805035894243374) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 7969732104954111623176) (lf 16040943787) (lf 16040943787))) (node (node (lf 1433743) (lf 3539327) (lf 101160439038008) (lf 1433743)) (node (lf 7717969971) (lf 7084369458605781860368) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 9372026958916594040896) (lf 1728595) (lf 1728595)) (node (lf 7584194641) (lf 7231799293808627335180) (lf 7584194641) (lf 7584194641))) (node (node (lf 5973155863) (lf 1144003926019784732) (lf 1108013059601662022) (lf 5973155863)) (node (lf 3825655861) (lf 7084369465202851627036) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 1130493676355878932) (lf 778323) (lf 778323)) (node (lf 7986683961) (lf 8560172033800502018062) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1597587) (lf 3424537) (lf 7969876227838769135638) (lf 1597587)) (node (lf 127005875364007) (lf 1008906378532118582) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728441) (lf 7084369473998944649260) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 138005084799056) (lf 15906676901) (lf 15906676901))) (node (node (lf 909820592747806859) (lf 3375457) (lf 8781695104366632828964) (lf 909820592747806859)) (node (lf 846771849111306380) (lf 7526974222785304559632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 127556839309448) (lf 8855301945472603127860) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507057873069) (lf 828737103596027912) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435957257) (lf 864770297789153296) (lf 9076843020541638803512) (lf 5435957257)) (node (lf 93091568025198314593222676) (lf 7896107262643771342864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443449541) (lf 9298167937122211463254) (lf 16443449541) (lf 16443449541)) (node (lf 16577880275) (lf 7969876222341210996748) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663780156267462668) (lf 1080956280485314600) (lf 1071986461069115472) (lf 85837127663780156267462668)) (node (lf 106115288703145) (lf 9298059818845317169180) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389402717) (lf 137998776270870) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 9002983963562884136974) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 7969741127546529169444) (lf 10000375941)) (node (lf 57727112241161) (lf 1135012670153392192) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336097181701) (lf 9298059827641410191404) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577798375) (lf 1130538762238869612) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787525) (lf 3244397) (lf 882796791798988838) (lf 112709673787525)) (node (lf 855780147877691534) (lf 9297915697060171284496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939107644646129676) (lf 9298023804341949300790) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 972852292208869384) (lf 1957999) (lf 1957999))) (node (node (lf 945853788350218387) (lf 1134996725959720976) (lf 972885277557784644) (lf 945853788350218387)) (node (lf 9002857885867424759956) (lf 9371954874934276915216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317907527) (lf 1130522262853320712) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135041812513980596) (lf 9076770938758344933388) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 532509) (lf 963864889196724268) (lf 9076897092324469669996) (lf 532509)) (node (lf 1564851) (lf 6641602578033813061672) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 1130538757407031332) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 1153011674492731412) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 1153022670682914852) (lf 4764917767)) (node (lf 128104447402121) (lf 1144024264971190339) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027664485213765386246) (lf 7084369475098456277038) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789388489) (lf 666607516339306504) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1215980696489771014) (lf 3449251) (lf 8560262118987189125158) (lf 1215980696489771014)) (node (lf 3020234769) (lf 7379481334988652527632) (lf 3020234769) (lf 3020234769)) (node (lf 15973564558) (lf 8265042170506912530496) (lf 15973564558) (lf 15973564558)) (node (lf 16175194287) (lf 8707908112678497615880) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429642899) (lf 864776894858919964) (lf 1153051260133146692) (lf 14429642899)) (node (lf 135802505339063) (lf 8264916049926136627228) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288983) (lf 1130533258238197772) (lf 6510288983) (lf 6510288983)) (node (lf 135805995245751) (lf 8781388847497343172622) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1466531) (lf 878307492130979886) (lf 1466531) (lf 1466531)) (node (lf 8389107741) (lf 7379562412976084877352) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 1130522266074546232) (lf 1925349) (lf 1925349)) (node (lf 141304358904033) (lf 81369229738004) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 738672807629848598) (lf 1138821)) (node (lf 30239724216359) (lf 1008905279020490804) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581247) (lf 7379481350381815316524) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 138004279394374) (lf 7852630117) (lf 7852630117))) (node (node (lf 900799099506311300) (lf 3244369) (lf 1062939679261327396) (lf 900799099506311300)) (node (lf 1417261) (lf 1144037459110920259) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 8855401021365870575662) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722712141) (lf 1153011673687425032) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1140973577) (lf 878287698908119056) (lf 1098979471933358136) (lf 1140973577)) (node (lf 12282388627) (lf 8264961079325340647440) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 8265105225299742343240) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 7231862344203410636812) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825377289) (lf 783718705078321192) (lf 1108019656671526982) (lf 3825377289)) (node (lf 3825655849) (lf 8855256896282189807644) (lf 3825655849) (lf 3825655849)) (node (lf 1007691) (lf 137998641971220) (lf 1007691) (lf 1007691)) (node (lf 7047159865) (lf 78070694854670) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 1044917583901933590) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1144021519950659638) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441922748) (lf 8855256905078282829868) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 1130533263338471512) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3162467) (lf 9003074047650059616292) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 9297861653864642740240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 8265060178308352278580) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 9076626821371245559816) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 79724123619464) (lf 918823943845543952) (lf 9003083065844430651448) (lf 79724123619464)) (node (lf 134702322573461) (lf 9371846788543219826704) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832672917) (lf 9372026976508780085344) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 1044912086343794700) (lf 2007157) (lf 2007157))) (node (node (lf 103364630315148) (lf 1144006675268616232) (lf 1108016358136594512) (lf 103364630315148)) (node (lf 105565532881064) (lf 9298077833243826683932) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389369885) (lf 1130538756467507222) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 1153052356020912142) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221666949) (lf 3309873) (lf 9002758795676143108132) (lf 13221666949)) (node (lf 31338833158153) (lf 1144019866924638272) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940559313576148996) (lf 9298077842039919706156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 140754334629998) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 3244399) (lf 9002893904764476096550) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 6715389541134645952528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 9371846809433940754486) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541573222) (lf 1107960283043250184) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10182836931262867980292) (lf 1143993478645571600) (lf 1098986069003206724) (lf 10182836931262867980292)) (node (lf 1499191) (lf 7084306414808068325404) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1130537656016338952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 9076897039547911536652) (lf 7986896951) (lf 7986896951))) (node (node (lf 6510092317) (lf 1008913530458210348) (lf 6510092317) (lf 6510092317)) (node (lf 2056371) (lf 8264916056523206393896) (lf 2056371) (lf 2056371)) (node (lf 6510288977) (lf 137999849930790) (lf 6510288977) (lf 6510288977)) (node (lf 115457101795695841518534718) (lf 828743699994705940) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 8560172045895129923620) (lf 11208302727)) (node (lf 128105521160329) (lf 1008918479804039244) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 8855256906177794457646) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 6124994647185017716744) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956875) (lf 3375485) (lf 9076843010646034153510) (lf 9731956875)) (node (lf 7583670289) (lf 8855220860888101011472) (lf 7583670289) (lf 7583670289)) (node (lf 44535388905489) (lf 7896125303430559924288) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452463) (lf 9003074032256896827400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429905047) (lf 900827138327379996) (lf 130849266335814) (lf 14429905047)) (node (lf 100617327796375) (lf 7084333436405832597532) (lf 100617327796375) (lf 100617327796375)) (node (lf 729175) (lf 140754333827084) (lf 729175) (lf 729175)) (node (lf 135805189939383) (lf 7231871352502177021966) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274378863047984037892) (lf 1008901984982138926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 9298023796645367906344) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 1130537659237564472) (lf 1925351) (lf 1925351)) (node (lf 141304224686273) (lf 1107966880113016852) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 747680006213517334) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 1135006073083625524) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325175) (lf 9297942734051098345516) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 138005219033158) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812294115631236) (lf 3424599) (lf 140748494864420) (lf 900812294115631236)) (node (lf 7315234829) (lf 1144052854756982908) (lf 7315234829) (lf 7315234829)) (node (lf 57730333745161) (lf 9371954891426951331886) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722662989) (lf 747672310303211528) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5435957263) (lf 878296495001272336) (lf 1044936275599687736) (lf 5435957263)) (node (lf 64324987412517) (lf 7379562399781945344016) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564352197) (lf 9372081006510169096264) (lf 14564352197) (lf 14564352197)) (node (lf 132507124990184) (lf 6789149493632830849036) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 729145) (lf 900812295390167080) (lf 1098997064119550032) (lf 729145)) (node (lf 3825639465) (lf 7896071240443822080028) (lf 3825639465) (lf 3825639465)) (node (lf 1810635) (lf 1130533258775068692) (lf 1810635) (lf 1810635)) (node (lf 1693418338057388088) (lf 1107963581578133518) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 1071939182068891670) (lf 4630618117)) (node (lf 31338833174565) (lf 918841539252813888) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 7896071249239915102252) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 140754334449752) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 3178857) (lf 1153056755543883812) (lf 86321394720907)) (node (lf 7449468943) (lf 6641584550441164013584) (lf 7449468943) (lf 7449468943)) (node (lf 42336231399437) (lf 8855446060660679245876) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 7969876220142187741192) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731932296) (lf 963849490866397200) (lf 107757508804676) (lf 9731932296)) (node (lf 101716973625493) (lf 9298077826646756917264) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854691476) (lf 1130484879457419272) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13724936101522781798452) (lf 1044912086343876620) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 990895282651824268) (lf 819749701120606252) (lf 1153055659521900632) (lf 990895282651824268)) (node (lf 516123) (lf 9298122869240100470812) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 1130511269615927332) (lf 15101304989) (lf 15101304989)) (node (lf 141304224653533) (lf 6125057704176870785044) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 828752496087728164) (lf 1006706695)) (node (lf 7046897705) (lf 918844288233209928) (lf 7046897705) (lf 7046897705)) (node (lf 13490495621) (lf 9298167914032467279916) (lf 13490495621) (lf 13490495621)) (node (lf 7584161893) (lf 6051162634893771505672) (lf 7584161893) (lf 7584161893))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 1062940778772873254) (lf 6346382602072256233604)) (node (lf 7583686701) (lf 7895981161854204739600) (lf 7583686701) (lf 7583686701)) (node (lf 1062970472097464516) (lf 8855401025763917086774) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735787) (lf 1062924286098538504) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339626117) (lf 878296495806578716) (lf 8707836088069808390212) (lf 99516339626117)) (node (lf 65424633159703) (lf 9371702679952213475356) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 1130484879725854732) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798679) (lf 6125057700878335901710) (lf 7986798679) (lf 7986798679))) (node (node (lf 6510092305) (lf 1144008874291871788) (lf 6510092305) (lf 6510092305)) (node (lf 4362575925) (lf 7379481348182792060968) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652184) (lf 1130533259983028262) (lf 140752589652184) (lf 140752589652184)) (node (lf 1153061709118619886) (lf 8707691946493453205524) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1122313) (lf 3211591) (lf 9076680879959936892964) (lf 1122313)) (node (lf 8560118005452542083208) (lf 1135019269370642508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 7896071250339426730030) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992018976014504) (lf 675614716265152520) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11745239183) (lf 3473789) (lf 1153055656166457382) (lf 11745239183)) (node (lf 7583834129) (lf 7084360451406527102992) (lf 7583834129) (lf 7583834129)) (node (lf 62128917192777) (lf 9371864829330008408128) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 1153056753664835592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675913) (lf 963856087936163868) (lf 1044953867785797702) (lf 1543675913)) (node (lf 9076653869361651925158) (lf 8855220867485170778140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729161) (lf 1130511268139532302) (lf 729161) (lf 729161)) (node (lf 1112522164304265398) (lf 828740402130911246) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 95119098552453) (lf 1135002771931029550) (lf 95119098552453) (lf 95119098552453)) (node (lf 12684992669) (lf 8855337967672552390696) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 138001863278660) (lf 1990891) (lf 1990891)) (node (lf 1157564759124345024) (lf 1098959680724140052) (lf 1157564759124345024) (lf 1157564759124345024))))) (node (node (node (node (lf 1204363) (lf 3211535) (lf 8560117995003019984918) (lf 1204363)) (node (lf 100617059377319) (lf 900827140072210486) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581121) (lf 7527082324569524437036) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 127551604064336) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3359067) (lf 9002983975657512042532) (lf 11476770955)) (node (lf 103915460010125) (lf 6641530507245635469328) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 7379562419573154644020) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 9002758780282980319240) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 139277) (lf 810737552788455440) (lf 1107986671322398776) (lf 139277)) (node (lf 64324987297813) (lf 8855301925681393827856) (lf 64324987297813) (lf 64324987297813)) (node (lf 14161584277) (lf 9298167931624653324364) (lf 14161584277) (lf 14161584277)) (node (lf 7986913395) (lf 8707691942095406694412) (lf 7986913395) (lf 7986913395))) (node (node (lf 221203) (lf 918841537642201128) (lf 1071984262045827152) (lf 221203)) (node (lf 466985) (lf 9371810766343270563868) (lf 466985) (lf 466985)) (node (lf 2056395) (lf 140754333892628) (lf 2056395) (lf 2056395)) (node (lf 1007723) (lf 1098956382189256718) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 6789149506826970382372) (lf 9463472261)) (node (lf 2751782921) (lf 1008911876090257472) (lf 2751782921) (lf 2751782921)) (node (lf 1663171) (lf 9371810775139363586092) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 1130538761970434152) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093899) (lf 3342697) (lf 8707691956389057855526) (lf 112710479093899)) (node (lf 131403384971431) (lf 7527028265980833103888) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132458639373) (lf 7527136373262611120182) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855504637150434525356) (lf 9002893888271801679880) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 1080953530431176720) (lf 1071964470836248644) (lf 12013707411)) (node (lf 134702859460757) (lf 9298122862643030704144) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 1130504670667014152) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1107962482066587660) (lf 16980549861) (lf 16980549861))) (node (node (lf 1556630) (lf 900814494413422636) (lf 9076897090125446414440) (lf 1556630)) (node (lf 1564861) (lf 9371954881531346681884) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1130531060825522212) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 7969732111551181389844) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543626759) (lf 3522871) (lf 8707691955289546227748) (lf 1543626759)) (node (lf 92919941079177) (lf 1008916280780783688) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369543813) (lf 7084360467899201519662) (lf 15369543813) (lf 15369543813)) (node (lf 108807456308923179341512744) (lf 8707493781512778776584) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 1044926379995037734) (lf 7527046286980775231620)) (node (lf 4362461201) (lf 9371720687753653223440) (lf 4362461201) (lf 4362461201)) (node (lf 1062970472097415308) (lf 9371954895824997842998) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194343) (lf 140746615816200) (lf 16175194343) (lf 16175194343))) (node (node (lf 810733704834072708) (lf 810737553593761820) (lf 9003056050843736145988) (lf 810733704834072708)) (node (lf 93696104703966975552176150) (lf 7084324429206577840156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118761685926038) (lf 1130511268005314572) (lf 118761685926038) (lf 118761685926038)) (node (lf 65428660084791) (lf 738668409583337486) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 417827) (lf 819750800632234030) (lf 417827) (lf 417827)) (node (lf 4094074909) (lf 7084369471799921393704) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 140754334040102) (lf 876645) (lf 876645)) (node (lf 1148555360443678910) (lf 882786895523250196) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 92918464454791) (lf 3424585) (lf 1044925280483328036) (lf 92918464454791)) (node (lf 3154485291) (lf 1135024762163740739) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 9371810776238875213870) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 6789140484234552836104) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171595) (lf 3408255) (lf 8560172056890246201400) (lf 1171595)) (node (lf 11216124835161132302352) (lf 8264952072126085890064) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 12396716465226405969936) (lf 9371909865326282195008) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584211049) (lf 8559955859918876213260) (lf 7584211049) (lf 7584211049))) (node (node (lf 466967) (lf 1080953531236483100) (lf 1108004263508508742) (lf 466967)) (node (lf 9076653868811560468630) (lf 7527082315773431414812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 1130534357884059662) (lf 15101272265) (lf 15101272265)) (node (lf 7986913369) (lf 9076626824669780443150) (lf 7986913369) (lf 7986913369))) (node (node (lf 99517413499013) (lf 819754099167117364) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 9298077839840896450600) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1130531062973005892) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 9076843000750429503508) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 1153055654958497812) (lf 90119)) (node (lf 8412526037914533249156) (lf 963869287243235380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 9372026945722454507560) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 140754334285892) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261111941) (lf 3490125) (lf 140748494782500) (lf 110512261111941)) (node (lf 11745452171) (lf 1135030259721961539) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 7896125293534955274286) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 8560027915313891016712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 702640709056036880) (lf 972878680487936056) (lf 1187857)) (node (lf 12282405043) (lf 7379517363785671557136) (lf 12282405043) (lf 12282405043)) (node (lf 7718232147) (lf 9372081002112122585152) (lf 7718232147) (lf 7718232147)) (node (lf 7584161873) (lf 675616915288408076) (lf 7584161873) (lf 7584161873))) (node (node (lf 172041) (lf 1144000075715338268) (lf 140753058463814) (lf 172041)) (node (lf 4362543159) (lf 7379517370382741323804) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 1130494775867523092) (lf 778315) (lf 778315)) (node (lf 7852597337) (lf 8707745986390446866446) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 8560172038198548529174) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 1008913531129298998) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115624304824) (lf 7379517379178834346028) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 138005219033168) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3408225) (lf 9003056033251550101540) (lf 1155085)) (node (lf 1062952877763674276) (lf 7895909104260166680592) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 127557845983368) (lf 9298023803242437673012) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104127639757) (lf 7969822176946659196936) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5435957257) (lf 878307490117713936) (lf 1153049060304551992) (lf 5435957257)) (node (lf 101716973740197) (lf 8265042144118633463824) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564237461) (lf 9371954913417183887446) (lf 14564237461) (lf 14564237461)) (node (lf 16577880243) (lf 8560172032700990390284) (lf 16577880243) (lf 16577880243))) (node (node (lf 121506572181645) (lf 1080971124227833896) (lf 1099008059235991632) (lf 121506572181645)) (node (lf 105565532897460) (lf 9371846795140289593372) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321693) (lf 1130531059885998102) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 9003056021156922195982) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3178801) (lf 8560036937906308562980) (lf 11074117765)) (node (lf 3825541157) (lf 1135012667535679552) (lf 3825541157) (lf 3825541157)) (node (lf 11953940561512800755778) (lf 9371846803936382615596) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638257831) (lf 140754334613612) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293082253) (lf 3309933) (lf 7969876236634862157862) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 9371702673355143708688) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 9371810780636921724982) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929839) (lf 1044909887320539144) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 1134986279256612880) (lf 1044942872669454404) (lf 1220629)) (node (lf 9002839869819446395028) (lf 9298239956233342550032) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1130531058946473992) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 9076842996352382992396) (lf 2023543) (lf 2023543))) (node (node (lf 794653) (lf 963864884029186092) (lf 1153056760912593012) (lf 794653)) (node (lf 1564843) (lf 7084324435803647606824) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 140754334023716) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529086) (lf 6789149498030877360148) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 882795691616272420) (lf 4765048839)) (node (lf 101716168319113) (lf 1144024269602144328) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736542807803314182) (lf 7379517380278345973806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789388457) (lf 666607517010395144) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448974183116652550) (lf 3539321) (lf 9076770953051996094502) (lf 9961448974183116652550)) (node (lf 7583670313) (lf 7527055287578597376016) (lf 7583670313) (lf 7583670313)) (node (lf 1949838) (lf 8855337980866691924032) (lf 1949838) (lf 1949838)) (node (lf 17114718443) (lf 9003056017858387312648) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145171) (lf 878307490923020316) (lf 118753162035270) (lf 118209782145171)) (node (lf 101717107859607) (lf 8855211860285916020764) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 1130534357749841932) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 9002749776382260445198) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351717) (lf 900827139535339566) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 7527136365566029725736) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 1130531062167699512) (lf 1990885) (lf 1990885)) (node (lf 141304358904001) (lf 1044916484390305812) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 7969732112650693017622) (lf 1204357)) (node (lf 30239724199943) (lf 1008913530995081268) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114341567) (lf 7527055302971760164908) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 138004547862598) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 3342673) (lf 1071946878650286116) (lf 7379454313395251101828)) (node (lf 7315234859) (lf 1144037463741677664) (lf 7315234859) (lf 7315234859)) (node (lf 57730333810761) (lf 9371909855430677545006) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792478797) (lf 6789149491433807593480) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1140973577) (lf 756694357259911184) (lf 1107986671322316856) (lf 1140973577)) (node (lf 16308953267) (lf 8855256889685120040976) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 9298167929425630068808) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363561) (lf 738667309400621068) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5972860937) (lf 810740302842593320) (lf 1044953867785797712) (lf 5972860937)) (node (lf 466999) (lf 9371765730346996776988) (lf 466999) (lf 466999)) (node (lf 614427) (lf 137998642053140) (lf 614427) (lf 614427)) (node (lf 1693418338862825560) (lf 1044913185855422478) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 1107967979624644630) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 900825483422728227) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922744) (lf 9297978762848117375020) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 1130534362850115672) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217805837) (lf 3195235) (lf 9076861023945032040484) (lf 42334217805837)) (node (lf 1433647) (lf 9371648630159615164432) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 8855355988668131672116) (lf 1925323) (lf 1925323)) (node (lf 139104396091597) (lf 1153022668803866632) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79724123619464) (lf 918813493921603600) (lf 1153052358839484472) (lf 79724123619464)) (node (lf 103916265447589) (lf 7896125277042280857616) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443285653) (lf 9372081019704308629600) (lf 16443285653) (lf 16443285653)) (node (lf 8389566579) (lf 1062926485121712140) (lf 8389566579) (lf 8389566579))) (node (node (lf 120956816359564) (lf 1144021519011135528) (lf 1108019656671526992) (lf 120956816359564)) (node (lf 516157) (lf 9371864809538799108124) (lf 516157) (lf 516157)) (node (lf 1843421) (lf 140754333909014) (lf 1843421) (lf 1843421)) (node (lf 14020088513050138345532) (lf 6789077440436839301140) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 9076545771971115532324) (lf 13221798021)) (node (lf 57728185999397) (lf 1144021520621748288) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940561512599404548) (lf 9371864818334892130348) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108016365787996326) (lf 1130538762775740532) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 112710479093893) (lf 3285391) (lf 91264834388006) (lf 112710479093893)) (node (lf 3154485289) (lf 7084324422609508073488) (lf 3154485289) (lf 3154485289)) (node (lf 121509793800333) (lf 9298077847537477845046) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332567834670) (lf 140746615734280) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 99516339626131) (lf 1144021517400522768) (lf 1107993268392165444) (lf 99516339626131)) (node (lf 31339772698647) (lf 7379454319987958022172) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 1130538755527983112) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 6051198666989325418510) (lf 8523800679) (lf 8523800679))) (node (node (lf 532497) (lf 1080958479508570156) (lf 532497) (lf 532497)) (node (lf 2056363) (lf 8855211866882985787432) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 137999850012710) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358953199) (lf 828743700665794580) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 8707745998485074772004) (lf 10134610055)) (node (lf 828755251310133384) (lf 1080976068271767619) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453701) (lf 9371765740242601426990) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461608) (lf 6789077433839769534472) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731956875) (lf 3391869) (lf 1153049059096592422) (lf 9731956875)) (node (lf 4362412049) (lf 9297942718657935556624) (lf 4362412049) (lf 4362412049)) (node (lf 62128917192781) (lf 8265060184905422045248) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 9076861008551869251592) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145159) (lf 918820090991370268) (lf 134148203872326) (lf 118209782145159)) (node (lf 135801968418967) (lf 7379481341585722294300) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288969) (lf 1130493675953225742) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365782) (lf 9076545759876487626766) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88255274414891845003001860) (lf 1008901980485607470) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 7527172394363048755240) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 1130538758749208632) (lf 1990887) (lf 1990887)) (node (lf 141304224555201) (lf 1044916484390387732) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 747680006884605974) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1144013272338382900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564847) (lf 9371729710346070769708) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 17181925446) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3473751) (lf 8560262117887677497380) (lf 1138699)) (node (lf 59926403915789) (lf 6198808649475800924176) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 7084369478396991160372) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930637) (lf 7969741112153366380552) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435957263) (lf 783715955024183312) (lf 1062950674377605176) (lf 5435957263)) (node (lf 31339638464533) (lf 7527136352371890192400) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449555) (lf 8855401037858544992332) (lf 16443449555) (lf 16443449555)) (node (lf 140753663541480) (lf 747674509326467084) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5973155849) (lf 900827139132686376) (lf 1108004263508508752) (lf 5973155849)) (node (lf 466997) (lf 8265006121918684200988) (lf 466997) (lf 466997)) (node (lf 2056413) (lf 1130534358286712852) (lf 2056413) (lf 2056413)) (node (lf 1693417238545760312) (lf 972855590743834638) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 1107967979624726550) (lf 2483200005)) (node (lf 22542605918217) (lf 963875884313002048) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 8265006130714777223212) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1130533264412213352) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743115) (lf 3211625) (lf 7231952430489609371686) (lf 95117487743115)) (node (lf 61026049810471) (lf 6715371526736136437776) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 9298167918430513791028) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 8560172030501967134728) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 1008895936393117712) (lf 972885277557702724) (lf 1204243)) (node (lf 134702591025317) (lf 9371864802941729341456) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070428668052) (lf 1130485978969063432) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549875) (lf 1062926485121794060) (lf 16980549875) (lf 16980549875))) (node (node (lf 12819030159) (lf 864785697394393132) (lf 1153056759033544792) (lf 12819030159)) (node (lf 417835) (lf 9371909845535072895004) (lf 417835) (lf 417835)) (node (lf 1810637) (lf 137999715713060) (lf 1810637) (lf 1810637)) (node (lf 141304224653501) (lf 6789140490831622602772) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 828752496758816804) (lf 1543577607)) (node (lf 7046766601) (lf 963880282359513160) (lf 7046766601) (lf 7046766601)) (node (lf 125907571875973) (lf 9371954890327439704108) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584161865) (lf 630578719320277000) (lf 7584161865) (lf 7584161865))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 1098969576328708134) (lf 7526974222789667537028)) (node (lf 4362461225) (lf 8264916043329066860560) (lf 4362461225) (lf 4362461225)) (node (lf 990904631520952460) (lf 9371909859828724056118) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194347) (lf 1071931485487497224) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312389) (lf 783715955829489692) (lf 8781623064364780814404) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 6420241642551826022428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 1130493675819008012) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 6789140487533087719438) (lf 7986798647) (lf 7986798647))) (node (node (lf 303139) (lf 1144008871808360492) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 8264925063722461151272) (lf 4362575901) (lf 4362575901)) (node (lf 17181712604) (lf 1130534359494672422) (lf 17181712604) (lf 17181712604)) (node (lf 9445881521099734106302) (lf 8781478922788425629716) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4899086345) (lf 3227975) (lf 1153029267752779812) (lf 4899086345)) (node (lf 1044936279962468488) (lf 1144026463994478659) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852103) (lf 8265006131814288850990) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 8707538817509052563464) (lf 1925227) (lf 1925227))) (node (node (lf 1187983) (lf 3506557) (lf 882806686732550200) (lf 1187983)) (node (lf 11215908652483279650832) (lf 7379508356586416799760) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 53331750363153) (lf 8265105220901695832128) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946257) (lf 639588118269378572) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825393685) (lf 1008895937198424092) (lf 1062968266563715142) (lf 3825393685)) (node (lf 9076653869361651925142) (lf 9371729701549977747484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 137998239318030) (lf 15101272279) (lf 15101272279)) (node (lf 1144050110474928310) (lf 7969822180245194080270) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 125905692598437) (lf 1144009973803499566) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091053) (lf 9371846801737359360040) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 972885277557686299) (lf 1925315) (lf 1925315)) (node (lf 1157564759124213952) (lf 1107966880113098772) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1335435) (lf 3244303) (lf 9076626829067826954262) (lf 1335435)) (node (lf 127005338443943) (lf 918834384642531382) (lf 127005338443943) (lf 127005338443943)) (node (lf 532541) (lf 8264952087519248678956) (lf 532541) (lf 532541)) (node (lf 15638241445) (lf 138004279394384) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3391835) (lf 9076770951952484466724) (lf 13624254603)) (node (lf 130304812884133) (lf 6715317483540607893520) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 7527136372163099492404) (lf 128107668906121) (lf 128107668906121)) (node (lf 110016382146554406048989228) (lf 1153012773199069192) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435957261) (lf 878300893047848976) (lf 140749837041720) (lf 5435957261)) (node (lf 93089501971846011145191444) (lf 9298023783451228373008) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832836805) (lf 9372026965513663807564) (lf 14832836805) (lf 14832836805)) (node (lf 16577896691) (lf 1153022669072302092) (lf 16577896691) (lf 16577896691))) (node (node (lf 221195) (lf 963877533915988008) (lf 1099005860212703312) (lf 221195)) (node (lf 106115288719541) (lf 7896107269240841109532) (lf 106115288719541) (lf 106115288719541)) (node (lf 137453719142602) (lf 1130494776001740822) (lf 137453719142602) (lf 137453719142602)) (node (lf 2072827) (lf 1107963581578215438) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 7231871364596804927524) (lf 10000343173)) (node (lf 7046766631) (lf 1008913531800387648) (lf 7046766631) (lf 7046766631)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 140754334580840) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835723) (lf 3391851) (lf 9002839861568947552294) (lf 112711552835723)) (node (lf 131403384971407) (lf 7895963147455695224848) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 7896071254737473241142) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 9076680864566774104072) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161191059) (lf 1080943082922860560) (lf 1098986069003124804) (lf 14161191059)) (node (lf 134702322458773) (lf 9371909838938003128336) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 1130511267736879112) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 140746884251660) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1556622) (lf 900814488306475052) (lf 1153055660595642472) (lf 1556622)) (node (lf 1548467) (lf 9372026939125384740892) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 1130533259848810532) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513899808129212) (lf 8560027921910960783380) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 8781478931584518651940) (lf 2617368583)) (node (lf 128104447402149) (lf 1080973869248479299) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 7379508373079091216430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 1152999579059339272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046286980976582788) (lf 3375481) (lf 1062940778772955174) (lf 7527046286980976582788)) (node (lf 7583834159) (lf 6641611572038928285712) (lf 7583834159) (lf 7583834159)) (node (lf 16040681615) (lf 9372026953419035902006) (lf 16040681615) (lf 16040681615)) (node (lf 132507192058031) (lf 8560262102494514708488) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 819744752848519196) (lf 9076843027138708570180) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7379472334386467536924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135254427492502) (lf 137998105100300) (lf 135254427492502) (lf 135254427492502)) (node (lf 69826975031351) (lf 7969732108252646506510) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 878301994572759086) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 7896026211044618059816) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 1130511270958104632) (lf 876647) (lf 876647)) (node (lf 141304359002353) (lf 882786896194338836) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 110510650499207) (lf 3457353) (lf 1062939679261245476) (lf 110510650499207)) (node (lf 7181033515) (lf 1144031961552699459) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964745) (lf 7896107279136445759534) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 7231862342004387381256) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 3441023) (lf 8707746009480191049784) (lf 11745222795)) (node (lf 11216124835160998084624) (lf 8855247882485865283600) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 12396716473473078755344) (lf 8855446067257749012544) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584211025) (lf 8707529812508821061644) (lf 7584211025) (lf 7584211025))) (node (node (lf 729111) (lf 1080949679992627228) (lf 140751984590918) (lf 729111)) (node (lf 1515577) (lf 8264952078723155656732) (lf 1515577) (lf 1515577)) (node (lf 123159866687688) (lf 1130538755930636302) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986913337) (lf 1153022669206519822) (lf 7986913337) (lf 7986913337))) (node (node (lf 125906229502117) (lf 864790095440904244) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 9371864816135868874792) (lf 4362592303) (lf 4362592303)) (node (lf 1597603) (lf 1130533261996294212) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 9003074038853966594068) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 6789140491931134230550) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 963869282075697204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 9372080988917983051816) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 16844980294) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261177481) (lf 3178833) (lf 972867685371740196) (lf 110512261177481)) (node (lf 15772016811) (lf 1135030264486920288) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 8855355985369596788782) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 8707601867903835865096) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 734172510832263184) (lf 1044936275599605816) (lf 1140973581)) (node (lf 12148170899) (lf 7527091316375616405520) (lf 12148170899) (lf 12148170899)) (node (lf 1761491) (lf 8855355999663247949896) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510992464) (lf 9076473701182937939980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 466965) (lf 1144021518205829148) (lf 1099008059235991622) (lf 466965)) (node (lf 4362543159) (lf 7896026204447548293148) (lf 4362543159) (lf 4362543159)) (node (lf 778267) (lf 1130504671472320532) (lf 778267) (lf 778267)) (node (lf 7852597305) (lf 8781532962685419290638) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1089541) (lf 3375389) (lf 8707745990788493377558) (lf 1089541)) (node (lf 8486322024707362447522) (lf 1080963977066709046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 7527091331768779194412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 17181925456) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3490145) (lf 9076843009546522525732) (lf 24740957921293)) (node (lf 1062944631225090188) (lf 8264843985735028801552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181279307) (lf 9371810779537410097204) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091621) (lf 8560117987306438590472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 663569) (lf 900799095143686160) (lf 9003074058645175894072) (lf 663569)) (node (lf 101716973740181) (lf 8855337954478412857360) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443449493) (lf 9372026971011221946454) (lf 16443449493) (lf 16443449493)) (node (lf 16309182643) (lf 9002893890470824935436) (lf 16309182643) (lf 16309182643))) (node (node (lf 121508719730837) (lf 1134999476013858856) (lf 1108015258624950352) (lf 121508719730837)) (node (lf 101717040857256) (lf 8265060165114212745244) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369933) (lf 1130534358420930582) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 9076842997451894620174) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221601413) (lf 3211569) (lf 8707610890496253411364) (lf 13221601413)) (node (lf 2751766537) (lf 1135014321366990912) (lf 2751766537) (lf 2751766537)) (node (lf 11953832472922519257092) (lf 7896125292435443646508) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577847527) (lf 1130537662861443182) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479126669) (lf 3342701) (lf 8560172046994641551398) (lf 112710479126669)) (node (lf 1071952929991475342) (lf 6420241635954756255760) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 8265042165009354391606) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 1062924286098456584) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3557007381) (lf 1135014318145765392) (lf 1062957271447371844) (lf 3557007381)) (node (lf 9002857884217955877012) (lf 9372026932528314974224) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 1130533257969762312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800691) (lf 9076861010750892507148) (lf 8523800691) (lf 8523800691))) (node (node (lf 4362313745) (lf 1008900885470511148) (lf 4362313745) (lf 4362313745)) (node (lf 2056383) (lf 7379472340983537303592) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 1130504672680280102) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902398014) (lf 747678906701889556) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 882795692287361060) (lf 9597689991)) (node (lf 128105521160357) (lf 963882476215304259) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 7896026214343152943150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474212521) (lf 7969660047360073564168) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1215997189231337482) (lf 3187075) (lf 1153040263003439142) (lf 1215997189231337482)) (node (lf 4362444817) (lf 7895990169053459496976) (lf 4362444817) (lf 4362444817)) (node (lf 53331750395977) (lf 9298059838636526469184) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 9076842994153359736840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12282159239) (lf 900809546141335580) (lf 127550328799302) (lf 12282159239)) (node (lf 135802102669479) (lf 9297933718055750565916) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 1130537656284774412) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 9076536752677232869390) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29140078370853) (lf 918841538044854318) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 8265006128515753967656) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 1130533261190987832) (lf 1876163) (lf 1876163)) (node (lf 141304358772929) (lf 1062930883168223252) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 8560027923010472411158) (lf 1335429)) (node (lf 56628540203047) (lf 1080962877555081268) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 8264925065921484406828) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 138004682096710) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812293645844612) (lf 3359063) (lf 1098968476817162276) (lf 900812293645844612)) (node (lf 3020201997) (lf 1135039058432458864) (lf 3020201997) (lf 3020201997)) (node (lf 48933703852041) (lf 8855446057362144362542) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792478765) (lf 7231871349203642138632) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44531361898505) (lf 774708755769425936) (lf 140749836959800) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 9297978747454954586128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 9371954905720602493000) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 738667310071709708) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 466953) (lf 819747502097350696) (lf 1062968266563715152) (lf 466953)) (node (lf 4362543157) (lf 7379562406379015110684) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 1130522263658627092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693418338862825528) (lf 1062927584633339918) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 1044917583902015510) (lf 4630585349)) (node (lf 1384489) (lf 900825483422752832) (lf 1384489) (lf 1384489)) (node (lf 140750441906360) (lf 7379562415175108132908) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986815079) (lf 1130537661385048152) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017446539126980612) (lf 3228003) (lf 9076897052742051069988) (lf 81000834017446539126980612)) (node (lf 3154436111) (lf 6346436645261274316816) (lf 3154436111) (lf 3154436111)) (node (lf 1663115) (lf 9298077846437966217268) (lf 1663115) (lf 1663115)) (node (lf 139104396091565) (lf 882780298453483528) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731948684) (lf 918841536031588368) (lf 1153055657374416952) (lf 9731948684)) (node (lf 103916265447573) (lf 8265060158517142978576) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854691524) (lf 9372081028500401651824) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389566565) (lf 1107962482066505740) (lf 8389566565) (lf 8389566565))) (node (node (lf 120958896808084) (lf 783720904101576748) (lf 9076843038133824847960) (lf 120958896808084)) (node (lf 499739) (lf 8265105201110486532124) (lf 499739) (lf 499739)) (node (lf 15101305037) (lf 1130494776941264932) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 675621313334919188) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7231862348606289805445) (lf 3391797) (lf 1153012775078117412) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 918844280247222307) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758963909) (lf 8265105209906579554348) (lf 13758963909) (lf 13758963909)) (node (lf 1908841) (lf 140754334679156) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3342703) (lf 972868784883286054) (lf 112711552835717)) (node (lf 4362461229) (lf 7379472327789397770256) (lf 4362461229) (lf 4362461229)) (node (lf 130305886822541) (lf 9371864823832450269238) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 972852292208951304) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10537312403) (lf 756694358065217564) (lf 140750642348100) (lf 10537312403)) (node (lf 65424767508519) (lf 7895963154052764991516) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 140754333794312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800663) (lf 666610814874189838) (lf 8523800663) (lf 8523800663))) (node (node (lf 794641) (lf 1080958476085649452) (lf 794641) (lf 794641)) (node (lf 1126004373065187498) (lf 6715398561528040243240) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 141302345474265) (lf 1130522264866586662) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358887615) (lf 7969822183543728963604) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 8781532974780047196196) (lf 11208351879)) (node (lf 1044936279962468516) (lf 1080976073842098252) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964805) (lf 7379562416274619760686) (lf 48933166964805) (lf 48933166964805)) (node (lf 1049465172316979368) (lf 7231799291609604079624) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956871) (lf 3416479) (lf 9076861025044543668262) (lf 9731956871)) (node (lf 7583834153) (lf 9371729694952907980816) (lf 7583834153) (lf 7583834153)) (node (lf 53331750395921) (lf 8855355995265201438784) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372026984762366017710) (lf 1153051256106614792) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870385950048390) (lf 918841536836894748) (lf 135247849717830) (lf 963870385950048390)) (node (lf 135801968320663) (lf 7895990175650529263644) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 1130494775464869902) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365750) (lf 1153012773601722382) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88255274414894044026257412) (lf 1008913530592428078) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 7896107275837910876200) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 140754334187576) (lf 1892547) (lf 1892547)) (node (lf 141303419248833) (lf 1062930883168305172) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1153012774138593302) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 864791194952532022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 138003205521488) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3490135) (lf 8707836070477622345764) (lf 1006739467)) (node (lf 130303739125925) (lf 6346382602065745772560) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 7379517383576880857140) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 8560036922513145774088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140957193) (lf 783705504496336912) (lf 1071957873766563896) (lf 1140957193)) (node (lf 64325255864357) (lf 7896071233846752313360) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564352149) (lf 9371909871923351961676) (lf 14564352149) (lf 14564352149)) (node (lf 140753663525096) (lf 7231952416195958210572) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10330573028832359645192) (lf 918826688060915747) (lf 140751984590928) (lf 10330573028832359645192)) (node (lf 4362543145) (lf 8855301932278463594524) (lf 4362543145) (lf 4362543145)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 1044913185855504398) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 9076843001849941131286) (lf 4630683653)) (node (lf 57727112241189) (lf 963875879145463872) (lf 57727112241189) (lf 57727112241189)) (node (lf 680003) (lf 8855301941074556616748) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1130534363923857512) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787531) (lf 3228009) (lf 828753596270444582) (lf 112709673787531)) (node (lf 61026049777679) (lf 7084306408210998558736) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 9298239976024551850036) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167116) (lf 8707745983091911983112) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1543675923) (lf 1008885487811190800) (lf 1044942872669372484) (lf 1543675923)) (node (lf 134702591025301) (lf 8265105194513416765456) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269451923604) (lf 1130493675550572552) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139104664576181) (lf 1071933684510752780) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12751913102) (lf 864785690951942188) (lf 8781713156148537688168) (lf 12751913102)) (node (lf 417819) (lf 8855446047466539712540) (lf 417819) (lf 417819)) (node (lf 2072797) (lf 137999715794980) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 738671707447132180) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 7969822192339821985828) (lf 2617319431)) (node (lf 57728185999369) (lf 963880277192015939) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369609413) (lf 9372026947921477763116) (lf 15369609413) (lf 15369609413)) (node (lf 7584161833) (lf 630578719991365640) (lf 7584161833) (lf 7584161833))) (node (node (lf 7527046280383705464964) (lf 3178869) (lf 1107976775717666854) (lf 7527046280383705464964)) (node (lf 3154452497) (lf 8855211853688846254096) (lf 3154452497) (lf 3154452497)) (node (lf 1062970472097464460) (lf 8855446061760190873654) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090799) (lf 1098953083654373384) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147990677) (lf 783712101566103580) (lf 1153040265016705092) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 6641602571436743295004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 1130494775330652172) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 7231862345302922264590) (lf 7986667575) (lf 7986667575))) (node (node (lf 319523) (lf 1144021519279570988) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 7084360464600666636328) (lf 8389140541) (lf 8389140541)) (node (lf 17181712600) (lf 1130537658029604902) (lf 17181712600) (lf 17181712600)) (node (lf 1153061709118619838) (lf 9002839851673342902292) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 4899282953) (lf 3293511) (lf 90165322760228) (lf 4899282953)) (node (lf 1044936279962452104) (lf 1008923977362178134) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874311) (lf 8855301942174068244526) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 9076473698983914684424) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745239183) (lf 3359103) (lf 882806687403638840) (lf 11745239183)) (node (lf 11216124835161132335144) (lf 7527082309176361648144) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 62127843385361) (lf 8855401031261475225664) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211053) (lf 7231790286609372577804) (lf 7584211053) (lf 7584211053))) (node (node (lf 5972877333) (lf 1008892084880957468) (lf 1071975465952673862) (lf 5972877333)) (node (lf 9076626847213796245654) (lf 7084360458003596869660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 137998239399950) (lf 14564384969) (lf 14564384969)) (node (lf 9372058511608756486326) (lf 8560117990604973473806) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517145063557) (lf 1144009971319988270) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091037) (lf 7896125290236420390952) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 972885279906660420) (lf 1925283) (lf 1925283)) (node (lf 1157564758318907584) (lf 8707836061681529323540) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1597579) (lf 3326223) (lf 882787995034877974) (lf 1597579)) (node (lf 100616656707719) (lf 963877534855512118) (lf 100616656707719) (lf 100616656707719)) (node (lf 532537) (lf 8855247897879028072492) (lf 532537) (lf 532537)) (node (lf 16443613413) (lf 138004547862608) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3440987) (lf 1153040262869221412) (lf 11476787339)) (node (lf 130303739076749) (lf 7084252365015470014480) (lf 130303739076749) (lf 130303739076749)) (node (lf 127557845983428) (lf 7896071253637961613364) (lf 127557845983428) (lf 127557845983428)) (node (lf 139104396091627) (lf 7231952413996934955016) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5435957261) (lf 819744752043212816) (lf 8560262128882793775160) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 9371810759746200797200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443482329) (lf 9372081008709192351820) (lf 16443482329) (lf 16443482329)) (node (lf 16443662547) (lf 882782497476739084) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 1008898686447255592) (lf 1108013059601662032) (lf 1286173)) (node (lf 101717107974313) (lf 8265042150715703230492) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 1130504671606538262) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 140747018469390) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 747687702794911780) (lf 11074084997)) (node (lf 31338833174537) (lf 1080969474624847936) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 7896107278036934131756) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1130534364192292972) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 3457387) (lf 1153022670817132582) (lf 86321394720901)) (node (lf 131404458746023) (lf 8264898028930557345808) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 8265006136212335362102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 1153029265873731592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 1080971122617221136) (lf 1107993268392083524) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 8855446040869469945872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 137997836664840) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 8707836057283482812428) (lf 16980549813) (lf 16980549813))) (node (node (lf 12751913102) (lf 918828892922937388) (lf 1153056760107286632) (lf 12751913102)) (node (lf 1548459) (lf 9372080982320913285148) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 1130534359360454692) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 8707601874500905631764) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 9002839860469435924516) (lf 4764852231)) (node (lf 101716168335497) (lf 1135017065582231619) (lf 101716168335497) (lf 101716168335497)) (node (lf 56630687899719) (lf 8264952088618760306734) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404841) (lf 6789068426640514777096) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3408249) (lf 1098969576328790054) (lf 1171471)) (node (lf 7583686673) (lf 6715398548333900709904) (lf 7583686673) (lf 7583686673)) (node (lf 1949898) (lf 7527172407557188288576) (lf 1949898) (lf 1949898)) (node (lf 17114734831) (lf 8707836055084459556872) (lf 17114734831) (lf 17114734831))) (node (node (lf 5838921751) (lf 819740898585133084) (lf 9003074065242245660740) (lf 5838921751)) (node (lf 101717107957927) (lf 7527046286976412385308) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254360342678) (lf 137998105182220) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204310421719) (lf 8560027918612425900046) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1368227) (lf 864786796906020910) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 8264961092519480180776) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 138001057890360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002337) (lf 8560172037099036901396) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 110512261111943) (lf 3375437) (lf 1071946878650204196) (lf 110512261111943)) (node (lf 11745468587) (lf 1080987066810892384) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 8265042160611307880494) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 738665110377365512) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 3473791) (lf 9002893914660080746552) (lf 11745222791)) (node (lf 1466419) (lf 9297969740255699828752) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078722576) (lf 9298167925027583557696) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722695761) (lf 9002677717688710758412) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825393673) (lf 1134996726765027356) (lf 1062977062656868422) (lf 3825393673)) (node (lf 35737953558581) (lf 8855247889082935050268) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 140754333843470) (lf 778333) (lf 778333)) (node (lf 7986815065) (lf 882783596988366862) (lf 7986815065) (lf 7986815065))) (node (node (lf 6641602578041397330052) (lf 864790088998453300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 8855401018067335692328) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 1130534361507938372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 9076861015148939018260) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p36128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10421c812f00ce0094285859c83d7365c26584c5099e1ad4258862108720a2c264870b0e464a9c2f8862b0c8219248cf8e3b1e8a46ec8759183024e075c872804120060f9c7a18425256e4aac09782970502019c85380250062184c11881eb10661ffc40b80b103423fec09e859c9e871f3c7a187f0a56f0f9c0208e3b087245e421252ab85460f3c1328325040945e62ce81bb028201a401280890502099415150e5886601948cf81271e8a3b9c014823b08f24af2391c4390e45400e3fc8f43a5561672418c07910623d06474880c9b2f132c26284cf01a21ad43108439051613243858723254e18ac32492b71b2e3d0430287851e86389496191949e873d0c23b8e13258645ea7a1c705200617448728f430ff208f408f841b0cb60bf445b884991b62122801c4990a4a144c5d0859d1ad206846cc4ff98cb608547a5d1db11653d068d68f4b23161c1423b8e4d0b3a113c28d8ba10342400a6cbc7790efe365c3cf859d089e144c28d91931e8245e49638ff89b2f365c3f852c991ce21126cbc779089e174428985250b3a4ad47088d671b2e4b1e382847703422e82962c12702363ce295bc4cb098a133c35a870b02661ba43f885d1256e4b0e289859ca5734a2c95c8078a5834a5c44352bf88664af623292bb80f221c495cc8e710154ade95a92b10e0a049c2278b26a56b388c959c7791c494ac624884771a7d4abe13f82c2a55b37ac18a8d96a54f132c26284cf0d6a1884385872725521e7c3e792a70b3a47e41f387f92557144c2e852a98fe61bbc1f39252a54f10e42ff92a58f4214242ce51d980ce1382393c4cb098a1ad431084390e16077414e82970bfe1e848ec87cf0e4d47663d086ef23b21c9e1e787270b391c8e3e686470fe61bbc1f3827f054607742ff87a10e461672945c43303ae20ec43882170eae119a264c61f0e161ec435b84c909964a2c29185d0a547125c335528b8f621c2c3f8879f25154a86320866ca53f147c921529d871a0e6465c44c98c3e1c2c3d886b709924a42470c8f10f22201640288e0a53710c422444618866118294cc82f252f239c438529583aa07aa3d4c7970f51491608d81271e653eb6034808a8e3f06140bc818f1f591326922879f0e3e187c38587b10d6e132426885158a2a16723d3c7970f4d4a1e3cb83dd0f51491638f870b0c3e1ec435c86b70f621c2c3f885cf0fe649141f3861f01920a7c2648299250a1d0c28a859d078e4a1c21252858f424a12943c329239e0cdc1e7857b012219c494392951b6e37cc6a082490242122c55c52958e0a049c949cb270cb22b02943cd45030a364238fc70b0c3e1ec435b871f0fe216bc943471f8f9e1e7c385861f0f621ae435b92930992134414c82a10ba216741e787f90e3e10941948742a527187c38587b10d6e4a462da9242a51f10c4303848308914a3613f83cea517131426592898a321672943c5d10fe14a1638f859ca5071cfc3dd40dd88321f6206cc0d900160372940c5b5089e135293fc79f0ed21f5a93ec73b0e6a17fa93dc7990e9e1f0a93cc3e10d361eb23dec79f081a1f9c3eb864707d616c43de867b085d49de3cf87e724eb10343ec5273838207345ca52718b761ef2217c79d0f761ef438e861f0bfd10b60ee803f0c4e0cd41328204812710bc1dd842c8123024c0048090a4df01a4048526d91ee228a411c8e3104549ae20b87daa4d3077c1b282610455499e30481ea8fab104c3ea526586de491a931c71d06d21dca930c30d079d497e2da84d6a4bb497488891130efe446a92ed25d231a1e0c8cf525d8f161e048ca525b827205ba3edc79f0fb5496621c81dd009a009292bc5070b3949562da859ca4a709fc15152519166232647388c8a49f492445a524d8c52013422e524b914221b2924c8e91061491e38e8772907304ec1e74803900620e2922c5af248712a426a52418f3e08b4324864b0fb548fe325822aa47b077c116523b8b6620b291cc103059148de0aa9235829e0092919c5f30e8548c6081922f84fe0b22916c5b50a6148ae08181bca4531e7c37687d8a44f0fa421552258a0e14da911c86b2443236c40b48cd87d610aa410c8cd1041230e46d88c2a43f1e743de521d91d221a2447c8f9111d225e4548896a43720144495219912e22a442c52178b7a48561f481b0a42721b44508836a42316ec26c40d18b7a0342906c5bf24191f563cf87d4a41f21a447488b48f1b1e541a7878ca41b0fdc0d8520b8e620f743d552098cf61ae2903c85111c623c2902c27f0589480e321866a8ce717843b746718ce217843395201901223d2469c6470edd201e40388d2a3ff23dc47551fd87ce10928f8c3db23e147ee06681b0a3f307840f183cea3ef09fc15451e5a3ca2c9c1738c40a3eb12ac2ce51f38f3a0fd435a87bea3bf1e5c8ef51f18f2e16ac39887aaa3c30fec8f0482991de20a28f7c1f107da0a8a8f6c1410375213e477884ea3d710ec21e859ca3d30c148f343d587ae0f545d151e784fe0fb41e751e585d20bcc56751e38386073455051e186020d628efc5ab0f55477641791db91ce20ea455c7fd1156177a8ecc41708121fca8ebc139004947562838532a3a723bc47648f791f223da8e8c425077a0dca8e7c3a3239b0f9421251cb87da0a92068c0d1105b0fcc0d84809901220b28e4cf350dee3cda8e3c4ad09bd) (ReplayFast.packedGroup 6 0xeec1f48f75037a03ec069844f2392049c79e4f7587d20f941f5842324ba4bb47ba8f9525df02640694fa58e3a1d0a77ac7d103d6126424d8085010e175c77a87ed08460f9492e8fa525db1c7431287429f4b3dd47d28f949deb126477a52e9877606f2973c0fb00494b7e0b0813f23270d1c1d24fa5813248d406b4fa38822105411647d1893214a43e84ef5a5ca3bd27d0c40f06e13dd68c981131f423dd277ac5ad1de93de62f085e30ddd3dd67ba8f770f0a3de27d0cfa10f161e1c7d14fa19f421e247d25245881606f28e4c1c1039e2d8c0558ba69177218c45d47fd8ffa22ca8c9d193233a46343c49112a32747248c98787222147263c5878522311f4624c849b0fa2049c8e485b90361472646c840b0856473c21283a10236491479887850efe3ce479d86250e3a1d0c96e87b10fd6472496f4f95824e046c9228f310f0a3ce23e8c1eb0932126c03f8085010e3e543e852cf82ae0d0a7cac3c70872102c46c92eb1f2a026406b8025095213342ce813d035d3e5696c8f948fa307ac04280870fa14a3604c80d691db1e7c3ce87f48fa3113c06b8775813206f23b8c7710bda1dd20f5c499093610e403f8085010e07ac3e883e7251a102c8e7842504ca0e8447692e725da4b3c15292c3237e4ba2973c1c1039e4b9c22792eea5cf0a8c13f82df16e123b61f3840b08564b9c34392cf25da0a8c13c827f25be1fac3f281c1039e2dc45c48b7d17762ee418084010ea21cc41ee92870f3223b447588ef11f223ec42e87c70b0e0ee2973c4390e260a9496191bf25d24b7e0e081cf176d47b68f6859c829f053c96652cf8872133c97785b925ce4b3c96f52ef8f6606f2973c4390b7206bc96f851b029e17ec2f8876f25cd4bb60d5852b03614b6e0ef92d38c9608b2946c4990a5148d62d785d0a45f102491747d189321f440f591bf0ba11f46042807f0fa207ac8dfc59309bd1f4646c83f325d610e48df41eb893210e403f808503d617dc3e8852911b20fcc2dc91bf836202e491a81ae8fa307ac33d868307ce4b4a294c5ad0ba107ae24c807f010a07ac29492d70bae2364975928d07e64b643238439036206bc96f80b908221f440128139027a4b6c2ad87768a5312640f585d7087201fc042852925ae46fc46c841125be4bae0e781cd14714ba68e281aea37f12642eb849b087201fc04292d711b20fcc96c91bf25be00848fc859925cf15640b781baa5bf0fcc0d880b9035e00948e2c139037546fe20c81cf039a340465f8751237e46d43c291c4a5af0f9c96ac40b085514a60f592d5251a126424d8085010e0f9c0498265054a0a8c26585b90a52035404c8f94a5ab4a34965c3bf078a10aa0f5c43900fe021404381eb25960f9c96a83c52586109413292df25ad4b962d985d090c30ee44328860a5c70d64970c8fd10af238c42b52df837604e496652dd8c8e1f343b752db8a2216e40a78532a5b316e429681aea5af0f9c22792b8a5ab4b2c1f381eb25a70a9413292d188161092966c5b9035d4b2e0f5849900fe02149468ef507e606bc0d880b925964b3415252cf8f3e47e2966c14f24b14b2e77a83f3035e10e40a792c2a5730a94155828101a948ae20a922aa5531dbc3b6836f0ab53e560938f94a51b16e42d688d8a4e710243774ef58ba223660e792728f67026406a432790e623a446c41eb8e16188424c849b087201fc0428087099207ac35b87b30f6a4aa413283270be2174477a4f9582223e5c7ca87851f353bd63da87b30f3a1c2c95c928d25860a642858ef5258f13742ce4ef5824e046c0888ef4a51b1e7415183cf251a035404c809d09c14a3605c81af02760092193c79d0ba24ae48fc85ff0a1214cc9468729079204ec19382a3004a02e40ad528d8f9a1c9494686eea553497432387cd25514976093925ca58707841408024a57f016495f52bda39e056a95cc7cf08421fda95bc34f042d4aa637785d10fee4a9e2048424a54b016401692bea1cb202c3fec7fd10e211927a1c5090e513bee00b85fe9b2f18fc232c43308c9205e0de81b9082205ba393c43300ca119a391c305079d07ae26584c5254a133c6cb8817248a1c8c09981eb0996131435a8621087213243858f4325561c9c9538efa8e4f133c35a862108721c2c87285ff0e4e078449d82a305de0f9c4904efb8872188495584cf1b2e1c8c40b924502663bec31592a8a557077c32485fe9df71c2c26486210d6a133c26284cb1b2e07ac39188171e86491477d52a98bfe1c9c138890ca54f4a9c76280651d2d4a9e02b805921a1439632485f10b321884385822f21ca08ec1238251208a42e414e8297009a081419283cf0f9e10843f94efb9df64396772877b0a263b72400c841100221dc2344efb9df643948ce877b0a264632874d1db10153bee01580290a363bea872d0e521d21dec28990e2a1cb45e428990e49e8710e47a1862b0c9216746b08e1d1ba2382c6a28029023e019411d917988f24ae27a1c5ff03ba4aa43cf859c902f1c2c3208621089e19aa391c4cb098a1ad43858723078e3d0a391c4cb098a1ad43858723102d43968c0877b22e5400e12f864900d608a240bc7f30f3e400a391c0410996133c35a870b07ce109439183cd0f3e0a8c3f882650ba21ffe24c808f0122019c097472387ce109402084cb098a133c310843923f24aac140917923f2)) (q (ReplayFast.packedGroup 6 0x4d2e9a58e80a70f1c743b6535b9d0201c49a54539a6b601a429c535b9d02063c82a533da6b64cf29c2c5d908c9118e2198462a7070ab4074537d881606da9b9c34d2659060601e808a816302c408281811d0242249b9826b26fa02229b9d055020a4df49b9808aa6d74dac04553818ee60d2c98fc065263e4cb29bec03b02363c3a9b5c03d26c705d47dc4539a01605ec82a45358a6a164429c532b80ca4d8a98fd32b10854c4e1f382a2816341dc0c08e8121124dac135937d20164d0c82080b1093a126c84390672626022401e81891f714c4e31f80650866020c0c48fb902724c4c233887311d221a498f8f0f00664c3484783371dea0eac9bcc5b924294c7e03281291eb60abc98f40b1a6fa402c135808f007a3ee40588189210d02c69a1904104d619c4048808f00763c3c01e8fb90082419c013800d0c7e019421981a12702119c439887711d2228440a8841025e4de41a583a7075203cc1f281ab169a02c45b653798c7e01940eb932d043202c615882cd211a4de405853819e1e3ee40d0853b0afa05bc2d68369035a175484887e30e9e2e929bed37d093a4dfe0be9086a6fb09ac047803d26f705c47dc53138a7614f4989816ea63f4c7c92283a8a63f18fc0eb834b06d208648488843263e4ca29bac03b011d4dae83b905526d64dcc9ba5379897a4dde384908aa6eb023c01e81871f714dae82a826320824dac9b9c49d0326421a9b5c22f20aa4dac9b9818703263ee49ad9086a6d7022c1c68399072a00f49b58b04a6e701940bd900b26e63c3c0c381931f72421c09c937524d34cb495b834b24d242429bac433107a23a4434933d0a4a00cc83353738c7e01940eb843302523d6c0c382af1f72085409c884310c621e4233853b26e305bc9b7c41103794db63be908ea66b190c99a536b95ea2c4c18283e5067d0a1e33685ff050e1b5c164534f90d223a4032934ea6d3085417d92c9a59220ea998d33121194d9e322826326cb126c9aa418182420602988c439008e4c429adc5250a4e4d6c8335363a6524c7495b53618952138a95bc1d7256d4d7e33b869ca6bb14ec3b8535388660d4c980932d263b4c7443b5311899e1172266c4cd098d49a62ab816e845b18dc2324181a11208b49889353262208bc30086450cda19bc128905524d2402c0c090670c1a4d1e9a3908a8303125c0c0535b8c22423a9a6c05908c94ce602c9328a62341dc98885d9267108b6844934d04594d6647488ad0bbd4d5e0ef822aa6ab186c337534d84a241549a69353847641029a8c1851f714d3e4398d96a69b1914934934b82f2402a0c0c181210d4cee0eb8057256f18f495b53358f064242985c367045508b6844822d20ee4c2c82a933b20824d2499a9310a69318fc95f533b8c2e191413093470cd94c2e02c8195210e4cd403c881110c621e49858059032a421c99a8079101a23a44348645266a10cc30b934725464cea9a3c70f21254cde2189336898f131c2ce534581ee04c27a0cf4110d14cde017844a8d971bdc365422da11641dc988908900b24cd403c880f11422104116834b265a4104322881110c621e4219933720164c0484893390c6e423484987cd0e1a4d1c10d866d0bca4d129a3c4330dde17cc9a2c4630a761db299cd335257d4cde02c933500f2203c4508841045a0d2c99690411022218c4679337212218ec95f532d83ae18fc10b422d80b24cd403c881110c6233c43c843300e608b4805930121224ce4985422d901e2284425881110c6233c40688e910d222b440588e7045a4154996904126871914934530b9b2e4102116c4332686424431d928b0efa41048478619083e19140ef822d055a0bec17a86f10d3219ac985844920cd4d0e2198643266e155c82087710ee6075c31f87190bbe19dc9a0d08d267f1f34849533d8a4a4cee2259066a67319140ef8433045a0ab484993390c6e42343e687710a76118a99cc43308ce14ec3b887c10f9a423433b86f70d994cde32281df06de155c1168771055a1f0484987cd211a19dc37b86370d994cd6017802b1f724cce2929066a6631c34849532f855e0852996c8112657218c43c8d96a65310cc31d853d08cd4c0e9849302a64f10640dd51938822464a992c5070abd4c8e923908ea64348744395309a612210a98fc86310f14c764508840a607075c10b9303042a0d2c84882ad0c8e1f3496e931b8be61bba98cc5550b394c5e94b88b2a62b01c482090770c7e01b47ad800300024bda989c36921214c460c89086a61f0ac410a530d88621844225530b9d02125c0ca9086a613218c43c8464a60f1e2484753058e3a18942ff530386a64bc2980c63b0a8a119a97fc8a1101d0de6034808e86ef0ddc1e18378a5fb00ec094928ca5f7186433752f183ae4bc294fc7b1253e1ada97cc16f001a03d404552f783ae0abc10a80e125eb20fc979c8db10394bc63198061042d4bae135849d01210d260fb8159068b0d241de8344a453105c914525d8b2a104c3eb4f3d8952138277ac13902b51f462d686c18af6174235ec6c10bc61af20f5c7e90ba9069e3e881eb0932126c03f8085010e3bd479e81a69f2b18a410341a986de0da413741a791b24bac1e083bb087206ec0de81a71f2a06a404c802501ae131c8f64f9591b23dd62dc81ac834f10e409c81a7014200920d3c3c1034e146e28d859c9e7b) (q (ReplayFast.packedGroup 6 0x16404a847f0c620954407880b1142239c420928b265a0854997909106960ac47ad83a707521dc484681b507ca1f34215484ba0ee3a0402c809508fe18c4219933104aa077c99a9055262a14ec23388771142212c935900b00e20d9411583a9044a192420d82ad0242423437d82faa617192c9855315a66a4154740926b262a402a99ac18f1d014cc604a864f04ee49ac80582711d024cc483b531586ca01c498a533180b2025423f863108660d940388255262a14ec233887111ce202c0c28fb9024201e40179332a62b05bc09c9350a4d705e47405089824201e2460c61f0cf61ec435b48bb902222ec32d48ad91762042436c6ed24d514ae380865a8a37149c84745179086177c43188b0856f145c2ce42198a56146a058c5b50a65025604a805120ee10cc844886d1d0201a40358067201641047ad81d70c7e02c43208643211a424415b854506a60862058c86d1d0222b484480b120ee09ac9b2906708de421c975810508d619bc30b908b0ce202540338f5b00d6410402888c1266149a641f881d91b6207407448c1855e18fc46088cf10c6207c07448ada0ee02544368e8100d6410431f806920160144219908920aa08e49b9884310c621e49349087115a190c9b65269812a01a48059077016211bc9349066915b02544368e8100d2402c82a88ad20ce14949b148ad812a21b4740806b208201a4805905520ee18fc028843304724dcc421886310f24db404a805120ee21b47408069201601ac820823926e6210c43188cf10f2019c7ad82af0c7e4224456861721162304846933f0bca10cc9c6876c918319dc37b86ce915b02544368e8100a241dc034900b00d6410411c93731086218c467883d11d222b40338f5b055e18fc0eb8017003210cc058846b211219ac46087190e3a423c30885df21261c34387938891831bc42ff86750d9e4cc2436d077016211f42399315210d200647488c08433200410c4095a0ee02c42359089012a21b4843847d08de3a04833826b0082023a40cc8e71031232e46d88ca90db10cc058846b21124cd413592eb0ce221a404786f11f72010401d90671e1e21b431586450c82190c820908d2122075c1588065025e06849a58219107a23a4460934726b70a4c30684bd26bd4d2e1a583a707520f9420580f303561f6c3a88b7490db02c423590890ce21bc433786010c2e422c14984bd26ee21b445088c50d3a19dc99853359d0202c42399315a0ce14949a840e1a5920be204ad077012a41548439089266a02c42359089210e11bc833861b0cd61bc482a80e1208208e431f8065262a046c787931121164cc441dc63f00ca075c158883aa62b415420f86f104724c1c1589330a60f075c9b4526982ea3ee42969306812b025483b4869807a023a41dc677042a0bd6367884310c6233a04ac0e1208218fc03281d720aa10cc058846b211208e498a8e8126b64d2c2f385e90c2e422c9348f5b055e4e4410a883d107620fc47488e711b621a4422881d05ea4ddc7dc8139007a009404a80e4a7270a1416153778c36419c300803708990bd620f82f50d320bea934d0892696185c845861b20ce17a42f380e1262a3a049ad904120aa08e4058846b26ee04e401e818124d200940828129107a025478788e900660a4c25e8815015d4d2e07093151d02410482a82390c7e01940eb80b108d64d2c7ad82af042a20fc46d881d01d24e460828107011600ec787534b81c24c54740935b2082415411c80b108d642249bb8139007a0604934883b11ce21149a5866b0bde17c49c7c0eb004949a60329268a71b14ec234538b8fc617529bbcfb9030e41529adc0e1262a3a0482090550472019421980b108d642248059373107a20fc47488db10d220749ad86010c36185c833908b02ea3ee40c0810526ee3d6c9bfc2af01d14dde0948f0f006612f4226535b81c2410403290550472402c9b9884310c621e431f843326b64db6848854508d14d6e070904100ca415411c900b26e620ec4738845016211ac84486430cd64d6c7ad82af02221bc49b5c41f05f54d6e805905501c24c5474080b108d64224820806504724dcc41d88e7108a190c335936b26971bc411c810502523c3c20f82fb05fa0ac4149937721194c56058846b211201cc239826d20ce186c3378643262a4242070d34b01c2421a9a5c0b1211211f42378e8126ce419a070d05521124d2c80580e1211219140ef935b1d02098c114822b081e06da9adc17f20a90386844905501c24d2e9a5909126b618649b6535ba1121914058846b0cde098c7408473262a419a42ec8f910ba0ee298ad31520a94d2e844864503be02c41b7822b04c63a042399067031614947dc53158a464db2070d0890c8a077c82a80b108d6038413193670cde08a497d90670c2e0ae4847908b262a00f401d8fb9068a3c3c1538319097a0a4c60d84db8b6a136a98ac0b10a7311ac047432f8a16050a070d00b20aa05fc74040b18162422483b8539262a01ac820806700d2402c028937f1eb6044480582af0c7e075c135849d0ce205c47dc80e104320d2c1a983a70752424419786430cde17943b7933d881a1f9421540e1886620f441f88e911b621a440e80e100064cf298ac0b11d024d6c82090770c7e4d2c0368f5b00a208ec086932f1076239c405931500f14e26846867721154cbe0eb823b265d) (ReplayFast.packedGroup 6 0x3edc02f87050c6211dc8efc46510ea222c27f85c70af9464e382907aa11f0df413784e50c82423c8c9866b0afa229c30c85ad0a6d464e38691798afa424e2d685d4a11f0df420f908ea12310640de508f9eba08bc04a826f20860abc02e84e520f2190431f93070de21c0c84b86170cd54236246847520f5422e9d285d0a10f18f48bc46cd80ca1b3283bc64b2551419e03692f8865318cc19450558c064d2a47cc6472635132633d84c891df077c92048e98dee4d6a473c057265d238e21c930491b701949a948d588664c0245fc06526e522f60ea926691631e5c93c48af8f3a4a0a3dec7bd24ed22a62e2927a914f186c95148a18b7a47ea3d7c7970f5d07a60ea81e883df07540f741ed83aa07b20d1c199034511162188444888f10c4223444d8862113244fc37f23c108460eb821088cf10cc233421583ae0852109c1d704251f163cc87c48f971e643e547c78f321f1a3e1c7990f8521963cb920a8f571e5c3d54469886611a23d6c7970f591f263cc87c890b7219442d482590ca2092442c8a9114d218e4548884903f218c40f481190c6204243bc8a110ed19e646a867891072354441487d91aa21f243dc8e310f521464718850913b23bc44e47fb91de1fea1dcc8ef07712206477888090bf23e442f485391f2214a445c8db111520564748814800f239c0034679917e19e244ec8bd0cf1177e45885de913722bc2ef458f913e163a42fc89b0b1d1fee44e858e8773217c1dc40078ff6001a116c05f045941062ba8528a0170194996500388fa4ce27d1c1df1f453e560ee8f949ff3077c8014f438f423d0a6cbc0651b2d3ee63ce92709eb71e7c93a47298f421ca2144c1e105111f4e3cf87d28faf1e7c3eb47d98f3e1f62114c1df0451089e0ef8226840f0774103420583ba0812100c1dd0401080e0ee8202844b077c11246858f461a123ddc79d0f751ee63ce87b88f6f1e743db430f83c60c3a0ffc1dd03fd1efe3ce87be9e1f0f8c8ef445d887211726dbc071247d233e03893429183104c93f40dd8f3e0372407c439249914ae2dd91f2874f017c0328f5284570f241e28372812b41dc11580652082077c02f8f5b101e0e9c034852b119e025404480ed01ee08a411285ef02ca009204ac095118214ac407864f008215dc24f452b919e41dc115805f1eb603d483b822b00ca410440783a700d20224006816f06ca14aa467d0770456019482083a7101e097c29548c1a0ee08ac032904100be3d6c40783a72326415412f80f524dd14ae8c990548557187c94f42a7854e0efc155451b8b26138a224c6e30e250e9e115900b00c641da194c23d1ff10ae607b812e8457203c04a90770a3601a4115846b08f611c432a908720ce010429193970116423c3c3877920aa4244849939b04be155c1b48fb9208205bc3b8857d267e10643f19277037a423496f83a5025203cc15883ef1e1e06845b9422b8a3641dc40780952606415411590870efe1e14848908f21264e841b4871d119e4102115c51b260641549cd8fb926d2025483b863108664c2484887792126423c2919067006e08ac820823d1ff24a2c84688e710ce22cc224852b0cb612c484586f1118108ae28d930320aa203c04a8779211e424c0348db703be097c1b283a9074e0894115842108460ca432482b8a6134da498190550a36025483b8631101e4e842ab836920821dc411e8ff926814c0e28d809520ee18c41cd838d23264104984932ca32702543c59323210d146e805851b26f5210e1e183bb2325146e83b80950a3611ec2389333210d146e80580950a36410442186050c0e4db48474843a0ee025411e863108664d1c4318843265a057c2338877114222e498190928a37203c04a851b20aa4e8484887790efe423c29390868a3702543c5851b210d4e9e020849ea74b164c27053118c424c428f4c40f23d14e8e42482fa86bf097c03581df2006192415d82bf06bd4da604a86050c0e4da484753a180d6097c9855303812a18c411e8ff90cb642343789302a73f218c421539d8f9a1dc2295c23d0a554e6e407809500d2149c847877921220da42ab925a8a3702543c3851aa697094c29553238f024244325855706de4c8a96ec34b0a7605ba255c4ab09ad0d7e115835f079d233e04a92dd211a1b360eb8631086608f437d82b11ff208542ed884310c621e446784670d9a14ec9a553998952135a9a8c64726a13fe60eb82b10df63fe27a5cf4b0cb54e5e020849906f14e5633d91c6a72318c498442b9879e0ae4272538d8c621ff291fc1df06de48fa98bd3170cb54e262cb855ea6ef12a426f530b83be4c2a9b6c52d20cd4c6e98d876ca6d3148c833444b8862112a10bc1d7042d4d8e31890e4a6a31f343b6534b8f821dc2969c07103be0dbc9695323812a1e1c991534790f20254740c63108c9203e7408191101d03f607e8024a61f075c98753358862181c22553318a8e224e2c7889311c6227a935c09d0b3921c6303862d0df6196a407c80f210d212e08b8078901f3a0483b8059012a11fc3188433266209544259041266a4154407853b08ce21dc43888a111ce2104405932d06960e9c0bc900b0aae42443bc908f066e3ee40159088901f3a049a8926b20164cd482a884b208241dc7409331101d4c5603681bc901f016404a847f04aa14944079067024200bc03c480f83ae)))) (q (q (ReplayFast.packedGroup 6 0x19d49418db70da2412482c46d18f1605f480346cf812a044c108805f01c63d34235822f04c61b4433a84990bb6416483581b91f76429c31d877d08ca4294439921d2152149c7de80370896183427284c92141176e02f86310e0a119443a9297119622cc982865b20ea41442ed86050f021b3c8389073276241ba33ac05f012a077c235849f20ae42543c087870c621c1484e909b213e119432588e3276221d433a909911961b3a368cf4d01c6084402f809508d615c47db86d08d9f0acc367504982f6403a116d0a325f23ed41164fbba4564b4a368c2631f750a1e2f586b68423038c7a6846b012a0a1c95182110c0e36d4368825f2742420c3bc9081210a3d86272835f06630cc421183aa8da31c14327927920a61e043c3908321024214325871d27621db483f87c10c5a0acc36892510cb50a1e0718f61012a172c83d864500d6098c9ab8229081e077c82690490f121e0c8409085210618649a5871d0cda1f9414387e31479413620f9049a0a6233c0dc4fbb84be064c82c4f6181c6193c826877f2742420a7a9c05b01d1084683d849d20f1038e04a812701c63d4c04a8f4d04223d747ac846b093a3d7c38284991eae18fc11e93b92609084604a8f4d08d608440718f531eb23d842e593089ec31c1438186fd1ebe3d849388f6281c73eec02f809504223d34235811325ea038c822849d0936410c81e85cb25ee13fc4448887243a4a5c232822d0bb241249388445096a411a97bc0950e061bf482392712091038e02f846b0c621c14232887310ea4874979888b09fe172c821849901c640f297acf4d08d63eec04a8d9710ea4bcc089805f26fd488e306809700660a4c05792232535206e157811500ba025c01984b701ca206c40c921d102a221c94d80af09f6176417292f69f7706e47a68fbb093a126c034924d26354a3e20f926e9f77025408993231f7549c632086170e1219b28c9c7810f0e3d9c7b293b11ed1413683d878b20a540fe25a928e8d9b4bd427d40e38c0e038c001844a8c7b104c1e74501911614021d3c5b10f6d0d861b0816e84233d34235822f04221274330826b074e40ec82187890f06412c82686cd209d0e9e1d38f551eba3d643c487831eca3d9c38e9380874f01741d3927120f10e9e94f90530f121e0c84091932779084604a83a71ebe411408a82af273a18e431e90a3214e40fc7af805d045e0d2c108539d845e2234822503fa73a42a21d3cf4d045e11ac04a83a7207e3d4c03086330e0a3d6446d8f67277e3d7424c8f570c0e4c1419488b31ec6476c978834b273a3da29dfc7851eca1b347b452a3a0f212648325193a10a1b369d884e4874f09bc7a6822f08d6025481f8f511ea63d643198705074e1b347ae84991eae1ff498246cd8efe1e147b38f651ed20da49d886cd1ec540fe04a8f4d045e11ac9df903f022a1c1402f863108ca464c94b88b3260a40f424c857125454efe04a8633045e22329dec05d24e2420a9ddc6070e0a196c45991db26054c5e23286f9262d4ee645993b7a52e365a9dac65b260a18143c58f571eca148c7ae52c1a58213ea9d9c15102854aa601992a8a7631c749a853afa41e11129d6c217263a119a9bdc4fb0cb612c49bd53ab855e08529d4c0412737186c22e44c78c36144c22e851d098d084610880e8911b0454934481f8c8619ba27ec70301d213f440f888ca70b0fa40d7530d806e4c329bdc60108b94046806853d20214dce20881b6a6db027406a5369860e050a9adc70d0cd54d4e131806b01194d2e3219386a68f077c3249357004a4d0e1858142a3e747cc82c823d20754d062de81aca67f4bec29b5321a642119a97ac88b10d54a0e94192f4a67319042724f4d9e9a06e2999c7811ea94cbe9c2929aa65b01a49b84f4d80d23d340069370a4f349e48295323a0f608f481f531ba74a49ec2985301a41e4c128efd3050c0e00dc45a908da43a112a7ddd07b211a3d627a6c069011e3d347dd8095045e098c135903b1eaa414c02e927108da414430d8f3d08b93d367dd8069012a3d341bc808b020a4c0498d825f1eaa41648ef9052a63708bc04a857d0b8e464e8c98f5f1eb23d4c38293099f6a365a8c9d19309fe221c8ed9297261241ec6cb9044a6134c0c81f83a71d014c0e02e82af0c6608528c9d1930e0a4c0a982c6070cb54c06034808b020a0de47dd80952602097c82c847720a54c0604a9305045e4c02982cf5f08ee3d62980d30108ee4c0e822863f24d14c0683d908da07e18cc9344f4d9f7601a47a6808e9f6f18c438284651f6b4b0427f4f4d80d24dc409c822f1f6e3d3412f905703123ed27dbd07903123eda7a6c095211a4a8c0c48f4ca4d30174157926904294be638286fd21454bd6830877f20b14b7e98e900a84234bd410852a9896e4a3a951c3a71eba49c4821529f80be49c2905d20b1b2d4a2e310845ca3bf017c318870523bd4a0e3c1878b214d49fe3828703214149ee2cb84e0a4f3094c83d5275816600927a6c3a71e9a3ecc938cd970c7e0abc905526f855e4c1a933c7ef0125493609c9370a48316cc0d6508da11a41e423b90949f7701a47dd808ea47f12bc270520b90f24e7c10a51fb8e1a19c28f9c253047241128f0c6490451423e847907908da41a2847c48108ea41927ddc069012a022c0829371027205040c9908f04c6061c7dd8f4d1f7a) (ReplayFast.packedGroup 6 0x9a401f807d236205f41bc9038987f09a401f806b201926ee30e8202919710248e74183919646c203ed1891376060c043807d0a7e42b401f91b11c86127c806861d21de081480389bb22c211ac29f90ad085a0ccc8e18fff0c2200dc7ae49bb893615768dc853f215a46c43c291c30f1610b4894453f830646c47a6855d0252469c7a38031051e462423a853f093646e412486090e0a22f431888e3a49222d432d453fa362060c2ae91a71e9a04a40f282a71e8e0a3c8c4847500ce010421c853f137640e40c486cf1ffd15768d38f5f207240447d48f4d2362172c2ae805f231115760c181050aba30fc47191b8987f060c08291b1091a3edc8c448e3a3624ea42da85d1231211d494f88e317e11576235849b23123edc8dc453f82ba46c48c4855d0a7e11d461f4f4d9e9a40e40be91b09e9b45840c191b120223d347ac8f4702523ea47b19007832644a27b1d1612362469c24080691ec643bc467825f093e023a7b1d29f23113d6680880390c2a0a3c94a88372496112c7ac91b09e9b46c401e81891ffd060e8d881832312414482990ad1e9a009c020803b22c23d1c237828f16593d360c180691e9a11ac0454f4da362060c8c490531e9a46e48568f630c2a41848b04f639e9a46e4856905100d241847b19161027200e47ff844b10de200c0f68315200e0222831c0650c7e4c3a7b1d05100d23d8c41e88730112098c87780650c7e402c96e84669ec701a490e8db71ec64582830c0691ec7126c0454f4da15a3d8c8308f4c9ec7009c020803b22c23d1c1478f62a0c3182423d863120a23d9412f90ef234e1c1482bd3b90cb5414e0c191b1007e414c8dc878b225209947b25053807e060c1348f64a0a308bc80890ad007e3d92808c249046209148dc90ef119e44a27b1c249090e2cb27b0c05d055e18cc983429b853607fa0c1c1831ebe40e20c1c1831e8e00ec0338089207246c48298f6321de097c1318f609ec711ac8c49051215a08bc31f8f63276e09ac45991b90c124042829c1831e8e019c826c03b01153fe6320935a91c7098c8774183a3623fe47d4818311c64134828c26504d23d82826c11b00ce029485682a7051e2b3c7ac916120930104045500f807e0a9a596c615252a484c22548e380ce02940468041007e458485682a7051e3d6408d8ace830746248d890390306046c29f855d157a2cb447191b8965b029424d9161234e136c25b8b2c91c7094c12488e2830746c4117846b2072403c87781832252099413590ad237200c414786090c6622f492488b52023196c38291a6a01f097c7b1500d8c8a18749ab8229040a47a410150098c520812803c26b22513fe606f81b89f770f9c2128f69878a0aa27a9cf5320713d9e31482029ecb01a40444f63830644a27b0cf4d23713d7e0ae81b89ebb4d3c2254f598902469a7aac0390c12196c45a921d24924a6c94a84b105164bf27a8c12901113d363c591289b6f00e42254d6d8c664eea471d0ad225210b4465c78523852076319824304291e2631f80650562482a368c63108ee119443a9297111622cc9bd46cf82724e3a33ac2c123c1176e20881ba8a03058401244fda6024aa215bc521056d038e07181270129044e325926481c7044c27e8f5101c605f47ae40e3812a3d3407181131eb213f42808d6d093a3d7c2ed8f5527423d9c3bc8f651ec23da21afc35f09c9176e0898f4d09ca12748c98f5e8a033d44031846b045e098c12f8f5f1eaa18c438287fd276913f60898f5901c601ac7a6809509fa36dc7b385011eba12747af84e50c924d5c1b293328a0336dc7b3846b0a023d7c46787831ea914066db8f670a7a172c31d806b0a0219249ab836503263d52280cf630df23ed423044fd82263d640718f4d08d60254117826304be3d7c7aa86310e0a107c9da88b710920bec15692d30f023d9a264c407084d0cc601984b7045b13ec4448887243a4a5c99742118a5a0d02074c30d1e85039e074800501cd044e07184c92742084402f80951e9a11ac116849d119e044c43a846508c61d4c808853f2139044e035825f0c8a08a41568113103908b604a80e309924e8412f821100be01ac7a6846b045a126427286491ff24d5c15683650662119423186310ea6429a198c11300be21cc43a921d25e63d4c072900f2012000c99a422d812a044c264821100be038c7a6846b045a4254318846510ea4bcc07482ad05663fe484c422d812a044c07184c92742097c108805f1e9a11ac2e58fb71b76429c116877b06be429419890a88993025410880e300d63d3423581130d9e132424e8645093608a415685011b6e139493884fd20d2403484b8f53096a1c0c40c888709f513f6089805f0b96064c828905b096a13f2280cf4d08d6038c10886cf0992127424d8645012a044c02f84e524e21404834909d212e18ec25a870325821192280d2710b96176c830905120b64ca425a87030a0221d22edc7890f0642bc85986190e1a19b2264c6cf0422038c7a686750bb6416426490a71b6e4122264cf4d093241ac04a81130422017c235863b0efa119485290a910ea222c27284c924fe428425a84fa8bb73d34071806b04221b3c33a8499012a044c02f846b0c62119443a888b0da2176c382825309f641848289063096a1de482d905f09921392368c05f0c62119443a92f30226192c9c182288ceb)) (q (ReplayFast.packedGroup 6 0x42b411a91890c7e04349d5884125fe0d7c03c410b8062042c77648e784ce1874073864100623bb4015805b21de3ea4029823b021a462431f88e70cde210423592ff00f11c86024905280b7016c8dc8f4d2252233c84f42bb8e420c3a02dd01100623bb4073864905763ffc02d82bf06d7062c894405b80623bb415d805a857f01c41b293568577418480880311dda09547d4810d01ce19240298e43213e01c41149357057e0aec1b2836b079e44a419c90ad005a182403c880d243a49246db8f5920e6458219cc049067207fc1f98ef4a13f00c440d8eeca0f70124313833d040940468c480311dda09547d4810d08fe18c483d91b12022427c8b050118c6200c4776847f04aa3ea40869010a0f700c4776847f0c623ea4029810d21ca41ea84fc0311dda14947ff802b257d41ee11780311dda01e4016819520f642b284ec6091ec5426e318847f005a182445d509985120f3a84bc059231122ee45d8078a0c300c48448eec81cf039c8dc80311dda4184844c491234d421603e803121123bb2840cfff00620614776507b84b244a2839c52d238541868c49061234d060e2968182a0c300c477680592382039c8dc807d0ffe41843038605005645848e1852d1ffd41860188eed2382039c8dc862d201b01f409292be8fff18b498b40e780623bb409091890ffe47048c4807d01ce1e2487740e7a0c245848e091890c6e00c477680e700fa390c037900d254a42b2806c04d201941868e091890c6e00c4776807d202300bc95f500d84ba40327a9c639261d039e8e080311dda3ea4159810d01ce44a483091db1032404487788cf1ea54186073912920c200c4776810d00a601f4405807920df1ffc8c4506180623bb4013802d005642b47ff905384ce1874567c3330409039e0188eed01ce00bc01591611ffe149456750118c72239a7acc3171eb1039e8e0807d056600c4776810d00a64044405881901cd40460188eed00f206540c591b11ffe1494803d18908e645827dbc61525353d6630981ec823318dc0148119257d3d36018818f1dd930fe30d84970cdd2f260918078902743a410a407d80fa204c8dc80311dda08ec128824721de44a485688cf0092016e02d9038959f06548d8481b82f240e2409c03104aa3bb20f7c31103dd1ffe0188eed06bf11e48d3407d80623bb403e824721590a6e01881791dd901f60188eed053644a403e823b21dd0a6e01882511dd901f611780311dda09548dc861d119e081481c833300b705cc7ff40319c8601f45679129006200ec02d822f0ffe12748dc8249047a42b4877806b011204a41af832d05351ffe02d822f006200ec047806b00ce43bc118823d215a46e430e93390cdd016e8c48031007601f4567912900b618c431f91b921de1274135855d80d6023a02dc031007601f4567912900b646e424e92eb04d60414094808f1f5201ac93490ee80b73d3402d806b00ce43bc7d4930323b622cc3ff405b806200ec567912900b6023c045825f025243bc8d38fa908ee4a7a02dcf4d00fa11ac24c91a722c204dc2ae9053116500c602d822f159e44a412f90ef04d646e43198265215a3d1c018828f117a492445a8f4d187d1ffe8d381378e0a11dc32d405ba34e01f402d80410ffd016e7a3811f179240e48b08431006612dc7ac8fb71f52025c02d813700d64624877846d103504de5e490391e8e21a40478fff007e04dc85681d5051e001c40980ae9f6f2f2481c806710d205c47ff4f5980fa11ac24e91892372018c382822c97933d1c03e8f59272e45845e4846b093a469c8dc811f096e4aa438286cc97933d1c03e8f59272e45841bc803f215a0a9c808828f234e12dc26d8bc89eb32b3c894822f04ca09ac12f90ad237243bc30486331ec6492445a8c3fa34e1c1432d847723112b3e03e9061093a469c8378c3f1e8e047c7db82691eb242b41539039051e3eb45679189008211b48b04fb7987e41ec8034f5982ba469c61f8f47023e41bc830837d04d2098c85682a721de0ddc147834d159530fe837807d20c2127401d8fad207230fc8b0852520e530fe830803b210209a485680390c2a41bc03e849d26a643bc61f8fb71eb220f4924839503d94206837807d20c21274046837920ff019c0dc506f80fa418424e906f20f6401c838c03b025241c283dc07d0a4a4e5c83d50079e8e30fc8d3807d20c212748b084db096e401c5f6507ba07241ce0ba8ffea0df469c830826904c642b487790731f5204a47a382a7051e107c837916109b612dc618838d072a306c6138407239d41be03e852520dd41ce61f91a71f6e2232838c379037130fe8308e43048a08e48568c3f21dd41be0c38ffea0d714ec2be5061a37241848d35069a536483c32d506180fa1e1c8e1852322c2094c7db870509064c1445991890aba414e9db90ee8abb120c38284fd1e8e00ec98288b3252e01ac232805f1f5204a42ae505180ce04a40454fb79f6e46e431891889f6f18ac03e849d234e3edc11782450cde18748564fb7a0a23edc877505180fa1274315837d1c8601ac9b38263187e458443492fb215a3ffc1a2831517b2401e23691889f6f18fc8c44f6380620a3c94a4f5f893a00fc13483789ebb14ec2344f5980c20d3410b4f4d80fa181c30291610a46470a2aecf550112096c856453f8c4e08120bec03f011d01f62ae853f215a) (q (ReplayFast.packedGroup 6 0x506618d81ec8fff01943ff508d807242327a5cf4b04290ca630384870651484e30a9212a82f032435b520b80ca482a909c039242550562bb9350a82700e430a9294a8231ac406a4efb80323bea909d29b24264a52905c63f2415503e303929aa81b19ec3e6870b0ddd502e0228623053e080aa04c73f068d501e56480ad15ed20c64189294844b037c270407180e20d9411254058c06090c32d53498b560f8c3d64815a7d20be208cc4790231038615880e11ea501f601c861500fa484c94d46cd8d9a4aa2002c4b7000902be11d9348800b11b401984fb066222240028815015d500e322866ca8031bf427d53ff85461af2575caeb27fa2b341698b1aa7fb0b3c16e8ad695d72b1c9fe8aeaa46748cc35c53fd85d22b829fdc637257d4aee30b86bb0bd619aa471c8e3106d400e02c92bb20054fe60568ac68be717cc35f509b80b2426a9fbc06506514276124909ca7eb016423353f38cf64aaa9f8c5eb0d7d4fbe40185dea7db189c29b53eb808200f42984097812e041c05748bb80b21c04301825508fe18c445d4f419e8201e2911c4bd24452316462924b25354fa69248846a7cf0acc08382f8a7cb191411453e3856218e402b82f925920852471d24b089922be12488e311791aa62db83f1115d1a8635086a90bfd1a06340859ca7c307840ef82c2a7bf16e405080990b3a0f040d853dda41a010c9d653db82c605a401253d98a0e15dc29853d7850a0b229eac4390876134a9e9c6a70d3e17fa39bc7370e7a17fa9e8c41102d606ea9e7c5c10b8633ea9e6c41102ce06da944c3f70b7e1e7435684a90f7e4a2426953cb881610643fb53c9a28a3b442399166a78f11b42428ea0a78b03c427253c387ee1eea979c5bf25e54eb62df93ac85971bb4163c2cb078a0b1a458c5a1210a22c29e0c6ad09a54efe10d8376a7771b849dd53bd8e8a0dca64bc391070e325a9ddc4170fb14ee6063920ca76b16c43ef85d4a75b0fdc0d741eb8b6207aa0d6c0c703594d3e2d8934ea73b168c432538f8a1e050a9c1c3eb243d4e060378224a6ff16c42ea537b881a1f84214535b87b2079c1c98322a6a712bc051534f8fda487a99cc5a70f594cd629385d2a66716c43f685d4a65f0f9421453298e9e4c8e4708f0ea6371e447b187c6a62f1f9c2ea52f58b661752900d2f52402068a987c5af2715239e2d688e6a61323f44788e430afe1eb2980c3e925994bee36387c4a5f30fa421452f78fd6024a90bc0c7242d4bd634d85a70f5d4bce1fb921ea5d7169c45852dd8952134a960c3b10641475e25791d68d471aac35185fea54b0ffc877c5c521dd4a8e07b82c2a53f1cc48d852838cea152a93cc3a1084949961808383215d49460f88307067d48662e18e42a1130fd484451e181824782907c1f1067d481e36387c8a3c302d401251d781da028a8e1c757113d087e10f8370a38348641ac45d98bb212fa8dcc7df0ba546c618090af87ba42ba844c5b12111469e3248226a1d30fcc874519391ee1f228c4c6e305894586185832ea1131fa484451298fd2175a877c74f0f8d43a62d98218a1cb23ac43250af8642214447887aaa15b07c41a050a38a0e156a850c0c52419427e0378024a12f16cc83750898d5e487a842c8f5110a1732840c26502f941ce35880c9055141be3f785d4979310545e45061a40e0c82829c8fb2073474c4325013868e40461e482a4a01b10941e282a4a00f10343f3842a9fff055c0d74fa98f223d8e40288fc9e9b10242154f47828a3bb62d993849d231d743e34e6b82be0d62721c4030ea21f1a5e4c0f30379239e2ba85d290c71914113481b900a23c233ac8971201176643188f4867323c44028794843303140d8420185460a0c35b404b80964a2a0d2c407073a47320c1c04903fd042e10d82c281cf187410040618b6606c202ac05500c201940318e6a80c3015474880611ce1015602a805700b2404a03ec6151ec5014e03691d68063014c07380311dda390c26e807d005e00ac8b082191ffd01f6085918900623bb48d38479067201f45e4410b81ce014c8c480311dda469c23c84dd0672060c085807d1c862034405921d24924a5c6cb846521de17640ef806f04ba098485691291ec600b47ac929503da3d1c8e1828b062a02647ff80430a5a458494d84b101b606948f5859d027a00921b5c06d027249621afc63f04290ce601890971dd9060e0188eed212e46240188eed067200bc8b0802b1ffe46e42928182867300c477691b908fe18c48729084821746248d3810b215a039c029805b21de18fc83780311dda00b4806429b8a760d2c9d6410b80623bb4085818f2251042e0188eed02160ccc0c28ffe82170a6c81c908102160774029804902720ce410281ff0bce009496180990551042e0188eed00a601b440d405b80de19d2029c0311dda016c877835f00a608d447380492159014e08580311dda3d347d4805306d645840178079101a48742258f4d00623bb47d4805306d64584017810b00f2202c8ed805b21de17649d54f4d80623bb4803836b86be0dac29291b091cf0d7c02d90ef00623bb411a823f048642b4894905323710dae01881911dd90d7e0188eed1ffe0dac7ff835f11ce46e2085c10b1f51239e02d90ef00623bb4121802b1f52014c086930310824bfc844807886bf00c4776802b00b643bc7d4805311ce) (ReplayFast.packedGroup 6 0x54ee0ee81df04dd4846a3d82df19f914663ce85bb095216748f5852b0d6a142c28c953b242154f601d80d4aa77033c05e8501297d54e62f086eeaa6f057ca93553587ce10aa15ac7990ea20ad2a99c04501a554c62049278aa5f1c743b7552d880e0e84213552b8b6e10baa94c5b727051a0e15e8682a3a3086c20591d0aa4f100c3ae92e31d2154963f293baa467187c919551f8c46547aa91c2a5008a548630e8204aa3f00fc102551d8c3a0a9aa8dc30111f623f44278857100a0c841ac81770f2154662f08742a013013480455178c321d0aa8ac00d002a0222a89c5ab215d544615482a50a7f011429f4d25803a003c06a4cdb887a10e42974cd19a4a334466d4d258ea21d5c69254adaa1652b406b550f868601241a0550d807a09b2a85c0130012035aa84c771226113662da84d92a0f165c29b5503871a540aa82c04109b5540e1cc8cbe9de71d3c77955018d363462a7fc5810a95533608194cca89b513461a82eb19f948b6227922ca9fb187c35c48e590b62392a7dc1e103be0b12a7cc4ad24ad1f2e3ae87ca8a03059c280545d8f425172a7bc043008a0d12601d4f717960bac60154f785c60bc462854918b7e4bcca48867b01b91a962dd8fb90d4a5242396c72d11555146a28808aa9eb12a436f84e29cd71d5c73554f38a0e14dc2998577262153c633a8546a92f47aca4b54ef82be4a0aa76c33f0c4e0d0aa75c4af01ad087e208821ea87b0c14a1e546ba8d6539ea738c74a9d309bc13b806b2479539e16d82d1186953962db86ad0f7d0ad620088f710a60ad442e54db881a536aa71d39909a6011c97754e1895251baa6fc7410e7250328e6c40b239939e620687e5084d1c4630f86190e2109367468e79049a3a5aa6ec5990b2a14c2a6dc7e5291d52ee32094baa88351045f382f119f953662df93ad066e1efa5efcbdf29b152463ce942701ba191ca4854d987362f9aa6bc7510f21514ea298be705ae31d297dc40125f553561f681fb295d534e32486eea9a31fac35454cf8172028aa66c6e3058d532e1288255047642e2a64c357037139de3ae815f1ced51a615f9469036d33463a78cd0a98f11c47604ee99d3a08f4774545180d25142a08d41105454c5698a81baa98b0fb40a980cb0355530e47588f71d21530601d8088a97f0d5c0db54bd9a76094c6a254bb8c861f6aa5cc6430edd52de20290eea96b082c1c48e8ca96701a40b754b190ae0d6aa57c03b054540460fe9010a95b00340b754ab84460b12a54c40b239d4b6e13b826f00d64b6a10fc167043d48e613f9238a94f10548f35239882a48e2a52c15d037551162dc9444a94749ec2ad54a182be1d741ad4bdf872e0e145ef48ef883223baa4fc3c9068d52761eb87aaa9371b7c3ed52398dc648e2a4cc3c3060e525e1ab81bca92b16dc3df52fb8ea24bea15ac2b50f89524e0f882a6a8db51b42ad46838d06027aa48d1eb085d521e2db83f1290d523e36f87d8a91b1f74914548b8d5a3ee2a44c3f10d5a16eca43c73f0f7d5216371810326c1520e0f19470a8e712f487b52e78dda51ca141c7a305060f3a1abc10125cd0ad61da82b506ad520618391e681fb03fc07e547f83f61eca967c3ef259d23be477806f037951f620987daa8f70b6c1798c8ea8f306ec8f6816e95030c243944a7f94fe2a042ff54778d2e3122a3ac5a70b562e9aa39c417246151c61838024a87f1d9ca1f546f8b6a134aa36c59709bd519e0d79467036151ae16d82e7181d517e1fe945ea8d301bc9ab54678086035aa32c1b1035e010c9465463a4b60d1aa30c1f104e1517e1fd8c68a8bb0c241e7545b8bca17843b95459879e47e414185fea8af10ec26f544b87da512aa2ac01b02dd514e17682db17a951460339320a89f113c269409f813e0a22a26c2f305ce3142a25c2a528930c941e7544788321f6aa22c1570365510e19982a6a8830bb41798c02a87f1d842ff54378b7250daa1ec411079d3ffe1f78ffea833165c26953398d2a4ce2a06c6d50db617faa02c3ef035d1b7613f82a48daf1b5c36e85fe866311b4198435d88e20d723ffc4770ffd4ff63199404a00711f48014f61847a3d8209bc631026d13f624184fc9adb120c6b65207880a481a9d5c6132831488e16d93fc820f041c91150ad87da42b284dc24f21352cb601c8b2c86c304fc1b0479b80ba4eaa33cc79b0cf122763cd889c9d23100c7484fb780723eda9bdc64728190d7e032835ea6070fac9bd421987e608627ffc5b91ffd46e62d891b88227155c08948d5847a4c0a265c06311a90cae31184ca85770cac15d4f67809a3d9a9a7c3eb269d4f0e2df93c2a753126c9d44f95809a3e52375c4170dd60874902543b901e4c44151543983624f7406b5437835e06c404c9236a86b05540d94fa184363e82748c5c51d2150ce20987d6a863105408181bea85f1f947ad542d8ff248a29b9c16b26e550ae1e283bb054904b607a812c919b1fac466542981ea06f2085c40f0215509e20c87d6a84b1b7c06e542387920ef40f882a4a13f0b141648099213d40461f690110681508603792daa83f16f40d853f38d6a3ee2990c419037d132e022829f040d131626284cb0b390ec630f93f286bb18c401786070ad64c84225435b86ba0ec41ad42bb82760aea40ec057103950762da84a924ad506e034925a9a1715cc2b8856b1a15))))) (q (q (q (ReplayFast.packedGroup 6 0xc2428f47398d560fb408085770ee205bc92d83610042193414187388a230cec2b085c7212a56c4ad787f5073a10840dd83ed28ae3ffc07d837d0e26193c9bb8511237e137c2be85970b36058c9d9944b2b2a0f240ac83470e56073c7b1433b8b8e4254ad895af0fea10840dd83a3073a3ffc19d870f0d621294a24810327023ffc2b88e828e7356041a3433b87da515c38993770a22512426f82a72572166c023833a8a230fb432e866305060a9c95c82a500860f241e68e7b0e724112141c3ed01f607740fd8325066a4f6c1ab82830ee21442ad8d05902060e8c7ff937701b2532c0e28a9715320b3454a5471820203ec1ab94710a1606d418355af8d5e521aad6c92f09ce24a2a5ed4bd04a209546f255ab887a17e42f7876f0ab156a60f082a4ab4f188c35f55a59546139c55055a3ab462d6c16d8b54ab470b9c1688b6aab430a441478f34ab3f16fc90680992871567630c861d0681566e2e188b0ab332e6c67980a9163d2e1e3a88b86ab2f20143c9559587da040420592c328e1564e4c482e713213d8e0e28aad1ec62a72ac8ce571da612f4758558f87e21cdc3df5577878a06eaa65c1272aed3a36a65958f047a094c746558fa9963a5c11c8ea6ab1b16ec26945118a2217fa2f9c5e50be53d8e90c8f630f29562e2de84d2ab1314c4299874108b94b4e9698558a7670ccc9d9558783ba077c139503b83ba40eaac2d5711242277c16889b4aae355c448a82cf121d55c617382db135d425690890948187030c01253b3901e55c2183c3072765560e2f485f70d7d4fc62f093f0ab031ce4351557b80821172ab8c3350a6d5126199957a9d2b1d041a0451f8e723d0a28ac51f0a293a0e7418e95289151ce2ab857ca8b3516455b81c9169551660e981cb1529512655c81c916990cee2c985970a6214bc0ac8151067655c2871c4ef19bd3a5674a9012a12b1f9482ccfff2afd41161f69458a08751cc88a503b83be09b2809d165231a11fc7674e7b87da404a31ec3c307760d1a196c307068d093e1969448849b1e7c182863c8483410c1208e7b046e093c1264241a086095c120824c9cf739ec121903aa087410c822823304960932822d0b9046a3a9a821d059208a08fc7424e9589ea139c55d4e83a12a3a0c11b824f1d293a0e74182432085425684a8edd046a438aabfc5c703a223640e28a9ea93f4ae415382a50086527aa89d21d266d2f065e09512aaf7203c19a8534aac7168c2d08cf0aa57558c2985471a3f251c41e75513aa56544cabd8bc4aa5730245e882e315c12f065e0952aa83f031ca0f557d847a0d7aabdc2cd05a22ada1cbc397070a2ad2a95d52b158e0b845584bc185ce0b6c1768bc0aae715c43c9456f8ade01d427a8494aabb0e34581545580265152a95c2cf05aa2abaa89c2d7059a2b32352c4190d494be62089428a42303d484848c1a9fe2192372d2470dca48ac15e8b3f15d20b6455f46e5a48e484415e88c116162bec1c1955b15f62a9c7ad86e50dd223045858939126a10343eb92f916820faca9552f98b560c043988147215d23064608b3707422bec20687d70e8a15ac97c8395154e55cc9818b40a423024c1be83a1248e4842a26d20723fe4ce2a20c7312a254b562dc8218a48f102ca145211857a2d0c57d8b3f16160c043a88403081606ec915815d15d20d6497092fa98070c04aae46e78c4e1d0a1b6c71d0e861784923430f87420e8c18742bda5aa556ca208c03083206ec84892d52922556c06e94270f3e4844a2686e7057a0fcc06891f9079e0db409f94c528460d5c2f386b6aaf33ffc1d25571a3f20d5aa48c4190f3e0fdc8fc9490a9330da41d2436d86da55c2a31c36927b652649239462a5ab4b5446c55778242046c72b52d598064b542069534aa2b5454a595575807e0222ab9c73126451a963cf91f90d4955c609f8725061d4b56aba82eb03822eda601cc0325aa073468052d5aab6300c0e08bba980707346018cfd05be48ac63a4c03980643961f592d48b0f161c8724c03980648ac9084c03a5ae300aab7cf630f254cbea52952698074cbc601556d87ca10aa997c40b2ada4cbcaad956ea65f0e8c997556f83822df2ab6d55b2ade55ccabb809306fa55b49159570aaef0e84049557583822d8aab9c1c1177155c60e08b70aadb0f74ab881c116c655b4aac557183822e22ab7c1c12ab62edaa1ac5b907e6032ca1a556d8b0e23aaab5c40b03751f2e20187caaab31a5caac556987a60c8228bc1d70a2e084aab3c3d70f5955963099294a7af0fdc2df8415241a4f74a1c928d27ad558e023928c8b0f0f7415ac8f7056a161c7215501a26244bca97871d2a3141868309500aac316e492b555faa164132942c4a9250a5032aaec27b07b20ee2aadc3e925a9556639887a8aa030f743d754778bc2188ca74520987020c8268dd2090cf654e2629d4771a36314c34c8d28a8ef540434a9476aa0354046285557a3f216f445084a923da525a9f9c3f527e555561fa83cea42351ec9088c74aaa71b7ca2355518c461ada81cc57f2071553e2008c74aa9b0e041ac554b8086056aaa4c72b29291ca610d840f240914462888728a7c3105408193e09f3f3e7c0868edaaa8f006c00680d4a45f040c91755458d861f0aaa1c381063954a635787eb2a51550620392788f9717143e542b586020ad2a9fc3dd2671) (ReplayFast.packedGroup 6 0x38b66f283c1078e109420f8c6288c309a42308e0b08c209a4aea825b276e3742230c4611adf0f1c0dd446184b6573c13295d508c235bc7169297045e476c7a982170696572c3d0879f2bc61ddc3238d971c1d578e29d855708ce577e3c58e08ab971e843cf8de90c8e1ddc29d84671bbd38b6aea82651c5a4edc6ef4e2d845e57548ed9297256e365c7094d6f88c2096caea929708ca372a230d5cb000208bc12d82652baa38b445a921d23b6118403295e31ade0ac470786472ba237c4a0795dd096240fc9548e0d1aba0a7c97e4d6f80ca577c11782130696064c0c38e091b16155ca0d446184b60994ae595d5252e00fc0ee84611b96017c6b787a10f3e4f440b083570bde1db2230cdcb08c2577aae5c25b04ca572aaf1c8d500ca35d2ae5d5df2bc6572a230c1871b0a506c29d8460abc70194af0c7811c25577e6ef80651b8d57766e680651c0d576e1e381bcabb31e043bf8de2abab22cc132825b04d208bc1e383cb1c5a37946e88e0b00ca57543a288db256e0dcc6d2884110ee1c9c29d941b2baf36440c38de4abab09a412d822f04ca22cc7168e0b2baa482c6e855d584d238ec705825b1ba208bc3d0879f056238dc98f834b11a557463d187a103ba10e431485fe8a2f0ac433b8516ab9b4c143828de0ab8b41543c38e409c5b38b4ae295cf2b9a0ab4ae88dcb1b92574e30381371b9957469058df1260a1c1470355cdab9e57346ef8ddd0c0e04dc6f055cf8c6218cc6e555cd8f461e7c82a95cd0c8e1bbc37893051bfa4dec70255cd8f02380c7098607026e3892ae2c7a30f42077421c86290bfe191cae255cb8f023762ae2d5c52b931e2c3bf8decab8b57146f18ded0a46571e3bc8deaab8b1e1cae1d5c31c631e0471855c38a461e047264e2d9c5a377c70788710f0e1e2c6f88e110a463822716d5c31bd21e1c72395c51bfe148c3c58e2cab8b181c09b8e20ab8718c437d88710cb61814ae187891b91570e3c48dc71bae1e2c2918dceab83382c6fd84731a8956fe30386051c01477631f82310f364774a0951d587d64752046c06b04be0232adec23d00ca3d2aaddc29125293d860888f6080bb017411e82af1e9556e6124829128264fa69f482fcab6f18947dc55b5ab6a2d1434d8b30ab6b1a6434b8b32ab6719043248270ab63018c2a28468ab5711b425a860d08ca000494d4f4b8c663d2aad4c5af0ba9495625492548a7f0cd429f53f380d221a2964c6fd01c1465e1a5900aa2af455c8b89141090245f217bc06505623d4c96482f6a2af4fcc8ab846d232d4fce23a93f2ab4b0194070559b8696476c805553180ce022a425c0290476212a474c057047601e2393c63f0e4d231625e8033118a23a2a77d10308de43da9f9d14f08de45c295cc317052207a2823c31b1f993a662cb85930a5d3a1e1f28421084d08ce8238e871d5208cc74c5047a572092c11f9046a573416c11a90baa3ab1fb43dd4fb98b5a15d48ea4e83860254da352c8e1293917261f587eb291514ae2e485a525721e74741859f03a22a7c3528a9727e614ac35a87e10fd64b745568aa9089e148c550856d0caa4634a0e934b154a1d3c8ca46a58b4a3a0c95c81d1153e0fac3ce85810afe3ee4a0e8aa50ac653bc55687e10d4953be3ce86ad155250741f582d3153253bc1728a94a9df2a943a79531153a53bc74855958a2613127dcd2b90b4a074454f83eb0b921e74741859f25ba3ee43df844f0a461f843f5941d15422ab45548aa50ada1d3c32a9195269646329f2c06f27c956063a7854ea3a30e848e8435d80b20d726b6c23d1ad951d62d19474a75700d49d554f7805a0252155c5230555427ea7d909e845b11b411646cf80da1b3a843c065210d538e2f3866ea9bf100c63150118c324042a41c3e10f5551c6009800901b50a0e141946381ea04c2108c211067d51662918342a8931c342725285808e117228fc1571cf50a0e14190950b8e147a7b1c5970b2614ca28fd2450fea521c38584e48a3b0fc43df442187860eec1a0433b8036003406b428388420fb47b1840b084a3d8c205810101f60cec385842107da527c36d84dd212a0e740dd851d0b6a51bc22b93d5250a1164a0694830506518c7a1451d86763d8c20581bb073a4254210870b07da3ffc08086db09ba1c34a3883cd0a3a147c1f6949f2892538ca6f451d894a128c2bb851d28f15126a249458a9c7008cad5816ea93f0774ad4547f839e0744492547187da0a94a3f82a8a8b30fb4a4f45118b7e1efa210c33b0e16425421091cd290e171c3fa44219ec60e8c21083e506761c2c84a94871ffe51c43868101037651642884f6386761c2c2e390951ec551c626e85b529c5144606c94cb0ae20714ad28510a8b3129425185771ece14942918361068d512ea7b87b2a88b166c26f543d87ca4a9a95cc5a30b4a2aaa19dc33b239a4ae29d9cfed03423cca95ccfff02060cec84a85c70fea23b41f894870e7e16dcad7869f23d61c3c04f943d276640ec95c53b3a7023a34a2c52b9869251c2822c3ef28893d8ea4387f4860f142c1834e838b4a1684551451f8a3e0a0c39cc1cf038a242a28fc2a725720a9402183cd0a2a39ea141c1fd0505144654b8aa3155a566c555433b820642542e394572b620fb4ad787f508420e741d181bb27020cec288870f0e7215f42ab84df0c9a166c8fc86a30613)) (q (ReplayFast.packedGroup 6 0x22d2456c7a10f3a20fa195c05706d618cc14d822f1ea635f47108705024a0cac19a83331c8e3654302802b1097196c45688e88657015c7a988d51af618cc10b834b0f3e38247248e0f24b2212c6b2832b1c7e4ff445992970e4e057c6d3806d1b554966405929726ba1c9a704c0571ea61e843ce877925bd36ae02b832b013238fc92c93fd027222e46ca92ff005601e26bec36b11aa5744117863300ae085c14d87a10f3a191c9839363109635f46d58e090ef24c749c6832b0dce359a9c6c7a10f3a1b9c720531d8c521e8c3ce833503e239046b384cf0d7d36ae1b5829b00ae4e349834d7d80ae212c1a58d7d1c4a35a4382812500f200ac6cc8333065600c49fe88b3252e1c9c29d815f1b5601b492d5307aba2191c3d0879d1c261de441f8e10a5bf1b9c7234e098e024ff241fc3350dcd0dae704829b04ce081c6a28dd100ae08bc3d0879f1c3a0494aed883f1c6e382c98f80af069600bc014802b11a637ec6b08d911c7602641a9836b1b4920fe3ce879f0c720ac47a986fd260e20fc20d888b09fe171c3fa8e3c9ebb37ec2428e1c9c130a6c133820719ab35147058c9788f2387246dc6f701c119863c48e3686a31e843cf876d0ede14ec1a58e2c869f382c103822f00f2570423e818b11b638a214dc29b040e09d214dc29b2bc6081c1e083c707960d3c32f86430cc219041b983512bbe109c94e4a658e9e394250dcc9719720e0c64d435187960f1c1b9859906a2286c7098cd52bce156250dc4792bbe389a1a8d5df143e38521a7c1dd0c3a0a6caf18351040e1e8c3d095d10bfe0d3c6f8802f143628ae2428e06943708bc3d0879f14361db40b5876e9437372c02b8e132676210497f8079024a381a1a7c3c7079638242398f5d06e64b7c1e583c706e608bc3cf834f145619a45328751143528aeaef8dda869f0d3c515874f1c594b7e1178dd925be19a4ad887891c914b7e1c68a1a9ebb3824239822f0f421e7c3b6876f0a76155c1a58e2d032a373a716d2df0e4d382611787a10f3e372431f8e2d1c061db43b7853b0aae0d2c704900b263a4fd2716cdc90c7e08bc1e383cb0e8a4cec1a78373108221dc3cf8a2b00b21d3c23384791be50a6e71695e306a2081c6a28d3f1eba574414d8d3c9ebb34e431f8065045e0f341e3879f0796190c32083731a9a0b146a492b7069e0ac44208c6d10ee3d7214dc43f1a7e34e43d0879f2bde353414d8e092be3155c3b6429b8c7e019411787a10f3e1db414d876eabdf34fc69c822f069e4c7c69f846d1a8157b623f8059271957ae3c587871c5d57a6014802b1aa5579e291877d1c2157663bc95d90a4637aaaf1d5e31bba57447168de50cbe5796aef8deeabc7081c13a82071a76377c2398dc7045e578c32095e4abc7371c11795e32bcb1e246f455e3845e56c43868deeab631e8c3cf86ef055a482a716c2070c9e09d26cfc4bd253536762918e2894b311fc2458df091b714946c8435187960f1c1b88207045e166413a95d511b618ac32f86410abe0d44aef8e5086a301541e383cb06e229641a88cd5879a0f1c162879f1b96383c1a78d9e86a30f341e382c50f3e38b46ce8dd506a215146368cd50d8e334a716c79f256e0d3c42088772b62369c6cfc2b118db319c3a78c6c94b30f341e382c507960dc46e38d9f1bbe37a41a985451c59287e70284731a9d236e0ee83cb078e0dc410382750c3a57543d187a12ba217fc13a85990abe0f2c1e3837111b62964af18a1f1a9a384c2398e02943f1e7c50f834f06a6367aaf1cd391b9611cc6e448db87960f1c1b8822f08d619a446d95df1bb616642af879f1ca20d3c50fca2b0e9e287aaefc3c1078e1e743cf95dd884a1fca46dcdc71b3e377c46d8dec94b316642af83cb078e0dc43cf8a1b14b229943ae8ded1bb20d346d54e09abba350c70484731bf15776aee8d3d08fa37c2aeec46f091234faaeac7a10f3e52e2ae5cde308f6377aae3c5271b114dae9b58ded0f0e39329b5c7812b8d38b61588c66840f081c6b744619bde1e047284213ab9238c2103ce2d08c2099412d822f040e572caea420788d600fc1098c991f5a155c2928206842711ac01f83c70796084c1b9941b26d63eb41038c99993211dc2418df09933381c2388df2840f11ac01f83cd07820f2c314845d0a460d0c1039073193211dc71287811bc132661e083cb06860f1c1b98ddf1b96384c6c58e111c0e0d3c18c870519314dae9b595d59c121234703536b88f638c67188de28427084c9b595cb88f611dc70b536babbe377a109d5cf08d600fc3cf8fad020a572c6ef8dcb2baa191c70786fb05621dc41a58213107e21249b555d58f421e7c3b655cb88d61e843cf847108ee1db401f8fad020a0f041e585e10c8e57746e68e211be61bec291852501c20d0c14582069c5b1184132825b04d208bc3cf8de51ba2382c032863f2b9638b41a5834f1c7657543238e371ea6210443b8f5d0ee157563d0879f2ba2578c3bb4e2d9bca1e841e083c70b2a1e743cf95d5084a107c6628e3d0fea38b44698e3b0ba21d3c2ba8cbc9c5b37441e683c7058a38dc1588e2cabab3744705863f00ca00fc1e383cb06e657943238e371bca11ac1e083c7084a107caea81051f5957963d0879f2ba21db4af1cdfb0aae11bc71455d58f3a1e7c15893070de21fcc71e55cb84d209946d2817b1bc9) (q (ReplayFast.packedGroup 6 0xdcc223d2ab28890016313817d02261e8c3ce844728161adc35f86f1051618446b4811f000918463d0879f26960cac3b68dd10c8e1982223c79f1c6a4d2c01844458f461e743cf863123be1bc437c86b71c8a379c71f87f10f0241049d88030821b33540be81130b2a1e7c2cc8d5320f614bc0868445006612dc5f6899b17fa111c2bb8867243a2fdc8ed88b50e9e1b9c5f58611026e21ba5f5c7a30f421e740ee861d0bfe190c32e86b700611b9e0be8d810dce21be3cf8e3b06561dc48cb8dd0888b04340898d5320f616642ca852f19aa05f43d0879d0f3e21bc3088beb0d0e12d45f68bfd088a15dc2bd921d17ee22d43a78d811c7a38ec3f893510e25360631886ff26092fae089907b10de18440be8beb159e188c71a8d81026d2fae089907b17d621bc6cc940b1b1a35626cccde70f0e38d25f5c1131c82502c6b346118c0e184471c486f822641ec3738beb1b3221bca0586111c812fae08983c7093a3d7c4348067037d21be0be81131b32502c6a38059005e4cdc0928f408dcf18740be81130f461e843ce879f03ba12d45f6899b17fa15dc2bd85ff17ee190c32e874f0fe23942086c1131aa641ec2cc85950a5e012466a817d0796077471186111bf2387430e87212a422fac9678e1f1c1212f46af86e71a820164017933710de204403c8105021a512c6bb4e098f461e843ce879f17da266c2bd85ff1c4e19743f84df99aa633546fc8e1f0c62044c83d8e230c2205f4380865b1b0322d4459921d252e36025f5c61d0f461e746f586b68dcf37e4089907b009205f41e386e71c3a3d7c0dd46e79bc2387c1e083c70f3a18c4ae28701116e2124373810517cb109420f8beb17ca1a6c17e46e7878e1b9c0444d9f8066367a6fcc11320f6388c3d1879d0c461adc5678de11bd61e1c70e4deb8e1e389a6d5c7891c7d366630e817d0f461e746988d63005e1adc384812527f635926c6c7871ac1354e6c68d5319aa05f408985950b3214dca6e86271b3222b46c88dab1b0d354e08984b5096e364ca058d529b331e7c5f68bfd0aee2fdc9a5874f1b3136ae3d1879d0c6236ac6a984fd0de21bfc35b8d929b57181c0be81132816364c25a93af20a936a640d8f0e9b1f4a5c3d187a1132a17fc3258d971b91360622580011d0106760ce8dfa9ae31e843cf864b06ce1dba0ced30d10ce4a5c0ce864b1b2e37420cec7a10f3e1db43b7853b06ce1c9c6e8419b8b2a166429b4007833606740034acf80922b3a6a5ce3d1a671de4727423f847e4cea64bc23b1bb528ae1e3942882fb11ac0be8c97101e28ac699847908e637ca699cd4108da34f2515c17d08d6325c4078d3f145637c264bcc9719aa5744320937699ab044c2cd859509aa502c2694c97992e05f466a4c9782fa1ff252cca591a7e11c469e483f91b22036abf8b1903862a9a3fed2b1101a35020bec3c702fa1b9e0338069037d08167058dfb08da38720bec46b022605f20ffc113079a0f040ff82050c460aa231dc7810ef237744568e0086bb1de46a5429babd637ac3c28de284b3192c6ef95e11c15081e6f28ddd1b0e1bfc8ef4113840e044c14d8259031e377a19ec02f207d09766ee8dfb0f0e3802103c113040e34fa089c113040e18ec69e835d053609746a2863104b234ec11787a10f3a1e1c6a58d4f0dce0cf4aef8d330de2477a31dc29b0f46166c3d084390c520dae95584de86bb0a6c12e8207022638246a2434f8a4a5162089c29b04ba044c64b829b04ba044c12c8de500b20d74ae8864b1c760dac43c8811069e00ac6c885250f0638a2231c4b128010dae1ae95d10c564d321aec29b04ba044c02c8dfb005e0d741a7c29b04ba09646f28121069d0d7602c880b252e0d7471d863b08c90d7602c832b0a76118a089c29b02265744325835d0f0e1e2cae1435d8536044cae8864b04b257646f6411388fe18c402c829b04b208bc1b581131bba37ac41f81f703e2573401788b51172487497f940f00f212c40828117021a35649468d7082270dac14d87fd06ba044c717817f1b521e047268d358aae0caa089c29b107e0cf41ae818b02fe363c6c081130f02366241fc7a10f3a1b9a3fec36b1c0206540c595c71bf11dde3d0879f0c960dbc3bb436b853609641b587871bb90dae117829b04b211fc31880590ffa0daa195c7a10f3e0caa1b5c631260a1e1c37895e48657192c3b6429b845e0dac195829b1b92372cae988b5243a0cac1b582071a720a6c41f8dc885370cac6e5804d040e0cac69c829b06d6099c117805911a612946e68705024a1b42469cdcd115a375c302847f00b204dc09288b925fe01e401585251b090cae6d588b323b6081c14d832b06d608bc4568d4b0ef23534469834b06d24bc469a48d38f421e7c4698d3f20c635226d5c20705360cac1b58633045e36ac4568d4b0c0a196c704d2b11a8136ae3828d409b2b35042468d4286570dac1958d9508fe015c9c8483f8c0e20fa6cac32b23b622cc1b58633053608bc4568d951af9369e70887791c2536563028e109afb381c24887050cb520fe245933686570dac1958491101b11fc703432b85361e843ce883f06d60cac40688b925fe35f4017812111d135f619588b3276e37c2406d5bf045e015c7a98633042e0d2c32d87051c461de46be802f103a0b7c4749513101935f63d0879f1c06234c6ff4d7baa26) (ReplayFast.packedGroup 6 0x2fb443382570486377c6e588ad0c22384470786770c5a1cb2017c005000637c4017805119aa05f408981dd0c3a037c706860d096a4a6c43588c300b60a2c0738e0f020e1bc495040e78dea4d7a02dc0031be2014406f8e0d096a0014017817d0c1a4a6c43391db0c3a10c408987a30f42077407389bb002217fc3218645023e384c6e58e11047e0cd46ef400580a2335400181dd000a18746f8805b01be383425a9445020f1e8c3d086410bfe29bc3868e1481bf000c66a810d0e1e385202dc00300a233543788703021a3832002c003000a34fa019c59b23b1001602880031be2382c0028e0d007e05f408980331aba016c6e58d6d1aea025e0338f5080b75114089819a80671bfc30388c5020e0674707805b1ae900160018df100a233540be8113281604340028d5d0de20a2c01984b7255221ac90e9221116a025c6ba819d00b6383c438825301be377a0cecdcb2b9e08f427e418390d214da08fc62b0c82190c3228e0f1c26372c33b871b03ae22aa08bc24300ae3d2a06fd3a1085a369a02fc23b022e015c40988e880a3000c70340058f461e74ad34003800600140288e1d00be388c12a8253047a35046f08dcd27424aca02fc25504a635042168de080a35114001861d02264a843868e26800701440028cd502fa044c3d187a103ba511402f861d0c823bec2ff80111376037c95083cd07821bc438682a9023e12d40018d7f00b6325c0728d4e823f576c02d8dd30476351c072c1292981037e3d1879d0e121ada02fc0510226017c25a84b701be38d4a058d6081bf5114028805f096e089202fd44500a233540be811300be04340728e352bb6037c3818d070946019caba81291c7a081c6b040e599aa017c086944500a205f408995db00b607fc954886710d64a5c445811d1b2e13ec37f8dd280bf5114089811f00be502c6b0819d03fe354202fc11f0de25114028800502fa044c1148e351ac2000c6bc805b1ba208ec0c18d448007183402f811509f608b444488870006200490e9297103256ac07285dd059a1a72114d445023e08962cd84e103ff0014089805b03fe089412a81831a71089611e80048307019c0c141ff847a355a0cec59b0449047e0ce80510de207fca228cd502fa044c08f87170d9a081e05283cd07820aa43d0879f1c6a35e43068d9f0526016c4338c4d1ba24a5c393853b0e9e4d4471d419da88a1c2c3119445000a044c0cd8ddb0476376c002823d1a8a00140be8113047a08e46f2842d159e38e46a58d91033a38ea0ffc05f02120cc20cdc59b0c2104363d1879d2aa1014666a87a30f3a01446fd861d021a5114aed868700a237ec30e81130f460f343d083c103ba19042ff801104060aa408980511bf618743d087a30c82016c6e48efb000a08ec69e8183825255d2028d5db000a044c1298255047a377469e8dc900ce4c2c265400599aa05f408980051be6081c6c4907b033637ec31895bf03fe356ca058dfd0dfe196c45988b7252e21240938445159e0ccc2f0818305160be41568d971d0237240288228888b0f041e3879d17ca377212ec05f1d0107fe052819b022600141038d8920f601240ff833304b9066e0028cd50f461e7430e819b021b37f408686b6840f001466a87a30f3a081c6fe86230d6e51143858e04840f05140028df319aa05f408987a30f421e743cf81dd0d0e066c6fd86310c061bfc32d88b3040e26545f98713088a363c9558e0308963722222c5950b324fb2103c005033637ec318817d1be6128c22285e10c4e18ec701820706a23722103ce011bf605149d08787040d18ee002819b1bf6180c318817d1be61bfc32d88b319aa044c2cd879d0f3e112ca228dc90c23016c2704445833600146fd8445099718ec701444ba52e476c21981d720161c9c3ad875d1156301c3468bfc888b00140cd8dfb0c0637cc3d187a103ba11142ff864b0c8e37243ff8dfe888b066c24f80051bf637cc37f868702261e844d28717282a1c4a0cdc00519aa044c3d187a10f3a077430e810d0336380c32185ff1352266c34a89a486d71904a22419b822605f4002861d021a37cc3cf8703180a500c3a8874f1c5a3722086ce05006f1c34a22400599aa10cc0be81130f461e843ce879f03ba043401b80050c1a0dac30e819b096a2fb45fd899b132e2ff494d85ff10ce18ac32086430cba2fe437a86891c921d1c455419b86d61874002860d021a00dc0a2817d0226066ca6e844b115a219c6f092970316350401f849d06f2207c6d184cb1c49066e0a2819a86d704340a285950b324fb4002860d021a00dc66a843302fa044c3d187a10f3a1e7c0ee836b088a387425a8bfb1336265c5fe929b17f21a242ff88670dea18ac8ed8e3711564aac3238dd11c761d6480544458c620014086817d0e02477a1b5c10d02fa1bc41b586f1000a1834086803719aa05f408987a103ba387425a8bed13364a6c251886b007e230c101828b26be503471b4005821a33540be87a30f3a001470f86230d6e1bc46f58e1d06d718c48ef4005821a0514a6e810d028a33540be85950b3214dc31388ad088a07743d0859b0f46044c0be8627000a15dc2ba899517da2fc42ff84ed17e61b6c26f4005915a189c08987a30b361e841e3879f079600143a28611133a30043a88bdd06d60dca308c7450f461e841e3879f07961d3c3ab89ad17c2)))) (q (q (ReplayFast.packedGroup 6 0x8fe23d8475228900160cd8439069e08bc002833d04c608fc862844522ae1bc419e870d0e1e0cc441d9152888b001421c8253067908fe21c8005067a11ac2f785e70cd60014236823f231e10e419e870f22ad08fe002819b069e10e419e826308da4364032826b088a09a41b5822f08d617bc2fc842d105e476c7a9900b256e46441a59195047e1b7c3b74445a1f211b4888442d8522504a12bc63704ad00161a7819b087244d400290cf04c610b2002c439226a0d3c0cd8005220a09ac2164005888e11141a7837d20f20824117826f000a049c8b24005887244d430a803922fa1bc4386870f22ee45d41588291102a0012223c439226a11ac2f785e722ca120c3359172888b10e489a834f033609a4216d173090645921b5c439211e02521aec3e726790d3e00880190a72066a19ec33d228611c48c6433d88ee11b48a8433588d617bca714331a32211b48aa419b83360cc2199c43d0ab10cc621c83311d663b0c2368ece866310e41988479090a44d2198c439228611cc8b242f9882a06f217ac5af27a909663a7803084af019415882f51ea5094e235823f8bde179c335419b833610e411f42438916531a11fc23f1d5e11d4758423f890211bc760419b8912066a116c30507da483a0ecc1d903b60ee2114c8070e0d089621d80f509c1081e20c87e52ad907fe21c843d0a6a1cac3c787950e8a15ac2ac8a7683d31b7c26f419d8f3e47aa0cdc439091e11f4899418d8df603820bec5e10bd61aea09bc41f1ec1047e0358868822701640168830821b182432d410787c21a5c2d187ac81cf0fa4a1b407d896e01f2058c613062e107c9f481e8812f1824124813680bf19eca9c86b6805316c48ea40058522091494a40038052001470b80032ba2044c80480971bc20cd471187850ef6017a04bc7830f16017e71286431c3901366f7878b1c7900a60148113000640241e083cb069d00a600280032ba2044c80483350052192c95a80032ba200a432280051c3900a600280032ba200a41b58e1c805300a400281130006389480483350ef2388a014c1130006402419a80032ba2191c321800502fa381c7118dcd1c3a388430293f6800b000c0898f67009a00140148499101e023c048806700b70324097402980065744058802880a338ac3c58de6805300a402895c9005238c4028c005000618a408985950b320142015c23d04a6371a014c0050006044c31485950b3200a424c802b00a310b402d402b800a000c014849b093238a470595d10c5210e40be87a30f42379401584471ba100ae11c932b0f1238ec3238e368053000c0028113009a166c8ec808e800b014400186290226025c0148acf00be039c00195d10c5605f40898e0d1c16362ca0586410c8a00ac6ae8e0f000a372a073c05f0226000c3148029159e402419a809700a257443158f67051610e40be87a30f4238347088d8b281618140158d5d024a0954382802f1afa372c45b92ab1092383c17c93e702e60ab46ba8da101bf0d949c0405f812e34fa014c0971a7e025c00195d10052191412c4029824a025c08980031ece0a2cae880291c16377c6e5864104a2015c9648e0e8053025c02880032ba218ac0be81131c1a502c6ae8ddf1b9600a402f87810562384c3238e0e812f1e8c00184390f4218a4223817d0006574404b810d024a0144315811301ce19043238e351ba2502c11d80df257d039e092805900065744315817d020e37446ea80e704a211946e388750e42222c6c29401031a12c46e78497101d041e092805100065744089817d04761e2471f8e372816190c0838e490052421a086c36b1a89025e0be8097021a34e46a4823d0f11043632780032ba21934028811302fa1e7c02c825501ce043409280790052041ca058daa821b202cacd9258820f1e246b240e780a2044c6e98dd5281604646ab40978c9e014400195d10226191c04b825501ce374c6ec940b024a037c8018dcf11a61e046e340e7800657443238051020e01640be812501ce23a2083c64f000618a4089802b01be502c0188d930f022b3c6f340e782fa4d8a06fc0030c52044c01495e9159e037a04bc0032ba2191c08990091a9a1e0469d833506b9014600195d10c5605f42cd805101ce025c6a286ff0c0634fc26f86491a7208f482b40978226000c7b38687079a0f041548003022601342cd809709c1039e001836b2ba102c6323944480a31a1c058805081bf358405ecd690f023562058c0032ba20dac001862908721e840ee940d0e25014602880730d0e000cae8870306d61294001862902fa044c2cd85950b32203c5f984d7297a14fc56780b080b72b3c2994051824a014437f811304aa02f4aed80f5158101460898003017a5744a2286470c92016c24b805102fa1e7c7058dd11c761c0c11d8c0517fe1d7498f40bd8006511431484390f420774a06405ba88a000c089859b0d0e203c7b3859509ae032402895d102fa1e7c320864702462c8c55c8b2b0e9e095471d40518d0e000cae881131ece013421c859b0b2a16640ee805109ae02f4a22864727b6157a028c577101d00be1218633024a1c1442540058562017a001c00500e6014466a800302fa044c6f8802f1c16128c02d8e0d2816357425b825517d9016e0018df1005e382c3038051000a01cc251843119aa05f4089859b0f3a12d419e8d09149e) (q (ReplayFast.packedGroup 6 0x173445188f70f92101420189dc8113089421c80888e734de437fc2250e711be637180048dcf102c4664439844a1b0c2fa85c30dce00140ce892f0dc6246420287c911f6474c2d086f9002210e40e88925081606ec466894725d6244c1f39535084a1c342518f6510ca0e8c48e46e7833a13bc37381d314651b9e277819d0bea001437189e70d86170c20287c911f6474c37c801108721bfc10183e90dce29cc20581bb0f0a10ac38684a31eca21941d18a028dff13bc0ce81c912dd1be6ad684ef09ea294a2fac00503d208940e7894c8997149c19f44c987ca132221ed0a9047a413a044c019002210e404486ff0946265449482d713c910ee14880b085ef181c01c824920d1067621d843928de089400282f70d0e1ac40e2819d0e16556c265843d128e074c523443d8b4610f43d644cb800a0bdc34386b1038a0674385955b03d223ac47b84cb13ae2934167948513f1132e00286c30b861f241ff84050dc6278a21ec3d707c226e20cec00503d21b0c4c3898112a6170c2d183e10dc61eb44ac88eb080a464a002c5f5033a1be400285ad033a1e7c21d85b9056e10f42da84ca8df31be42fa8005033a173c2db87f88df31be42fa92470e7207fc2d6819c8df31be42fa4807a76e20bc2164801a786149c9d6478f838224923adc3e7200d180e00182a4887b10ec21c843d056e1454301475994b257022fac5f50bde125a2f3c75b0f3a1b9a27dc003079a0f0415240058bde17d40028497a4561bba19ac6b52b1900160ce85b5000a125c0ce84190a5217bc2f384390942127c336826b010e1d6427d8785066a1fe41cc911c8f0b0fa42124759883214a40ff8023002217e421c957f2606473c0ad95170a69001629481ff000a06742dc896b0392484449444978a5207fc2f785e70872128424f866d010e125c3ac478181e6424224bc4ed092d1dee1eb93388eb7167c8f5475994de13bc112893e8dff10e437f93c908e21cb623f8eb08dff10e4899824322cd1be62dc819c8deb4254a4746e78b46168453946cda16208c487945fd882606eca138369012507a621d81e884071facaad41ff8d9a28f410189790bfa2a1c21d84391ffe283439883dd03fe23c443287a90b4e1a1cac58a6a83ff17f454386cd147a080c4bc8fff141a0f741ca87310b721be466d85610dce1bd43f28a8d03fe214440283210f220c043a78a2527a229da37cc5e70bf23ffc3a146f58d9a28f410189790b7217f4373819d0fe117f63668a3d040625e42fe802300221e742df840b292d1b9e3668a3d0406556c4bc46cd8d9a070c4bc46cd8d9a16e451591ea8d9b073449c469d8b7e0fdc979948b0c7519860ad85368c970fd435787b885ef16ec17b463b8d5e50e2314d4431f75189e0639044840f0a3c0d14203a48e18ea0ffc5f50bde179c0118019002217e421c81ff0c9e192c4bc8147141a1b344d086290406023c313865714fe127c2bb8a77040e0694546876d02de05c40d0874f1e0d18a6325869d12f1189e32589790c76080c0948147141a07fc32780230032004421c81c3147a0694366808f093e15dc0b7937c8407192c4bc8147141a07fc10186611341080e314865914b507fe0a284390c9625e410185350e561b344d0839b028e28343138a871b5207fa101c64b12f2051c50680110032080c366808f038628f42f780230bf212742bb8a7702e20694512877302de1d5c81b420384062684366c64b12f2051c3308a0c8d3b070c51e46898746024a330c979038652a451e464b828a10f421c85b90a6e179c2fc8fff275a1d0a31dc1c11271080e21c8203000a128452d4203830a080a0d9c3f70365080e31d839b045e3a9c10189791ffe192a101c22f0c760e6c7538d450bde179c00c8011028e28340e18a3d073a28949ab8e97041627bc20482311d0a0c948f382028c97051498083aa8c7705142fc8439087a18ec506814712f216e429b93ad2a2d18ee2f3822f0bde19bc33681850c763ffc4bc463b8bde008c00c85f90aee29dc0e18a3d07ca069499e8a2502de1dcc73b8a8c89930e7426446298872193c25141ad8b7a06b2313c439087a184639f86038b6e14da2eec7f7057914fe825823b1d1114e62db853089f71e742df91ea89af508c85644cb8bea179c008801f0a7e132c27d81a10a72036c35f8f49038a2a1c34d89ca899714fc2fa85e709ae260426586bf12a61a6c80044d78a72071426b453f94d607144b744cb8a724b5c26589788a7307140e192d7147913ee4bc81cf03a2242c923896489af272c008801f14d6036c0568f00899707444b2449789f224ba225c6572ae511163b68a6486d738142368e26869f49b42e64335866a16e44b243358a52071451e42f7887610e49e042538236396a11fc3e72019066e20492ae800b00140cd823f08de121c2409166833700140cd825309020cd41358439032653ba129c46b0bde179c33782530872066c13590f503260012129c43922ae11ac2f785e70cde10e4002847504a61c3c8a3870d22921bc40cd834f045e09a4131836b21860a4417b434f800a112c23a8445047e10e4235819b069e107ca77444b88721114235819b000a08fc1a78447883e43d21a7c5ef0bce0d3a222c41f000a1204243846f033611ac2f785e722ce440c1a7c26b0cdd0cf62d985d28663183cadd423f887208fc89b848d2265) (ReplayFast.packedGroup 6 0xc6e2884b030708c46ed404d830638540ca8351009a385403c8e3d03060cac03c8e3d1c2a060c1b5861b0f3e166440f8e5103da36b42af8545180106560c180791c7a38540268599032a190caea823706d2156c125836e832b060c70a8599032a15642af824b06d607b69cb81ec849738540c18079069a38f20cace51032a060c03c8e3d1c2a01341258dad06a638cc1bd826b1a9e287c0b9881886f7013470a80791c7a060c0ca8e5104960d4c71983c707961d445ee837b0c8a0dbe61f836a86a736b472883c7079611f44258d4f1bb60dec135835317b9092e0c180791c7a385402688cf1bb61d44805883d2492092c1a8c8311c65092e0c18e1506d6000c1258dc4869b0134195c26b03db353c23c8e26832b060c03c8e3d1c2a01340018dc50a7606546ed82371ca214f43ae81ed1c66402c135883d143e4924125c5230a4a393c9d58d9a846f1e843cf86430ed907b603c8e3d1c2a060c29e8e331c4e51142368641187e38120cac53b119e0cac2fc418380f238f4026879f030614ec0ca8ddb04c20cac5328bf4832b001470a80791c7a060c3d187a10f3e0654725864103da17fc530853b0f421e7c22241ed8006371430d86171c0a201c72241958f1238520c1c0791c7a385402681950306392c31b823710f24e7c0f690631bb507b62cc81ec846f1c9c2338ddb00c6233c6d64183800a065403c8e3d1c2a01340018dc50f461e842cc86410306264c2ff86010c36381484688730e4e376c0f6c8cf1ae2157a0c1c003030637120cac0791c7a385402680031b8a2fbc0c1c26104d6376c6a78727005a21e4408824b11d101e603c8e33030601346b88ddb1c2a065472580791c6611ec0018dc50c124fda0cace1500f238cc3d0879f0b3206546ed907700f2060c71941958306000c6e2823708f61f2203cce15084e013403c8d711bb60dbc0018dc50c1238541a8864727ee392a03cce15032a353c23f80031b8a00b4728836f0c621824327843303aa1e743cf80791bb657b40868d4b03da1bc41a5834d201638b4722883d273e1d3c3a492490bbe344c34788bc83db385423f80031b8a00b431886090f3e1184265875703da4fd494c9294899738b43a78cca83db0a2c3278d4b08fe000c6e2802d0c62182421981d50f3a1d5c3a593f510e621dc9249359117207b4347810d06223914378923288c31e743cf8d130ea233221d8cc450ea230921a6c0031b8a1e8c3ce94fd0516148c5968e0480f33854002847f0c62000c6e2864f0f4201e40868d4b0df61c0472583b11c8901e623f80031b8a016401688b925fe01e4125c1251c4d06567288e1506de18c41a6824b032a38121a6ce150c9e11c41a68e04884f11dc713436f800609246e2434d8a46352a125c5231a65065671380031b8a0f1c382807d1ad63d540de41838efe3942026c1831bde0134aea8e510efa1e0c72784cb1c6501366f780030f420f043ce879f079638f4026878708c238cc727876f0bc221aa0c1ce15000a06540ef81831bde000c6e287a3079a1e841e083cb049638f432285ff0c32186c30b959d1c9e287c72282a5062e0a4460c424b9bde060c6a7834d032a0dbc2304195869637bc0018dc50306353c125802d078e1e7c1e58ddb06e60dc470a900b107a49247ac81951c9e38cc434855703da4d2c3048e3c869b05fc6d641839bde000c6e283cd078e0f2c2cc82450306019c03580691afe0b0c6ed8e151b5a0dc4157834d10de39442af854518cd060e213877710ea16542cc84cb110e4d9c1318182910f1e841e3879f07960dcc1b886432be1132e00187a107821e741e584ca90eb1ddc213800307821e843ce83cb10ea132e265951690eb57547288def0efa393a3bbcdef084e21a43bb486b89963e92434c0031b8a0c5c18a8e4f0a4e366a3bbce3d084e38540018dc50c1237bc12287770a46381401c847103da20dc9258db68eef38f46f787871c9d109e2138ddb0f421e7c2cc877720ee15623bbce331ade37bc3bb8868909700140ef87a30f4211ec2378e3d1c0a191430d85fe884f37bc719820907820f1c21383cd1c2a21ac4258e4b058a0ac4418841f18dd21be00187a10f3e2f3ca5c92da90d738cc6f788698f063942425c0031b8a09143238351106311d471348198a4a366a409c03d1f59202e2f0876c8f93191c1a8478f845e000c6e282470462353c08f8dda827b04f48f683bb035d1e1600293dd27b51ce628385750a5d0efe1f180ad2401030e1e483bf067d02de00280b701851c7e00280bf24e91bfe38f8e5f02e239b237cc39507322f5a301c6030df23cc425a8f228df312e425e91428c07463c79f84b722a517e66d685451ca117d620987d88bdf170c90345e78812481221cc0c505450d3e1a7921886671f847ad42f5872a1e52112c361079d07fe8f98245049208c485c41e990ca158c8424023a43a3eda00fc0030522025200cc3cd0c05004623b84911d5d0016a2b801903fe008c2d991eb0baa00640ff80230b660f040d8822500060f340028011003e1c2c15282f501ad0676123823104923a5a011c005003207fc01180898fde424a011c02312ca08943c74023844a07340e1890a80330894a3f8225087217d42e1819d000a07a436185ef0046006400885f9003e102c37c85e703761bfc39c80d72a6a1e14386808907421dbc0b783330ac2))) (q (ReplayFast.packedGroup 6 0x4646c84143878216540d88ef502f6369208cc03d07820f1c2ca81bb02723bd4045871f0361043608980031b76379412283c7021a37ec08c814317b20c5408f8d908287044c00183c1078e0f2c19f811fa7e606ea086c0031b76379412283c10796047c108810c823f000c6dd8317062a38e42968d90823310fc0194113800636ec6f2824507820f2c6a2827702260d0471c831717b23d74086c0031b7601745e18291051e0432089c0031b7609dc6f2824507820f1c0898425083e2f8a089cd451c161d6423e8d9c821b358406fd3111c69025e0018249047a36ba046cd950922124c70b403399320812011cd611abe11dc6ae4001804600040198041078e50a404540338066000203ec2490462374202ccd791aee11dc6ba40018046017401b804d000601f40468001012a49fc6dd8dbd1a6e36d4092825500b222ec01386d08003000c3cf80df0ffa09246228bc704e2025c45a88b324924a5c45e8001005a3a0469f40978492025c70f8e070e0218c4086409784921c1404b810d0e9a35c470940df9c3a38d46a28e0b024a183c12384790225023602e87a30f3a188435c870b288901f602e80030f461e7403e862126221ae4378870b011a02546dd8d371b6a35546df8255023102361478d611abe34c46ae8125213501f6001801f00fa04940468dbd1c6a3834382909a811b01f40928079008e000c14887031b7636d412a80590da101f60018d370522351a00fc01f1c3d01e6001807d00f236f203ec291051e358a02ec003079a0f0415193110031008e01b800300ba36ec70e8dfb0c2a008c145807d1a8a121409282470226382a03ec3cd0782000c151828b1b76185401c808d1ba208c494a882f1c1611b49db4023806e01746fd8e1d046e00dc001805d1b760f1c011822f0462091c6e88d45012206f40dd8bc901bd008e01b805d1bf638740c1804d0f3a1e7c01186f10dfa38dc9158d1a80470f1c0de8127000636ec03e8d6100721e743cf81771c6e047c0a184b1004622220bbc70b1a362f24593414388c6047e97e8d4527f6382a02ec183009a000c02e80951be61854124811f1c4232640bb411f9be6000c04a87a30f3a1e7c385811f1a82122c0ca828b0d7a346ca7e84b1055a388c7db886723b620740a1419589161c2c001809500721e8c3ce879f242622f4258882f00be1adc8ed82ad0c3e207471181438ef20caa08fc24b00060f342cd83c10b2a1e740ca405d8306013400183cd0b360f042ca879d00ba047c0a1870b0496065626a93fe8287120c00181951b7e09241258142832b000c1e6859b07820f1c2ca879d032a0afc117823d1b5e092c26a82a303764fc41b29468857f18b4382800309fa3554125c03b078e41440de41958c5a120c38282490329050e0018dbf00fa359208fc04d006e060c02e84830f46166c3cf811f0286092c6a4870b29a60b04270424b800634dc124860702ed050e026818300ba120c30387050006049412a814304961c2c6df8d7b10e1092e24183c728522c9a0a1c125009a00dc08f84830e0a1e8c3cf824b164e050ca6982c10261050e2cd814284971c14092909b04aa120c303870b1c1e05de0bb8870823f120c38280030b3609c408f8daf1a7209240928bf315721c2c0a1c0f509c5047e24186070e0a000c1e683c7047a2fcc38582c517a60ac46df8d49007200ba02ec705000636cc304811f051e356c0a18dc900ba34f4248802d005d01766e480031b66182401d8c9900ba41446b94143800636cc08f828f1ab6050c69e803b046b097c2ae4143800636cc3828125213637c208fc0031b660924382811f1a7a1244092802d117a20cc424888b05fa074427f411f879a0f040018235054636cc30482490e0a092c6ff808d1b921ffc6f8408d800a00ec1e5859903be097c08f806b011a0de40a191e0849700141e683c100060a8c01d85990e160d34125864904be0afc08f806b011a02d49a3434d80761e743cf805f1e7a0324a98424b9b92000c6d98609055a37c464c95bc846b000c6d982490e0a08d469e8c99079a0f1c6208bc70e16097c6ff8dc9058a0ac46054235800636cc248802d188222f438592491bfe22d4316810c830700dc00183cd0b360f042ca879d0f3e0a9426981831be636cc6fd8dfd0e0a075430782910492092c6218c45187a26f45e3868d0972356c11a82711a7a35c40168e03117a18bc3a393ee846b097c11a424b993237ea11ad2fd1b9201746b94183806e060c2ca859b09a6000c1e683c1054a092c11a862f0c66326419584b5187a0a446e18d711b5d0cae7128d711b99092e00183cd07820a9401b8dbb1c3a0a4425a8c3d046f11b470542358b2a166c2698003079a0f041528c990e02183400181ed012a12d461e82931aaa08d41178255047a34dc6d7806b26e908d69d7865a83db1c043068039052222ba0c1c0031c3e36f471a87050c2a092424181830c5e18cc0188d711ba5065630a8183a60a05de84688b480f30a4c6aa4037809a00dc3d1859b0f3e137c3208496809b01e471e8177009a1e3c11780031b8a16542cc82311bb6191499f4177809a08bc03c8e3d000637140bb8c3f0c8a060a0bbc0051c2a01e471e804d045e186c40f8e510f1e366c0018dc50f461e842cc8e330ab214f40ca8a550bfe19146ed82351a9e01041bc81771b590656719804d1c2a) (q (ReplayFast.packedGroup 6 0x7740c9953b03fe0e544c641c9a1560c541034193812617dc2f485fb01be545c2f885e9001e00840ee815b030e07240c9895b093a071433592671411064e0c98ff683933f4c7fe83171f7d069e8fc83e90e8e003c00e810501a617dc2f4811b024e1d2435c95830de212c4a6581c90e123ccc09381df02363c5431981dd012a0414007801703763d94045846b034e0bdc79041c9824e077c08d8f1503c20b1479b82b113d607244aa4747801e007408280d30e8e1d2608d81271e691d1e2fb85e90d72560c3f795a88e6f1cc44bf472783c2078c1f383ce8daf283c3988a8e8da328243988a828d9f250c398891a8d4b102c351424183be0774ac382408d470fac8fc46a1848e08c474d469f8d3e07440e289608d3f25d40e18a3883231a7c0c481910326397a34fc69f1d4a061c733469f831e06147e7468d87ce003c0f081dd003a5044a4f4685924218b60e189068c1307340e089608c0f17dc2f480d107e61adca4f45ff85ce0bcc4e645f992fe1a5c4a842418482263229ec00f003a4224a4580d68a631e741fb91f88a5b284c34b8a0e8a0326c439889d089ff26c40a3895089fb263439889a68997101c1f491f888cf0c04aa644638d3e1f641dd83c5243e164c342446184261f52222c7650fa50ff605580a916d10f365a187511615062eada8ad115ae1a5456c417f82fe39cc80c818b1f5d05fe1e68e6502fe3f321e6c17502e63a8a164c2c929f603f2102c26f03fe262200cc003079a0064151870b0409004e009800901a90f2e1ff83fd19ba1e0463543718796335c1b881d1198110fe07a81b88877105407981b6885f1064848821d095247b2213c41506810f2e1b88cc10796073458643cb86e233048748c2b17920b3c63543b180661f5a1bdc3e90b6601841a981ae86e3102c1f48a2706df06f498a821086d71d943af802e86af52cc0068fac86a755ac194924486a3102caab434d8fce10343eb4341837a00140dd433f8b621f5c01987d8853b1cc41c886a4852f0a5c14e83ce865708ec7a943298132010c0024319837a0eec0d842c18e7e53cca4342bf80ce04a40c0424d8b620fdc0d7806127ba06f40dd8099000900ce323921f0cf600ca029c773049a1db2002c00500a50a6e002958e84bb0014280424b800a5322122c005281908de00294be843b00141ab40fd800a03f2109c005287d08460029436840b001484f41ed800a1a8a0cac0050dad060e00293da82ef00149e9411f800a1a8208bc0050e6d044e002923681cf00148f040bd800a1b3a058c0052585016600292aa809b001493e4037800a1ef2019c005085d00be00285fe804b0014012402388ee3ed412e401f8fd220048944001809a000401b802f003e008c00183cb07821ff432780330a460f1c3cf826f084a4e5c476837126d641043b84023803e00dc3278001000609bc0114051a3c62c4c0e08b8e805700140734023800200dc00f802b13260f1c98a81bb078216542128be3038607345a68ab9035e06c409c871e803f008c02c8023003e01340008037005e0f1c0dd800500061e8c1e6859b0f420f042ca879f1a6a511495594d30e160a9427080b1273201e461e80bd000601446f080951c0e387c84e8631249e4152028c00307820f2c25b84b900a2379c6de83411c820c5c60c40b180764142011c04d000200dc01781130c9e00cc02085232bbe1bc403580032bb6412408281290046023c117811708ee377c6da80b11c21045e0018de1012a388c058c28f0161044e3fe8036803f00dc00f87fd003e016601b864f0002000c13b94bd009a577c37883c1078e10945f183991b62377c69d81cd2135007e0268001005e00dc00183c1078e0f2c035801f084a2f240c0833f00d6000c1e687a107821e7c048808b043a086c01d876f14360a8c6d88ded1ab20a3c1d8401f800a193c019804100d6577c0ef87a30f42007c16087130c4217fc10e808e803f0f1c32780330a46577c3788003079a0b2402c870b022608bc088811708ee378404a8e23003e02c208bc0031bbe36d4708843b1c19044e020855c811b060429b402f805e00dc00087a10f3e166483b821280a3189430f8dfc805f00dc089808d006e000400181130f3e1e7402683c1078e0f2c109829b00a200bcaee40518a5a0cfc976402f8de2000c028878b1a8636e46e78609005a00bc70b40518426000c6f18db11a76371c6ee8609022e18cc02b832903da0ab46f4937b00a1044e0008003006e193c137811f1ade4fcc1e383c1084a00ac0bb8113083e572a089c00307960f0419f83c70b2a1e742cc8bdb17ae0dcc0a1811282ef0f0400183cb00020cfc1e38425006e060c0bb8bd683070e1cae5411f878e000400180370c9e09bc015811f0002000c1e083cb067e2f640bbc1130f4216543ce85990e8618942984143a5da14c202ec05d0286306c34a8c1e82871a6c34b8cac80bb32bc6108699196d00de01b805c823301a409c904102dd044e00181131b62370418c8d8282274ab418b831b1b0d043630b80df8e1e1ae202ec0012bae04640898003021a09bc01e806b011601746fd8de5083e0f1c1e08425000636ec1e6859b0b2a3874aed81291ac20a8c26a828f096e30c202ecde5083e0f1c1e08425000636ec1e5805d0a5a0d0460b81430522037a08cc0031b763794089810d2a7609bc0358311062a) (ReplayFast.packedGroup 6 0x1e743a180df078210ac3cf819d0fe21bc40e48731142a034c04b85e90bf61e743a180df078210ac3cf819d0fe21bc40e48731084a069c2d183e10002166c2ca859903ba170c0f38205046636f20f3d58303ce4a02102c73107c200042cd8595040a08ce34d944f14010816398879d03be1eb46e988eb046223dc27e8e43074227ea0f3c1df03c21a1cac1870b0f5a133c16288eb0a5e276447b8577296e28120e4c00108d61e742fb81df03ba37046eb828f0522359c7209583021a12c42678e391c0218cc17b41a78bd217ec3ce87430f3e17c40ee8a090da22a246e081e7133e0e843b78a210ea239320cec0d3032700042ca86c081bf025c2f485fb01a61e743a185f70a02393c06f87ef0d72273472087031c45037e0ee80970bd217ec069879d0e8614046e081df1bae08c44c489d10f3e274c72780011362271c3f885a30b8619a4432953b11d60e8447b8e431365025e8e780d3078210940c985f10bd219b4069839d012e034c06f879f13a6077c0f082e3059a252495189f481bf17ec3cf85f10ede17a433681df03ba037c6ed82311b89037e3ce85f70bd2077c0f081dd0e1a037c162819d1b7e36bc6e182b10ea2276a0cec1df046237646e98751052226ca04bc39d012d064e0d380d3033a064a0d3c3a32a75067603e81a5012f263c2fd879f0be21dbc4d587511ca21fbc7ff843c80fb077c0ee809700fa36ea0c9c0d3078210ac000879d0f3e1f443f840d38d4617a42fd8193033a034c0e491f907ca0fa421187430466069c10286870e2e401429681470bf225ea0d3c2330d0e069c34b86d70e2e08162f885e904d619bc9b2849d0a69069e84981a6839307840f181c907ca0f3a0e4c0d3033a064c0f081e3079e1a1c2f485fb084607243a18501040a262413587168467003c010815a840b077c0ee86cc8393108c4e685e903be17ec0ee87430a0243cc8588701046246f4135898881a706740c986870be217a4007801d084a0fa406989d1040a08cc4e68695137e19ac0e4866c84670f944d889d107d22544119820583be0774102423383be07840f1809324ce1f9438689c723e2274c16288eb0b8626bc47b840524321f1c9de89b281a710941f483e503be17ec0ee80d303fe545c119926709a6079c0ee839309361cdc82f423383ba077c0ff822f0be217a433641a7848225fa069c19d03260f941f482330d2e034c4d192670879034e34b85fb2a76545c17a85f10bd2003c0ee801d0dae19ac0d3808701a50bd62fd953b2a2e193c334926709fe256c4ba89670e6e15b42d1948311e2201417a44ff8936134e3c08a088937003c010815b038a1b441ca81471fad08ce4bf89a72a7608cc9338241838a2a0a119c6870be217a4007801d151e1a64538866b0393021c24d80d309b5069e14982911e2106760c9819d04660fa41f281a70482072221ec789133d07262f481df0bf607743a181c913120a44858424183be077428084fd05223a2c11d904e834f17a400780210bf6077495e8743034e140412082911f85090614881851d15069e0ee90b1034e4012119c19d0855069e14884fe833b064c0f081e3079e003c00e83e9033a041406994ca833b108c1f483e50d0e077c2fd81dd033a07fca8b81dd03be07240ff903b0be217a4007801d0cde1b3c09980db001e00842da844f09a6165c330419d884640ec1f4894f134e262434b89a324ce07144cf4193a3f20f940d38193033a108c81d874720760e542fb85e903be0774120898d01be08ca0e4c6a10a7d06761f483e50bee17a400780210bf6056c0e48743033a256c39b95a90d7e3ff40c28eea833b0f940e483e9012606741d0843c8baf05bcab5443d8bd217ec3a18021001e056c00b956b1f7205ba0cec3e50bd217c421e819d0cde0f462bd85d6833b077c0ce83d0887b26344d3875913110f461f285e90bf61d0c01083e9001e056c0ee83d1131a269c0a387311f810f461f285e90bf61d0c0ef81dd0a7e491c36741c980420fa400783e502b6077c0ee877707a209c40e48a09133e25d40f38147087907260ef81dd04e21e240e4878087a3024c1be83e907ca0f442f481df0bf6193c3a1877f07421e2c3c08783038a25fc4ae85a30f5e15c447890f3100a1e323c5ca090da225d45418a21028e16ac18090608eff17ec2f483e50e861dfa3c0c1c512b51dfe1f4877707ca1e043c4877f248e246a3bfc7830efd1e260e2894e8eff077c0ee877e8f07071439b478183be077450486d1133e1dfe0f3853e8eef25440e289c68eb3051c2d58731077e56a44cc443d83be07747d9823d1f7907260f381df03ba10f20c9d1f907ca0fa40d383d10326108c92385e9001e00842fd81dd003a034c483891b121e07243ac92bd0e861b3c0a38eff051e3f023acc91b0bd2077c2fd81dd121a079c3a186cf214a08f482541c9923617a42fd81dd04d61d0c48681e70d9e42c20c9c00f003a024c0c980d3120e246c0e4890d07261d1a0e4c943269223d440485ab121e246c2fb85e90bf60774a9d80df2a2e1d3436781c88e9b416c1478f1a8327024c2fb85e9001e00840ee81930e8e54ec06f815b20b63f4c27f828f1e361d2609492448e8f024c3a385f70bd2077c0ee81ff01be416c11890ba8e8f024c2fb85e903be07842fd898d134e1d0c39890bd224e1ae438582c522560ac44c5419383be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d60fa86dc8dc3116c74c467b8e2a19ec38b46d78e9e43bc2b5956e8da309d401f826e8d9f0c2c9c7455d808212642ae46cd86620a4440a46b98a1249520e4d3ad0392149c8dc46b18b461cc4470886489ff0e54398833909fd14461fb85108d4b0034004816e8d4700fc2ae46a18b8a560214bc003052d0b062db82c0877f16a41df42438906090a342c3811d050cae02b832a88c71f742314609807a3d92126c5310499181e2d687388bf30dc45c545998706546a2cad31528f1146620885188af35154a5644ff87b25562265c61728ed12761c68e6a8763185c808424f8006093a19fc36b0fad06ce1f5840d03650bde28385770ab506ce3f083b10665066e0dd80bd212104363ef833e8033043400c807d893a13fa00cc07d021a077c0f0819b00320eec1f383f3231206ca00cc00f03c200840ee82a30996031400c8579122a073c84b89ea803307840ee82a30996031400c89df039a245200cc1e103ba0a8c26580c50bd217ec0e585b3035e051400c874305ee290c4fe87310b290bde0e682f68b2b10542ca42f78bd217ec3a1949f0d0e250c48d86cf0b321654207891e8033072c007802103c61054a5380190ba9072e17b81cb1241166620e87a911e221442f34595801e00848fc80191c9d132ea4f86b103c20774151800f003a035426581e70365132e0078021099615e67a6840900321652265c955038a27ac3f792d6833701f408686070af217dc265819b12aa070448a419b8c0e066a2bcc60707ce132e9f081b3887a277a03ec1dd03c204340d98423099601f434f449d87ea166203ec10d00fa424a0d9c4cb0366248430484cb0366248403e92f50397073c51c41b38996127403e82f721124bd421e407d899601f424e85f905b60b5448681b3120e072c49a9089087906ce0ef800f002e07741f980d1293e06cc2cc892b0d0e1c3c4a489430b4e559c13888eb11ee1fd4972808b296e15e449845f9899601f424e81df03ba248420b82d7132214041f9949f03661c3c13887f5001e005c29ac7d1011514063048920893b0ab424e8a3f0a6a248203ec07d09fe133c2fb44ff83c2078c29f843880fb01f4267c3bb285101f60ee81e10846132c2f881df0bf6527c15181b30b321a1c387807d07f2104421e89611492290c50b876f26921d4447588f70f8a0ac415980f51ed901f60ef81dd23f201f40de812904e210f44c844cb83c207741f3949f0546133c35786b1248e1a14007801d01aa132c27f8943129224ac48f85a72ab61fbc49a921911f6474c7ff8865123513fe093840b03be17fc215870b1c420ac46e644cb8996101c21584250fde1c3c1d0807d121a073c4cf44cf87ce527c343868509fe17dc3038501099e4d2447588f7038224ec2fc82d9080e49e448645f9927617e44a4468d81a63eac15790f08d0b07840f1879f081a0f3a280c68d12860b7c54744cf920e1a3416f897a893b0b6c16e893a88731e74aaa419b855a077c00781e103ba16541f3819b09f6000415187b308d612c4267849d03be077421c920b1b5e484c6e444399b6a484c6f8442387e610e2086c079136a1a14915810d135e108c0e882410b6617449c585d50ac2274c3f4904113861d3ca5b88fd100a3ffc28087908d0b01e420f89b48cdb103493945f78bee17a40f081dd0546505ca4f453f8a7e10640f385f70be21bbc29f866181ea139231dc1e7131517fe39380788bf34bec48f453f882e13fc34284ff082e2484298893b082a0b7448a452da9b20e9220bc52d0a62104420b84ff0bf228e429685310bfe27f429f88fb082a10644ef8a490bde28fc944863a8bff3ffc296453f909e17fc39585f90a7e13fc50b83010a5a4eb40a2863b01a226d41ec92088c7714b41fb85bf020a00742cc94668bff14b41fb85bf020a00743df853f29ca18ea29fc52d09fe14fc2fcc417020a0bda2f3c37f060255a22ccc6af293d08160ef81e10409165620487268a6b0bcc29a456dab260bb417189b4882f073420b453d8af2174220bc4170fda1fa451f852d0a7a14c229ac2df13bd0cde19b83a4882f14b49e185b1082e4cd477644178a5a0fdc0828535082e14fe2988a3f0a7b0b7c20a89de8a6b4834296452f8eda0dca296c60909ff1e7435244178fd214f2102c417040912761f3822f03be179c204949f0e4e49c403e443d8386106c0ef81e1002e078c0ee8399087a260c1ff849d12e243bc2b5874f11fa20143c887930e561cdc327860912b6241c5e48955059e0b544a8894f07da47bc8568271068e0e7c094925b03711276820849c89fb15d42e844d38fc6509221ec419039a10f224ec41b0d3d126e07a9370887b50a448344238386254217bc1cd03a224d217ac56b0eae1e42120c9c7059e27aa119c15d0a91081637082c483cf077c0f08415254507263ef93c283671e7c20c91f8834f16fc0d9419d833a17fc48782e9127506764908a3f05d626d2086c10d135e277c17489f0821b04344da82dd1399043616782d3147d037e14887ac81a70acc1588f6e80f3102c03c40978a26133203cc00f003a034c2ca859b01be000404b8079289e491c06b4097812e034c3ce81a714261e7c54985e90bf61d0c06f83c1085606743f886f103920004212837d0b3616542cc85f72b06043494084cf00fa14bc27e8577074229e47418a28834f034c04b85e90bf6) (ReplayFast.packedGroup 6 0x1a363cc8437086610d42e2874f266114d62b085a903324104ab5815d0a6a176692381c1126514d63cc85c506dd14c62d887ed0ba51466484924712c513c628c84f086df10dc219836e89e3176429884f10d1a29d228cc69f0a6a176491a85610386261428c89728d3f15d491a468d87fe175c8208a668aa348d4ad484a90fe60adc9d645358bb213c429a8a75018e154229ad04109e214d453381cd0c77031c499462d837a4c540d645d98c5a1764278863b0c5a176427882f305d224b487489c08c770ca4536462d8bb213c44b69211038e24b22ecc5d926ed17fea5d866a8bb314c42ec8655261e16bc3cf8431086648d4254921103861ba411b85ff09ee44cc45391668bff242415b80cd2681176698781c312fa4c9c848806d0bb206b6075804d035914c63e884f114a248d42b085310fa217fc0e189688bff1f442788a51261e297406882e9137914c653185190a6117ee3f486a88bef037c0dc45f182063cf22f4c0010b39175e2b3850089e313c4294421d87e648ec05c81af01960872278c4f10bae154427885d7038626148748bc913aa0b3c4fb44f18bee509427885e90be117de2f484f10fc617c60e1897c892b10c42198075092917a619484f1096210c421984191ffe06ec0de824d142214bc54886bd0e62273c34d91870a4644e22ebc5750bad17660e6893c8baf158428c81c3039a25cc4998bc921d227a416789c48adb1a1c39585108a6315d452b44f1838613c491582dd12ad13c6278824d0832105429889f705a627548748551839a252a298c4f1241a09341fc93dd275a16c425887d1086210cc2a8856d0ba202cc21f815d01be14c42928a5709d244ca2b6d3dd275a48341fb879d2a160cec14d946703ba493425792568aa313c4126841521d20b740e6891689e313c491582dd13e513c60e187d1086210d434a85a707ae4ce427888f3110612fc26184e9014a25a449385b30db914fe3ab911a8a6b15ac28c45318b8a43bc33a842e8a5f16cc1f9923b0a5b092c0d744f187ae169c278445388a64f6228cc3ff0a0114362188433095e428c89a845301bd140621b84330e9e43bc2e294f089e310c421a84f10d2a176499c44558ab651b4a51850d0a1e1c3424f819d08aa05da1b7c36f11221522268d2eb0d3623cc44184c288c307b44c2443d8fde54d2217c43708661d3c2a84427886e10cc3ae855088471a549a444179462248c9dc896287c309fc1de830b054a47dc0228018879316e4026853686f71abc3ee92f286df10d421b87fa86d716c43df4353a83a4ea21a8c1df03750d062d1905324310cfe2038fa1277e086c1e487452a8a0b12194c5b3271504f609e859c85930fa41a8429b87ee567a114c22911e5096e12d86a28367187c33e801c801f003c0d9425d801e0cfa0cdc00f0335092e0078328848b003c2304241801e0daa11bc00f085d00ce0078032843b003c2134213801e0d02086c00f021908460078352840b003c1b741ed801e0dea0f3c00f0f09078e007871e816f003c05b4005801e0012015c00f00550786007829a83bf003c12e41dd801e092a0e5c00f0a3106760078244832b003c11b4183801e525a0bbc00f043903f600780fc823f003c1094117801e0842089c00f03d9039e007819481bf003c0c140bd801e05da03ec00f023d01e60078116809b003c0894037801e039a017c00f01790096007804c8043003c01b401d801e00ba00cc00f0049005e1dd81ba801f1ce4007801905c20b8c16687471241003e00e800f002e484439c81e70032105c2e387f50032290c97c83e10b4629242f885fb03ba1dbc50b92190ea223ec85991d301bd005e00785c70e72072a007c0790e72003c51c80170e4e24d200bc1e103ba108c0f38240801f003c00b802101ea10fc8209370801f41042b680790e7216cc2ea80190516067410281df001e078400b802103ba01f432786690e1a022c1368fff06fa0e9420882c92ae229244ef8a35080a1b5a03ec56d03be003c00b81dd0a6a09c200ec0790e7201f429883f7275a078c20c8411082a0074979852d0a221fa429382410e72006421e8417859e105a21ec5f10bf61dbc5248a170ae21d441c69120803b15b403c81e30a621054208873903d60074abc953a8483090451c441783a2277a00ec07d003a483400781e30d5a035c9d6873903be0774387870927860cdc13681290d1a277c0e889ea840b0674102958483c714fc2984079887a078c20b807d00f2248431d869e83c710f42b685e9001e078400b80210bf607740f1850100f21cdc1f382a51a4a134429783a10746056c3a194f30bad14be21e81e30a0201e41f392d083c715b40ef81dd03c601e439b840b0bfe0f9c96b84fb0bee4914387812904e1078e21e856d0d3e18b40f18017004241040b7843e83c717c40ef85fb03c6484420893d1073e14ba316ca4312c217a400780210bf627f43a1815b072a1cc40a38fd725f20e9221ec43d038601f44a8862d03ce0b3c4aa462d8c5a105c21e474783ce277a393c2e7003118ee0f5853f285115b639c8727131226442b682cf0c762432393c73913221c9c03e843d21d20734486473980f20a2c00c4727933e1c9c39c899103a603d44864739933e491c0e7890c8e4f1c9c92289908e6f07840ee931300f11c9e0e8899e818f031c2de86dd81ea0c6221cc4150871)) (q (ReplayFast.packedGroup 6 0x51041808b0907422af4915856c832713fc20583e7262a55ac2128361087a2ce48e785d90326529a2eccabd0adb0b6457344ff966e15b427f81c5166d15be08983e08adb074458b4557a3fe48622a3c3e9200d04361fa810c8a1f051c9ad44ff8b3e2a9225fc41524610b26205879d05920a6c0de44638fba5242230d22b15cd114e3f39228886f055c776443388261da426141c98a0e16dc3ce87b7243e1cec1dd825d0d021f62007c00f038a07242198a3b0386003a21ac0f526c110ce92381c9001e070449b443186de06f20fdc6d308c505b60fd8e7a801f003c0b6442f8ff20af21e3c1550056092c85141bf81be06fa066c5071e7a12a4916824b250102ee05d80cd00310ede30c86170a21069e0d393ac864316e40b480df009a114a007c571001d066e20c819a83a716e441641a78a0e055401593df01be428a015c5070b7206e40de831901be0f1c935400f805610bc007816d03a6069a10cc36f037210cc18c41d38b3e074c0e88fff13fe4f441a08a1883a7170c0e98a670b7207440e78a3712660c8410c88b113890c8627786dc83a7074c0e7893283a7485c1db41a78056069c53d816d001e10bc1908a670f3a074c1648a3683a7074c31d43218b861e6421893ad028a055c1908a06886313bc4999247076f074451b41a7885e069c2b481a70a1e05b20d3c16d0a8e05b40e881a6875f12bc02641a789fe0514007816d0b861e64217846114620ebc0d389ff06430e5419043af89de134449143218b4210c421b84350b9a228c452885f109e22041d783b7097e15b41904461896205b40e7846089ff4eb4217416d885e07240b6859f147505b60e481cd126e2f244f682cf25aa2722007c42f005607240b6800f09fe2a120d3c1570582069a007c02b085e05b4007850f0a8f0744522450f839e151a007c42f0a1e16fc00781cf248e252a287c1d1085e13c452544d18b7e03d40dc831927ba10ce05980de82db05b4219859f146d10ce53e81cd242224ca0b6c16d086613444a581d30b3e292a268cbc913ee491c52592d5059e2752219c16d086648442d18431086a4c9c848850f014a026406f80cd019624b426889108a1f3dd420c93152122141c9ef804c8a1b10343f29226886705b40e6879f0b4610c4219850f10ca23c443d85490ade16e42838a2f0b3a15dc286454988321462287c4190a1e14661f482048a1f143c20c87a5039227fc37a87f88a1f10cc28c932689871f5c3ed86df0ff105b60e48a8b039205b428384c3126e4c9c0b481632122078c9ef8232898707242ec416d8f3e05b4a0e84c282db07243cf85b90a0e3ffc9c292150b3a282c0a2809d0e620e5402690af0602288c3b4816d264905362878163029a4da2217c42f039207444bb442f839210bc4bb4519a84e155c8be44c38392168c2d38a68882f06e41b7c0ef01d600620dbc0ef279900ae1b7802b02be257c20894a480570dbc0af81b7005607440ae85db14310ece316925480570fa4966815d26fa00ac0338179086210cc75785251d850dbe0db8519086610dc2e085491122474c0e781d10d3e0dbc20b84f10b420ecc525436f8f3a0b2421984370b82152490d88fd06de24b490693ad0166013427880ef279a1a321b7d20d014a4eb41fb85bf086610dc2e085491122220421884350b42130c34387bf25b2149c6fb8df506dd1a7e2cf8a4512464b544db92eb018e28c2346ca751d2228722ebc74f0bad15a61fb85688c5b142c0bb41ad835a424228cc51903a2258a29ac5b7001d146620d842f839e14620dbc1c912ee06dc54581c90b3e14d451d4233809a3dd20dbc1c91ffe282c1198a23036e2a14213c3f7063b104410242338b8a100c3ae815f084e0e0418091c0836f07247ff8a0b036e1a1451184110d1a18b449b41ad81de06b20dbc1c914d206dc3468936836f169c0e48fff14160f742e28431086e10cc21a92d513921a6c0db8a3b071e4bac47588f111e6223c2178851110615241db84c302e20a3c18e41b78b7210c421b8433086a48549c2840b014a02cc261804d10fe03bc4478233036d1a360e4859f0bb3073451d459f87d215a620582048a8f491c4a24535839a484449b450184160d6a27fc1c9151613c6993920d275a092c84843b38d1a0ecc2804461882e2912217c437086a1e642e2885e839313c43e88461145e410451b85690a6a258c2178a4b1ffe07244ff8a4509fe0ca452044ff872a1cc41ee865509fe1e544db88df01a2474c99c8a308a6b13c4230842f149648440e0892288c310bc2308495130a491c0e0894a892b16b498b4461885e067c97a87e708c110be24a85470a6a4104ab581ed02ba25cc217921b11fa48aca5b89568a8f125482084f10fa210dc2198a2f146e258c2b385c50e9e151c44788dd1ffe27fc2cf83f9049a291439885d7872a1e422cfc4f1208228dc3e885d7145d14d682085c503da25ca24ac19909e21f4421b84330a6a17642e2874f092a28bc3518a310ace16ac2a38a45243623f40f58a41240e17c44f044958bb217140cc87d12ad6057434f842f0b3e16ac44a921b10fa23f438f85612666297c3938945092a13dc8378a908e4f2f24a5b89f28e3f167c2e845d9a08213c42ec8a368dbb491c4994535833216a435185ad0a6a1742351d04109e21f445178a370ace1a3234fc799086e10d42e28893085d) (q (ReplayFast.packedGroup 6 0x2baa1a7c5c3069d127e9ee802a88ab315c34a8c588507079c63b82eb1811079e16f82d1186d028e0de83c501460c620f0c2f324460b9c60841b583ce06d42e3849f212a1fd422a870d0e1e19740f041e7874a06d42e3800703ce127c26582830fe9132e36f9447238e0904331871309962f0224fc1e70b8e001c3fc8283853655fa0f3c1b9036a171c444944909c212bc06f8577093d06d644585c7036a079c84a82830fea0fc40dc8101011600fc01e889b0375079e0da888b03ce1c3c28d87dd2afe144443d85971062157a28dc1b50b8e4c9c3fa41e783ce04040da80070ab6508499241e7837206d644585c702c6146c0bb81b5212a0a0c3fa8813008214e42aa8610836b146c07d81e70a3606d40b4888b000e171c3fa84c30dbe23bc3b2875f0ab6471c00e86651781146e0b4888b0b8e146c84a82830fea022c409803f07e206f444dc3c32811146e2e3888b11261fd40b48007112a156c38684e30a3612bcabf83f728cd225691e86db09c9224e36f84e49117171c9e581bb0b8e1fe444480fb03cf079cabf4889a1221fda2adc3a50ab62f02443cc9d0d36305a2adc26f04ea00fc045422184fe0882128d2d30ab508e611c90bf04763ab211cc2510471220e3d194f890ff0f9caa042a5901e50ec15247879fd23f943c38fca84ab095411d90ec90fb021422884a28adf3e1c1588f6a861b199400e41258c7e11a208acf9f024a045472e4223862e411a110c221079e0c34111856e90f71e742db92568a73141c29c48798c2e547222ac57708a919ce2f2867290eb053c3d9487383e652ba367c50727d6022c03490a282cb05943674819a47a09d440c826c85570aac29b487184e256cc91e486f8376058c0bb42a9aa460aa2143c5e1050d21ae43491990df6468a434c6f70e02466a100c201054d219e009904c847308e474e46e98602051c90444458dd2111224fc49f0082129242fc5912831212e16a8aee9063190ca97445585064e9c22a41e1a38e46fc0f0481d85b62dca20ac4152409206630e866a887309fc21c445588aa037c40bc0fb247d2056020928a90230e64aae480789e21fe2400c3f3035d1bce7688ed50de63b4a3fec3990ff91ffe0f891ca8ffb0e341ca8c9489f313e42778cee8ff71c2ca2347df871a2f6a396d3c904861cb4899459387fe1014a6f44f589ea438a051c59301451f4e06581f3054d1ece05c87b28f2f4f0c28886af0fed1d560458fad20fd03f620a81bd0376058c07e474b8a6a2aaa31dc34115390d5690c875107063ea218fc3930cae0ce2106c3c7035d001e003820d07e609f60808116841b50d401541dd829a53140ee817702d2037c058863a82932b7416a8ab2800f48ac9e887d32afe0f9c20581bb239e10940ae837d039e08bc145852b038a2a644828a9d153610042b883010fb62ab41ae853515522aac3cb88650e620f7435888eb11e242bc3aa874b10a62144402814906aa0c7c3ca820d0ca622f441780070e8e09f442e47db8ea24b8c90c47d3aafe4f4420581bb02ba1f4c1ae81cf0fab071454c8a9505b22aa23e9c3e7039e10941be81c515321f2654a8a9d155a1d4490c820b0f111e2e2a885d90fda15b209dc01b0276426239cc5d90b7e15443ce840b270a4f7436ed1c5030515460c987390bb21b743c5920d03d6154414d833b2a16205a3c5c1930f161ce60e687388f17176436e819321121edc3c545518f3a093420c85508f7b0e9488d47b7882a093236ec6dd03251ece06580188f5f48ac63947a986361e5236ec1cf0db91e3e67d875119791e36693875119a51e2e3c58c7305e6322a3c5c2db05be33da3c4d4b111f91dde3bb935e846f16f43cf82368f0b1d142614783970e2ed23c0c65707261e52340cc8d0ea231b22ecc5d903261a042ec856d032607040f68bb28eff48d42bd813c8bb3064c0e685d88e6f1e84930421d8b66087209ec4a90b5e000439b813d035e490405d810125d11dde4618776801f047ca134007801e001a28bc00f0a2d1dde007889a8eeb003c9ac45df801e177a3a3c00f11551c7e1f982e48bb31c7c2ec87468edf144c92a47698caa1e4a2ecc1930382064c2b687690fde102ca9a8b6105a217623b4cbb103260b7c2ec4759875252d23a3c71f03261ce60e08b928e6f12a415b92348e3f48ac2b681ed032631cc0f6871f05a230ca393c3ef05c91c7e0f685b307e603440d782e519d6051465e85a7071a3ffc94f8c9e8dbb073467a456d887a15b467a81cd03251a8e1f9841904091a7e1f982048d1b10042334681839a33e231dc4af299d18b6a4091e902dd17669158b6e8adb10f42cf819303822eba227c44f0afa3d8a27fc57108c30e543584053a8ba014a21ec1cf0327064c58b843d09fe070c552824d082a2b9c00f82dd167110f659d84ff03262c5c0e18aa5087a4244993852f15a616cc9c582e9167110f60c98b1703862a941eb8b3d07fe0e647ff8af90e6210f458483010ea21664721857f215e062414e443d89fe064c58b81c3154a10440de81bb0a5e2b4c2308193059e2c5a172c5b300c206bc021820788221dd41a8419389fe07b427f9333154a2cec1f185ab03262b4c1728af9028e0e548f8873111e223d44288809040e0c8a172cad3081613fc1f291cf08562af43f782e51671064e27f8aa5081610f41f38b39084a0df40c98af9028e) (ReplayFast.packedGroup 6 0x491c2ec409f81ba1b4c9dd942708321e7c38e87250c960f3c144809f044906de0db936f01d6045c119804d077a02fc0f181df065d0d6e0af875708cd039e20883f304fe039a0f0c38506b506ae0f08aea818b0fcc06281aa86670b745b240ff83a203fa112d455264108860af868c81ff073c11085c707de089407f84f109cd03fe1f782250442106401383330b82159427680ff163a526c37a874508c22bca276d2110441139e908883e844b167c27385650b82009c1108225038a491c5558a97116213b4a6d8aa889cf009c9238192866748440c9422588324c5499390910f3e0fac19993030d0608921f7c4e704421a8c0e287c107dd139e110802709ce14647ff851906ba10343cf924721224c9c98a94550d4a18b40b780050faa0e8c27a451987ce1034102835d07ce10340e2879f0b42491c0c98a9b155217042b284ed264e4c542e6816f114a04fc8e983cf2a7e2aac3f092ca89cf069411083e7081a0814110835d038a1684013924703262a6c55485c10aca13b42e688a523a654fc3a541aba64e4244352802f035510f61ca8af280a7191c02943e1850a1c8a110c1d109ce10f428c8113839e2c7a07fcacd16361d7c58e40e781fe1cdc355811301ce52aa07fc27f08220fcc8fb84fb017208841e782c301fe0f823d7c3f3063914660e78519004e139c21e85510f5e222e7ff8af28f5f1d3c2b2868508c22c0c2138b1c8a33139cabf843d89ce10f428c46dd8f3a16fc9ee86dd2759146620585190cbb073c0e28aac887b167c21e44ef8eba4a0a25fc0fb03bd10f6273840b087a12fc0e281cf09de13b44668aa889df15942e185a10b9a13bc45144bf89ce12fc21e81c5039e2a5c55592eb11d613be91588f7296e1ae225fc65d097e13b427781c5155112fe32e843d0aca170c2d085cd114623dc0e281cf155217bc35c85c30aca16842e688a311ee22a436184be8cbb102c46687af09de0f9c21e8565081607142128aab06fa48e40dd86b90e9e05742308a9b034a473c32e47af887a159420585c30b42173445188a511ee474c74881c5039e233454e8aab034a4e7454d443d804e10f2273c4e711161ebc9238d03245631ec96a82d318751ebe44584e70b42009c2e1924725f2226c27687af0aca173445188f70bde3a4444947af8f5e0b4c96a8c3291370dc467b86851ffe328a225c74f0895222e4459247038a2e6a445c88b0aca170427385a1248e07145cb84ed0b9a228c47b8e910fb5224e9158c629117009c92381c51725139e01384e7111303d497c9429087e0eec098814f296521d63a7846089cf009c92393cf038a2e6c01381c517261bc42738869a4562daa273c5650b421014a5b88fd1202215c90d8805110a173427392f9087e2e0c0ae838d047a528435086d70c0a082c10790569063483405993ad036e01323edd2f917051f267ff8c9c8f7307140e78aa2804f48ac013433f87420cfa391c40f0e451be61cd86f881ef03dc3b2c6e309c91d7e27688b08e7b04bc098803b01b5198e3989264815f0ce44324027815e009c331859f0d7207140e78007152e536c1698aa88dab07142cf8bac815f02bc0138663038a073c2cf8aa2815f1b54013859f015e009c0e281cf248e001c55486e985a62a5a36ac0270cc6167c35cc1c5039e2a62057c0270dce02ba32ec1c5039e1f22057c02727a219740e281cf248e167c5568a9d152e02bc5554663a48e009a32ec027248e001a31cc69b1a5d17de1c485008b9710143cc8c028b4b01ec09845918d2a1a64616416582d605940ca45779ef23fe22aec55d015202ac5aa455da7f22a621fec3fd155a02b456d45578daa1692141c4030fb503362bb80cc834f15dc0d341e183c20a0a0f3c2db03cd078608281e08aab1c0c434451787e621d227cc3db0dd113d61f692508593491c164435188220d42219c7a10d71039603380e4879709fc08542f584be1572128c6390a2d08f61c682f4831b08f40c641b58e0256e20a9c3f50d5e1efa013c1d1004d020e1fd83ca80f31f740fd83f10c2201e42c887b90d4e02f41208a80804f054c01384f50aaa020c58a8cdf09e633bc2ad8cf319e203d49b98cbb0682071464e80a31721020e0a9802709ea155427384ed19ce3394589855b01ea33a49b98cb90682198c0518c9a804f054c2aa8083039e07140138b910a722c52013c1cf27a2172c0138539000e2c745668b1f160602be2ab92ea804f073c2e387f52afe15dc01340838aaa054c90881b5000e13e4575402781ea1384257927b08d645f4a51825101be439c0138083015e3b820dac5c70866156c0da94248b4b1b6c2d245558bee073c0e285548bef4f442fb815309ce1974003957f036a1a7414d923e8cbb03d4268843f0cba198e0e28b8e8cbb138425781310106037a308c3f100f21eea2fbc15309f207142fb85558aaa2c522fbc4ed163613445cb43ef87de55fa2d2c0250e1614422adc0f51125132e0568acc869f0fc439e87b882a707441a7414d825e04cc078808e8147053405180bf01660dbc2fb40a3829a054c20b80df06de028a1a7d3d109960d3c0e2853907df48445cd415387de054c0d5434f89960d3c2d285a12ac615562688b90869f07141a7853981ea146ea14843f078a058c0b481e326a608ca1a7cb830ae20d3a265c1b5000e073c5818b150ae216841a78b1f284a)))) (q (q (ReplayFast.packedGroup 6 0x17b4a8c410788321e7c2da82c90b2901f603e921103c501f60f1924700fa07446538451194617bc47d91d3065e14046528107182e034422b450180fa074419781e32772115e0e28b7688a30cbc21a81e2814f02a40538c1a846f4e7c2ef41e380fa0cd40f1807d03a2073c579822507d2228411b41e380fa0cd403e81d108a2073c58081b103c511460e78af283630fa40d84335838a073c54d407d80fa484419a42c98b2e0b221c5c757071614044728792889f0e8c1a1444b82be1d5c2a5433580fa41640d28335044a0f7e84893270f3e1a941d9433587be08920fcc1f91d290b262da844f0a6d080e3a7878e81d71d5c588407d80fa1344197407d838a03ac03e82c90406112a164c07d01d608942dd85c908161e742e182c9039e2aa42b885ef120222142d284f3154212a40de91ed02ee0b4c2288335152d0b2603e80eb0407089406882c881d701f42e380eb044901f682c8203044a01f49bb420388ae171c3f8955b0ada001c34485d9296e23f440281cf1552080c54a456d844a171c2de843b0ad916f6a5b88fb23a6073c5548aab020e2a5a2d2c5cd039e14aa0d8c5bd270a08440d844579ffe112e0e78aac886b01f421a444587463d9a21dd41d0002033606682f6886703d4a7a43df8f3e5072075c3f107bd01f636d84a90866067403e845728dd02de20c9315264e058405b909101d6077ca1394470e1654140994333859e0cca183c161060d016e07a805a87bf1cfc35494e50fed0cde01d92ee85831fd4a84427b8cee1dda139c7310f22237446f888f23a62302122c7e50bf9086675481851fa507ee768901308f63b020e4cf9504e500ce923803280f3506c21f403380661aa403c80332b5e032690887f68067491c019409f8012056a019d22b0192027c65092f918ea33f465f838100f20fd41d292110fee34043a886c7226244b42db8032813f027c064c0790b6e054c39d80c901ea0674272409f813e111416e81c316e103262db873502a502ce06486b50f91027e8508079866e02cca4480b3066e534403c8c350166070c7ff8b6280f302cc03c94d1066d01e605986a903920cdc05980791a0233b497c8cbf08061d4404f80a3172a0f7c0fd8737028a0b0427741fb904e23dc3e286c30cc1027e6808cbf0806540c3b88cf52a6e3a4436b82ff11fa193c39f94871e86215c38580bd2942082432640798fba09141f880dd00f21b6404f41c983922f243b441c99ffe02ca079c74711ae1cca059c3370dce02cc0798761186903ce05980f31942070c5be40f3839202cc97c8cbf066e03cc68081fb179231d20fdc75108061e645ca814703320c041c083d904f6172c42e8855104e21341ac873709f20574676872b03760eeca7241c98166070c1678bc916e103ce2db87dd01ba112c3ee81fb284e03cc353824081e71f740e440b38166307497c8c290602540c1fb85bf09e24f7462a9537029e086462740b3a5f24eb49ee80b301fa03cc21d941b026102ce05982e10fa902ce90680b327ba4eb41fb814f009a0dbc2d247d598ea0b345f342e185c20b3c5ea4737972a1cdc2d481a28ed3070c5b882cf16c50cde19b8769248e33f23e4c5bb27311da692387688f7316643e34769a4560cdc61a82d318e91d9e1cd875f8cae1b5a26ac56b069d134607a8f3c81e3159c3b440ed81da03c400c80b708b2135219bc41b25f2540c2688cd70ebe1fdc6958751066e11123afc75f09a3106c97c950305d230a43b387f718aa1d443b08337a78613449d68771066e44c23b3c2e909e21d860e18b628ebf13c4222c1c3176d0ebe1d782b6869f1d3c7d494b680f31f742228078848b07ec3ee824524ba1d9c1a7474b81e2006201bc03702550a0614091d68e6f30d40568b948e4b13b47fc47238706161a37ad0410aa11b5607a93a48d6700dc80781328c97410432546b18b6650a421f80f525f20eec18c81af017e02cc09c80df2966518a346c3e30b8a51322bcc5270ba100ae0dc802b0af1192ea2a873c8c8f03c42d2462d8bba201c15e46118742499a2d0c5ad0a6514668d3871489eb0c141a344ef81ea04ba276c3f50d6618643df44e7a2c20062225c4190f3e424426e8594813f509c04f8772844b03fc225822503a2073c58a42258b3e0892230c7570d61112e908832e848b1f740fd86110bc209121a7c761023e02f41a742458db20912197c0ff03c60cbc0e88cf2865f03fc36a81e381fe009c0f1832f089607440e28ceb19762e4434293ad02ae3272225c0ff065e078c0e881c5084e2e42197c1e301fe15a419742038736112a0f1c0ff004e07440e281cf03c633ac5c88b1525f232ec34287c883c7073c07f802704060cbc0f19247160e1a147ff8af68407073c07f8203248e2cca101c20301fe0cbc0e792472456170c572920711f6474c08387af15a1080e07f8203039e491c598432fa48e1ee2144ce9102be13ba101c0ff0512080c0e886e719e5080e14482251ffe009c07f81d1065e073c1018b15193a20c43428cba865f1b9c675428983a203fc1448d1f01fe11841978cb088c3009c07f8d170aca089423081cf0eae2cd40db8cce85130894144832f9ffe0892144c0ff05120cbc2cf8c9c865f15940e780ff0d0a0cbc0db887519990fbe2b28874865f159443a8b328513009c39c924719d508960e880ff038a1ee49238b9083c7) (q (ReplayFast.packedGroup 6 0x1c5d747c9800e33d23d9c0071a411e8e0038d228f43001c67f478f800e33b23c4c00719c51e160038cfc8f07001c60e4777800e32aa3b4c00715f51d860038ca08ebb001c659474d800e32d23a5c00715a91cee0038c288e6f001c6244735800e30d2374c00718a11b960038bca8db7001c5f346d9800e2d8a35cc00717291ab60038bba8d13001c5cf465d800e2e9a316c00716f917f60038aa68b9b001c5a845c7800e2afa2e1c007168117060038b708b7b001c64445bb800e323a2dac00718e9168e0038d188b0f001c5db4571800e335a2b6c0071a1915a60038d008acb001c695454b800e34b2295c007168514360038c9289ff001c62a4461800e343a21cc007164910ce0038ca8885f001c63f43ef99462f2463081c3059e2dfc96a8c1e87b303e40ef43cb82060f2a1cbc0f906a10e2604c81292a790d660038cff07120d642ba8cf886b3001c67f835907071b541c14359800e0e5c67f8177179231e429d83890ac20d6467385ad271634142e2874f296e23f421f942925f203d490d880502ba51541dd83c519861dc42a7838d0f2611c423b873d054a45321cbc435000e33fc19d95a88713001c2948cfe8707175419dd2110fe50c660de93df042505de0038cff0efe48ac63c817700160024a1a8233187202fc1688b1c82ef001c67f8fff194a0e0c67c85b302ee424418c8d05040e1a146614177820203d407d8177022e08cc1f9833a8707001c8208cfe86f714bc9934359800e1f4467f43558f421e8c00e4341872e0e24581433585b20b5458d433387763da2197c00706024c9c2fe815d0e8a227caa7835885770f140de42b5800e2dc45c48bbb17721c8c5be42a98e9a0a441498f08850716cca024281800e539a122c1e9044b001ca3541e9800e2c6456a82cf15d107461f980b10f660a8a0e7c12702223e6a0e5c00715f62ba45a08b430b0e2c2a0e2c70f055106c6003947a8307001c2174113a9861eaa083c383056903ae003862c81cf1d3c07540c7800e334205bc0070dc901f6003908906f63402003c1d1038a001c03e80b72456491c0c182810cba0cd40e787a501ce4f441f785d8816f01f4434800700fa55fc2b68b7703062e6c06380b717264f441a08b82818f001c03e856d16ee060c5cd85c30b462e5c829920680fb48ac2cf80c700fa08940f4810707de001a083c1830225039e54d81830b762ab2003c1cf000d009e2df815301ce0aec21c4007848a001c01381cb000e041c1228007004e2a7c11280b70ae21ab45c9856d27a22ddc5c18355050614acaa44027804e060c0d8402789fe009c083c5c90449009e9d6814507ee4f7408385c30306009c07e8739065e159406894e520b22b343958af30e9e0e541ec831f8bae237446f88f7109e4b043e3402787ee041c03e831f0326009c9e894e506662c0a18fc10708c201f2003c2450866001c0e5caab248e2e62003c24508660c7c923922b00fa072c54e8685000e064a0e5caa91532060c19781cb0dd10c7e1228433172e2a7c5e48b6b063e0b4c5ad4433830606c421984ff818e2c72219c569086513ce3428b0c8867041c82c8af309e6064c9e8843289e7041c82c8af308c31a142138b02848b073c0c184f3048a1184279c183155a167c58f42459a0a09145df44618306041c2e644338306171c58e8b030fee4f0c199c57108c106c60d8832e835b558439c41838a9648440d681832afd06b627881ac863f02cc11241ad835a060c2e384ff0e8a0c7a0d6c1cf038a07441128183173206b458e431f8832130a0f4c43b0e71060e9158535248e073c199807d05020894a6d840d038a12a40d88aa903061764003c0070b79060e2b285a30f3e1a240f483950e620c7c47885b509e62a5440291ed15421e540c1864f10f90cce0e2859f15550c7e9ce8731063d091690b822481df172c3c140bd8e6a02f206ec74f0eae331205bc2250b82089405b941f0776091428680ef0f4a171c3c284fe816f089412280ef0a76171c06e81c503a20ccc27f8b830e8a02da122c0c701de491c0e281d10aca21d45cd40ef886603ba083d3b9044903be92381c503a203bc5cc8d050d0a06dc66140ef838a074411293b917361a143ed40c7818e089206ec7e5012603bc993824501ba509c08386d924c510ce219822481df03bc9be80690261164e2c98c7b0802331235ac0b50e9516963ae85a4889715ac22542038f82080a144c5c50511059620881648d4f01f462f4281862201f205ac0b505011a264328a9a8cdf568404a464d8d2e347a31dd199228a12f47994627ab2e23422fec7fb284d17be2ec85510f1643921bfc30106fe549a2e0d48500f914ae0ae801683d314ac2e08a9b03d22aaa2f6d22b15310ff61fe8b348bbf0a4488a428387060c0414145cda48e2e6a2b1cb9b1d222e0a199c5630665172e3a78757171916f65548a9705a62a622ddc63b15551186395835486670e0c23040ff866603fa2d2c7891d2115b6188854ba45601f222ac45518991406ace866e88af11e48b9425584aa3ba2124c70104922f320fbc3090039041e92d8106818707dca8680c288a31d1499140ed8b6a12a407642c987ca0e8c73c40ff96aa0ba45b9407d83a201f416480ff248e316a07fc451248e03fa228d24708a103fe07f8c7088a3189c0e28b6a859301f416481cf15b90b267ff86b883c7) (ReplayFast.packedGroup 6 0x51c47a8809034650a421f80a501ea02d41dd83c501be04ac15183330102547a0b1c625006f02d407a9429087e0f140b1816901be535401b4625a48e172c915805b24224b542fcc6050b6a1e3c2b487c90d1a1ae2116c39f0459172e915924700661cca2d1c5390d0108a611493488a9748442a545318ad60e2a27ec49308ee3b72249c1fb08ae123423a8ec488af1244247845683f707ec809849308fa459a27ac3990fbd0fb61d5836d87da13d2121c5b109d900461b6872d04860042279d0fd222a12dc78d44298af6203a1e3c6db038617321dfc62506d50db6396836d090a11b4762436d9d6a11e489b414f972e053c5d842e19ffe161a011c02319de09cc0118cef0b3e07045d44273a48e00aa011c023039a00aa011c5a304e6070c08280230aea3452139c5a325ca070c5d4414f820a008e01592f90045020e33a86a0804700ac29d827306da48445e485f901061dc41c2815f0046172c5de82e10ad6171487787d10b4a1b5c47e8ba1041e082c90d854f24d211dc07a8f9c8047057c1c2856b0eae0fdc01593dd0a7648443b8841b1ffe053c0f683a506de470c7bd885311ba446c88680230f250db620d833b212609ce29d841b0b0e00cc45587f91ffe06dc43e81ed0bf20e94398836c805722141398b45077e14c458d88d104e62d1401583f508522d1c1df88851ffe48349d682e503da0f1c5868685032500ae4428273168a0efc2988b1b0056104412688d0805700ac44283bf246900ae4428273168a0efc2988b1b11a216c41fb93dd241a51940154429877e221413991b916890efe4428273168a15d49998b1b0326070c55483f71ffe13c417281ed09e62d1a139c3bf16361e9444287db085207b41c8873111ce064c1398b0d074a0db63ab913106da44ba139c7db110a239c0c9842903da0efc58d8391082213f40dd8b4702ba09ca468c1c3155110a61df8fff08522aa23edc3bf0f4a1fcc27ed327077e424444284fd155214bc91581aa89fb0efc214c1c316350efe442956b0b3e057455485ab09fa07b40a383950e620efc3f391b1168e2c3413993d103250efe27e81ed0e620e542cf8aa9028e16ac1df91b116190efe27e81ed0e620e542cf8aa9028e102c442956b27a2064c2b59329168e0d341b4842907ce2b5c1df87da89fb069458688850b5a234427e819291a322141c687bd168e100c1a585ad07ca167c55483e30b5655ac922806d0a76044ca9b86d702de1cac17f813902820d0c29983a30af64a4a3edd5a916611f2e1ca82728f7b22141f290068407080c39a82dd113513fe3c184ff0fb61a1439d47338f420b7444946818f42070c43a460585ba10be0e185c084070b4c17485b481bb080c06e8cfa870748443024327864e10bc1c190e903862e92302c42f0b260b741934383988a10bc1698592864f4be421792470de210fc0ae8ce90b26101436390411972338434087cb0ac223f490d88050d0a0a241c186a10a0a4a7411e87a50dae16943028d97064e1cca36cc38503862e12340c6d50ba110be340922b085d1a0634086890b3e0b743c44681a48e070c3c4464b8e0646aa2c9d24709a313442c992111792192c0e186d916e9192e2c983990fa248448208bc925f21dc40e1864b18fa32145b7868109d23ffc3de464b87fe0e6436b865505d2192a36ccbc921d20ba460a464b96da43a4605459397921f44637904118e6484463d865525f2318c2c9838d0dad03fe32586d911ae03fc5ad853116ce0f74ab5815d11a62da41ca873104e62d849e88b5908061d4423385990f8e40e442a42738b8a1d3c2b5827281ff23444708bc901fd23864698b6907fe235c32586d9225248d45b38b5f0b4e219447588f721de2d840e693d1152e2d645e4872316a9235e36c88d70ac2192c4698b69208215ec5b08b5d0b8a1a141ca874f16b210440dd815d04e62d9c3f687e916b62d941ff86550dad192e222922b0c96568c54b464ba4562d542228b5b0db24be407a843f05ba2d9421a864a91af424c36c444596ae11140d28b58888b1b645ab88d711a62da45b085c5248a55ac03684031d2223f442b921b100a16b41a583e50896127411e816f0a060bfc3958151068e0d0c222853691af410436c48d38db212545ad921111a3073454b48c58382167c2e646998fa248d4254925f28de000404b45d78ad6175a326c5af25b918e631c8c110d36321a31cc6970d2a30320bad02f222605d47f6445588aa18e434c864c8c7318e468e48c383164d3c42e874b0d322212460c65524151e9e19c87a6917b22843b486850a5522ee76a81792065086610c818f030e39a245cc301028e550a459cfff107d22ae1cc83950ec222ac43488b19ffe2362455d2f9115522be975843b0f1d1c5e30d86210e2d1d762da820b0ff515568cf8f45096e45721f7c55510d61bf438291b685c3070c5b941ed8eba0b845bf81ed19460fbc0e68afc85c3070457e81c3248e328a003c00705c100ce0038032879b001c1e64023800e008a2eec0070bb90af600382bc915b001c62948ab800e540a453c00717bd229600394529147001ca2f48a1800e2c2a44fc00715d1226e0038c0e9127001c6484885800e2cfa43ec0071a5121d60038bb890d3001c58c485d800e2cba427c00718d120c60038b88900f001c66347fb800e32fa3eec00719b11f6e0038c4e8fab))) (q (ReplayFast.packedGroup 6 0xc2c41c837504f219fc9bd83b902760c4c14b905c844b3f5447c8fd8834f05b445081a5016d05b6139852b02a6100c3a887c711fa201442b834b018a14ec3b8853b0a56100c3a8834b117a0e3424e94a1047a057c1f2875f0dae0bfc104872b0b8e193c1d18275203a506c1a141658b6649040d7904d00ce4ba208bd32700da424203ec5cd05ae1702013c0c502da05940138033107e00cc434807d0e56118c01988a107f60e141e6803308c614ac08b81538b8a09ca08bc033263615ac2b98193034e10e203ec03307ee16fc9e1851102a6539438593d70489009e0b2816d018a236401382db044a00cc08b807d291a0a0417382f70ad10a0600e84fe822f00cc459407d8ec20b9c3c1402780fa045c01393ac822f1abc0198281022e1ffc1e286dc80fb00cc0e687fb00fa0bde342832085b71fec173873a82cb05b43d082db02c90b86043946285b705b42a587dd003a1e8c342874d1ffe1a020b6c0c505b61fac0b642dba1ca05b62cf816d248e170a139c01d0325031613980c50b760b6c5e4802a818b0b841868571065e1e14199801d05ee0c3406285f886671e1416786e8865f1594342801d0f650c8600e855085c307b4139878503860b82139c2db04e50c3697c82f785b600aa050c0a1056d0b6e0e081cd0b0e167c3c242bd87d652520efc6850ff501fe03f8085009a077c27342b590d216e446c427d84d619c20fdc1fb0926115c27e8ec28483000492a41e98062078e37b864a83bb05e473441cb8bca202a0dfc1e3270d05a62d8803282cb07342e1416395c2070c54c41438aea0072087d04d201d0426820801c8203197c18640d3a37e1752051d0f7220611cc751403789d613dc011401d8156007443d84af006e028c0698155037e4f2c2ab84e481a702ac9d6801c814702ac00e83f704f900de00e887b095e02ac05181050d3a0af200ec0ab0b3e141c2dc80a30306034c2f484af0b36220c01b81090abe043c3fa814326e61d8c3b5810109ba0074026871102ca116c91241438fea22ac1d28673223a443c7d2912f025601d423b846d1d5a44941a99100825710cc398856c821f02ac2cf80a3039a04aa084c0ab0b3e141c2dc80a301a617a42578883006e05ac0b483a5009a037ca1a81090832130c120947302861b82084c8ab020a1fd488e81631efa043c0848ead209a3c720b1c1030449034e17b8817064102ae9e880ab02c6072c0ee94db015610ec06994750f4a00dc15682b483bb02ac051858705be058e91585c0822f1a9c16d8760820f10ec3bb40ab8382028a054c0a9015603fa069c0a301a6041c9e8816d022e040c0b181cb91b2028a0b1c0a3057a1f8420581c10c0a18942fb81bb0b0e10043a8815d25f64b84233411781a6028c92290910bb9041e0518037038218b2069c0a30382034c35c86e710e9034e0e680a38146041c92385a3020e14e408b8107248e034c02d81c30b0e10d432e4117820e491c06980f526e600dc05181170ab6070c29c85a724560ad208bc05b0386146c2c34107820e21a408b802b24560b7444f41178b9600dc3b4810710d2028c2e181c30bfa0e3c2d3886511d6214c91593d1113e072c45082cf08324244197874b05021f4c43741078146170c2cf85fd006e1da40a393d111420c041c09440814700cc0ee81630fd600ac3f0852b07d600dc3b480a30bfa10ec42e8117085e0c0420185a90f32051c1ed8199020e4bec413884d11f6068c16988b9077202943a581e504f20a8a0eec033014620320b1c033006e1da405185fd028e0f6c1f580b70b9221742d495290b6e1d2c3dd80ad0e56068c415885109f24d6c450952d0b8d045e9e888a081470fdc0518169022e127a051c0330b3e21a4278852b006e1da41e9838f2862227c9e881e911421e5c083872b109a2374a6b81890bcd00de01b80a303ba00cc20c81631162070c36e85fc83bb028c29a80368147028c18883330b3e0774915862503820b4422241dd806e0ccc92381dd01461ef43a582d3085f48ac44f433383ba028c01b8163285a22c4908833283bb00dca6d855b1165028e01b80a303ba536c45941dd806e4b9c20c81dd085e19d431291cf05ae231233ac037085e028c9738419113e00ac8e782d90b8d10be0ee80a3107d05b60e088748147484401bc16d006e05b4923810501a6028c02d842f0bf3070c2c3442f82da17e4923810501a6028c07b842e8bf305b4923810501a6028c0e182cf01fd05b6459859f02da48ac312840b239e17e4462462583821702302c1c1106117e616b816c8bef0704356416d9166102c922922b27a206ec437889f02ba05b42e191cf119a17da0b6c59f0bfa102c0b645f78b8e0b64015416d87c6228429591cf0b8e0f342fb885510ae474c98481591e1e0b34343872b02da1d2a2e5c43b10b90cce44f82cf0e950a064528869113e0b542e34203874a53a2069c86901ea146c43480f500b61e143b2805b0f0a00cc1ac86b902c615a407a93730ff61d443fa84030b6a080c39a88af11d623dc06987c4840700cc1ac85ab02c615a407a93730ff616d439180370ec1034e36180d3278a22520b1c16310d2016c2ad878482c72364095d21110d2424420c886f245650d4140405b80b6491c915820280b748ac2e5924700b6484496a85f902c6016c2e592d528ea491c91586050f1e1d8435c842307ba) (q (ReplayFast.packedGroup 6 0x1ab4418837f0fa903c62798f17096a3c62008c4a300220142044c7a50de2109c013400f8f4a000c00780270de2022407588d881131e94013859f2456189416c94a91189003e00793dd034a20fa007c411037a12fc0dd4003801e3ffc00140738a9e160c2a6400f811201cc2e18003001e169c068885c801f022403985c30ed21cc400194350b7203c4434949d11d623dc4168517022e14ac00783ff21de227c07e855080e70224078800310d21da41e98073114204f42958797079a054c395816a827b13c40014073811203c4434876900060e3c9e8819300e61f041ff87970e5604ae2e2874f0ad64c6a044d22b01e20912039c4f10a55014609e808902561e240398ce903121f8c672838300a10626044812b00e633a43c485d524521b54a128c6f16260b7c6724073811204f4039805082d7100c3dc40ab872a15ac3a785c5063d01ce044812b0156338497c816b080604145168789027a01cc1c18bc9034631bc0f58ce707c616ac94e815f21de549c08986d70b4a23ec181872f0416083c8e9865b269222d445b877510921a3c17e4089811204f403981c1248e10e2044d247031212540444189827a01cc99981c1165202ac2ec956b02ba062410488eb11ee3a440d2816a841304f403981c126662ca42d6906f00564d2434384230d322c82055c13d208202aa0fed5472a9504f62cf812b0f1204f409581fd0412167c66f8ce509a633a491581eb02ee31bc2d386b116260b44617871f02d61c8c7ff8c9a841304ac2cf878883fb167c09581fd02561bc416f81a283fb48ac637412b825607f42698209083607f4848812b00a20dec8f24209a42207f60fe81c300e507f6095822517921edc10481fc844b04ac358822503fb07f45954225825608240f581cd15c60b74015412b844a00cc97c816b025648442304209825605ac20893d108363ffc0db8551037605740e68b2903131f2c57a412b8256106c028812b1ffe0822095c12b049e2f240e1807321d2062464082cf188506261e98751070e0ffc39885991c8615fc14e8189236104ae3a8838706961f0420d87f5038601cc7ff83a502565402127c1c300e63ffc8748bc918ba0b3c60c4209844a08240e68af4844b073421c420988361a1437a408988c2082403981c3038233a4595832701123442104c46103fa167c5958ce9179243a464182cf188907f60e6859f19d1069e1fb82e4834733941c18b1283332a6c0548b7a814f029ca03416d897a12e47ee40738d1201cc5d1816d266601420b6c07317461a241c181eb174101ce0398b8f0d1205b424a8ba482db01cc5c7840b0d1206645bc816d173a068c1f2842b034a473c3f7816b169a2e84201875e83470f941be8424833306645d28073171e55ac0ae816d0f962e720ccc073171e1254344416da0821a22039c41b00a201cc97c816a80e748445d28bc916da0d2c36c83fb0f4a0f543448529208215845ce834f1d221a1416a828902be1b5c39588fb11fa2de45a685810b4a0b3c32791d3104608245ae87ad28c207c434380731cf605140cb416b82da32e40b58807179231940e182cf170a43a4612416da48e05ae582816b1972167c0e08b8482d70734582415bab6e117209dc05b107d02fe09d85b5038617040ad816b0a0e073408b9091264e4f7c44f80df017e08ca0b5c5bd027616d40e185c10e6205ac0db81cd113d05ae42788a3060208f4472849c82b7056c09dd2470275056e0ad85c1038616d20adc13b0e621e94188859f0b6a0e4497c87f50a1a213c1d287512a0104ee44f81c10b82167c0e685b481e3167c00140858242049c76c400f82b614aa001c83f081603c400191fd0e95000e07885fd00061da4042813b0b56219439888eb11e223dc428880501261f9429581531c862284007815b113e054c19f816b0bae064a09dc0f1010a4bdc2e140f180061da4042840b0bfa23342e185ab10ca1cc447588f111ee2144078874b06ba14ac0ad842e81e303c427c88a081e30e84007c50f0b8d000e042840b0276000ca92942f0fca0b2444f86d3001e23bc2e388a104160b343a580f104ba064c2b5815f0716405c327951504a903c635581fd0e8239ea007c3e5060a0e74a76800e800706940b683e5254e17f404286f1004e14ac0a988a11c8623ec8e993490d0e0f8c2d587ab0e56240c201816d0f3204ec1f2819900060d1c73d82ff0e960a344304003874617f49a4868707c616ac3d5872b0276102c001824f01e20a143a58f6725d62174a9984d882db14ac44f815b11fa215c8e6837d073a0e8c45085c704165284139413b827647320add4b704e504ee09d852b02a6051404286f10bfa0e7445083cd004e100c3e385ab07c623ec41491d303464d2405286870c520a4c3a5413ba9b60212078d4a7064a50f2042d22b113e03c404280c5264e057409d839d074622842e386570a6209ca09dd1cd01e317f404280c50ed20f6c0a3839501e2170c2d591f10e6223c48d8882310a2201499388a1064605740b581e5032615ac3c08795032e171c3278073074209da078c0850fc202da042c42f0bfa05b445081a50ed20e540a383db0a56054c3cc80c50816066415684050d8e481c47d88fd23a620148f885c30f3a0fac2db81a727a2064c3a785d701e21d7c36b872b0872171c32787bf0742089409d8049010a09da09dc15b1dea) (ReplayFast.packedGroup 6 0x11860e18aa287b348ac16e8ae48677199c1ba80030c360b6e30b864c8587199c05a83750c36185c30c833b0586000c014864d16650b0e923833a813719942f185e1010209ac13182db01b6024c04d809d0fce138c377866d05850cee333837507b2199c05a83750c36185c19d83a70c9a2ccc2d884ed08bf0ba456843a78c9a2c5219dc6170c36193433380b506ea186419d83a725ea0b040e18baa8677199419d86170c32133c1b5445b88b60c7c1998eb688b744e41ae8ec6886711a431f8e93064a430a213c37b0c05103e72a84b91d8d101e7f1831b22d90f5e192835d22d50f5676f833322e90f3e192902887270e4c18f83331d7d0e4e766835d22810b16162916d1dae0c948a5437181fe1a6c5c842f186e216446668697184d0b663078615228d0b3e04a94f700723ac2162c2c5227a0ccc75d42c586ba10ca110c39f068907e6213878c816713cc05980f083bb07740c281711ce907760ee8fb080a7014c3eb41998f9e0f3a09dc3d51dc5030e20780c30589047e09481988217408c0bd90f882070c140fc811e817f02fc44940fd85fe0d043c9407da5f220fa019c2211062042c07f810300fa1ae4019887507ae04ec9159211285210fc062801d0b821ab41dd83c502ba518c83987d505aa03f4a0d94750b9a07c4089872b0c79088697c8102821701f435c922b059e1702081c83f00fb0b64316807d0a6a21d491585c1020620c4398810b04410b6603e840d245617041f291cf267a173416c80c480fb040c418838d08161ab4081883100fa473c3168301003a4cbc3ea407da48e01f400142e3a48e000a165d11321ee0c8c8814221803a1f52085c7570442239411e41038206173408586ad050a00cc5e493d110ea06942e087d50c5a0e4c0b342c78f9605c405542858006040c03e41678e62135203ec5cd05e201f417192390189042e081924700061734178807d2a4a0312081c01d0faa0e8420385c1020650c410d91d11196042c0b3816105960b1c3a2862d050a006435686c30da2171432787c311fa15ac1ca9596880f0e849238003080e47f416880fe88af3b6c192917087b3016c001434986920f62222c003039a20fc15a882c888706ec0ae87ca887b05ac1d4811b024e110478c80e50879110609081271d4510f60888f7285c703fc17185cc88733af418f8eca886b45348b783251db110ce764831f1dad0bae17582f30e6910be79e936d09c110ae5cb82df16d506c60d880c505be16d2213c7570e9e33720e3c0dd038e03ba194d42b28510b2632887530f25007e00f81cd15a1007e39b83990592008c2018329189a0ffc00f8fff2082312c60d8c470e6204aa201c1c301fd0b2620d82dd0591100605a863a87d70e6c338830b00ee3a9a1edcee5233a0ccc8c043d59da212e472c43cd8f962b721e4cf4701fd0e2e201876683ef016c062411f823e07da10ac215108221dc1c543bf8c363fe21d6d0ef075a1eaa1dcc72b1f710e8e17f802a80a7014c3ec43978082056a16bc32f0646452a122c397048a2adc16b8ae0848b091416f8bd0872f2fa4122802a871f072c40f438b88d61192028c48900a10e1624580508707121c028437f89d601421bdc57300a10dd627b805086bb12140284359890601421a9c44300a10d3e22080508687123c02843418ace014219fc47f00a10cde23e8050866b11ec028433388f20142197c47700a10c9e23a8050864b11cc028432388e20142190c46f00a10c7e23680508633117c028431389220142186c48d00a10c2e32c805085ff195402842f98d0e230a075c59f01d50bde386857682ab055418c42ed845e0d02173c39705f105de2cf817685af0b5c19a42db82520cda164c4d100b5007e00f803285830d6458e400f8bf6003a15dc59300b5083e107851c853b05c40c3901882db3fbc0b68ef8813f005404f42978902014205fc0bf0d4d001e003889b05aa1b92146c1ed09ae30da140c78b0aa24e0c2ec41a38fee1fd437881a284f309fc1f38409079d09ce40e8b9680eb01d4028403780a2472408280d90d7a22b401b8f3484bb0a7c35d419984960642053c0a7033109561cc843c848b0bb417882d718ed05a6040807b0031023e0068015011d028e0518050829f1ff437f407980f2030427740b589d20142059c4b92085021e76a81851fe101e607a803307ea01e41b5825d010e0aeca88408784ba095403c80b3016a191c00c816907ea487c0988087048a0144117803306d64ccc8749089020a1e7497c81b9037a0e943fe81412856167412d84ad004a18ac13c8281029e1c1413942819f9a120c7e442799eee49a485c424582d213b4122414f83da051c820814e84eb1c0c25a802284e705a41fa921f222a1c0437b91130e4a445a12ec03307ea01e439f836a84ab00cc0b483f500f215e41b542459ff2139203cc03302d2175412286b500f202cc0b487b124f614da122c079016605a412287b1049f142c29b4245a6fe00ca03cc24525f201e4a314245816600cc30387b1212502ce1fa803301661f4494583bf08b90896004800d0935003e019800e841f05a42d8800e8413039c0c941fb8a160f220efc1df1e1a0a4479641df851e0a4c83e41a38f4a009a0c4c0c7058105ae1cd84f48147028c9e38e9f08f243d203bc07700a1054e25281fb00a104f63b087c903be15a207ec62d0d72))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8433280c50cce000402b861b0c2e02bc34a81f5076202c43bb40af82061d32054c61d005e025402b861b0c2e1864333822f222a451c8d280391eb220bc94b80e104c64374835809b815e45a202ec617005e01743338057222a186c8a3861d012a18648d2822f00723d64417929723b60384117826321ba45a445f80af0632402c818853b0f360d2c8338f9880bb015c017861d0c36185c30c866502420af432681e3077601743f9820f076e090c04d942901b1026e04a866f003e02cc04d8317182e50a41798ac88137452c15d8f3880bb078c30b861b0cca186401782bd0c9a187402b802907d20f9c1f2805d01360afc337828d05f202a4625873125890a3604d86650c2e187402b8667005e0af430d86190c9a00a40f183e500ba025409082b90519026e33286170c3a015c333802f057a186c30c864d0052078c1f2805d07ce0fa404a812101b2026c9a2828d85ee1bdc16141e38c2e187402b8665057a18641b587f3201a0a3430d864d08aa04842f185e1084a5504336867305e21d440f1428d8cca185c30c8667005e0af41b587f30c36193402b861d0bc20a3415f80d9013651c4953954110310a3630b86190cca00bc15e836b0c36193422a87f30c3a025409080570bc6178414a828d084a0174204866d05861b1c31c8c12858746a418b9116857f1fcc04a8f391e320c5c161805c857b186430b87f1057a1fda15dc4bd052a007a02ec7f3047e0172090c0570c3a185c30c866502420aec33280c50cce015c017861d0c36185c30c80950c9a446487b802304460d4c05981fb045e098c15f90b71ee604440e7c2af0d99048633386650c32185c30d861d005e015c062822f012a1934011828d03da0c5c18a914b1fe609b425e8291083e20cc79c884900860bf408281cf024254c476b42bb83da0a361078421239e1fca08fc11f1da905660ac8e9284f3115c8a7426d8072504c2ef8f59052246920fec095059e0b147ac81fba1ee440c1928ea28207015c30e86190cca178c2f088ab071a3a1c1f281030fb907d633280c500ae187430c85e30bc21a5c398878311560e3474383e50e76040e08187f083cf491484892e906d61fca092c03911c610b2057c0650249015e130826b005e187430d86170cce08bc04a82cf03ce0744198882f23b64a5c02b80af003a15f202bceb1218644cc02b900b069610cc29d945b0eae10d20f3c02f04d6186c333805180a2450c7588337226501460f38051064a45920f3cec106423b3a057c61d005e0254117826b0c360b3c333861703a20cc441b924b0c0202bc22641d181c2451a0acd0c3064a433208fc3d7229102c642f9254815f18740178095023e199c1a984b104c209ac30d86170c32199411780e1097a02bc05883312a16036441785b3076e476c0c58607050201d41a08ec11a823a4c767835f075e3bb40f340b18b5a08bc333802f04d6098430e80950516504c41791db03d2047c30b84b101c212f405786190cca178c2f080b100260fcc0fa86ef0a8e147c085c7af074902c6333802f04d6187430b80e1097a02bc30c861b01621f4c0e880b903f502c61178667005e09ac130861d012a0a2ca09882f23b607a4121861709f6047c25880e1097a02bc30c861b058a19942f185e10bca551c058810b061e09e498b86ee8163551c73d91cb02b202c2085c10b1d823a4c805834b0749042e25e80af096207f403a810b00561a5457f41e983d23b0474990631da907a619283d70656433208fc26b28c5042e203831b064a3992070d169064a3b4a057ce57064a3ca2049c37b0e6202ba017c61d0c36185c30c86650cce07a415d802306fe00ac01784b5063e12dc1a9822f20fa116c8c38f2d04d6098c094910921a63e3c20f8f59055e4e8c419402f8cce186430b861b03d2199415d802306fe00ac16d80010c3a00bc135826108b60e4c098813301260ccc0c281791fb6092c80f409380460dfc062822f1cfa3abc7478291064e01940708eb31d72173c26e859d0c0e142c15b8e6102e20c6c73781ed00da0e7c0b7402f83d2199433382bb0046186c017810b018a0dfc01580930252422a085c61b0c2e109a049c37f005604c4099811f06f6042a017c6670c32185c30d81e90cca0aec011837f00560b6c30e802f04c6116c0498333031e43d2049ce7d06523a7a017c1e90cca199c15d802306fe00ac30e826d0102186430b861b05b61804117802f02520e9c17d809322c641d41ca841f05220a3217dc0c50b9e0bea017c61b0c2e04bc059818702f6186c30b83d909723c0c0178ef687b33f84017902685f700ac136822f02520e9c17d91391f0a432431f8065251d0e9e87a90b51ee20cee31f888c85f70bec81e8329883e0a4418b828d058607b217dc02b04da04a4117841f06520bec42388452492476c1af92b920c90ca606282ad055e3d5c2b78291062e0bdc98b828c85b70dfc117915f058a44f425c826b04c63c9c87f90cb0252107c31f806524de3e2215dc61b0cca07a416d80c483d3186c30b94e1067607a433380b50652007c16982ba865307a430e86170651007e00f8c308677491c0f442c38842473a0f4c2c30f4a199c05a83750c36185c30c800306760e9c1ec85d90b5a4c5c30b86650bc617842f28b350eda1d3c01882f907ce07d437781e887b3181c00143a7816a0dd400183d9074d) (ReplayFast.packedGroup 6 0xc0d28b0707ca4ccc599859f154616ac1f192452ad601b404685ad0a76044c0b7872b0a1605441968533085214da030c0e115ee018420880e480c301845998003049a1182030c41b01f215440708af701be2cd40308b070822110a07cc0e115ee4f44072c061160d03860e18fff1545018606f8b350006070c55186850b66064c283857501c20eec106806081c316cc34f81bd02aa54ac92040df8386000c55184d3264e00ac848852f08bd02fe023813281731d3c56240ab872a1cc42b5800301722c542d3886511e2201411e80ab0f2102e61ca873101722c7c09580df0f9502e698780028157175c3a28b03163e1f8ca1940a78006014c046d0410325014e0538acd011a2b241f2853b000602ac20687e724ee49143418052816f17fc017867081572b6c055802b014e2b34205808d1592473c0d28aaf07162b2a055c0030b5a029c8378acc814f100c0538fff1591029e0538ad90006100c05580af034e2b2a053c3d3014d02be1fd835a8157100c1e9885711fa4a9456d84f115b2029e0468acd0722000c39880a701562b6c2d9856b264e134c20c815d005606f498a80b71596058405c88df23a64ce416e8ad1158e02ec05740b980061e5436082fe816f0fec3ab823d11ca119a055c08d08062b32053c731011a2b341c883ff02550236001808d26662b62046c3950ad6023400180a715b6151c1a6845101fd029e1ee83950ad602ac99483c8811b000c395873100522b62010c0ff0006029c1fe80b7011a008405c40b781fe02dc56481a50173070c56640b7814e0ff407f856b00060e540e18731159a02b6228834c814f03fc00181c3159a0694053956b266605743e5808d96662aac0568ad8811301a4046407f8526394a03ec07d248e0224001407da45601fc03e8fff0172118c05f81b7000602dc16887af0e6902de03e81b7016d02e603e81b701c101fe072800300fe02262cf81c1050901fe03f80e5000607342b4407f81ca000c46c80e500061774044810300fe0dec7ff876101ca1fd43d0873127a215442be874f236a06fc8d9407f81723ffc3b080f901ca041c3fa87a10e6203ec03f8ef1003a06fc779855081f7039407c88ab01f610449b9855102ce16d410d9392820f039400180890bb902e67ff80e50006177404480e50ec21e8405c8731003a15443e581730155040e07280b681f30394001800711b1039692381b700f90386075800281bf0fe4a5240d1a3f600bc7fc40cb85f21af401840c9886e000a05cc3d307ba1e82057c0f90465001e00380af0b3e48ac5e040b188b60742003c0070b66133c1728061035e518c07281190371001e05880af2456001a05bc1cd000502c6057859f24561b6c39a82cd0b6902be2cf83f3015e4b540018445039a032c05c80b1016e167c8489327056a14b205bc01d06a204f2058c59f116502be91d80b901960fcc2d981af04261064068859f043a0b94874843d015e2ad455d8ab715622b1416e802b21122b0c2d387231ffe2aca057c3f305ca167c21e923b0172032c2d981af0426106410e90e9016202bc58182d515bd02c64258b1e815f43a41f982e50b3e10f4176821d015e1ce40af85a50416038457040afa1d20fcc172859f087a0bb491d85b3035e02bc05c80cb043a037c0dc9381019202c405b83a91d1a1d443218eaa819310f41768ae1016e1d62058d0e907e60b942cf843d05da08740588227247602e406585b3035e084c20c83c5078602bc16a8adf15de02dc06483a91d1a08e428081c481c31a147ff8148819316cc2cf853d07521dc41048eaa816f16cc0bc8077047614f42d2873881630fcc172859f21d210f412282ef005502be0728609037102a6311825c813707040e68b90811b16b404586a50aea1b3a02ec5af0955015e02b805d22fe0c7c8cc405d86b20c8c8b44057a2b244e41979146806f0dd41bf8022805f00bc01b9092805f1874017803700ae1864332911d11563a1c05b403780ba484430e802f012a01743e0866700ae186c30b8619045e026c05780b1006e07f4162882f1192023408f87cd0efa10d2046c6770c6e1b2a01bc0370152173c02e86190c36199c06487cd09ca137c03385970119032613180b10c2e00dc02e87e700ae1864332866710da06ac26b887900763eb41bb87fc816302bc2f086670c32185c30d802f00ae187404a809b0bca08bc87b81fb04c610b485b882f0c7e01948ed929708d2085c29d834b0ee614fa057c02f00ae440c333802f015e063c0c38ec11fc600f4a9840afa122017204dd115234a45a4117914700723d64417929723b6074413190dd013622fc805853b20620d2c1ab40a98a5200de02e8667000200bc30d86170c32199406280a9015e000c05880c90fc23a64a378037115a06b41a0918e81930bac00140b1815e000c02b861d0c2e199405885b709d902c611f8182815f19940fb40a980ba015c01786170cca02a406480031156445406286f703621bb488b40a98c3a00bc04a8665018a017402b861b0c2e186411780a9015e098c05891192296437c13686f7105e46a48ed87cd235a4adc032916c816302a402e87e10c3a00bc04a8665018a015c30c866701620d14111874d0d2a041c2be40b180ae187430d86170cca148496e823f115902be01780570c36199c0fd861b0cce1864162861d005e025418b80a900ba)) (q (ReplayFast.packedGroup 6 0x7cc14381d10f6a09f49888159056210540b1427da996494c01581630d8e08b655681c3163d08ae0c38e6482370b4400b803b007e046c30b9203028e4aec03e864504fa0a1c3da82a3045602220d4cfed030e444a08dc03b007a3dd401f881505a2005c0fa856102861a9416a80c50f16024404d82c3012a06a42aa8e1b1fda4ecc8b38f33228a386410b81870a86150408d84bb096608b42c78a9b100a1ea216ac03b09dd0b460fa81430e1619840b3429f86de4cb214dd41b007a08862088161086106ce5cd87cb16ed059e00b870f03ea059c0088069035e06b40d3815d00021e2c4098091209a02247d68f75007e026c0d481b3051e07340e0837f17361d3c15f41b386120884116851527e206ca147c0ab03862a6c55687cb1555059e0fa81af035a069c00b817d0002149411f928b0c424c4440a82850a46144c3528f7529961e2c2ce867d0d7e48ac1b680ab04aa058c0e1816681570b040558af282cf2a6c556816715550a360e681c116ee2e6c0b38b9882ff2a540e18ab680ab01540bf8359063e46020bfd13d065e456a00bc43f002d053e1468fec822f0cbc81240a19eea02841194017829e005c38581af035a1c3c0d381f502fa045c008803d2a62139208bc143022e3dd4400955f0021045e0dc81bb07760f142088771038e045c04880672a6221cc2f993f105a206cc26f414f802e069c0fa8525047e205429181bb051e104431e814e802f07d49ca80170a4a08fc3108815050a148c35b80c5034605fc147c843037505e674981792029005e21f801680bf01e40cd8bc900bd08d604a8011025e0ae401d823502f6444a00bd395018a005c95d86bd0d760044311809503720a6c97e80670302085e16193b31e660a3c07f40178372005c3388091002101568ce82d722d9005e0629395002e188c14f81f30d6e0744a9880112996480c068807d0c8a099c21a837709be4e241044017802e0a2c117805503ea05f4033818110020e2410b42d18302541c26f4217aaee0a8a02ac0c5272a004430b920301a201f432286b7086a137c315805502b21ec42cb82c50abe0b343c5882f23b61d5c10b42cd859e559404a42c3859a0c8c1618f28859b3c84161c11b07450afe8b7919f0646453215ed0cd0646430a15cd14522ce436c8ee8f968137026c030416382c607040e68b6a856b56640e181cd15590a367f183231fb90a1605f928a828f1c3c0a3807c84db06c436740df850a09b2028c05101be01441468eb3063e3b0a0fec7f303f90a5e0e681c10e9e2e6a0e3c1c704110a36028833306ba44d2142c28d061a0a12146c28d064e0a5c89b428da28a0c848b3428584da0cd41c19132850705248fa427981961562136c26d228644d4197915084db09b48b28323231909b618f835922e5000e3bf800280bb017400141e783ce000a044c089000509761cb8002849b0ee400142458b42000a0adc15b000505960b2800281a7034c0014243a666000a11fc429000508ee393800284731a6400142278506000a111c6110005087629e8002821b0434001420f88a6000a106d097000507ae0f580028417424c001420587a2000a0ffd5a9000507f619e800283ef1d6c00141f58a52000a014c0290005078e837800283a34ed400141c9a716000a0e2c8e7000506fe9728002836f1f4400141b18b5a000a0d7c7e9000506b63f18002834f1fbc00141a38fda000a0cdc7e7000506262e9800283071744001417d8b9e000a0b9c5b3000505562d88002829316bc001414782fa01e4143413da46a000a095c0030b5e490c0948f3c824300043b741198a16495208bc11702323b641ac8ee682330e141ae919e822f457475e83132299044e197833f1db1041e05f801081f715ec00140f986fe5642070c5d50005031e8109029064640ba062c03701c2018203ec671005e19aa019c3e5068d009e3988339250d007638b957a8007007403e80fb0ee2031c07c81a3000615f468591b48007009c01982e10005016e47e921b00e500ce07c8007078e001c01981c300fa0ea445380070066009c001805b018a48ac3ae8113022e068c28c8106822f48ac47790911d1a07fc01f812903363c4c0d08fc4822701f4013800324561d7445383a910c64844083c1a3217d02fe02080be8207020405f40fb804e484400140f9804e0b8a075c31f1ce1009e01381c10065009e2cf802681cb002c004803b0465009e46c80f911560394378807d004e1e9445883a5003a062499386df288e045c0b78139083208141f980ea81f301f400e81051156039437880270f4a22c41d28189264e1a94685857d00ea514475240eb91620394378807d004e1e9400e945b1f4a0e9445581892456001c33485b911de1b7c26f85971ec614dc24c81c881cb0704075803281c302d401b802a81bf0d0c19382971d5d032e338802f240502b61c98278811b0f8c030933911d623dc04680ad1152064a046c06107c64ce447588f70de21f0436186c7011a02b40c982090ee23a44065922f15bd02b68208002811b1b1c9e8808c81270e54049408d83260694ab5922b02ba0f32030c0df160e4f440c9808d15ee000c0308b152ad605749998b330b3e2a8c1ca87310f9615ac0568b3481bf023457b83810602018458a859f1546051c001933328822cca046c00300c22c541f2808d200e2cd2046c061162a) (q (ReplayFast.packedGroup 6 0x5ac0e387711d5500861058033034e03ec000800d0a4a144c08c80ed001a144c29280fb0002046408380fb041600340788061012200cc0a181670016008425c811d1ca90086078800d0a26149410580fb0002046404880330286059c005880f034e1e2c291809503ba395c1d583a9052a0db4010411d801a03c4030820b01f60244019814302ce002c40781a709720cbc72c93550c8a0a9ca668bc081e300342898525041603ec00081190066069c078837f013504660d88f751002167402394ea820f011c04b40f181f6003404880330286082c0b3800b101e06bc0d385250a4607741d583a91ffe0db4078403381f6082c00085250a26148c0068091028606c43388107101e031400b8095023207747688ed71cca0e8c0e081cd063605c42ce8e73000e079c03684dd06c21bcc5cb803303d904663388075074607a2083c51301f6090207fc32f023a395204bc5130362167404b936c81e307340e08371173103b603b807502fd00ee0f982ca801b003479e800d01f6000401d408f840e0372038c00b00220254167811f03aa0b64148863504f64d7c38c871b118e0b14401861903de1d0a01dc11901d9003608380fb0416005c0c280710ce2015c008808f047e0024006803b007a00fc07280950cde03fc12493b280e3061408380fb0416005c0a181b1034e07240f8812d025e053401f80e500ce003401e80950cde007c07f816d038606840c3817118762f1461980f11e0a1d3c118922b07520da403890e083e303ec100818501f641c40084185820e03ec10580170002050c0d885230a26149440780bf273611740a6859d013a09340f881a703920eac37c81cb223206143bc803083e303ec1058017017e05342918525101e00040d8851308ba167404e824d020e094c09884e5272e07c41d586f9053a3f32083c0fb000206c408385130b3a091c129c4dd0cc109367ff8e7b01b5091e07d810702624e5c05f808f082d07c62f185e103362f24377410781f6082c08381a70ce213bc3a48010820f03ec08381f1011e08fe1bc841683e303ec08384ef047e07c410383a8847f081c0b5410789de03ec01d8201020d08ce25c8293003d08ae836831f20f90896059801e843319f435f41859fa206140b88ea706f2406a0f9c1f3063e0d6488342018416034433041fb9d1e0ccc86041f3a1f60cbc87a40d38e12034a0f8c1f1063e0d7475041f19d3e0ccc87a402d820a00b4123829106621b349f18833055a430442493e505fa098422341e9830a3fb20eec22b1d4502c60c2818f1f99002e0ee800b06660cdc8c780b10a4a06147f741dd801602c48b4834307aa14940c28fe683330a9c0ef80a6801706640588ec71a8e3b4c19383d5001604b405f84c6801702c40cc800b1dde0efc9bb400b816206647638ed3064e0f54292939b018a011c0a181b10502396c004800b1cd2077410c81c90466094c0d086a5155a0da412c419983323b1c769832f1dc506660cc8313066645fa0ccd199067e45a20a3c11d00c1044e089832f06b23f6a089cfe5063e3f7a018c03102260afc1ac832f227d044e018837b022645ec1979194822700c429281470286044c291804102e2061c0cc832f231640b488693971f5a0bd4132822f053e435c8418135063600d49d5882f106a476c41088d502963e4c0d081291e5d06662918041223646b481a837905ea09947d6822f21c2025414f831b006a4eac09a882f106a476c41088d502963e740d081291e75051e7f5832f1fe9046e0d888011eea133406b4113806201a60898ecb062645ba018c37b235e460c0188ee7064a45740c280688063460c71d837b235e00c48cf831f22ba565440a4031a306467c18f915d06f646bc01880698a4a3fea018c03102e240da018c37b235e467c18f915d0a4646ec0208031272e01a47d687030a4a3fec082822f006205140c3912304be420487590a7052200d49d586cd10660abc4248fa705fa04a40e18f75054e03fa060c43508720d74199913e8153190403e40999f4606f203cc71708b9017e1ff86d6809f013c2928010809f04b4098809900f24eb408380da809750ac0de400d801a1aca00bc00103ea05f400b82d100964a2c0278147002201a402a84af003204fc09c823f015212bc26e873d025e01e402f8299054206643f940a9802e0b44027814700964a2c0fa8011000205f402a84af0cfa165c2728129000a0aaa02ac59d2632050414f404f8096005c7d682d1018a4a2c00880d1257601f43388645051617ac143822f03461ec4162804f107a492416680a904ce07c4a65825503f5013e0ac811f03d20cac758404b85a2005c02581a30d7a0a1c03e804f00aa004431093950d6d0156048887f0111013e00b82d10096068c143807d0d7a0f9c142804f018200f401f82010c3e015412682248097046c025804f828e041a025c11b05a20314027804b0092010c04a81d50022185c90180d1257601f43388435023e0a2c0e9862b050e08bc0e887b10f6a0b1492986130e360b340b1882f0e8e1b14364802b03822ef2027c11b03e6004400081f502fa005c168811b03e6031402781a92622532c1d1423fa75a200435e404f84fa013c11f8010809f013c31085230a26050c2ce86a50cfa0d9435d827107d909f6988801083e70b44062811b03ea05f406892bb00fa19c432280871002) (ReplayFast.packedGroup 6 0x44132825b007604dc15e402980ae037c0088029001e12f401187010e06459a014c12f0c1a02040d8822f06460c7c31d8023024a21ac04a84dd04ca0adc02a8174804b0044014802f004900a601e81a70012004400b805700520594433809b001e12f425c9132805300f400b805701be00243788007045e004408281e7005200ec009825f04ca038c3078043008a44dc023c4b5024901161ac90c10c662232021d133219a00e40e7403da2f2037a017c12b002100a600881c700520004004811b010204ac00880df0362005c38984dd056e015408b40298012046c0088067004a54c48268167007e0662012d291002b031c82640139f1a3e2c1ac8f7e801f3ca479583591e3d002604c85ef001e06c400482d101c10026009800f0012071c04c80150416069c0d781ad004a11240b1808b007a045c076815d06ae00ec1cf828d051d00960d3886704d609a4a24813b054e019c0c3809b030205b409c811d083e04b200ac00901320592009c009013203aa007c00901323cf40339531008202e2004c04701a2011c04c806900a2001c017865f001e00242cb8509033a137a007c1b10bb20a0405e80288013011c0348051000e00bc32f8355036208bc2ce84ad0202002429380250e3a03042a2800d001e02b43868087063e0ccc730807f1d71003e034804701821514006800f0026512408a401380ea01a40238051000e12b40808719095e06c411780990de213740698f7501ae049c00580450d4a3ac403b811f00e20d2c1a7826104a20562007c0690182554c0d881e3052d002603480510362011c003802f0cbe0d542ce8319013214dc0218009001e004c024400f83620384023806900a2001c017865f06aa08bc04c86f102ce1c34a248171001601bc09388bb107605e2004c009002a12b4080800f041a055c12a80a3074a03a41b194990329003e16284ad02021c64017809f0026003c069831100c2002ca49860b014e0134348894101e501360308219014e1a6c005404380d201440d88537008e001c017865f06aa16742578099009a010c06a801902a201e40f1825501461c840294079808e0126069807500d2026407c80ad034e026a021c069036214dc02380990092010c03c807500f6034c07c809a80f7069c0564079808e0264029c0d300a500a62a880290bb101a60d880e1008e186c942880f01321e2c0b394cb00a701ec1538052808f02640a98011000e144c2918525036201a408992550b3a12b402c816702321c4c07f84dd008e10ba02cc80f04e209dc38a871700f20164371800910e20d9c074406982a6004429280f502a60044289833f1a8201a492a880e80d3054c00885230246001c13b806904e103d60f48ed080d31de40348edb06ce06b43b84087845e1bc4386870f010e01dc005826704c202540ac82912b49026600e946280ff0c7c37880d3030e002c0518677119e095c0fd407b801619bc199829100fd00760fa800702d6144c00e802f0cbe4ea41aa9254803b07d40b580f5003a01ec0a6812e80f707d4003807b0e26192404c401d83ea05ac2928523000e020479e84e1102a203c00e84af04de069c097824d01ce0e920b5c1f5000e08bc330816b03ce00ec12f80f503de0c7c19790c706763e0a0f7c66102d6082c385805703ea001c0f3803b04ca03d4071829104be0ae40fa80070cc205ac0f3803b04ca025412f8323057a10fc0b5820b0e16015c00081f5000e020411781b1020a1bc414d80550042137401a81cf1f01079e0fa800701e302040bd80f1012105a616893a909ba1c4a07bc08105a24ea422e880f0e26178426e812f013a03dc0b4824d2686080a0eec1ad0415075639888651036175a0e3c00703e906860038182830b167c5c081c1248e2bfa028c4a100a105560aa818282ff1cc41ee82c682e301b412580a082cb059401e88132a6206e2045d531011606e400a932c829f050c136413b854e053a059c01f027602ca0b5c70d0415053e1548224829b03ec988414781f6060a09dc399071a308a09ccef7096a3bf2096c4cb153d048e1ed8123067e0cbc76b41239d920c4c8b6411d86fe05b2069c01701a503fe08e832f062603fc2078060823b002c08e813b028e396208ec1230666018425c8f2a81a307fc0689376823745c48c283592281045e04881710041044e08983330626382a089cd45065e34fa06bc80101ae3dd2083c31f1cc103c60768139053d02e609580b8818f019c79e40b9a09a4a42048c0c70172024480f40ed830e0082075c0410ea901761a8820700b9039e2088221037500360069021079e39ca006c00d06660d7480f40b986b20c7c81540b19fba39941928fe28123045c063407781620772010c113029d00360758e6e800f008407d800d0122004400380fb036207243384007800e008407d800d0122050c008838f018100ce0d881e2800f001c00680330286064c05c81c300ee1d3c58f40b98e9e2ab203bc00d0066050c0c980fb03621d3c12181930172039c0488b490b56078c18583eb073a024c5804033801a050c2f7874f01f6050c0068077061607340e08033000e03ec006809103622e6c0f18671177a0dd4768407780ee1d3c0e0800716a501de39c81c1169d00ce03a819300ee02e2010c0fb041600042898021001a02440a18033034e06b429284590506046c07683510752)))) (q (q (ReplayFast.packedGroup 6 0x66c0ff4025801a10ec01083df163d008e0668001029212a498c813c80430084ab5840b029212a409e8023036e0002011d3190b2900860068b03036e00040108551027a49542a980d10ea200c2010c1b700020d040118288803b06c4ac440098066003408481dd03d617640168021001205cc0708177003a06dc7ff801702ca002c01287af0bb6057444387cb18761a6c6794025998a05fc64a401d801a07ac016800903ea04240ee85d900420074662831d0782009200ec17702fe06dc000801c804b0094662401d9ffe009464a4009801a008400e802d005e176c0ae81f50ac204240ee81eb0bb2071c0e08b99173606cc1cf81b700121a8490d88fd115252dc3618b6b0436030c173402f83822e0a016c1cd0039009620893150bb606f40b080bb0141004e00685130a4a004a00ec00d004207ac012801d005a2a740b981830392003458881431ffe17640bf8af0805b0034010801d0066070c581401d801a00942089315037606f40b081b101c2060c01687af063a029c1e081b70142059405d80610d360072016c00d03ba00b40e38223045900b600681eb038e088c9e88411037605742ec81bd004a00b4055856b073e08ec54f85ab036e002435088912436474c47e83ad296e1cac1a48ae0805b00340f593d10bb210440dd815d03ea06dc2b080090053020c9524025801a00840f581c7161e088c1608025155605cc0c181c90ac22d2420893d1037617640ae92a511fa06dc90d80090d41009600681eb038e0084587822303860b02010c033004207340068021070e0d2c0f581090bb2057c3ab81c30362060c01281dd0ee203ec7ff8009074a4432012c00d03d617640ee81b1030615ac55680fb254a002402d4021821200340f580210bb215ac0af8757036e0024039921b11fa3a440ee8b1e8043077401040238a064952010c1b7001a07ac08485d902be15ac01081c1071a0d2c004807500e6226490d888f104a23f446e8197028a3a442b18d05044e329c398823c80430d2c08480dc803f0f94227401d802e002a00dc4c9160100560068507028601d41bd82ff029e09e476e400d836e0032007c63f00ca0852006c00d001e02a4330400f83ea006c007400d803600340fa800f8286003a006c1c70036082c38781a702120264006813309b602041358269054e077c07380b2801b0084084809904161c3c38686f1001a00740e3822f003604c4005860f008e3abc016913a801b00840e3801b003e04c400a826700190086084809904161c3c38686f1038e006c8b4916b0046008404a801f04ce00340984021803644cc0e3822f020a00e436682b305623e2c86681290041008e105870f021202648b4801b2266069c0e3813309b63ca4134801f054e0aea00fc1c704d2082c0d3870f0036025411594490252008c26d82a7003e08cc25a8f0a804708ac14981df063e3c2a00ac01506660c7c73e402184c20036051818f02f6061c006824b1cc6041c058401d8252512200dc1f5000e0074011921103ea0084292801b017e056c22e81cb0061007600e92110042006c05f828508ba0fbc2f085e3092d008e010880f0036008c13b801d242207d429280bf009e056c10587f3074207e2011c01d242207d401085250082097407381f8803b4844010880f03ea148c292801b0de2008c105804104ba20540be845d000e00742898001039608bc018859d02d2038c014825f004900a60148035020a00bc8bf8f8d039e4342017c62f0ef245b486a888d1f2100a67a78fe31fca3f1c317888c804b008c02081f50036082c010852504ba148c28981a7000e05f4000859d01ee0a7c09a8169025e027440780e3242211740e58031045e180400e8029033e1e1c011804103ea082c010852504ba148c28981a7000e05f4000859d01ee0a7c09a880f02d2038c117845d0c02007440a8025030e0a44884402981b60a2c3c380250386023a012c035252a20d4410814b06360c5488540238042006c0fa802302fa0b4400081310e26144c9634023804207d4291801b0cf601640034021824207d200dc01b04161c3405f93772735006e33880d102064e6a00ace7f06ba4192009cf75099a0462008c00f004a004c0629291018a00540084013807a004c02b80171e7a004403380b88027003c01280110d0e004c0339531209a060401f80e5021e085c04a40138d0e00f4007878b004a037c003822f0036004c088802b00861c0418c823900220184200904d00d649a486d401380260c8c7cb401ba28a3e0438081110055003e01e800101be06c4003822f00220414040802f002e015c022803b04be0994024829b053e00841278515001e02541488029006a44cc8a290c30e02019446d86cd22920abc26e8f80801f037c01e8011000e0204024829f0036011401d8265005e005c02b80250e0609d401188890972003c094804b01b5012601e802f002e015c012801100921c0c13a8023097206e4094800f801e0cbc792404981be00f408b80910022001c022803b04ca097c017801700ae0414000822f012a0a440149133228a430c15b80630c6206348a484dd24d23e02022c0df000e03c4008402981be001c01e8105005e005c02b801100020094014812904ea010c19181e505220ae411a825f01220a6c0d44043802608bc00891670e02011404a81b50086107c12f803a808b) (q (ReplayFast.packedGroup 5 0xa60068009004e152429a819b003e00a4053818b0d7a083c004800d003e0364030802b1e920b4c2ae402983ee009e006800f163e074401381b706f5009e004800d001e0b04015801f00c2009c54f842311e2201434a81b7018a0bfc11486c300521e4c3a2944680530024006801f1022104c2fa80b7002e0044075800a804f0024006800f02e6007c011806100560b0434a8fff15e609540138025828e0bfa011c5610305003e004800d005607d40a1819301f60bfc0118007001e0ba416e80a7004a2c441e58aee804b0024006802b05d2029c16e81f5000e03ec007802500fa190c32086eb28fa2b7a012c009001a00ac17480a7004a07d407d82ff003e03141cc8061005a005c889919903861a540148aaa805b003400480c5234100960068009005607d40a1819301f60bfc0118007001e0ba416e80a707ea00940068009003e2c44577827f0e520a9405480108053106c7ff810a80470e6402f400f801a106c007855102860554004800d0056008c17480a680470024006841b001e15440a1802b00460b740e185ec8047002435181fc801f0024006802b05ba107400680090eae007c2b583fb073200ac030800f0b0a16242c5858d094e112c4488899111e474c42d88dd0ef602bc24e823d0f260b24181865303b203ca007c00d001200ac00f802d05d2029c011815f0eae15ac1cc841b00c2003c37d86fd0f26237446f81c3111e22048e9877b005100b6006800900560bbc00f815f0eae15ac1fd839900c21a4c34587010f262374429888f093a078403981db060618fc11b835e801f0034004802b003e0ba4053802302be1d5c2b583990836018400781e10386215442c88531102474c44b88dd0ef61e4c3828029805213042bf94fe8053003400f80a503a60ad4555802588320432007c00d001200ac177815f0eae15ac1fd8399004a127442c8853112e2374039800f01f90096006800903ae007c0af87570ad60e640158061076a0c0c180802500e6224444791d3113a23743bd823d0f260b2432980f2804b003400487570ad60e6401580251182189c3834025801a002400f80610056003c05a402382be15ac1fd8399051254dc36b90ef005216942c48505076a076c328865311fe0b7437d87012afa19e411b40118212004200fc13d01f60034004801f083600042f8876f25223cf41d980cf0355007e00f813d01f610ec000802301a20042011c4590a26131402e402180120bfc1bd8279223d007e0068021004a00b4588838d248a55ac121840b0b3e01b45a48aad0046064c10486a528aa05bc2b59323042604fc0a0872b0e620914580801f000d008e011956a805b) (ReplayFast.packedGroup 4 0x12018c00908560012017c00904e60012016c00d2a6100ae1ba8004805301d40024027810a0012012c00d0aa1008e00480ca80430b7c002401fa996001200ec00903d9006e0e08004802f0734002400f80122e5a005c2f30009001e00487f2800b06dc0058243001a00240d8810903260004005801f00560bfc0078017034a4914ab5840b28aa1a942ca91cf000a165c003801c802f0024006801f0016006c030802b002e02342d381d51535005e006801b001606141ca86d7080a48ac576400f8b3e002e004800d0046154400f800f00c200ac0d881c50a0e050c10e80170d9e002c34a82c1004e095401093d10749008e012800f00460b04013c01f0d52521c0db8016804b0024006800f003600ac12a922b15c2101436b81b705fd008e006800f003e006c03085a7004607544458a9e80470024006801b0b8a007c007806100560f8ca26922b15c1006e004800d003e018401480270036068c5a485a700561a540d8802d16021cc41ca8023004a1e9a016c1c72952009a00dc00d0052009c00d82431691006e004800d005200ac00f806100362c440168aad084623c440281b1071a062410281c50ac20bfc1048792805b0034014801f00c2169c0139301019205143318b0080370814004800d005200ac00f80610b4e009c17f80930035))) (q (ReplayFast.packedGroup 3 0x682004c007000a064407d8077005600741ca8032800f000c108801f000b06dc0e380032ad600e41d09245005a01042059541077a0044011826306e5000e0018005037e10643cf80fb002600d400840038006001600d922b0011000e00181b7006e00a40068005000e082a002cfff07ee0c743fe83a51d45000e0db81ff002e001c000801b0006003c5cd800506fa0e6c1ca838d16962ddc5c183f10e7e0c14183821f2a1e006401083e116d5001600d800f000a009417f86d7080a17c45b540098062002c0174005800a002400a400d801a059201dc00d012d00de0048037000900e60068088806b002405b40338882) (q (ReplayFast.packedGroup 1 0x1c980800500020424352800b002200ec00f400b800604242058009000e4c0401a800b003603ba005c023000a009a004c003034a06c400180090742) (ReplayFast.packedGroup 0 0x1f501f6000cab581f50012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36128 : (runProg 6 (evenMask 217) (s36128,get4 s36128 0) p36128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h64 h76 h79 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R Z7286 u64 64),(R u1 Z3 1)⟩,⟨Z931,Z4434,Z931,Z931⟩,⟨(R u29 Z1564 29),Z5407,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z6560,Z2522,Z2522⟩⟩,⟨⟨Z179,Z3672,(R Z7536 u99 99),Z179⟩,⟨(R u93 Z1076 93),Z4696,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,Z5549,Z1829,Z1829⟩,⟨(R u113 Z2719 113),(R Z6798 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3885,(R Z7696 u64 64),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u29 Z1255 29),Z4837,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2056,Z5746,Z2056,Z2056⟩,⟨(R u24 Z2853 24),(R Z6916 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z574 12),Z4184,(R Z7784 u99 99),(R u12 Z574 12)⟩,⟨(R u12 Z1416 12),Z5125,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2298 45),Z6172,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3061 60),(R Z7129 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R Z7354 u104 104),(R u65 Z31 65)⟩,⟨Z979,Z4494,Z979,Z979⟩,⟨Z1639,Z5441,Z1639,Z1639⟩,⟨(R u113 Z2554 113),(R Z6616 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z7552,(R u65 Z233 65)⟩,⟨Z1141,Z4758,Z1141,Z1141⟩,⟨(R (R Z1866 u99 99) u104 104),Z5603,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2763,(R Z6830 u99 99),Z2763,Z2763⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4006,Z7716,(R u24 (R u16 Z370 16) 24)⟩,⟨Z1330,Z4859,Z1330,Z1330⟩,⟨(R u106 Z2175 106),Z5853,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2928 113),(R Z6993 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4296,(R (R Z7807 u64 64) u104 104),(R u16 Z682 16)⟩,⟨Z1444,Z5153,Z1444,Z1444⟩,⟨(R u45 Z2331 45),(R Z6260 u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7152,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R Z7493 u104 104),(R u65 Z65 65)⟩,⟨Z998,Z4539,Z998,Z998⟩,⟨Z1724,Z5469,Z1724,Z1724⟩,⟨(R u113 Z2602 113),Z6680,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z285,Z3811,(R Z7588 u99 99),Z285⟩,⟨Z1193,Z4795,Z1193,Z1193⟩,⟨Z1948,Z5659,Z1948,Z1948⟩,⟨Z2786,(R (R Z6848 u99 99) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z447 65),Z4041,(R (R Z7740 u64 64) u99 99),(R u65 Z447 65)⟩,⟨Z1355,Z4896,Z1355,Z1355⟩,⟨Z2203,(R Z6000 u104 104),Z2203,Z2203⟩,⟨(R u106 Z2992 106),Z7019,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4335,Z7844,(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1488 93),Z5313,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6392,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,Z7212,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3596,Z7520,(R u1 Z102 1)⟩,⟨Z1024,Z4586,Z1024,Z1024⟩,⟨(R Z1786 u39 39),Z5517,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2664,Z6754,Z2664,Z2664⟩⟩,⟨⟨(R Z321 u15 15),Z3860,(R Z7610 u104 104),(R Z321 u15 15)⟩,⟨(R u24 Z1212 24),Z4815,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R (R u103 (R Z2025 u99 99) 103) u104 104) u111 111),Z5711,(R (R (R u103 (R Z2025 u99 99) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u99 99) 103) u104 104) u111 111)⟩,⟨Z2822,(R Z6868 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u79 Z550 79),Z4146,Z7761,(R u79 Z550 79)⟩,⟨Z1389,Z5096,Z1389,Z1389⟩,⟨Z2242,Z6080,Z2242,Z2242⟩,⟨Z3038,Z7090,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4379,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),Z5362,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R Z6504 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3294,Z7252,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7310,(R u65 Z19 65)⟩,⟨Z936,Z4450,Z936,Z936⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R Z6576 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3690,(R Z7540 u104 104),(R Z188 u76 76)⟩,⟨Z1091,Z4706,Z1091,Z1091⟩,⟨Z1833,Z5572,Z1833,Z1833⟩,⟨Z2736,Z6803,Z2736,Z2736⟩⟩,⟨⟨Z357,Z3979,(R Z7700 u99 99),Z357⟩,⟨(R u93 Z1287 93),Z4843,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5759,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2867,Z6948,Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4254,(R Z7789 u99 99),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u12 Z1421 12),Z5133,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2306 45),Z6196,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3068 60),Z7134,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R (R Z7362 u99 99) u104 104),(R u1 Z36 1)⟩,⟨Z985,Z4506,Z985,Z985⟩,⟨(R Z1655 u80 80),Z5449,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),Z6632,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z3763,(R Z7556 u64 64),Z262⟩,⟨(R Z1145 u88 88),Z4764,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5612,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2772,Z6834,Z2772,Z2772⟩⟩,⟨⟨Z380,Z4012,Z7725,Z380⟩,⟨Z1337,Z4866,Z1337,Z1337⟩,⟨(R u106 Z2179 106),Z5864,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2942,(R (R Z7001 u99 99) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z717,Z4308,(R Z7812 u104 104),Z717⟩,⟨(R (R Z1464 u76 76) u124 124),Z5161,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2338 45),Z6284,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3180 u64 64),Z7165,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3547,Z7497,(R u65 Z69 65)⟩,⟨(R u24 Z1002 24),Z4550,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u113 Z2614 113),Z6696,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,Z3818,Z7592,Z289⟩,⟨(R Z1198 u88 88),Z4800,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,Z5670,Z1960,Z1960⟩,⟨Z2802,(R Z6853 u99 99),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z473 12),Z4046,(R Z7744 u104 104),(R u12 Z473 12)⟩,⟨Z1359,Z4903,Z1359,Z1359⟩,⟨Z2211,Z6016,Z2211,Z2211⟩,⟨(R u60 Z3002 60),(R Z7030 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z792 16),Z4351,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1493 93),Z5318,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u16 Z2450 16),Z6412,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3235 u64 64),Z7238,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7524,(R u65 Z116 65)⟩,⟨Z1031,Z4603,Z1031,Z1031⟩,⟨(R Z1791 u39 39),Z5527,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2673,Z6759,Z2673,Z2673⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3868,Z7620,(R (R Z325 u15 15) u39 39)⟩,⟨(R u24 Z1216 24),Z4821,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2042,Z5716,Z2042,Z2042⟩,⟨(R u103 Z2830 103),(R Z6873 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u79 Z556 79),Z4151,(R (R Z7771 u99 99) u104 104),(R u79 Z556 79)⟩,⟨Z1396,Z5101,Z1396,Z1396⟩,⟨(R u12 Z2251 12),Z6096,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3044,(R Z7094 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z905,Z4399,Z905,Z905⟩,⟨(R u93 Z1529 93),Z5369,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),Z6520,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3304,(R Z7262 u99 99),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7318,(R u65 Z23 65)⟩,⟨Z957,Z4455,Z957,Z957⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5427,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2530 49),(R Z6592 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3718,(R Z7544 u104 104),(R Z192 u76 76)⟩,⟨(R u24 Z1108 24),Z4715,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1837,Z5579,Z1837,Z1837⟩,⟨Z2744,(R Z6809 u99 99),Z2744,Z2744⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3991,(R Z7705 u104 104),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1307,Z4848,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z5785,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2887 u104 104),Z6956,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4270,(R Z7799 u104 104),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u60 Z1426 60),Z5139,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z6212,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7142 u99 99),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R Z7372 u104 104),(R u1 Z41 1)⟩,⟨(R u24 Z990 24),Z4519,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5455,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z6648,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z273,Z3774,(R Z7565 u64 64),Z273⟩,⟨(R u24 Z1155 24),Z4785,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1924,Z5624,Z1924,Z1924⟩,⟨Z2776,(R Z6840 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4026,(R Z7732 u64 64),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1346,Z4872,Z1346,Z1346⟩,⟨(R u106 Z2184 106),Z5956,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z2959 60),(R Z7009 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4318,Z7825,(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1473 29),Z5179,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z6360,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3195,Z7183,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7512,Z88⟩,⟨(R u24 Z1006 24),Z4555,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1751,Z5499,Z1751,Z1751⟩,⟨(R u60 Z2633 60),(R Z6712 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z293,Z3828,(R Z7599 u99 99),Z293⟩,⟨(R u24 Z1204 24),Z4804,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1970,Z5693,Z1970,Z1970⟩,⟨(R Z2812 u39 39),(R Z6857 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u106 Z495 106),Z4130,Z7748,(R u106 Z495 106)⟩,⟨Z1370,Z5083,Z1370,Z1370⟩,⟨Z2215,Z6032,Z2215,Z2215⟩,⟨(R u60 Z3006 60),Z7054,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4362,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1500,Z5329,Z1500,Z1500⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6428,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨Z3255,Z7242,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7528,(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),Z4614,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1821,Z5533,Z1821,Z1821⟩,⟨(R Z2679 u124 124),(R Z6770 u99 99),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z333 103),Z3876,(R Z7629 u64 64),(R u103 Z333 103)⟩,⟨(R u24 Z1220 24),Z4826,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2046,Z5723,Z2046,Z2046⟩,⟨Z2840,(R Z6882 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4166,(R (R (R Z7775 u64 64) u99 99) u104 104),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1407,Z5110,Z1407,Z1407⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6128,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z3048 u124 124),Z7118,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z920,Z4406,Z920,Z920⟩,⟨(R u93 Z1533 93),Z5377,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),(R Z6536 u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3311 u124 124),(R Z7268 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R Z7345 u104 104),(R u65 Z27 65)⟩,⟨Z962,Z4471,Z962,Z962⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5433,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2550 113),(R Z6605 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3724,Z7548,(R u65 Z221 65)⟩,⟨Z1131,Z4754,Z1131,Z1131⟩,⟨Z1859,Z5594,Z1859,Z1859⟩,⟨Z2750,Z6813,Z2750,Z2750⟩⟩,⟨⟨Z366,Z3996,(R Z7709 u104 104),Z366⟩,⟨Z1323,Z4854,Z1323,Z1323⟩,⟨(R u106 Z2170 106),Z5807,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2893,(R Z6984 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4278,(R Z7803 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5146,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7147 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,Z7390,(R u1 Z45 1)⟩,⟨(R u24 Z994 24),Z4534,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5462,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z6664,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,Z3799,Z7582,Z281⟩,⟨Z1186,Z4789,Z1186,Z1186⟩,⟨Z1940,Z5653,Z1940,Z1940⟩,⟨Z2782,Z6844,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z434 65),Z4032,(R Z7736 u99 99),(R u65 Z434 65)⟩,⟨Z1350,Z4890,Z1350,Z1350⟩,⟨(R u106 Z2188 106),Z5980,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z2982 106),(R Z7013 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4328,Z7835,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1483 29),Z5185,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6376,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3206,(R Z7207 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z7516,(R u1 Z92 1)⟩,⟨Z1017,Z4568,Z1017,Z1017⟩,⟨(R u106 Z1756 106),Z5508,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u60 Z2648 60),Z6725,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z297,Z3843,(R Z7605 u104 104),Z297⟩,⟨(R u24 Z1208 24),Z4811,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1975,Z5700,Z1975,Z1975⟩,⟨Z2818,(R Z6861 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u106 Z505 106),Z4136,Z7754,(R u106 Z505 106)⟩,⟨Z1383,Z5090,Z1383,Z1383⟩,⟨(R (R Z2236 u99 99) u111 111),Z6060,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3012,(R Z7086 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4370,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),Z5342,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3261 u111 111),Z7246,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨Z164,Z3651,(R Z7532 u99 99),Z164⟩,⟨Z1042,Z4686,Z1042,Z1042⟩,⟨Z1825,Z5540,Z1825,Z1825⟩,⟨Z2705,Z6793,Z2705,Z2705⟩⟩,⟨⟨(R u79 Z340 79),Z3881,Z7690,(R u79 Z340 79)⟩,⟨(R u24 Z1224 24),Z4832,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2050,Z5741,Z2050,Z2050⟩,⟨Z2846,(R Z6909 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4172,(R Z7779 u99 99),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1411,Z5117,Z1411,Z1411⟩,⟨Z2273,Z6148,Z2273,Z2273⟩,⟨(R u60 Z3054 60),Z7125,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z924,Z4420,Z924,Z924⟩,⟨Z1553,Z5386,Z1553,Z1553⟩,⟨(R u113 Z2518 113),Z6544,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3316 u124 124),Z7275,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,Z7290,(R u1 Z4 1)⟩,⟨Z932,Z4436,Z932,Z932⟩,⟨(R u29 Z1566 29),Z5408,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),Z6564,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z180,Z3675,(R Z7537 u99 99),Z180⟩,⟨(R u93 Z1077 93),Z4702,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z5550,Z1830,Z1830⟩,⟨(R u113 Z2720 113),Z6799,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3886,(R (R Z7697 u99 99) u104 104),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u29 Z1267 29),Z4838,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨(R u24 Z2856 24),Z6922,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u12 Z575 12),Z4186,(R Z7785 u99 99),(R u12 Z575 12)⟩,⟨(R u60 Z1417 60),Z5127,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2302 45),Z6180,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3062 60),Z7131,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,Z7355,(R u65 Z32 65)⟩,⟨Z980,Z4495,Z980,Z980⟩,⟨Z1645,Z5443,Z1645,Z1645⟩,⟨(R u113 Z2555 113),(R Z6620 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3758,Z7553,(R Z244 u77 77)⟩,⟨(R Z1142 u88 88),Z4759,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5604,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2764,(R Z6831 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u16 Z371 16),Z4007,Z7721,(R u16 Z371 16)⟩,⟨Z1333,Z4862,Z1333,Z1333⟩,⟨(R u106 Z2176 106),Z5855,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2933 113),Z6994,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z696,Z4298,(R Z7808 u104 104),Z696⟩,⟨Z1450,Z5155,Z1450,Z1450⟩,⟨(R u45 Z2332 45),(R Z6264 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7155,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z7494,(R u65 Z66 65)⟩,⟨Z999,Z4546,Z999,Z999⟩,⟨Z1725,Z5471,Z1725,Z1725⟩,⟨(R u113 Z2603 113),Z6684,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z286,Z3813,(R Z7589 u104 104),Z286⟩,⟨(R Z1195 u88 88),Z4797,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1949,Z5661,Z1949,Z1949⟩,⟨Z2787,(R Z6849 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R Z455 u77 77),Z4042,(R Z7741 u104 104),(R Z455 u77 77)⟩,⟨Z1356,Z4897,Z1356,Z1356⟩,⟨Z2206,Z6004,Z2206,Z2206⟩,⟨(R Z2994 u124 124),Z7020,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4346,Z7846,(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1489 93),Z5314,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z6396,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),(R Z7214 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R Z7521 u64 64),(R u1 Z103 1)⟩,⟨Z1025,Z4587,Z1025,Z1025⟩,⟨(R Z1787 u39 39),Z5521,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2666,(R Z6755 u99 99),Z2666,Z2666⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3861,Z7612,(R (R Z322 u15 15) u39 39)⟩,⟨(R u24 Z1213 24),Z4816,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5712,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u103 Z2823 103),Z6869,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 Z551 79),Z4147,(R Z7762 u64 64),(R u79 Z551 79)⟩,⟨Z1393,Z5097,Z1393,Z1393⟩,⟨(R u60 Z2248 60),Z6084,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3041,Z7091,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4380,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),Z5363,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),Z6508,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3298,(R (R Z7257 u99 99) u104 104),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R Z7312 u104 104),(R u65 Z20 65)⟩,⟨Z941,Z4451,Z941,Z941⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5421,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2527 49),(R Z6580 u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3691,(R Z7541 u104 104),(R Z189 u76 76)⟩,⟨Z1095,Z4707,Z1095,Z1095⟩,⟨Z1834,Z5573,Z1834,Z1834⟩,⟨Z2737,(R Z6805 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u16 Z358 16),Z3980,(R Z7702 u99 99),(R u16 Z358 16)⟩,⟨(R u93 Z1292 93),Z4844,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5774,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2868,Z6949,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z579 12),Z4258,(R Z7794 u99 99),(R u12 Z579 12)⟩,⟨(R u60 Z1422 60),Z5134,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2309 45),(R Z6200 u99 99),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u60 Z3072 60),(R (R Z7137 u99 99) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,(R Z7364 u99 99),(R u1 Z37 1)⟩,⟨Z986,Z4512,Z986,Z986⟩,⟨(R (R Z1656 u80 80) u88 88),Z5450,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2575,Z6636,Z2575,Z2575⟩⟩,⟨⟨Z263,Z3765,Z7558,Z263⟩,⟨(R Z1147 u88 88),Z4766,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),Z5620,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,Z6837,Z2773,Z2773⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4014,Z7727,(R (R Z400 u80 80) u88 88)⟩,⟨Z1343,Z4867,Z1343,Z1343⟩,⟨(R u106 Z2180 106),Z5865,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2946,(R Z7003 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4310,(R Z7813 u104 104),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5163,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2339 45),Z6288,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3181 u64 64),(R Z7169 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,Z7498,(R u65 Z70 65)⟩,⟨Z1003,Z4551,Z1003,Z1003⟩,⟨(R Z1736 u42 42),Z5479,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2616 113),(R Z6700 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,Z3821,Z7594,Z290⟩,⟨(R Z1199 u88 88),Z4801,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1967,Z5671,Z1967,Z1967⟩,⟨(R Z2808 u39 39),(R Z6854 u99 99),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z484 u42 42),Z4047,(R Z7745 u104 104),(R Z484 u42 42)⟩,⟨Z1360,Z5077,Z1360,Z1360⟩,⟨Z2212,Z6020,Z2212,Z2212⟩,⟨(R u60 Z3003 60),Z7034,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z793 16),Z4352,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1495 93),Z5322,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u16 Z2453 16),(R Z6416 u99 99),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3237,(R Z7239 u99 99),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7525,(R u65 Z117 65)⟩,⟨Z1035,Z4604,Z1035,Z1035⟩,⟨Z1818,Z5528,Z1818,Z1818⟩,⟨(R Z2675 u124 124),Z6766,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u79 Z328 79),Z3873,Z7621,(R u79 Z328 79)⟩,⟨(R u24 Z1217 24),Z4822,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2043,Z5719,Z2043,Z2043⟩,⟨Z2831,Z6875,Z2831,Z2831⟩⟩,⟨⟨(R u79 Z557 79),Z4152,(R (R Z7772 u99 99) u104 104),(R u79 Z557 79)⟩,⟨Z1400,Z5104,Z1400,Z1400⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6100 u64 64),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3045,Z7097,Z3045,Z3045⟩⟩,⟨⟨Z906,Z4402,Z906,Z906⟩,⟨(R u93 Z1530 93),Z5371,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2511 113),Z6524,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3305,(R Z7263 u99 99),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,(R Z7323 u99 99),(R u65 Z24 65)⟩,⟨Z958,Z4462,Z958,Z958⟩,⟨(R u93 Z1592 93),Z5429,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),(R Z6596 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3719,(R (R Z7545 u64 64) u104 104),(R Z193 u76 76)⟩,⟨(R u24 Z1111 24),Z4730,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1838,Z5580,Z1838,Z1838⟩,⟨Z2746,(R Z6810 u104 104),Z2746,Z2746⟩⟩,⟨⟨(R u16 Z362 16),Z3992,(R Z7706 u104 104),(R u16 Z362 16)⟩,⟨Z1316,Z4849,Z1316,Z1316⟩,⟨(R u106 Z2164 106),Z5788,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6960,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4274,(R Z7800 u104 104),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u60 Z1428 60),Z5142,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2315 109),Z6216,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7143 u99 99),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R Z7373 u104 104),(R u1 Z42 1)⟩,⟨Z991,Z4520,Z991,Z991⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5458,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6652 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z275,Z3793,(R Z7566 u64 64),Z275⟩,⟨(R u24 Z1158 24),Z4786,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1931,Z5643,Z1931,Z1931⟩,⟨Z2778,Z6841,Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4027,(R (R Z7733 u99 99) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1347,Z4874,Z1347,Z1347⟩,⟨(R u106 Z2185 106),Z5964,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2971 u42 42),(R Z7010 u104 104),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z722 u77 77),Z4322,(R Z7831 u64 64),(R Z722 u77 77)⟩,⟨(R u29 Z1475 29),Z5181,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),Z6364,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3198,Z7202,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R Z7513 u99 99),(R u1 Z89 1)⟩,⟨(R u24 Z1007 24),Z4556,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u106 Z1753 106),Z5501,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u60 Z2639 60),Z6717,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z294,Z3829,(R Z7600 u99 99),Z294⟩,⟨(R u24 Z1205 24),Z4807,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z1971 u104 104),Z5694,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2815,(R Z6858 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z502,Z4132,Z7749,Z502⟩,⟨Z1380,Z5087,Z1380,Z1380⟩,⟨Z2218,Z6036,Z2218,Z2218⟩,⟨(R u60 Z3007 60),Z7082,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 Z797 16),Z4366,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1501 29),Z5330,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6432,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨(R Z3258 u111 111),Z7243,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z7529,Z141⟩,⟨Z1039,Z4616,Z1039,Z1039⟩,⟨Z1822,Z5536,Z1822,Z1822⟩,⟨(R Z2680 u124 124),(R Z6771 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u79 Z334 79),Z3877,(R Z7631 u64 64),(R u79 Z334 79)⟩,⟨(R u24 Z1221 24),Z4827,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2047,Z5724,Z2047,Z2047⟩,⟨Z2841,(R Z6883 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z567 12),Z4167,(R Z7776 u99 99),(R u12 Z567 12)⟩,⟨Z1408,Z5111,Z1408,Z1408⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6132,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z3049 u124 124),(R Z7120 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z921,Z4415,Z921,Z921⟩,⟨(R u93 Z1534 93),Z5378,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),(R Z6540 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3312 u124 124),(R Z7269 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3384,Z7347,(R u65 Z28 65)⟩,⟨Z967,Z4476,Z967,Z967⟩,⟨Z1606,Z5434,Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R Z6607 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,Z7549,(R u65 Z226 65)⟩,⟨Z1138,Z4755,Z1138,Z1138⟩,⟨Z1860,Z5598,Z1860,Z1860⟩,⟨Z2754,Z6815,Z2754,Z2754⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z3998,(R Z7710 u104 104),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1327,Z4855,Z1327,Z1327⟩,⟨(R u106 Z2171 106),Z5809,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2895 49),Z6987,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4280,(R Z7804 u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5147,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2325 109),(R Z6232 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7149 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7490,(R u65 Z62 65)⟩,⟨(R u24 Z995 24),Z4535,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),Z6668,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z282,Z3800,Z7583,Z282⟩,⟨Z1187,Z4790,Z1187,Z1187⟩,⟨Z1942,Z5654,Z1942,Z1942⟩,⟨Z2783,Z6845,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),Z4034,(R Z7737 u99 99),(R u65 Z440 65)⟩,⟨Z1352,Z4892,Z1352,Z1352⟩,⟨Z2189,Z5988,Z2189,Z2189⟩,⟨(R u106 Z2989 106),(R Z7014 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4330,Z7840,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1484 93),Z5186,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6380,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3207,Z7208,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,Z7517,(R u1 Z99 1)⟩,⟨Z1018,Z4572,Z1018,Z1018⟩,⟨(R u106 Z1758 106),Z5510,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2651,Z6726,Z2651,Z2651⟩⟩,⟨⟨Z298,Z3854,(R Z7606 u104 104),Z298⟩,⟨(R u24 Z1209 24),Z4812,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z1976 u104 104),Z5701,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2819 103),(R (R Z6862 u64 64) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4138,Z7756,(R Z506 u76 76)⟩,⟨Z1384,Z5091,Z1384,Z1384⟩,⟨(R (R Z2237 u99 99) u111 111),Z6064,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3015,(R Z7087 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4374,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),Z5352,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2491 49),(R Z6448 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3263 u111 111),(R Z7248 u99 99),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z173,Z3654,(R Z7533 u99 99),Z173⟩,⟨(R u29 Z1044 29),Z4687,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,Z5541,Z1826,Z1826⟩,⟨(R u113 Z2708 113),Z6795,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3882,Z7691,(R u103 (R u79 Z341 79) 103)⟩,⟨(R u24 Z1226 24),Z4833,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R Z2053 u39 39),Z5742,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u24 Z2847 24),Z6911,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4174,(R Z7780 u99 99),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1412,Z5118,Z1412,Z1412⟩,⟨(R u106 Z2279 106),Z6156,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u60 Z3055 60),Z7126,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z926,Z4422,Z926,Z926⟩,⟨(R u29 Z1554 29),Z5388,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),Z6548,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,Z7281,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3333,(R Z7291 u64 64),(R u1 Z8 1)⟩,⟨Z933,Z4446,Z933,Z933⟩,⟨(R u29 Z1568 29),Z5414,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),(R Z6568 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z183,Z3677,(R (R Z7538 u64 64) u99 99),Z183⟩,⟨(R u93 Z1082 93),Z4703,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z5553,Z1831,Z1831⟩,⟨Z2731,Z6800,Z2731,Z2731⟩⟩,⟨⟨Z353,Z3977,(R Z7698 u99 99),Z353⟩,⟨(R u93 Z1281 93),Z4839,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2095 45),Z5752,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u24 Z2859 24),(R Z6924 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4187,(R (R Z7786 u64 64) u99 99),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u12 Z1419 12),Z5128,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2303 45),Z6184,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3066 60),Z7132,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,Z7356,(R u65 Z34 65)⟩,⟨Z983,Z4496,Z983,Z983⟩,⟨(R (R Z1653 u80 80) u88 88),Z5444,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z6624 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3759,Z7554,Z247⟩,⟨(R Z1143 u88 88),Z4762,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5606,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2768,Z6832,Z2768,Z2768⟩⟩,⟨⟨(R u24 Z372 24),Z4008,(R Z7722 u64 64),(R u24 Z372 24)⟩,⟨Z1335,Z4863,Z1335,Z1335⟩,⟨(R u106 Z2177 106),Z5856,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2934 113),Z6995,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z715,Z4300,(R Z7809 u104 104),Z715⟩,⟨(R (R Z1462 u76 76) u124 124),Z5156,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),Z6272,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,Z7160,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,Z7495,(R u65 Z67 65)⟩,⟨(R u24 Z1000 24),Z4547,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1733 u42 42),Z5472,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2605 113),(R Z6688 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z287,Z3816,Z7590,Z287⟩,⟨(R Z1196 u88 88),Z4798,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1956,Z5662,Z1956,Z1956⟩,⟨Z2791,(R Z6850 u99 99),Z2791,Z2791⟩⟩,⟨⟨Z459,Z4043,(R Z7742 u104 104),Z459⟩,⟨Z1357,Z4899,Z1357,Z1357⟩,⟨Z2209,Z6008,Z2209,Z2209⟩,⟨Z2999,Z7025,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4347,(R Z7852 u64 64),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1490 93),Z5316,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),(R Z6400 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3233 u64 64),Z7216,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R Z7522 u99 99),(R u1 Z104 1)⟩,⟨Z1029,Z4588,Z1029,Z1029⟩,⟨(R Z1788 u39 39),Z5522,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2667,(R Z6756 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R Z323 u39 39),Z3864,Z7616,(R Z323 u39 39)⟩,⟨(R u24 Z1214 24),Z4817,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R (R u103 (R Z2028 u99 99) 103) u104 104) u111 111),Z5713,(R (R (R u103 (R Z2028 u99 99) 103) u104 104) u111 111),(R (R (R u103 (R Z2028 u99 99) 103) u104 104) u111 111)⟩,⟨(R u103 Z2827 103),Z6871,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z554,Z4148,(R (R Z7769 u99 99) u104 104),Z554⟩,⟨Z1394,Z5098,Z1394,Z1394⟩,⟨(R u12 Z2249 12),Z6088,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3042,Z7092,Z3042,Z3042⟩⟩,⟨⟨Z883,Z4384,Z883,Z883⟩,⟨(R u93 Z1527 93),Z5364,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z6512,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3299,(R Z7259 u99 99),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z7313,(R u65 Z21 65)⟩,⟨Z953,Z4452,Z953,Z953⟩,⟨(R u93 Z1583 93),Z5422,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),(R Z6584 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,Z3696,(R Z7542 u104 104),Z190⟩,⟨(R u24 Z1099 24),Z4708,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1835,Z5576,Z1835,Z1835⟩,⟨Z2742,Z6807,Z2742,Z2742⟩⟩,⟨⟨(R u24 Z359 24),Z3986,(R Z7703 u99 99),(R u24 Z359 24)⟩,⟨(R u93 Z1293 93),Z4845,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z5781,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2871,(R Z6950 u99 99),Z2871,Z2871⟩⟩,⟨⟨(R u12 Z580 12),Z4262,(R Z7797 u104 104),(R u12 Z580 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5137,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2310 45),(R Z6204 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7139 u99 99),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R Z7368 u99 99),(R u1 Z38 1)⟩,⟨Z988,Z4513,Z988,Z988⟩,⟨(R (R Z1657 u80 80) u88 88),Z5452,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6640,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z267,Z3767,Z7559,Z267⟩,⟨Z1148,Z4767,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5621,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2774,(R Z6838 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4015,(R Z7729 u64 64),(R (R Z401 u80 80) u104 104)⟩,⟨Z1344,Z4870,Z1344,Z1344⟩,⟨(R u106 Z2182 106),Z5868,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z2947 60),(R Z7004 u99 99),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4312,(R Z7815 u104 104),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1468 29),Z5164,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6292 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3182 u64 64),Z7177,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,Z7499,(R u65 Z71 65)⟩,⟨Z1004,Z4552,Z1004,Z1004⟩,⟨(R Z1737 u42 42),Z5480,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2626 u99 99),Z6704,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z291,Z3823,(R (R Z7597 u99 99) u104 104),Z291⟩,⟨(R u24 Z1202 24),Z4802,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1968,Z5678,Z1968,Z1968⟩,⟨Z2809,(R (R Z6855 u64 64) u99 99),Z2809,Z2809⟩⟩,⟨⟨Z491,Z4048,(R Z7746 u104 104),Z491⟩,⟨Z1368,Z5078,Z1368,Z1368⟩,⟨Z2213,Z6024,Z2213,Z2213⟩,⟨(R u60 Z3004 60),Z7039,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4354,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1497 93),Z5323,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),(R Z6420 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3242,(R Z7240 u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,Z7526,(R u65 Z125 65)⟩,⟨(R Z1036 u88 88),Z4607,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1819,Z5531,Z1819,Z1819⟩,⟨(R Z2676 u124 124),Z6768,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z3874,(R Z7622 u64 64),(R u103 Z330 103)⟩,⟨(R u24 Z1218 24),Z4824,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2044,Z5720,Z2044,Z2044⟩,⟨(R u103 Z2833 103),Z6876,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z558,Z4155,(R (R Z7773 u99 99) u104 104),Z558⟩,⟨Z1402,Z5105,Z1402,Z1402⟩,⟨(R u60 Z2259 60),Z6116,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3046 u124 124),Z7105,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z907,Z4403,Z907,Z907⟩,⟨(R u93 Z1531 93),Z5373,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z6528,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3306,(R Z7266 u104 104),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R Z7324 u104 104),(R u65 Z25 65)⟩,⟨Z959,Z4466,Z959,Z959⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5430,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2532 49),(R (R Z6600 u64 64) u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3721,Z7546,Z194⟩,⟨Z1114,Z4752,Z1114,Z1114⟩,⟨Z1840,Z5587,Z1840,Z1840⟩,⟨Z2748,Z6811,Z2748,Z2748⟩⟩,⟨⟨(R u24 Z363 24),Z3994,(R Z7707 u104 104),(R u24 Z363 24)⟩,⟨Z1321,Z4850,Z1321,Z1321⟩,⟨(R u106 Z2165 106),Z5803,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6963 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z585 12),Z4276,(R Z7801 u104 104),(R u12 Z585 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5143,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2316 109),Z6220,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7145 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R Z7375 u104 104),(R u1 Z43 1)⟩,⟨Z992,Z4530,Z992,Z992⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5459,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z6656,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z276,Z3794,Z7578,Z276⟩,⟨Z1161,Z4787,Z1161,Z1161⟩,⟨Z1936,Z5645,Z1936,Z1936⟩,⟨Z2780,Z6842,Z2780,Z2780⟩⟩,⟨⟨Z406,Z4030,(R Z7734 u99 99),Z406⟩,⟨Z1348,Z4875,Z1348,Z1348⟩,⟨(R u106 Z2186 106),Z5968,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u106 Z2978 106),(R Z7011 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u79 Z767 79),Z4326,(R Z7832 u64 64),(R u79 Z767 79)⟩,⟨(R u29 Z1477 29),Z5182,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6368 u99 99),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3199,Z7204,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R Z7514 u104 104),(R u1 Z90 1)⟩,⟨(R u24 Z1008 24),Z4566,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1754,Z5502,Z1754,Z1754⟩,⟨(R u60 Z2645 60),(R Z6722 u99 99),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z295,Z3830,(R Z7602 u99 99),Z295⟩,⟨(R u24 Z1206 24),Z4808,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z1972 u104 104),Z5697,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2816 103),(R Z6859 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u106 Z503 106),Z4134,Z7750,(R u106 Z503 106)⟩,⟨Z1381,Z5088,Z1381,Z1381⟩,⟨Z2219,Z6048,Z2219,Z2219⟩,⟨(R u60 Z3008 60),Z7084,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4367,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),Z5335,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6436,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3259,Z7244,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3645,(R Z7530 u64 64),(R u12 Z159 12)⟩,⟨(R Z1040 u88 88),Z4619,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1823,Z5537,Z1823,Z1823⟩,⟨Z2681,Z6774,Z2681,Z2681⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3878,(R Z7688 u99 99),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u24 Z1222 24),Z4828,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2048,Z5738,Z2048,Z2048⟩,⟨Z2843,(R Z6893 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z568 12),Z4170,(R Z7777 u99 99),(R u12 Z568 12)⟩,⟨Z1409,Z5114,Z1409,Z1409⟩,⟨(R u106 Z2269 106),(R Z6136 u99 99),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3050 u124 124),Z7121,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z922,Z4418,Z922,Z922⟩,⟨(R u93 Z1535 93),Z5381,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),Z6541,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3313 u124 124),(R Z7270 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3385,Z7351,(R u65 Z29 65)⟩,⟨Z969,Z4479,Z969,Z969⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5438,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u113 Z2552 113),(R Z6608 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,Z7550,(R u65 Z227 65)⟩,⟨Z1139,Z4756,Z1139,Z1139⟩,⟨Z1864,Z5599,Z1864,Z1864⟩,⟨Z2757,(R Z6817 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z368 16),Z4000,(R (R Z7711 u64 64) u104 104),(R u16 Z368 16)⟩,⟨Z1328,Z4857,Z1328,Z1328⟩,⟨(R u106 Z2173 106),Z5813,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2921 113),(R Z6991 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4292,(R Z7805 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1440,Z5151,Z1440,Z1440⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6244,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7150 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z7491,(R u65 Z63 65)⟩,⟨(R u24 Z996 24),Z4536,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6672 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z283,Z3803,Z7585,Z283⟩,⟨Z1190,Z4793,Z1190,Z1190⟩,⟨Z1943,Z5657,Z1943,Z1943⟩,⟨Z2784,Z6846,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z441 65),Z4035,(R Z7738 u99 99),(R u65 Z441 65)⟩,⟨Z1353,Z4893,Z1353,Z1353⟩,⟨Z2197,Z5992,Z2197,Z2197⟩,⟨Z2990,(R (R Z7015 u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4331,(R Z7841 u64 64),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1485 93),Z5189,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z6384,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3208,Z7209,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z7518,(R u1 Z100 1)⟩,⟨Z1019,Z4575,Z1019,Z1019⟩,⟨Z1761,Z5511,Z1761,Z1761⟩,⟨Z2660,(R Z6747 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z299,Z3858,(R Z7607 u104 104),Z299⟩,⟨(R u24 Z1210 24),Z4813,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2019 103),Z5704,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2820,Z6863,Z2820,Z2820⟩⟩,⟨⟨Z512,Z4142,Z7757,Z512⟩,⟨Z1385,Z5092,Z1385,Z1385⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z6068 u99 99),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3018,Z7088,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4376,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),Z5357,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),Z6496,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3292,(R Z7249 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z174,Z3656,(R Z7534 u99 99),Z174⟩,⟨(R u29 Z1057 29),Z4691,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1827,Z5545,Z1827,Z1827⟩,⟨(R u113 Z2713 113),Z6796,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3883,Z7692,(R u103 Z342 103)⟩,⟨(R u24 Z1227 24),Z4834,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R Z2054 u39 39),Z5743,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u24 Z2850 24),Z6912,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4175,(R (R Z7781 u64 64) u99 99),(R u16 (R u12 Z572 12) 16)⟩,⟨Z1413,Z5122,Z1413,Z1413⟩,⟨(R (R Z2293 u76 76) u124 124),Z6164,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3056 60),(R Z7127 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z927,Z4426,Z927,Z927⟩,⟨(R u29 Z1555 29),Z5389,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2520 113),Z6552,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3318,Z7284,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z7309,(R u1 Z18 1)⟩,⟨Z934,Z4447,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5417,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R (R Z6572 u99 99) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z186,Z3689,(R Z7539 u104 104),Z186⟩,⟨(R u93 Z1083 93),Z4704,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,Z5555,Z1832,Z1832⟩,⟨Z2734,Z6801,Z2734,Z2734⟩⟩,⟨⟨(R u24 Z356 24),Z3978,(R Z7699 u99 99),(R u24 Z356 24)⟩,⟨(R u93 Z1286 93),Z4840,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5757,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2861 u64 64),Z6930,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4188,(R Z7788 u99 99),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u60 Z1420 60),Z5132,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2305 45),Z6192,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3067 60),Z7133,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z35,Z3451,Z7357,Z35⟩,⟨Z984,Z4498,Z984,Z984⟩,⟨(R Z1654 u88 88),Z5445,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2557 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z3762,Z7555,Z261⟩,⟨(R Z1144 u88 88),Z4763,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1879 45),Z5607,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2771,Z6833,Z2771,Z2771⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4011,Z7724,(R u24 (R u16 Z373 16) 24)⟩,⟨Z1336,Z4864,Z1336,Z1336⟩,⟨(R u106 Z2178 106),Z5859,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2939 113),Z6998,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z716,Z4306,(R Z7810 u104 104),Z716⟩,⟨(R (R Z1463 u76 76) u124 124),Z5160,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2337 45),Z6280,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),Z7161,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,Z7496,(R u65 Z68 65)⟩,⟨(R u24 Z1001 24),Z4548,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1734 u42 42),Z5475,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2612 113),Z6692,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z288,Z3817,Z7591,Z288⟩,⟨(R Z1197 u88 88),Z4799,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,Z5667,Z1957,Z1957⟩,⟨Z2796,(R Z6851 u99 99),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z471 12),Z4044,(R Z7743 u104 104),(R u12 Z471 12)⟩,⟨Z1358,Z4900,Z1358,Z1358⟩,⟨Z2210,Z6012,Z2210,Z2210⟩,⟨(R u60 Z3000 60),Z7029,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u16 Z791 16),Z4350,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1492 93),Z5317,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6408,Z2435,Z2435⟩,⟨(R Z3234 u64 64),(R Z7218 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R Z7523 u104 104),(R u65 Z115 65)⟩,⟨Z1030,Z4599,Z1030,Z1030⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨Z2670,Z6757,Z2670,Z2670⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3866,(R Z7617 u64 64),(R (R Z324 u15 15) u39 39)⟩,⟨(R u24 Z1215 24),Z4820,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2041,Z5715,Z2041,Z2041⟩,⟨Z2828,Z6872,Z2828,Z2828⟩⟩,⟨⟨(R u79 Z555 79),Z4150,(R (R Z7770 u99 99) u104 104),(R u79 Z555 79)⟩,⟨Z1395,Z5100,Z1395,Z1395⟩,⟨(R u60 Z2250 60),Z6092,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3043,Z7093,Z3043,Z3043⟩⟩,⟨⟨Z894,Z4388,Z894,Z894⟩,⟨(R u93 Z1528 93),Z5368,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),Z6516,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3300,(R Z7260 u99 99),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z7314,(R u65 Z22 65)⟩,⟨Z954,Z4454,Z954,Z954⟩,⟨(R u93 Z1590 93),Z5426,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R Z6588 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3716,(R Z7543 u104 104),(R Z191 u76 76)⟩,⟨(R u24 Z1107 24),Z4714,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1836,Z5577,Z1836,Z1836⟩,⟨Z2743,Z6808,Z2743,Z2743⟩⟩,⟨⟨Z360,Z3990,(R (R Z7704 u64 64) u99 99),Z360⟩,⟨Z1304,Z4847,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5782,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,(R Z6951 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4266,(R Z7798 u104 104),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u12 Z1425 12),Z5138,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2312 45),Z6208,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7140 u99 99),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R Z7371 u104 104),(R u1 Z39 1)⟩,⟨Z989,Z4515,Z989,Z989⟩,⟨(R (R Z1658 u80 80) u88 88),Z5454,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),Z6644,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z270,Z3769,Z7564,Z270⟩,⟨(R u24 Z1154 24),Z4784,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5623,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2775,(R Z6839 u99 99),Z2775,Z2775⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4016,(R Z7731 u64 64),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1345,Z4871,Z1345,Z1345⟩,⟨(R u106 Z2183 106),Z5871,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z2957 60),(R Z7007 u99 99),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4314,Z7821,(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1471 29),Z5178,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2357 109),Z6352,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3183,(R Z7180 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z87,Z3564,(R Z7500 u64 64),Z87⟩,⟨Z1005,Z4553,Z1005,Z1005⟩,⟨(R u106 Z1749 106),Z5494,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2628,(R Z6708 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z292,Z3825,(R Z7598 u99 99),Z292⟩,⟨(R u24 Z1203 24),Z4803,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1969,Z5679,Z1969,Z1969⟩,⟨(R Z2810 u39 39),(R Z6856 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u106 Z492 106),Z4126,(R (R Z7747 u64 64) u104 104),(R u106 Z492 106)⟩,⟨Z1369,Z5082,Z1369,Z1369⟩,⟨Z2214,(R Z6028 u64 64),Z2214,Z2214⟩,⟨(R u60 Z3005 60),(R Z7044 u99 99),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4355,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5328,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2473,Z6424,Z2473,Z2473⟩,⟨Z3246,Z7241,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z7527,(R u65 Z126 65)⟩,⟨(R Z1037 u88 88),Z4608,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1820,Z5532,Z1820,Z1820⟩,⟨(R Z2678 u124 124),Z6769,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,Z7625,(R u79 Z331 79)⟩,⟨(R u24 Z1219 24),Z4825,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2045,Z5721,Z2045,Z2045⟩,⟨Z2835,(R Z6877 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R Z562 u76 76),Z4156,(R (R Z7774 u99 99) u104 104),(R Z562 u76 76)⟩,⟨Z1406,Z5109,Z1406,Z1406⟩,⟨(R u12 Z2260 12),Z6120,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3047 u124 124),(R Z7106 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z908,Z4404,Z908,Z908⟩,⟨(R u93 Z1532 93),Z5376,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),(R Z6532 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3310,(R Z7267 u104 104),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R Z7331 u64 64),(R u65 Z26 65)⟩,⟨Z960,Z4470,Z960,Z960⟩,⟨(R u93 Z1594 93),Z5432,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R Z6604 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3722,Z7547,(R u1 Z195 1)⟩,⟨Z1128,Z4753,Z1128,Z1128⟩,⟨Z1858,Z5588,Z1858,Z1858⟩,⟨Z2749,Z6812,Z2749,Z2749⟩⟩,⟨⟨(R u24 Z365 24),Z3995,(R Z7708 u104 104),(R u24 Z365 24)⟩,⟨Z1322,Z4853,Z1322,Z1322⟩,⟨(R u106 Z2166 106),Z5806,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6982,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z589 12),Z4277,(R (R Z7802 u64 64) u104 104),(R u12 Z589 12)⟩,⟨(R u12 Z1430 12),Z5144,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7146 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7386,(R u1 Z44 1)⟩,⟨Z993,Z4531,Z993,Z993⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5460,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z6660,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z277,Z3795,(R Z7580 u104 104),Z277⟩,⟨Z1167,Z4788,Z1167,Z1167⟩,⟨Z1937,Z5648,Z1937,Z1937⟩,⟨Z2781,Z6843,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z408 1),Z4031,(R Z7735 u99 99),(R u1 Z408 1)⟩,⟨Z1349,Z4889,Z1349,Z1349⟩,⟨(R u106 Z2187 106),Z5976,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2979,(R Z7012 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4327,Z7833,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1478 29),Z5183,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6372 u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3205,(R Z7206 u99 99),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z7515,(R u1 Z91 1)⟩,⟨Z1009,Z4567,Z1009,Z1009⟩,⟨(R u106 Z1755 106),Z5505,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u60 Z2646 60),(R Z6723 u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z296,Z3842,(R Z7603 u99 99),Z296⟩,⟨(R u24 Z1207 24),Z4809,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z1974 u104 104),Z5698,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2817,(R Z6860 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u106 Z504 106),Z4135,(R Z7753 u64 64),(R u106 Z504 106)⟩,⟨Z1382,Z5089,Z1382,Z1382⟩,⟨Z2225,Z6052,Z2225,Z2225⟩,⟨(R u60 Z3009 60),Z7085,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4368,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5341,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6440,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨(R Z3260 u111 111),Z7245,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3649,(R (R Z7531 u99 99) u104 104),(R u12 Z161 12)⟩,⟨(R Z1041 u88 88),Z4676,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1824,Z5538,Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z6777,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3880,(R Z7689 u104 104),(R u103 Z336 103)⟩,⟨(R u24 Z1223 24),Z4829,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2049,Z5739,Z2049,Z2049⟩,⟨(R u24 Z2844 24),Z6907,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u12 Z569 12),Z4171,(R Z7778 u99 99),(R u12 Z569 12)⟩,⟨Z1410,Z5116,Z1410,Z1410⟩,⟨(R u106 Z2270 106),(R Z6140 u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3051,Z7122,Z3051,Z3051⟩⟩,⟨⟨Z923,Z4419,Z923,Z923⟩,⟨(R u93 Z1536 93),Z5384,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2517 113),Z6543,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3315 u124 124),Z7273,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3390,(R Z7353 u99 99),(R u65 Z30 65)⟩,⟨Z970,Z4492,Z970,Z970⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5439,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2553 113),(R Z6612 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R Z7551 u64 64),(R u65 Z232 65)⟩,⟨Z1140,Z4757,Z1140,Z1140⟩,⟨(R (R Z1865 u99 99) u104 104),Z5602,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2762,Z6829,Z2762,Z2762⟩⟩,⟨⟨(R u24 Z369 24),Z4002,Z7712,(R u24 Z369 24)⟩,⟨Z1329,Z4858,Z1329,Z1329⟩,⟨(R u106 Z2174 106),Z5816,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2927 113),(R Z6992 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4294,(R Z7806 u104 104),Z671⟩,⟨Z1441,Z5152,Z1441,Z1441⟩,⟨Z2329,Z6252,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7151 u64 64) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R Z7492 u99 99),(R u65 Z64 65)⟩,⟨Z997,Z4538,Z997,Z997⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z6676,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z284,Z3806,(R Z7587 u64 64),Z284⟩,⟨Z1192,Z4794,Z1192,Z1192⟩,⟨Z1945,Z5658,Z1945,Z1945⟩,⟨Z2785,(R Z6847 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),Z4036,(R Z7739 u99 99),(R u65 Z446 65)⟩,⟨Z1354,Z4894,Z1354,Z1354⟩,⟨Z2198,(R Z5996 u99 99),Z2198,Z2198⟩,⟨(R u106 Z2991 106),Z7017,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4334,(R Z7842 u64 64),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1486 93),Z5192,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z6388,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3209,Z7210,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,Z7519,(R u1 Z101 1)⟩,⟨Z1023,Z4583,Z1023,Z1023⟩,⟨Z1773,Z5516,Z1773,Z1773⟩,⟨Z2661,Z6753,Z2661,Z2661⟩⟩,⟨⟨Z300,Z3859,(R Z7609 u104 104),Z300⟩,⟨(R u24 Z1211 24),Z4814,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R (R (R u103 (R Z2024 u99 99) 103) u104 104) u111 111),Z5708,(R (R (R u103 (R Z2024 u99 99) 103) u104 104) u111 111),(R (R (R u103 (R Z2024 u99 99) 103) u104 104) u111 111)⟩,⟨(R u103 Z2821 103),Z6864,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z522 12),Z4143,Z7760,(R u12 Z522 12)⟩,⟨Z1388,Z5093,Z1388,Z1388⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z6072 u104 104),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3037,Z7089,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4378,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z5358,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),(R Z6500 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3293,Z7251,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z177,Z3671,(R Z7535 u99 99),Z177⟩,⟨(R u93 Z1070 93),Z4694,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z5546,Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R Z6797 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3884,Z7694,(R u79 Z343 79)⟩,⟨Z1254,Z4836,Z1254,Z1254⟩,⟨(R Z2055 u39 39),Z5745,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2852,Z6914,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z573 12),Z4182,(R Z7782 u99 99),(R u12 Z573 12)⟩,⟨Z1414,Z5123,Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R Z6168 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3060 60),(R Z7128 u99 99),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z930,Z4427,Z930,Z930⟩,⟨(R u29 Z1557 29),Z5404,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),Z6556,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3322,Z7285,Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36128 ok36128)
