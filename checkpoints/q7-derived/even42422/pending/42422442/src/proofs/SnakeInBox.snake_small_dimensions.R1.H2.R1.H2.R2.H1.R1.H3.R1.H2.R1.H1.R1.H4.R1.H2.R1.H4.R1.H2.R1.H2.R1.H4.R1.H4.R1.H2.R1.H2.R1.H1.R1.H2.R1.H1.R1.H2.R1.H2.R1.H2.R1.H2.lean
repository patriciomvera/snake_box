import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s30689 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309863) (lf 1153030368606601272) (lf 155653)) (node (lf 532511) (lf 16912769148) (lf 532511) (lf 532511)) (node (lf 1630279) (lf 12214452278) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942032) (lf 7674521149379438624776) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13490004103) (lf 3490139) (lf 8707908146763358076998) (lf 13490004103)) (node (lf 11068532865973856010252) (lf 86871887822876) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947140) (lf 138552827412566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 9076897037348888281096) (lf 1908841) (lf 1908841))) (node (node (lf 14161436819) (lf 864780749122306076) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 810734799580200990) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 1130531059885998102) (lf 16309199059) (lf 16309199059)) (node (lf 16175194321) (lf 7305793436785970806798) (lf 16175194321) (lf 16175194321))) (node (node (lf 7896026205551489900678) (lf 1135006070465912884) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389140541) (lf 117659287601196) (lf 8389140541) (lf 8389140541)) (node (lf 6510288921) (lf 1062963871671484496) (lf 6510288921) (lf 6510288921)) (node (lf 2072827) (lf 1153030366324899862) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3424567) (lf 9003074058645175894072) (lf 1597587)) (node (lf 1466531) (lf 8855148807692109463576) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 9298113881832055013440) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 9002758780282980319240) (lf 1990887) (lf 1990887))) (node (node (lf 3020136461) (lf 3244399) (lf 140751447720016) (lf 3020136461)) (node (lf 11745419407) (lf 7527136358968959959068) (lf 11745419407) (lf 11745419407)) (node (lf 121509793800333) (lf 936833943771676680) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 9076536751577721241612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 774706001822973982) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 7822284265248361283614) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400518164) (lf 1130538757407031332) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880243) (lf 1153035863346249742) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846101) (lf 12885450816) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564735) (lf 112161863598126) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1062977065811017832) (lf 2056413) (lf 2056413)) (node (lf 141304224686273) (lf 7674593222366639472676) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 8560226106682844512324) (lf 10000375941)) (node (lf 12282290311) (lf 7527136356769936703512) (lf 12282290311) (lf 12282290311)) (node (lf 48933703852041) (lf 138551887888456) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564517) (lf 8707745983091911983112) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3391869) (lf 140753058463832) (lf 1171471)) (node (lf 131954281660588) (lf 7896161312436369653788) (lf 131954281660588) (lf 131954281660588)) (node (lf 100949364644900102929465358) (lf 1130504670935449612) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 8560226075896518934540) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822230220957885309060) (lf 1080971123556745246) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 7896161313535881281566) (lf 12953526453) (lf 12953526453)) (node (lf 65426915254295) (lf 1062950677531951160) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705544077493) (lf 1153056754067488782) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 237595) (lf 954875276826345539) (lf 237595) (lf 237595)) (node (lf 141300197744825) (lf 100067638165556) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321693) (lf 140754334629998) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 9076734923155465437220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 9076861041537218084932) (lf 9597689991)) (node (lf 15637880969) (lf 117657945423896) (lf 15637880969) (lf 15637880969)) (node (lf 936859236700815496) (lf 1080981565829988430) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047274535) (lf 9002947931467330224136) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435940877) (lf 900803493190197272) (lf 9003083094431732973676) (lf 5435940877)) (node (lf 93091568025198314593337364) (lf 8264916051025648255006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 1062934733740933134) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 7674521152677973508110) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985504407) (lf 11543273516) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548443) (lf 8855247897879028072492) (lf 1548443) (lf 1548443)) (node (lf 1108007568553853078) (lf 1130517868967493702) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1112522164304265398) (lf 9076861015148939018260) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302559) (lf 1008922871206674499) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 116560312827956) (lf 55531042054213) (lf 55531042054213)) (node (lf 16980353181) (lf 6789041405042750504968) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 8560226090190170095654) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3440941) (lf 9002947957855609290808) (lf 1106053)) (node (lf 6509797401) (lf 7084252369413516525592) (lf 6509797401) (lf 6509797401)) (node (lf 98530627489893313900199942) (lf 131953610063926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140752589668560) (lf 9076473698983914684424) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13490135177) (lf 3473761) (lf 8781713137456840015942) (lf 13490135177)) (node (lf 15906218149) (lf 94568469331996) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939107644646129676) (lf 138554572243056) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404873) (lf 639588118806249484) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46731190542357) (lf 918820090991370268) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 8855247890182446678046) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 1130494776941264932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347153) (lf 8781532962685419290638) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13745439023113) (lf 1135007169977540662) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 131952938975276) (lf 8389107757) (lf 8389107757)) (node (lf 761931) (lf 127550328864795) (lf 761931) (lf 761931)) (node (lf 14020088513050675347548) (lf 9076734915458884042774) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 9076897063737167347768) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 7379472332187444281368) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874311) (lf 123158187999296) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 7305739390291907379208) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136196747268) (lf 3408241) (lf 9076843033735778336848) (lf 81000834017453136196747268)) (node (lf 131403384938639) (lf 9298023790048298139676) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 1044920334828765192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930605) (lf 828739303156154380) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516071190661) (lf 864780749256523806) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655833) (lf 105563719991326) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206597) (lf 1130512369261789222) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679221) (lf 1107963581578280974) (lf 7852679221) (lf 7852679221))) (node (node (lf 48932092846089) (lf 109956397858883) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228309039) (lf 11677581358) (lf 4228309039) (lf 4228309039)) (node (lf 2056415) (lf 1130538761970434152) (lf 2056415) (lf 2056415)) (node (lf 141304157569216) (lf 882795692824231972) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 9076734940747651481668) (lf 13221666949)) (node (lf 11208532105) (lf 9298023787849274884120) (lf 11208532105) (lf 11208532105)) (node (lf 99135164195684672269221896) (lf 7896161338824648720460) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 1153029265873731592) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863667727) (lf 3506557) (lf 140753326932056) (lf 43433863667727)) (node (lf 12148170899) (lf 9298167905236374257692) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 1130531059214909452) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 1044912086343942156) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47830836387863) (lf 10603749406) (lf 47830836387863) (lf 47830836387863)) (node (lf 864792845495992472) (lf 116558836432926) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 103367511432038939215151126) (lf 1130538758749208632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1103514964915290292) (lf 9002839851673342902292) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269907) (lf 1135019264605519939) (lf 1269907) (lf 1269907)) (node (lf 17248559289) (lf 8265006135112823734324) (lf 17248559289) (lf 17248559289)) (node (lf 8389369933) (lf 140754334679156) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 9076861023945032040484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 936857580050448454) (lf 10134610055)) (node (lf 11745468587) (lf 138548666662936) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 15033172046) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 1062924286098604040) (lf 7986798631) (lf 7986798631))) (node (node (lf 106505) (lf 963853888912908312) (lf 1153056760375722092) (lf 106505)) (node (lf 103916265447573) (lf 7084333437505344225310) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 140747018821646) (lf 123709085556937) (lf 123709085556937)) (node (lf 131407344877742) (lf 8781388847497343172622) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 11678277678) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564827) (lf 100067101294636) (lf 1564827) (lf 1564827)) (node (lf 5973401685) (lf 1130531063107223622) (lf 5973401685) (lf 5973401685)) (node (lf 7986913369) (lf 1153011674626949142) (lf 7986913369) (lf 7986913369))) (node (node (lf 122606218043535) (lf 14227767363) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926681115943859833552900) (lf 123157382692916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510338079) (lf 8707502788712033533960) (lf 6510338079) (lf 6510338079)) (node (lf 3473695) (lf 9076861025044543668262) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 1071957873766629432) (lf 1597573)) (node (lf 532505) (lf 9297861658262689251352) (lf 532505) (lf 532505)) (node (lf 118210990497927) (lf 918839882334961728) (lf 118210990497927) (lf 118210990497927)) (node (lf 843843) (lf 7674584199774221926408) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3195235) (lf 1153052359779008582) (lf 9597722763)) (node (lf 1433647) (lf 8264952078723155656732) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 1130484879457419272) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145161) (lf 8707529812508821061644) (lf 16175145161) (lf 16175145161))) (node (node (lf 83418980840616371656237074) (lf 1080971123422527516) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135801968320663) (lf 7822239229252087496734) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 1130512369127571492) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952553) (lf 8560181040999756775438) (lf 17248952553) (lf 17248952553))) (node (node (lf 5972893719) (lf 105564055650368) (lf 5972893719) (lf 5972893719)) (node (lf 12953559197) (lf 8264961095818015064110) (lf 12953559197) (lf 12953559197)) (node (lf 1007711) (lf 129752774836312) (lf 1007711) (lf 1007711)) (node (lf 114852565098911132447113276) (lf 1107967979624792086) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 891820484265033796) (lf 4630618117)) (node (lf 15369412773) (lf 6715425574329711493144) (lf 15369412773) (lf 15369412773)) (node (lf 57729259986953) (lf 1080973869248528456) (lf 57729259986953) (lf 57729259986953)) (node (lf 8929278100447367282850) (lf 8781478916191355863048) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049477) (lf 3252619) (lf 9076870055333542608976) (lf 95118293049477)) (node (lf 16174669997) (lf 7822338307344378200092) (lf 16174669997) (lf 16174669997)) (node (lf 61028331806791) (lf 1098963530357309448) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016824868412175078228012) (lf 882782498684698636) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108525670533) (lf 918823944785068062) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543129) (lf 8855355976573503766558) (lf 4362543129) (lf 4362543129)) (node (lf 990909030104334484) (lf 1130537658029604902) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852564533) (lf 1153049057485979662) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094446217) (lf 1135017068199903304) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 9298167915131978907694) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 1099008061853302892) (lf 1728667) (lf 1728667)) (node (lf 1157563658807279808) (lf 891802892078989348) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1543577607) (lf 3457353) (lf 1071964470836396100) (lf 1543577607)) (node (lf 15637733513) (lf 918817892102406168) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035271) (lf 8855446073854818779212) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 8707754990291166740488) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 702645109250031640) (lf 140753863868504) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 138548935098396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192783) (lf 1130493675953225742) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007367613317292) (lf 1107962482066653196) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84022336846697872777953286) (lf 864785690951942188) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516147) (lf 123155906297886) (lf 516147) (lf 516147)) (node (lf 135804653068487) (lf 1130517868833275972) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986896983) (lf 891794095985967124) (lf 7986896983) (lf 7986896983))) (node (node (lf 85837127663780156267462668) (lf 116553870327875) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 8265042163909842763828) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 7305541231908302716936) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 828753596807315494) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 9076734941847163109446) (lf 13355901063)) (node (lf 15771984011) (lf 7084261378811794538524) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 117661971955796) (lf 15772246155) (lf 15772246155)) (node (lf 15638257863) (lf 140746615881736) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023080049508360) (lf 10939990040) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 6936804533563976614036) (lf 7895990176750040891422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 137998642118676) (lf 123159329734856) (lf 123159329734856)) (node (lf 1657386792662171728) (lf 7231952417295469838350) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 100615985488007) (lf 864790095440904244) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 8265042159511796252716) (lf 2056371) (lf 2056371)) (node (lf 48934106505241) (lf 1130537660177088582) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986683961) (lf 8781478923887937257494) (lf 7986683961) (lf 7986683961))) (node (node (lf 999903581552459918) (lf 1135030259721961539) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111478853765) (lf 8265006136212335362102) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321431) (lf 1152999579059339272) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 7674728341350577111096) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 8781695115361749106744) (lf 1597575)) (node (lf 319523) (lf 7084261376612771282968) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 1135012667535769664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 7231871349203642138632) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3309929) (lf 1062963868517204048) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 7896026204447548293148) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724033677) (lf 882790748243132424) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 8707538819708075819020) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190675) (lf 10940022812) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 100066161770526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 1130531060825522212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 8707800029585975410702) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825410069) (lf 1080969471201927232) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 105564793733166) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608356753915930) (lf 135247849783323) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345000124) (lf 9076861016248450646038) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9002902928456405270596) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 98966247473176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 117661166649416) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 7305793433487435923464) (lf 7047258149) (lf 7047258149))) (node (node (lf 918820095354028164) (lf 3539321) (lf 1062977062656868440) (lf 918820095354028164)) (node (lf 1581229) (lf 112160655638556) (lf 1581229) (lf 1581229)) (node (lf 52232104501263) (lf 140754333794312) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104396091621) (lf 8560181039900245147660) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822122132367603810436) (lf 86866653634590) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107974297) (lf 1008893184392675358) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269653250196) (lf 1130512370469748792) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664576181) (lf 9076870019049658892302) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 828746454143238280) (lf 13422362691) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819226783) (lf 7084369478396991160372) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 1130538762238869612) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 8560226089090658467876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 8707908145663846449220) (lf 4764852231)) (node (lf 12416491657) (lf 1080947480969461784) (lf 12416491657) (lf 12416491657)) (node (lf 114912455598217) (lf 138552156323916) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 936823495189987336) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95668115988614) (lf 783715955561054232) (lf 1153051262549065832) (lf 95668115988614)) (node (lf 64324987412501) (lf 7527046288075924013086) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 1130512367651176462) (lf 5436448841) (lf 5436448841)) (node (lf 62129856700463) (lf 1153051256375050252) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87421443301523) (lf 1080971124496269356) (lf 87421443301523) (lf 87421443301523)) (node (lf 94905178124558540946620442) (lf 95669054717996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553951430) (lf 1130531062973005892) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805189939383) (lf 1044916484390453268) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 990878240020267148) (lf 138546787237955) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 112162266251316) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 8781280757807751200776) (lf 16980353237) (lf 16980353237)) (node (lf 3277077) (lf 891803991590617126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4899151881) (lf 3359067) (lf 1071965570348023878) (lf 4899151881)) (node (lf 59926403964965) (lf 7895918118056491204636) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 138552693194836) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 9076861008551869251592) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 878288799225069596) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 95668115193886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898653896) (lf 1130538756333289492) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363561) (lf 8781478919489890746382) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6715326495144419672198) (lf 954862087988478004) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150015983770) (lf 8265060173910305767468) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 5973385289) (lf 114359611883600) (lf 5973385289) (lf 5973385289)) (node (lf 7047159865) (lf 1153029266813255702) (lf 7047159865) (lf 7047159865))) (node (node (lf 6509813789) (lf 1135039060579942512) (lf 6509813789) (lf 6509813789)) (node (lf 7822338331541218279556) (lf 8265042165009354391606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510288977) (lf 9002677715489687502856) (lf 6510288977) (lf 6510288977)) (node (lf 3162407) (lf 1153029269094957112) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 936849883469054008) (lf 155655)) (node (lf 794655) (lf 16912449603) (lf 794655) (lf 794655)) (node (lf 47834058006599) (lf 116560447045686) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709958095056) (lf 675614716802023432) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10268778629) (lf 3318163) (lf 8781695123058330501190) (lf 10268778629)) (node (lf 11611234445) (lf 6641602571436743295004) (lf 11611234445) (lf 11611234445)) (node (lf 100344237589254090412032012) (lf 9298240000213807661152) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161895) (lf 1153055654153191432) (lf 7584161895) (lf 7584161895))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 7822230222052832739358) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 1062934734277804054) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 7674728318260832927758) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7896026205551422750854) (lf 12080930868) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 8855446056262632734764) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 1071971067906097179) (lf 5973286937) (lf 5973286937)) (node (lf 2056435) (lf 936831191771381782) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 9076861034940148318264) (lf 7158066364012550996100)) (node (lf 1351717) (lf 9297870665461944008728) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 116561118134336) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 9076545756577952743432) (lf 1892547) (lf 1892547))) (node (node (lf 5167620109) (lf 3285391) (lf 8707908152260916215888) (lf 5167620109)) (node (lf 12819226767) (lf 7822284264148849655836) (lf 12819226767) (lf 12819226767)) (node (lf 130305886822541) (lf 1130517864806744072) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 9076545758776975998988) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 783715955963707422) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655861) (lf 8265006123018195828766) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 140754334023716) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 1044913185855569934) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825410057) (lf 13087801408) (lf 3825410057) (lf 3825410057)) (node (lf 4362592311) (lf 963865983540903982) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 1130533264412213352) (lf 1810587) (lf 1810587)) (node (lf 141304224555201) (lf 7674674287159932289060) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 8707800059272789360708) (lf 11074117765)) (node (lf 100617059360903) (lf 864774696573861912) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 954875276826361932) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 8781532959386884407304) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154370575) (lf 3416479) (lf 1071986461069115480) (lf 3154370575)) (node (lf 1466419) (lf 9298113862040845713436) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 1130512367516958732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590573) (lf 8707800028486463782924) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1237015) (lf 1134996726899245086) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 8265096195010743402526) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426780905495) (lf 1130533261190987832) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980628) (lf 675621313871790100) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 253979) (lf 1008918473160097859) (lf 253979) (lf 253979)) (node (lf 17248559295) (lf 7527136372163099492404) (lf 17248559295) (lf 17248559295)) (node (lf 6241820749) (lf 1108019656671526939) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 1153035864822644772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 1153051260133146692) (lf 10134560903)) (node (lf 1044936279761125512) (lf 8855446045267516456984) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044945627757707400) (lf 14362001486) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927751) (lf 9076734907762302648328) (lf 7449927751) (lf 7449927751))) (node (node (lf 122889) (lf 918823944382414872) (lf 9076870070726705397868) (lf 122889)) (node (lf 101716973740181) (lf 8855211861385427648542) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 1130533258372415502) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796782) (lf 1153003977508569102) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171548823) (lf 13087637548) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 108862053744710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805122822326) (lf 1153051256911921172) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 2080563215) (lf 1135023665269669972) (lf 2080563215) (lf 2080563215)) (node (lf 46734143692805) (lf 117659824472116) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826911) (lf 7231763262812585050120) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 1044926379995103270) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 9076734934150581715000) (lf 1138821)) (node (lf 532509) (lf 7895909108658213191704) (lf 532509) (lf 532509)) (node (lf 98531217785703672605851654) (lf 138550679928886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140752589652176) (lf 1153003977105915912) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 900803497552822404) (lf 3490145) (lf 9076861042636729712710) (lf 900803497552822404)) (node (lf 12684992653) (lf 95667980976156) (lf 12684992653) (lf 12684992653)) (node (lf 100344827939109294114897932) (lf 129752774959212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 8707502790911056789516) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801155093) (lf 85767142006812) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 9297969747952281223198) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 1130504672546062372) (lf 1744981) (lf 1744981)) (node (lf 17248952557) (lf 9002893891570336563214) (lf 17248952557) (lf 17248952557))) (node (node (lf 48929945346069) (lf 12214362166) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107741) (lf 138550008840236) (lf 8389107741) (lf 8389107741)) (node (lf 761883) (lf 127553751547992) (lf 761883) (lf 761883)) (node (lf 14020088513050675347516) (lf 1153035863883120662) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 1153055657374416952) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 8855211858086892765208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453641) (lf 131954281152576) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 7674674271766769500168) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049483) (lf 3457393) (lf 1153049061915164752) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 1130531058946473992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 8707691942095406694412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235077) (lf 864777994370547742) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542169) (lf 109961766567966) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510330671253) (lf 137999850078246) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415253) (lf 140747018534926) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 84122774184073) (lf 954873085252239432) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 8265096203806836424750) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 140754334580840) (lf 1826971) (lf 1826971)) (node (lf 141304157438144) (lf 8560172045895129923620) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 1153035866970128452) (lf 13221798021)) (node (lf 1515687) (lf 105563317338136) (lf 1515687) (lf 1515687)) (node (lf 114912455614661) (lf 9298113888429124780108) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 7674737322161552801800) (lf 15638241445) (lf 15638241445))) (node (node (lf 81605370723245044522893318) (lf 3539325) (lf 1108016358136594520) (lf 81605370723245044522893318)) (node (lf 16308936883) (lf 123155772080156) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 1062934733606715404) (lf 5436465229) (lf 5436465229)) (node (lf 8855504637150434525356) (lf 1062926485121859596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447000599) (lf 13087522846) (lf 47832447000599) (lf 47832447000599)) (node (lf 516157) (lf 8855401012569777553438) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 140754334187576) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 7305793440084505690132) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269899) (lf 1135019269370642508) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 9298023803242437673012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241755165) (lf 140753998102555) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 1153051257985663012) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 8560226107782356140102) (lf 11208351879)) (node (lf 11611234443) (lf 6346391615862070296604) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 1135039055815114830) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 1071931485487562760) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435924489) (lf 1080971123154092056) (lf 1153056760509939822) (lf 5435924489)) (node (lf 134702591025301) (lf 7527055295275178770462) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 1130494775867523092) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 7231871352502177021966) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488019) (lf 11677491246) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 7379562415175108132908) (lf 2056383) (lf 2056383)) (node (lf 48934106603545) (lf 1062958374113345606) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913337) (lf 7305658333195195957270) (lf 7986913337) (lf 7986913337))) (node (node (lf 855771350710796430) (lf 1080981571400237142) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111747322053) (lf 9298239976024551850036) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 8781289765007005958152) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 1153051258119880742) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 1098979471933505592) (lf 1138823)) (node (lf 794649) (lf 85772107743256) (lf 794649) (lf 794649)) (node (lf 1035945575462789314) (lf 8265060184905422045248) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 106994141370981130044981282) (lf 738665111585325064) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3342691) (lf 1153055658313941062) (lf 11476770955)) (node (lf 61026049810471) (lf 8855247889082935050268) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 1130494775062216712) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 9076464693983683182604) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83418980840614172431630340) (lf 1134996726765027356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 8264961087021922041886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995510293) (lf 936838892849070116) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175145169) (lf 9076689875064563744782) (lf 16175145169) (lf 16175145169))) (node (node (lf 31337759301641) (lf 954868685058244672) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980123837) (lf 100067235512366) (lf 16980123837) (lf 16980123837)) (node (lf 778267) (lf 138004547862616) (lf 778267) (lf 778267)) (node (lf 141304224719085) (lf 140747555405846) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 8560181070686570725444) (lf 2483200005)) (node (lf 99517413499013) (lf 7084360455804573614104) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 13422411848) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 9002839845076273135624) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3424633) (lf 9076897076931306881104) (lf 112710479093893)) (node (lf 1581231) (lf 8265060165114212745244) (lf 1581231) (lf 1581231)) (node (lf 44535523106831) (lf 1130537656016338952) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873101) (lf 8560172032700990390284) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136348821) (lf 918821190502998046) (lf 117110136348821) (lf 117110136348821)) (node (lf 11511056563710617616408) (lf 9298077834343338311710) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1098999269653364884) (lf 1130538757541249062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 9076861011850404134926) (lf 7852433461) (lf 7852433461))) (node (node (lf 828746454143238280) (lf 1135017065582231619) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 123156980039726) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 1108015258624950299) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 8560181053094384680996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 1098986069003272260) (lf 2617319431)) (node (lf 1515685) (lf 8855355973274968883224) (lf 1515685) (lf 1515685)) (node (lf 114912455614601) (lf 9298167931624653324364) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 9002902895471056437256) (lf 16443547845) (lf 16443547845))) (node (node (lf 86871016292486) (lf 734173610880778264) (lf 140753998102616) (lf 86871016292486)) (node (lf 1482805) (lf 6420241643651337650206) (lf 1482805) (lf 1482805)) (node (lf 6510223439) (lf 1130504671069667342) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 9076842996352382992396) (lf 1957999) (lf 1957999))) (node (node (lf 84023517438318590189256710) (lf 900814494413422636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516139) (lf 9298239963929923944478) (lf 516139) (lf 516139)) (node (lf 122609976533143) (lf 107762542116932) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986896951) (lf 8560181044298291658772) (lf 7986896951) (lf 7986896951))) (node (node (lf 103914386137229) (lf 123151745400899) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 109963242962996) (lf 680003) (lf 680003)) (node (lf 16980386013) (lf 7674476113383164837896) (lf 16980386013) (lf 16980386013)) (node (lf 3244303) (lf 7305793449980110340134) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 1153035867104346182) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 7379409283991684235292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 9298167936022699835476) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257831) (lf 9076842994153359736840) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 10201096216) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 8264925058224903012382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131955422757064) (lf 1130531059751780372) (lf 131955422757064) (lf 131955422757064)) (node (lf 1657386792662138960) (lf 7674674275065304383502) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118208171532423) (lf 864790088998453300) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 109962706092076) (lf 1400987) (lf 1400987)) (node (lf 5973401625) (lf 1130538759688732742) (lf 5973401625) (lf 5973401625)) (node (lf 7852597337) (lf 9076626829067826954262) (lf 7852597337) (lf 7852597337))) (node (node (lf 8191210140077751713934) (lf 15033720928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 9298023804341949300790) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321375) (lf 5534689829625983565832) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 882806687940509752) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 9003056044246666379320) (lf 1204363)) (node (lf 1351843) (lf 711652309242986520) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 12885540928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876163) (lf 7305658325498614562824) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3342697) (lf 1071971067906162768) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 8264961085922410414108) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960662733) (lf 1130511267736879112) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 9076473701182937939980) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235091) (lf 10469531676) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 7379562407478526738462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 1062939682415673380) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 8781587005880947834894) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972893717) (lf 1080971125838446656) (lf 5972893717) (lf 5972893717)) (node (lf 12684992669) (lf 8265042160611307880494) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 135248185573464) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 9076870023447705403414) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 9076689904751377694788) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 7084369463003828371480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 9298167929425630068808) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 3187075) (lf 1071984262045827160) (lf 918828891447050372)) (node (lf 1974445) (lf 1008892084881047580) (lf 1974445) (lf 1974445)) (node (lf 61028197523471) (lf 698136016963354636) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823949) (lf 8707754992490189996044) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230220957885309074) (lf 107212987547678) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 1080950779504345118) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 1130517868027969592) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 1153052356020912142) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101165338640520) (lf 13423370312) (lf 101165338640520) (lf 101165338640520)) (node (lf 1581121) (lf 7379517383576880857140) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 140754334613612) (lf 6510321749) (lf 6510321749)) (node (lf 3416479) (lf 8707800041680603316260) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 9003056050843736145988) (lf 2617434119)) (node (lf 1515657) (lf 10201186328) (lf 1515657) (lf 1515657)) (node (lf 128106595131529) (lf 1080980466318344270) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 8560226073697495678984) (lf 1892455) (lf 1892455))) (node (node (lf 783713206178758790) (lf 810737553325326360) (lf 9076897090125446414440) (lf 783713206178758790)) (node (lf 31339638464533) (lf 774706002561171486) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 85221681332238) (lf 62128917192781) (lf 62128917192781)) (node (lf 61030076637231) (lf 9076870017950147264524) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 100615582834835) (lf 1135001672419401772) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 7084360466799689891884) (lf 1564861) (lf 1564861)) (node (lf 999917328870719638) (lf 1062957274601717828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805928259798) (lf 1062930883168370708) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 990895282651873428) (lf 1335374) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 12080234548) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 9002641686692668473352) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 8560181054193896308774) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740205143286557491204) (lf 3391835) (lf 1098987168514900038) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 8264852999531353325596) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 8855446079352376918102) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 1153051256106614792) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 774708756574732316) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 6715425577628246376478) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 1130494776001740822) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 9002839848374808018958) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7895918115861830975622) (lf 954870335466537012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 112161729380396) (lf 4362575925) (lf 4362575925)) (node (lf 48933972287513) (lf 138002668650576) (lf 48933972287513) (lf 48933972287513)) (node (lf 1693418338862694456) (lf 7674737329858134196246) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 253977) (lf 16107462768) (lf 253977) (lf 253977)) (node (lf 8412634141899923931268) (lf 109963377180726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 9076464691784659927048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 7674737348549831868472) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155659) (lf 3375405) (lf 8560226100085774745656) (lf 155659)) (node (lf 6510092319) (lf 16913031292) (lf 6510092319) (lf 6510092319)) (node (lf 56630687899719) (lf 9298167919530025418806) (lf 56630687899719) (lf 56630687899719)) (node (lf 140752589668572) (lf 8781325793804024987656) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110511187370117) (lf 3375457) (lf 9076843028238220197958) (lf 110511187370117)) (node (lf 15906218155) (lf 7527046286976412385308) (lf 15906218155) (lf 15906218155)) (node (lf 100344827885064449117683724) (lf 131956428636256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584161865) (lf 1153056753664835592) (lf 7584161865) (lf 7584161865))) (node (node (lf 1220629) (lf 900809546141335580) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 7896017198347805163550) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 1130538756467507222) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 882783598196326414) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 12080144436) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 9298167914032467279916) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 1071971068778758224) (lf 778333) (lf 778333)) (node (lf 2056427) (lf 8560226081394077073430) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3277113) (lf 1153051259327840312) (lf 1089541)) (node (lf 10773132750418740527108) (lf 86871619387416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 117660629778496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 1153012773199069192) (lf 1892515) (lf 1892515))) (node (node (lf 5167751181) (lf 3342703) (lf 8781695128555888640080) (lf 5167751181)) (node (lf 16040452239) (lf 8265006121918684200988) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898132676) (lf 85221278679048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722662957) (lf 7231952416195958210572) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516339658901) (lf 810737553727979550) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558553) (lf 8855301933377975222302) (lf 35737953558553) (lf 35737953558553)) (node (lf 117112149942421) (lf 1130504672680280102) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 1071934784022446094) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972893705) (lf 918844288233209928) (lf 5972893705) (lf 5972893705)) (node (lf 4362592303) (lf 1008901980485697582) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 1130534363923857512) (lf 1827027) (lf 1827027)) (node (lf 141303419248833) (lf 828752497295687716) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 8781587035567761784900) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 7822284261949826400280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 1008918473160114252) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709733) (lf 9002893888271801679880) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301854223) (lf 3441021) (lf 1099008059235991640) (lf 5301854223)) (node (lf 3691421747) (lf 116558702215196) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 85221547114508) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 9076734909961325903884) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830433718291) (lf 1134993975838007326) (lf 47830433718291) (lf 47830433718291)) (node (lf 12416622745) (lf 8855392005370522796062) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151174) (lf 1130534360702631992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 7674584206371291693076) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286299) (lf 1080976068271767619) (lf 1286299) (lf 1286299)) (node (lf 141300197728441) (lf 864790089736650804) (lf 141300197728441) (lf 141300197728441)) (node (lf 8389369941) (lf 1108019657007087732) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 1044925280483475492) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 1153055658179723332) (lf 11208302727)) (node (lf 3154485291) (lf 123155503644696) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747592) (lf 1080987063388209230) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927719) (lf 1153035862943596552) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435940873) (lf 918817891968114712) (lf 9076897092324469669996) (lf 5435940873)) (node (lf 134702591025331) (lf 9297933719155262193694) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 1071934784895041550) (lf 7583965257) (lf 7583965257)) (node (lf 131957436268718) (lf 7674584203072756809742) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 100615582834823) (lf 819750800632234030) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564851) (lf 98967589650476) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 138001997561926) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 1153055654958497812) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86441664369572064459407374) (lf 1135023662652096579) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 8855446060660679245876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338135) (lf 7305550239107557474312) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 1098969576328855590) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 1044936275599753272) (lf 1204357)) (node (lf 794653) (lf 8264843990133075312664) (lf 794653) (lf 794653)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 7231862342004387381256) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3514795) (lf 1153051260267364422) (lf 1138699)) (node (lf 15906218125) (lf 7084360458003596869660) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082885) (lf 698134917183275016) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145189) (lf 8781289767206029213708) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801187861) (lf 107212853329948) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 98966650126366) (lf 135802102669463) (lf 135802102669463)) (node (lf 46734814781461) (lf 1130511269615927332) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177937) (lf 7674737325460087685134) (lf 16175177937) (lf 16175177937))) (node (node (lf 1677910025) (lf 918839888039215168) (lf 1677910025) (lf 1677910025)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 127551604064344) (lf 778323) (lf 778323)) (node (lf 14020088513050675216444) (lf 1044917583902081046) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 1153056756886061112) (lf 4630585349)) (node (lf 12148121765) (lf 94568200896536) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 138551351017536) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990851) (lf 828737104132898824) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093899) (lf 3482023) (lf 9076861048134287851600) (lf 112710479093899)) (node (lf 1433773) (lf 109961632350236) (lf 1433773) (lf 1433773)) (node (lf 8707854107422429315212) (lf 1062934733338279944) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 7305793435686459179020) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 878307491057238046) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 7896125284738862252062) (lf 4362543157) (lf 4362543157)) (node (lf 134704470204565) (lf 1130531060959739942) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 9003056021156922195982) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094462613) (lf 1080973872671359048) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228243487) (lf 116559910174766) (lf 4228243487) (lf 4228243487)) (node (lf 1728715) (lf 1071986464089030764) (lf 1728715) (lf 1728715)) (node (lf 1157563658807279808) (lf 1153029267752779812) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1105927) (lf 3408201) (lf 1044942872669519940) (lf 1105927)) (node (lf 1368201) (lf 8855337958876459368472) (lf 1368201) (lf 1368201)) (node (lf 128106595147973) (lf 116561923440716) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 891787498916200456) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911371) (lf 3383707) (lf 140753461166168) (lf 96217938911371)) (node (lf 12282388627) (lf 9298239962830412316700) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 1130533258238197772) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368015970476) (lf 1071933684510818316) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47830836371475) (lf 783720904101576748) (lf 47830836371475) (lf 47830836371475)) (node (lf 499755) (lf 117658348077086) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 891820488761327684) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041811574325428) (lf 882786896731209748) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1286173) (lf 13690830915) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 105565196386356) (lf 565315) (lf 565315)) (node (lf 8389369885) (lf 140754334695542) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 1153056755543883812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 8781587036667273412678) (lf 13355835527)) (node (lf 15772000427) (lf 6420178592157042720796) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 16107044942) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 1098953083654438920) (lf 16040927463) (lf 16040927463))) (node (node (lf 663565) (lf 1134996726496591896) (lf 1153056760912593012) (lf 663565)) (node (lf 134702859460757) (lf 783713201815928862) (lf 134702859460757) (lf 134702859460757)) (node (lf 132506252353741) (lf 1130504671472320532) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 747675609374965774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171532435) (lf 13087653934) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 8265006130714777223212) (lf 1466539) (lf 1466539)) (node (lf 6510288983) (lf 1130533262130511942) (lf 6510288983) (lf 6510288983)) (node (lf 7986815065) (lf 1153012774138593302) (lf 7986815065) (lf 7986815065))) (node (node (lf 999886538786652302) (lf 1135024762163740739) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 112713432342661) (lf 131953475846196) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054815) (lf 9002650693891923230728) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 1153056755678101542) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 1107986671322464312) (lf 1204359)) (node (lf 794689) (lf 6420178589958019465240) (lf 794689) (lf 794689)) (node (lf 963880284776317062) (lf 112163071557696) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892581) (lf 9076536749378697986056) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3178857) (lf 1153056757825585222) (lf 13624254603)) (node (lf 61026049777679) (lf 9297969746852769595420) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 828747552714588168) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 7305586270103599759372) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237060) (lf 1134992876326379548) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651925158) (lf 8855256897381701435422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1130517866685792292) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952529) (lf 936826793724870670) (lf 17248952529) (lf 17248952529))) (node (node (lf 48929945346057) (lf 954868679756505152) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 864786791201767470) (lf 12685058221) (lf 12685058221)) (node (lf 680011) (lf 138004682096728) (lf 680011) (lf 680011)) (node (lf 141304224719037) (lf 9076843001849941131286) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 8707755023276515573828) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 7379508360984463310872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 8265096218100487585864) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 9076626821371245559816) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 3449251) (lf 1153055658985029712) (lf 112711552966797)) (node (lf 1974447) (lf 8855355975473992138780) (lf 1974447) (lf 1974447)) (node (lf 61028331806735) (lf 1107970729612066824) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 7674737324360576057356) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283269) (lf 918841536971112478) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719541) (lf 112160789856286) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098995421161226388) (lf 140754334040102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329169461) (lf 1153051256509267982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84122707067016) (lf 1135017070347386952) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819292335) (lf 131953073193006) (lf 12819292335) (lf 12819292335)) (node (lf 1663131) (lf 1108015261108060268) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 1153030367264423972) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 1107993268392230980) (lf 4764803079)) (node (lf 1351817) (lf 112160387203096) (lf 1351817) (lf 1351817)) (node (lf 128106595147913) (lf 123158993305676) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 9076689871766028861448) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667109314694) (lf 711652308504789016) (lf 9003074085033454960744) (lf 95667109314694)) (node (lf 31339638579237) (lf 6641602572536254922782) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965263) (lf 882783600545136654) (lf 7583965263) (lf 7583965263)) (node (lf 62129856929839) (lf 9003074034455920082956) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 84023517546404981246148614) (lf 918841537910636588) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 131951999451166) (lf 417835) (lf 417835)) (node (lf 135804653068439) (lf 138001863344196) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 936830092259754004) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572181645) (lf 131948912164931) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 8855355988668131672116) (lf 1614019) (lf 1614019)) (node (lf 15101304989) (lf 630578720528236552) (lf 15101304989) (lf 15101304989)) (node (lf 3457297) (lf 7674728331454972461094) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3473751) (lf 1044943972181147718) (lf 1122313)) (node (lf 1417261) (lf 7526983236581629083676) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 1153049057083326472) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 13087473688) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 8855220868584682405918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430988) (lf 1062934734143586324) (lf 131956429430988) (lf 131956429430988)) (node (lf 1657386792527921232) (lf 828740402667782158) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118209782210711) (lf 918833285130903604) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 918828887218683948) (lf 2056363) (lf 2056363)) (node (lf 53332287332425) (lf 140754334302278) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852597305) (lf 1153022669743390742) (lf 7852597305) (lf 7852597305))) (node (node (lf 253981) (lf 15033172035) (lf 253981) (lf 253981)) (node (lf 117111747289221) (lf 105565330604086) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 6789068426640514777096) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 8560172056890246201400) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 9076843020541638803512) (lf 1335435)) (node (lf 1368227) (lf 7895918115857467949080) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 7896161332227578953792) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 7674593206973476683784) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 1098992666073038928) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 100066027552796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323533) (lf 891797947497889800) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 1153003977374351372) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 7527136360068471586846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 1130534359360454692) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662515) (lf 9002947934765865107470) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759285257) (lf 1135012667535679552) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091053) (lf 109962840309806) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 138005219033176) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 1153055655092715542) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 1153030369411907652) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 8264961083723387158552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 123158724870216) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 882780299661443080) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828892453707914) (lf 3219847) (lf 1099005860212703320) (lf 918828892453707914)) (node (lf 16174817453) (lf 1080949679992717340) (lf 16174817453) (lf 16174817453)) (node (lf 100948774286038799349235726) (lf 1130493675819008012) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091597) (lf 9076689873965052117004) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7822230218758660702340) (lf 954849988058832926) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719513) (lf 1134993975838097438) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426915254343) (lf 138001058037816) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 9076897040647423164430) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101165338624136) (lf 112155421147203) (lf 101165338624136) (lf 101165338624136)) (node (lf 1441187619047702584) (lf 7896026217641687826484) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 1108016358472204398) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 8781587017975575740452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 3539277) (lf 9076843027138708570180) (lf 4764917767)) (node (lf 1908921) (lf 7896161310237346398232) (lf 1908921) (lf 1908921)) (node (lf 128107132035209) (lf 14227767374) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 8707800026287440527368) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739465) (lf 810731500307120152) (lf 1153055660595642472) (lf 1006739465)) (node (lf 64325255864357) (lf 7822194193255813709854) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 137998239465486) (lf 6510223437) (lf 6510223437)) (node (lf 110620845065368920025317422) (lf 1153055654421626892) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118207768879251) (lf 1135014320024813612) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 7379508371979579588652) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951382) (lf 1130538759554515012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805928259766) (lf 1098959680724205588) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 990895282651873420) (lf 639043) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 8265096207105371308084) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 9076428662987640897544) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 9002902911963730853926) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10268778631) (lf 3440987) (lf 1107994367903858758) (lf 10268778631)) (node (lf 11068532857727317475340) (lf 8855148809891132719132) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 123159664394326) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 9076870015751124008968) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 783715955829489692) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 7084360459103108497438) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1130504671606538262) (lf 5839167571) (lf 5839167571)) (node (lf 16175194345) (lf 9076626824669780443150) (lf 16175194345) (lf 16175194345))) (node (node (lf 7896026205551489900690) (lf 1008905279020490804) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575917) (lf 11543363628) (lf 4362575917) (lf 4362575917)) (node (lf 5973385241) (lf 1044949473161969744) (lf 5973385241) (lf 5973385241)) (node (lf 1693417238545760312) (lf 891795195497594902) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 4362330137) (lf 16107044931) (lf 4362330137) (lf 4362330137)) (node (lf 8412670170696942895236) (lf 8265060179407863906358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490641) (lf 6124994647185017716744) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227943) (lf 891813887195267128) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 8707800052675719594040) (lf 77978150488493595035746308)) (node (lf 237593) (lf 5829873772398985314328) (lf 237593) (lf 237593)) (node (lf 47833655336967) (lf 123157516910646) (lf 47833655336967) (lf 47833655336967)) (node (lf 1153045214564942032) (lf 9002686722688942260232) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13490004101) (lf 3408225) (lf 1153049061244076102) (lf 13490004101)) (node (lf 11611185293) (lf 8855211860285916020764) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114947084) (lf 138553498501216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040712) (lf 6789041407241773760524) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 29139004497941) (lf 900827138327379996) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 8264952079822667284510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 140754333909014) (lf 14430134419) (lf 14430134419)) (node (lf 16175177961) (lf 8560172033800502018062) (lf 16175177961) (lf 16175177961))) (node (node (lf 1677910037) (lf 900819991971561526) (lf 1677910037) (lf 1677910037)) (node (lf 4094009373) (lf 123156845821996) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 140751447654427) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 8781587010278994346006) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3359035) (lf 9076870042139403075640) (lf 872488965)) (node (lf 10773348923200854310916) (lf 7084324427007554584600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 9298167925027583557696) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990891) (lf 7231952413996934955016) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3375473) (lf 9003056057440805912656) (lf 42334217805837)) (node (lf 96218744414351) (lf 8855301932278463594524) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 137997836812296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 7674674273965792755724) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525703317) (lf 810734798842003486) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543159) (lf 9298023791147809767454) (lf 4362543159) (lf 4362543159)) (node (lf 134704470319253) (lf 1130511269750145062) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 1098956382189322254) (lf 2007157) (lf 2007157))) (node (node (lf 5973155865) (lf 109962102161480) (lf 5973155865) (lf 5973155865)) (node (lf 4362592287) (lf 1080959575597367342) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 1130537662458789992) (lf 1827019) (lf 1827019)) (node (lf 141304157569248) (lf 7674728330355460833316) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 9002947964452679057476) (lf 11074183301)) (node (lf 1368229) (lf 8265006119719660945432) (lf 1368229) (lf 1368229)) (node (lf 99135754527527676485877828) (lf 13690847308) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 9076680864566774104072) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301985295) (lf 3473789) (lf 1108015258624950360) (lf 5301985295)) (node (lf 12282405043) (lf 117658213859356) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 137998105247756) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 1153035863212032012) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 30238650343447) (lf 10940039198) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526425) (lf 9298113863140357341214) (lf 12953526425) (lf 12953526425)) (node (lf 103366625961301253300994070) (lf 1130537659237564472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513849524) (lf 828743701202665492) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1302683) (lf 1080976073842098252) (lf 1302683) (lf 1302683)) (node (lf 17248559293) (lf 7822284277342989189172) (lf 17248559293) (lf 17248559293)) (node (lf 6241820701) (lf 1130538762775740532) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 8781713118765142343716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 1153056757691367492) (lf 13355786375)) (node (lf 7181033515) (lf 131951596797976) (lf 7181033515) (lf 7181033515)) (node (lf 1044949476249731208) (lf 1135030259721961550) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986798663) (lf 1044909887320686600) (lf 7986798663) (lf 7986798663))) (node (node (lf 663567) (lf 954846689523949592) (lf 1153055660864077932) (lf 663567)) (node (lf 134702322573461) (lf 94568603549726) (lf 134702322573461) (lf 134702322573461)) (node (lf 7584096337) (lf 1130534357884059662) (lf 7584096337) (lf 7584096337)) (node (lf 131957436235950) (lf 738668410120208398) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118207768879239) (lf 107214061289518) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564843) (lf 8264961094718503436332) (lf 1564843) (lf 1564843)) (node (lf 48934106603593) (lf 1044943975603830854) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913385) (lf 7674584207470803320854) (lf 7986913385) (lf 7986913385))) (node (node (lf 105014031999119) (lf 14228414548) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 9298167918430513791028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338127) (lf 639585919782993928) (lf 6510338127) (lf 6510338127)) (node (lf 3440927) (lf 1107976775717814310) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1062950674377670712) (lf 1335429)) (node (lf 6510092317) (lf 8855139800492854706200) (lf 6510092317) (lf 6510092317)) (node (lf 127008023060679) (lf 109964048269376) (lf 127008023060679) (lf 127008023060679)) (node (lf 827427) (lf 7305649318299359805448) (lf 827427) (lf 827427))) (node (node (lf 1006739467) (lf 3162467) (lf 9076870049835984470086) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 7527082315773431414812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 698136016694919176) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241481) (lf 7231790286609372577804) (lf 15638241481) (lf 15638241481))) (node (node (lf 83417800140907063963435012) (lf 963856087936163868) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968418967) (lf 7084369466302363254814) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327403610181) (lf 891802896575283236) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419314385) (lf 891790797451083790) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825410071) (lf 918839882200670272) (lf 3825410071) (lf 3825410071)) (node (lf 12953559213) (lf 98967723868206) (lf 12953559213) (lf 12953559213)) (node (lf 778315) (lf 138004279394392) (lf 778315) (lf 778315)) (node (lf 14020088513050138345532) (lf 1071939182068957206) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 7674737355146901635140) (lf 2483134469)) (node (lf 12148056197) (lf 95667712540696) (lf 12148056197) (lf 12148056197)) (node (lf 48933166964745) (lf 112163608428616) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990819) (lf 8560117987306438590472) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 3506545) (lf 1153051260938453072) (lf 112711552835723)) (node (lf 12953444525) (lf 918820091125661724) (lf 12953444525) (lf 12953444525)) (node (lf 8707854109071898083468) (lf 1130533257969762312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016382146554406048989228) (lf 7674728317161321299980) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 900806791725080606) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639449) (lf 8265060166213724373022) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653364932) (lf 1062940781927301158) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566517) (lf 9076842997451894620174) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094462601) (lf 1080973874818842696) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575607) (lf 117659421818926) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 1130534364192292972) (lf 2056403) (lf 2056403)) (node (lf 141303352131776) (lf 7674737337554715590692) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 1062957271447437380) (lf 1006706695)) (node (lf 1908903) (lf 109961363914776) (lf 1908903) (lf 1908903)) (node (lf 110514274869385) (lf 117661435084876) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 8560181037701221892104) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911367) (lf 734172511369134104) (lf 1108019656671527000) (lf 96217938911367)) (node (lf 16308953267) (lf 131951865233436) (lf 16308953267) (lf 16308953267)) (node (lf 5436465225) (lf 1130538755796418572) (lf 5436465225) (lf 5436465225)) (node (lf 9298226494919463764140) (lf 1098955282677694476) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447049751) (lf 864785697394393132) (lf 47832447049751) (lf 47832447049751)) (node (lf 499739) (lf 9298167906335885885470) (lf 499739) (lf 499739)) (node (lf 135804116164759) (lf 1130512371275055172) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 8560172037099036901396) (lf 2023543) (lf 2023543))) (node (node (lf 1946329101) (lf 13691805772) (lf 1946329101) (lf 1946329101)) (node (lf 581699) (lf 7822320306140008218676) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 6789032397843495747592) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 7305739406784581795878) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 9002947965552190685254) (lf 11208417415)) (node (lf 11745452171) (lf 6641539521041959993372) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 16912449614) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 1107960283043397640) (lf 16577798375) (lf 16577798375))) (node (node (lf 663561) (lf 1134990677303123992) (lf 663561) (lf 663561)) (node (lf 134702322458773) (lf 7822203200455068467230) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 1130512368053829652) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 1153012773601722382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145171) (lf 819754099167117364) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 105564659515436) (lf 1466523) (lf 1466523)) (node (lf 5973401673) (lf 1130534361642156102) (lf 5973401673) (lf 5973401673)) (node (lf 7986815033) (lf 828744800714293270) (lf 7986815033) (lf 7986815033))) (node (node (lf 999903581552459926) (lf 14362001475) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377215173) (lf 138550545711156) (lf 125908377215173) (lf 125908377215173)) (node (lf 6375989279) (lf 9076437670186895654920) (lf 6375989279) (lf 6375989279)) (node (lf 3178789) (lf 7305793459875714990136) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 140749837107256) (lf 1335431)) (node (lf 303139) (lf 6641539518842936737816) (lf 303139) (lf 303139)) (node (lf 1035937878814244998) (lf 1008911876090347584) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925349) (lf 1153011673687425032) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3211625) (lf 1044949469739286608) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 98966515908636) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306155323589) (lf 1130504670667014152) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 675616915825278988) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657363) (lf 1135014318951071772) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 9297978755151535980574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 137999715860516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 8560226076996030562318) (lf 1990771) (lf 1990771))) (node (node (lf 1677893641) (lf 1008911876090257472) (lf 1677893641) (lf 1677893641)) (node (lf 12685058205) (lf 8265006131814288850990) (lf 12685058205) (lf 12685058205)) (node (lf 614427) (lf 138005084799064) (lf 614427) (lf 614427)) (node (lf 9445872513900345131228) (lf 1153049058022850582) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 8781541999571487998020) (lf 4630814725)) (node (lf 1368103) (lf 8264952076524132401176) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 116561655005256) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 1153022668803866632) (lf 7047258181) (lf 7047258181))) (node (node (lf 774704907278172292) (lf 3506553) (lf 1153056758496673872) (lf 774704907278172292)) (node (lf 16174817455) (lf 9298077833243826683932) (lf 16174817455) (lf 16174817455)) (node (lf 43435743043599) (lf 1130538755527983112) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639725) (lf 891789697939456012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6641530511650192507012) (lf 89620801503262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 963857187447881758) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 1130511270958104632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 9003083042754686468110) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101165338640532) (lf 13423108168) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819292319) (lf 138550143057966) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956932425629850) (lf 1108015258960576620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3219847) (lf 936838888352776228) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 140750642413636) (lf 2617368583)) (node (lf 1908901) (lf 963853888912998424) (lf 1908901) (lf 1908901)) (node (lf 128107132035269) (lf 131955086458956) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1153030365385375752) (lf 15369543845) (lf 15369543845))) (node (node (lf 95668115988618) (lf 774702703288090648) (lf 9076861061328427384936) (lf 95668115988618)) (node (lf 29140480991253) (lf 7379472335485979164702) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418185) (lf 1130511268139532302) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897071) (lf 9076861010750892507148) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84023517546408279848181766) (lf 1008900880973979692) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1007659) (lf 138549069316126) (lf 1007659) (lf 1007659)) (node (lf 135804116066455) (lf 1044942876092203076) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 9076734914359372414996) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 846763051944411276) (lf 131954482479182) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 9298077846437966217268) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 8707493781512778776584) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 882796792335859750) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4899020805) (lf 3490135) (lf 1062958370959065158) (lf 4899020805)) (node (lf 24741897609229) (lf 7822131141761518780444) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 131955623329876) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 8781713103371979554824) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 734173611149213724) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 9297942726354516951070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430984) (lf 1130533258775068692) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192107241) (lf 8560117990604973473806) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145159) (lf 98961281540148) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056347) (lf 7822338316140471222316) (lf 2056347) (lf 2056347)) (node (lf 6510288981) (lf 114355115524123) (lf 6510288981) (lf 6510288981)) (node (lf 7852466233) (lf 882787996242837526) (lf 7852466233) (lf 7852466233))) (node (node (lf 4362330141) (lf 15033983072) (lf 4362330141) (lf 4362330141)) (node (lf 8412670172896167502018) (lf 7896107283534492270646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 666607517547266056) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 8707746009480191049784) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3408183) (lf 8781713129760258621496) (lf 1597579)) (node (lf 1400995) (lf 8264852997332330070040) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 8265096213702441074752) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 747672310840082440) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3342701) (lf 1107999865461997648) (lf 1155085)) (node (lf 11745452175) (lf 7379562406379015110684) (lf 11745452175) (lf 11745452175)) (node (lf 130306960629957) (lf 1130512367248523272) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 7674584201973245181964) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525670547) (lf 774708756708950046) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 864777995108745246) (lf 1515577) (lf 1515577)) (node (lf 102762974726246480931749908) (lf 1130537657895387172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 9076734911060837531662) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945329673) (lf 12886237248) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091037) (lf 8265060175009817395246) (lf 16980091037) (lf 16980091037)) (node (lf 1810635) (lf 17181925464) (lf 1810635) (lf 1810635)) (node (lf 141304224686305) (lf 1153056754604359702) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 936856480538820676) (lf 13221568645)) (node (lf 12282355879) (lf 100065759117336) (lf 12282355879) (lf 12282355879)) (node (lf 57730333810761) (lf 131954818023496) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564549) (lf 8560172030501967134728) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828892453707908) (lf 3375485) (lf 1108013059601662040) (lf 918828892453707908)) (node (lf 1974465) (lf 10469621788) (lf 1974465) (lf 1974465)) (node (lf 100949364581849158054887438) (lf 1130494775330652172) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104396091565) (lf 936825694213242892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230220957683957892) (lf 963857187447791646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 10603839518) (lf 12416639129) (lf 12416639129)) (node (lf 48934106488855) (lf 1130531062167699512) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 1153055654555844622) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269787) (lf 112163272900684) (lf 1269787) (lf 1269787)) (node (lf 12953575609) (lf 8264961099116549947444) (lf 12953575609) (lf 12953575609)) (node (lf 8389402717) (lf 1130538762373087342) (lf 8389402717) (lf 8389402717)) (node (lf 3482023) (lf 9002947946860493013028) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 1153049061109858372) (lf 4765048839)) (node (lf 1908873) (lf 116558433779736) (lf 1908873) (lf 1908873)) (node (lf 1044949476249747652) (lf 1008923970718318670) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274567) (lf 8781587002582412951560) (lf 7047274567) (lf 7047274567))) (node (node (lf 122893) (lf 864780748853870616) (lf 1153056760107286632) (lf 122893)) (node (lf 93091568025198314593337380) (lf 7895981169550786134046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965261) (lf 1130531059349127182) (lf 7583965261) (lf 7583965261)) (node (lf 131957436268774) (lf 1153056753933271052) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 87421443301511) (lf 11544059948) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 7527082324569524437036) (lf 1548459) (lf 1548459)) (node (lf 1108003719927611542) (lf 140754334285892) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805928128694) (lf 8781695095570539806740) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 8117414155484147122316) (lf 1597518) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 9298113875234985246772) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 6124958618387998687240) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 936839987864404006) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110511187370119) (lf 3473755) (lf 140750776631366) (lf 110511187370119)) (node (lf 11068532865973856059404) (lf 9297870667660967264284) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 131955757547606) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1153052355618258952) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 819740898585133084) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 7527082316872943042590) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430150867) (lf 137998776336406) (lf 14430150867) (lf 14430150867)) (node (lf 17248952559) (lf 1153022669206519822) (lf 17248952559) (lf 17248952559))) (node (node (lf 7896026202252887867526) (lf 1135006073083625524) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 116559775957036) (lf 4362575901) (lf 4362575901)) (node (lf 6510288969) (lf 1130531063778312272) (lf 6510288969) (lf 6510288969)) (node (lf 1024123) (lf 8560181045397803286550) (lf 1024123) (lf 1024123))) (node (node (lf 6509813785) (lf 16107724912) (lf 6509813785) (lf 6509813785)) (node (lf 8412670172895966150788) (lf 1080963973643878454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345474257) (lf 7305586267904576503816) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260711) (lf 8560181064089500958776) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p30689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4022907c0f702794836614821114c9482e04880d4a41302440685207812202ea902c7810f551d8e38c87488ebf1d7c3108762a3df47bc901c20704262b2a8f7ca65234708345095121838e44842db4a21823e47ba122c67b0489283e8d18207141e07d451051a1a34207d4512520183f62ca28ffc201144947f61058a12a3f7081c55551f9842a47de1098a4aa3eb0f542e785d107fd182e109821118511826305859b0c11208645a8820a3e71d5451f51f187aa194c1ff85db0a5a43ca8f7c5db21e5287e1ea8657230e047c1ff4a19a3de287c10a82031431287e8f78a1f0402291a8f7c1fb0426084459151ed8eba1d6c188855aa3d70c342ad41dd838a0772506ca0d042a084c1068a08a3d317cc30151e7a3ce0844100820b140d479e8f38a0903ea28628f3c1fb040e29c28f2c0910171478e0e581c50171478604880d2a3bf087c1358022a3bb0c0c11e51db802e18c28ecc66b23af0f3c2055029a0521dd43b99014a05340a43bc90cea3ab03bc76251d38cee1b7a8e8c3cf00be10328e7c2c706f147363b587692019472e37287c68fe31fc48e4c8bd0f91471e3728894a38b210445d87c6a387145c8e0c8c510db22d443651bf8c621e0c38f85b6a37b0e941de48b3918a1dec3dec7bd116546ee2df8788a3730f341f24e8f805e00dc74751b7917621028dac217044d1e2e3bf878aa367018c04547898efe1e228d8c77f070a1e2a8d7c66d0d2546b63c1871b0b6d46ae16d8639006608a28d4c73f0f31469e07b8138817f07bc1dc80d8817b02f400580be94530edc51447378e761cdc318448b87121ab43c741ef838e07ba242c4850b12122a87fc5c90d4e43fa8d2d14b0fcd468e50781fb14f94686509919f83f62a02506d19f141a082c523519f840e0844552479b8bba1e6a0a0c7810f321e6c38c864d0c6104ee09d800d02811ede02483f88f6b001c3db87b4a33b1a74239519b812a123c05d441b80e20f5c2ab86790835466632483f6a32f18e411351958e2a13da294c70101b1148e29185290b6d464e1678378a3230f5c22886710831463e1638314a15342a480190050eda402a854d18f212e1dc4854518f8ef21dbc84f518d803605ea8c5c275058145ce0e29172a31303dc0bf4f2fa3123cbc79487791df946268c48f230ede3bd28c4c7710eda3bda412c8a31049461e1ea821b0096008a8c2c4ff0b6d460e327849f07fd460624b870d09e545fe32b804b07f520fe441883ea2fb22f43f8517b8e321d828bcc45122ef19c48b8517581f20de204ec1cb013945ce2db836303bd10561eb8414a2e30f5c20b516f87ae45ba3f4c4bd0f7e1fa28b7c67d082d45b610e8244a2d703f40bc516981ee05e28b3c4e90c051f7e2ea87dea2cb0e6c0ed485f90be233444251638262047c0115161823604ac011515f8c4e1d120edc5db03b545762eb8530a2b719e48acc3d70835455e1eb867d083545260e291488fa322c43e85147838a451a8aac8cd10bd1f6645187d8913b22c444e51538e321d0a8a8c7810f3521be45e883c90c7233443747bf8f7e218a403c8c3100d453e87d8886a29b21bc46688be90ef223443b514b8f7a21ca893c1c5224d45262ef9147872207728a2c83f11061fda05ac5df016945060b181baa24f17848a04a73838e072c069481189da13a42fe85d1098a20445398c3f173a30cc36c91270582303c05a914384162ab2893d1270f4631043dd82b916e545061cf81dca27f1cbc1c2878ca27b206c45a88c4a27719bc34951398c8e1d143108692a26f18543ae51358c42189c36f51338c2a185c36f51318cea1d72539c2b314e522ae3df88aaa22f0e1c88b512f83ea2caa539c81109da13a42fe85d10f5229cc1058c0e94e7303c89781c5038e29ca897caad0f0244741cf81dd21e644ac894848f015a16dc07d8023224644b61008b2aa25702cc0ee5129843e08841bc5127818203148818b2a96bb11bc2db481d8efe2d723e2c7c5103a0c1a892c8c10779448e06781f0a24303fc0f7511f906220664618818a23b0f641ed85b6a23715a427e851aa1fb43f437a51198d5209fa88bc5cd0d521e3a539c20114e544563bf832d0e5e0ef43c588c1a1f620c23ddc77f07121aa437888a711521f143dd885f11821e3c2c290f6a2270e5c09290f2a22307740ec83970279443e162830696d70cfc0dd4b5d8b9a1e3258dc12d037928a60e3816103dd223e3238692906f194c1fe46e78fde1b9645d87f881b31b9430f86e681af035c00980d8902313a41e188110402303a408c4e910220edc595481189d213b44088c3e8f871f0c41b481189d220445fd48178f86205a408c4e9078628a4607820b10220ee459548118ba20e846078327077a20bc3e28811074230cc5ce80c716b91ece3d9888f0c2528a62e884e909da28a4556837f181d28a61ad80b514520df458d83b9058128a605a8b6b04220dec514510d867e01f4885c16503752d7636c829b04ca2ab405a8b72945302d48798a29024a2d72884c29b114e441e4668810a20b03dc0115103838e07c2880c4ff0a6543fe378878f21fb22a487dc8c311811f8e46687e28fd722343f550f986ba0c5287bc589098102d60e280b50fbf0e6c0ee47c18f821f7a87ac6270c2e0e7c2f090f303b61e74092874883b7071409381daa1e707140ed50f1811206f2877c6d90de5) (ReplayFast.packedGroup 6 0xc0494047618076022a0f3c1e71c22097c7dc46f78e321d7229cc3d70ce2115420b45358a6a167429c46db80be1fe21fec3d507f9183e250840c8c1b176c0ec423991761f6a0f3cfb9252a09747d181e704721b6c37b824f00f63e843e6888310023a7c6898f671f821b6c33883d70c1e18342ab8419089a3e9c31f8fbf0e321d8417e83111f42014c925823c9d3f183c3068d15860208f2204c3d5008a462211cd29504710ba614f8378847308e47d742e385d20b8c1bc423983ce1834127825d1f423e8c20482388ff349dc2508d128473015403d87c711761fe47729259012208e2689c21923b91abe34a86ae83cf079c37bc053049e3e8211cc0e91d3d079e0f38faf0db608e47e0824f1f4219a410c8fb7034a1bdc03d46db8ce20f5c01692868ccf188c312802283cf015411c8fc1049e3e843088f6724d608e47e08055049e3e843088f670432199c68a8d1301c603a47728e9f0122496403d81850346065c7d18f450082074c07b81e7231a211a0f3c3cf081a1b6c29d81e701aa05fc14f830906f1496610c87cd231b220c400823b11230a4406a46db879e103429d918d01a518461e7830524b24a04250d273108d08e61278fa104ba3e8c3088faf094208e2308c61104ba3e8c1278fa100a61b6c4488409800249ac2048fb69123014c93c46db8f921f3c3e688bd105a220c448884910021b6c8ec518989460fea308cfbb049e3e8402991891f5e3edc25082391f460694308807a89430f5c3378d151a260094016925d1f4e1924226841907f6152c2a884938942124c2db42399f6e014c0d4823900f54a36324928ca4b7152c2db440988123d9a8c4c24f1f42014c7dd825d1f4646247db81a900f60004204926b1ecd10260d4866b00a60c0429f815524b61f744518408a4f3068c03d51898f9a49e444182fd23110a1614f8285012e09ca94dc16903754a6602a92768def1f344418801047a0c0c37b5297917a22443095295834a3eda949c52d05d61d22948c21900a6477633491dca51f1a5c365528d889a1a4a93ec3cd005a0f9a8c4c80125011c5e0d691888db719ac10c823b05220f3c36d46f784ba3e8a36dc66f24fa189c38b86130db63ef437b86e2a51749a436347638e321e4c3a146118f9222f441e861122ee11347d383cd005a0f9c1f288450a221d8c285847f1f7e3d147e08e9f05d60c140208f67035a483a3b1c3cd0ec54a262a985b68c23014c10c87c90f9a22f4441883d100208f430886691f8245dc2268fa70ec700b41f388450a221d8c7df82eb1e8908e63e488bd107a1f34441880100a61dc47e18fc104720bf418092890aae3d9a11cc219047a08e433282911f7a1be406c52898ce20f5c20c8761089a1c647d392851f7d4a1e7d3844d082d47268e4883ca50b00b44224763805a0f9c422850b1f7e191c3b152838e321d6a940c2190cd608f293fc3cf24ea103293cc66f0cd608641e787c90f9e1f3493c88bd105a220c37e8891109220047de927d0d2a1c5c309527d879e0864335823d081a0bf429d8760a4f319ac10c83cf0f921f3c3e688bd105a220c44888491002103411d853b052249e293dc84724e608ea93cc7610c4e1c5c37186130d2a3ef293bc3cf0cce14f420652758a761d7a3fcc2190ff149be330819500f61f3c3e6882d1106226c40086870dd61bb49378fbc85170a2c1418378a48b21bc42141518432063c1808151248a08f2939c883100149c62d384a4a4df086411e926104760bf47e082910cea44c4936c6270dc11ba631386e8a4d700a47a280f7005a3e9c1ea925d004a345468980e31dca02440118221043e074c1bc81e7054648220e9c28b03a6489a934c6270e8521161e6863f0a1e0f9a204c3cf03c221143e5840900f6031492e91e11dc9158616987488abf157c2d28560a2df01cc8b7526789fe1572932c51107cd20de1ea8836a4c701440aa800100f549861829248a4bf1de43b98fa305d63efa92ec02b004e3a7a92dc3cf081a054c9218844a4b3199c2a1840ca4af01ec18dc8830f990c6618c83650635495601c9206a357085c8d552538e860b2c3a35249843249223e9c8b10fa54946006800902f1493e004817aa49b086411d924ba39601ea924c66100b608f2923c3d7082549163ff924391461f7217dc06d082d0bde17d835d05ed49062e7923f8be2180a91ec1630bea157291dc1270bb614ca91cc4e90e99060622b86490d2505f60c0801502f9444607b81368e9b173c30147478e9a18643a346d1803602b488846cd8da2185c366523789d2174425752358efe1724052848b0d5a09fc919c8c7101722b44054c218e5e1ccc61052318f521822407c839101d48be10991a28ff31fe4420823b018e4762916c265053548ae32b8234a45314942db47bb89aa1eea913c091016d489638c8744a4471c64910c6530e8907c61b0835b0be607c290fc5d30f5148761ea8657046a04740998023015a0ffa90dd21b11be0804469521b83f608444945219876a0c4a796c62f00453bde7968ef6a42f03dc0bd521389aa484a77bcef51dee1dcc77d4f2d9e5a1de43ba8f269e5b3c8c3bb8f2ca41b47e4906521590aa230c4305213818e1b6478d4c4589aa139c26f8c44a42320b444d500985ce04da802d009214e425c3bb9004844f085c017827b044d4026804909d0eea400a804c7790ee6)) (q (ReplayFast.packedGroup 6 0x3d9c00d9244912319ac02f86e5112208ea925c05d24951a6e34d926ea5030b1c178527b8a5a0ffa93ac61f0d8d49be0498272a4cb177c914525f8ba61e5a68ac05b1a2949362e78530a4931744252524585fa05fa91ac35b063948ae01f864907f548a61c890f2a43b0ecc0f54e9f86023a7a37cc6f90d2547b63379282a3b3177c0ec51cda48a10328e3c5310b5a129a8d7c5a70c0546a60ec85df07f146761fd83f90ca614ca8ccc5f303d9465e2968836a307019c20a4fc380ce3f0a8bfc46f0139343e6878d110b6d45ee89f8637006a225c437925aa27f18dc3434e9f9d3e44d62508f66a013402474f512b8c9e0fea891d133235d446689a86d0a22f0edc87fc5f3220543d62ea81d8a0132124307823a883319f420c4fc38ce210627e0d11d24f53efe33d91ec82a319840a84fbd80a649327ddc21b24393ede3bf90fe943f19d491447f98cc61fe2466c3892469230e0258a1e916b1e1487a48ad8712446244dc3d51135184602f86108fb7017c3ed489381f24022446c7672399222e10b919689171dfc24548838f0246a2440c5df22551e463bf87908457085c1154225842e0892114c217045107460e081d087d30f341f441e583860792206c3cf081908ee10c823a90ff0ee4891487d8efe445a41cc77f227d1e363bf878c8f1f1dfc3c748239072208a3f6c8390fd91f8641c87e0905322344144865911a222a42dc88d10c920b6446885a8f9f20b43e740079106001a423c883108d2166456885890a322b442847d5915a1f52427c8b5109d206e45a881a8f73230c3dc435991860d6242ac8c310a921e646688788c27224c309459990fa166243dc87f0b3121e643c8598905322042cc47b990f616621acc82906b1001e3dc80069f5f189c3644fa78cd6017c25991d68c1b07143064fa18baa47a27b3c05f25013d16217929885f70f5c17d4ee5843648aa113c63d044d3a7e02f91d89d1f00cc7474e1187b246723cdc7810f351ede1ea87b6949b0f548c148bd87aa46623efc1c50fbd040e0e481028e4b1e0c3924273843e09ca239c3d908e5075e0e281d683b307140ec41df838a077a11ac21b04690fe61ea83f887ff0f541ff46a18f0a1a823ccc7810f311e5e3c0879688330f5c20c42d184420b42284c3db0a1107b60e381ec83e7071c0f941eb838e07aa3cec7810f3920761c5881c87f70f541fd43f787aa0fda20bc679082d0a1610f828491770f548bf489b89320fea439c36d06ce0c52435c4ff0ab121060ac8022907b04140db482b80ce45623b1c59906b21d8c440480388723b923ebc67922e11f3633b91708813193c2044763911a20aa307c82d100503d6307825b01e91b4633a875a88170bf493a43e7a38e1a1a1f2c035079e225c44a88bd117620f442083e507ce103420585130a1a17ac235859910e615222b1c5ad0ac5055e2ef86d081eb38440ab80f5088a3eda0aac8870227230c43540f59c22044c7d0805302263e84526860f0f9a3edc708853b02ae1db43b98fc11f7e3f0c2ab87191ece03d47a2925f1d3e3e9c31b802d24de3eec32687930e89044e125860e81eb065438c8157005249640aa80f50f921f3c17e88bd105a44c441e87d711363ef432e8ee51f4e044c7dd86350dda1a1a089c6530ec61e4c285922305a6044a772c3cd0c6e4992526c60f0f9a14ec7db8e1102ae3ebc1e7865f00aa10344218841117a22ec41e87c70ee63efc92c8f4502ae1db47e08e9f1f4e18dc016807b0afa0f9a3e6c60f1f6e38440ab86810eda1dcc7e08fbf1f861c649438fa10432198402992491ece0c348bd91310cf23ef47d784650ff20f3c77280690e2e3d140cf92590f9e1f3441688831092226c400840b04761b6434386350c6e3eec7d3870b0f2629341a29222a493055c3b68fc10ee63efc9438fa100a60654924925900f63d140168e9f1f4d49260ab92871f4219843e787cd105a220c424880124920bf48bd86791f5e492e1e7924aa50f19ec185917a8c1f183c7db527ba35a16dc07f8508a4f30a84905527380e6455a935c0fb0b6d48a6936875a8a5714ac914525d84320a5411d525b879a0f9a11ec2190479345610c86611a290a1634d82848ff308643fc829524f50916037821d062209127d1c64d0ec5183e7d1815682ab014492c860f02a94966014819f00f5492e29f840c9f471de47d152118b3221ce43988b510f9477604a85b69f7301b48ac4e9f8e32194c94948b18cf61d6a452c6990b6d228e0cb807a904f1e4c36347dda4221f3a0c5d1c900f5055607a818b02a91bf62a8925a82af22c40ab441787ae01c42ab84188827175c29941e787ae104a0abce9f1f7219c40f3841d07ae055c209c067082d055e708815703ce3ee43248fa708763eda0abcfa31c223a7c8ee80711ece064c4138fa1060201b4772805304323ee433883d703ce107434986eb0dfa1c1c7de8fbb0cca0a5434a823d10061ffc41688a3114a1f7436e84130a7603140ab51dd9d3e079c20e91771f7122c612e8fb8914322c4450518d8036036a74fcfaf03ce3ee47db842f04be3842413c24f1f711f2e466882706b1183e3ee88a30f95079e0f3860f00ce38440368e9ea31319c4946460f9f72079c12e825f1f463ebc0268e111f6e093c7d0860f1ece01a474fc0e31dc9183e29f860e8ff3198c25d91d68c1f0f3c335860f0fb7) (ReplayFast.packedGroup 6 0x41f2863c5d5245142b62d2852ea1170b143e550238be21812053c3830b86029c08681d09fd3173c3024fc9902e219a7e1c67903cd3e6641688c89ed73c8c0f18f8c9e6711cc2db4ed78a6614bc73cc0492255386e0e78f4c9bff19343a28db78c4e1b1a6d9ceab1d961ddc76a481f8f7e12f22b0c5d5228d0bfe2ea81dc85d301c420a42d5875e0cf41e5405d85aa0ba402f805d1bf90ba616a8e1b00b637fa16ac05100a601547b542a980a610bc335807b238a103213bc1ab242d075622a8fc2830316742938fc082a7010409f81c503aa16da012c0251e66054c15492992116060433592c8830309dc7cc80251e660aa494c908b02a6093c12e81811fd2408c3e386e50fb509de73c856105d2009479982a92532422c40f815301821b4c6d98db700d206043e487c722fa1b948da82290706093c12e92951fd2408c76b8f6704760b5413b82ff254906060c082e902a6097486b90229cf342b4154802502a619b431986928303009479982a92532422c0a9866d253a060473c45619f92009415481530c964ae2226c06922090aa6863841d103e0aa496182e982a64a7473c802b04ae3f22154c1530ac2113484587c70dca0ba440f8f33004a0a441548fe920c319ac11d42e982a61a4417446e390f221a428f456182a61a44347841d004a19b4799929d1cf2418401682a504ba095c8118fc90c861b8c31390d70f9221bc8be925b25a208a4285856121c9435e40f929d1cf24b0403d481fa596054a37dc0f905a1054e86b90c72526054c37d41d380d246340c14153a1ae3ccc06080250da64a7473c8db31b6e00ac0a9908b00aa10c40e9806b1fd2207c953807a903f18e401587c90f8e45f4372888b0452207c1c1826525794a9e799806925763e620e9c1d31e664a5401241539e6600940368153254d4b0e94e92cf1cf14af63308053103e08f416283a925494a9e94a8ed6a54b0d64409829aa53301b43e651c9805a06a40c58844900700a492c91c910054a363df887aa4f3189c3a4526d857208d28bdc7cb100a09fa8abc62124d942b695280249f770b6c1124f339f763cca37dc2531f9103ce32b80f2830310ac21290ad20c21bec0c050e98fe208a2871c5f522053d861bc8db98e3a0b42531ca59098e298a2a2c8710a89230e02283f88aa7154c8ac48918cae012c1ff43e5805a01ea174c0d9004908e631386170e91074e76b8153a53a03a473c4025a53a39e401292d281e7012c1fe4025a54e435c94e8e79004a11148634025a53a39e4012804f1e66014c7f4804d24f1009696392a721ae00947e4863907ca438c32e929d1cf201ec3e487c7063645f43728899111608a434382750dd643a40798fe904964a62079d0e3254e435c32e881f047a0a4419182c10792408a012d29d1cf2074c7b080251e66013c0799259218d03ce01288c31e6500960e98f610086086c1f2802521160f5c95390d7253a39e4048806d004603cc8f081e1257a224403d87c70dca08e4174853b02da054c7cc4891a53a39e402880531f323fa40b6915683a700948458fbb03a63cca174c06d01aa4564148867d1121074e02183d7043601b4048802301f236e46da91e101aa0ee40e982e89f774a740718e7891874a7473c804f254e435c87187c70dca091c7f488a3852a207a1f2c02521164a7473c802b005a3f24830865707ca4b6c85647cf9f7602da1f2c44b1135009694e8e7900aa438c95390d70cba36cc6db87cf004a0114021804120c23f247b0863711461a1c8bd88990a220c6c1f28189831201ea451d29d1cf20154461831b1145230e95390d721d21bac31b88010fee4adc445902304ea0f24160824b0522224640f8fe88f9f4a7473c92c521c64a9c86b865d253a39e404892db215a1f3c448802b005a00a47e490611ec212648f288c3218e01a49258f9891231f3c04890c7253a39e402a90e3254e435c32e81a5249601ec7cc87c700d2035444882a11fd11f3e96d90ad253a39e402a88490f9e4a34961807aa51b4a9c86b929d1cf200ac01680291f9241847b0865709320ffc296928ca5b74a740778e78a5b3192422b889aa32f01248cb489b808a226a96bc48710b221ea968c2dd25a14b560389176a54f4a7473c92a725a703a476b52bf8ce24afa968c64104514b3e0d2807aa59b0b1c18b52cba53a39e402992c9849e3fa2963d29d1cf24b0e0d290c6a54f097481192c121c6093c7f48665253a39e402982571f92097481192a704764ad414882951f324b0c79952a7a53a39e40158801063601ec20e92a7258e422a953d29d1cf24a9c212804520c14b1e94e8e790ce20bec962c0e31e654b0e034920aa5834a740d18e78a0130a4480452bf88a20bea95ed29d1cf2067c86352a7a53a39e420e842b084a4a9a95dd29d031a39e295cc6f921d14ade01a82db04514ad602d830104794ace28d886d0b314ac62cd855ca55f18548b852ad82ba040a946d28d218d4aae2d28602a553144492d52898a9a4a22953d0ad20c2192444d46f98cda1be2952c6ff21d14a8e8be82288a73019c29c529d84be4a7486b52a1824a0e5c94fc5df21e54a7612d9299a0461de48635295854a482a949c77920454a363b990e4903f198411d42d78f921f1c8be86e5045246d411d823d07060b5c13283a906b2207c18344af80a64962254c4a90b3e12ba922c6e51122))) (q (q (ReplayFast.packedGroup 6 0xda43e68d6b085a2414050895286d3338410e8d2f06e607141b48dad05560a5447e80a1129940265398ce0934f00fc656865d0ccf332c53980dd19c119764248da100b236040e389371ab6197401c8cad087a26da32ec8491b4201646c089a71ad61f346d6865d07ae24dc6ad8637039207140e58667016e4e4401182fb04ea34bc10d8ce11a36015c14a803726e93a7e37391b4934f21246d081c7134e26da49bc045126d269e02c8d810862108c6568d5b007224de24c91e2909301646c0825f195a45e46b581c7136e168e2178d9080b307240e593871996402467085a307aa01149c593831ad612cc02c88490046269c12f938490934e2c424825f1b4121269c580631a060194697900919c24e0c6b584b308523a7c12d8d4080b34e2c2d1805901024de202cc41d201233849c18d6b096601649c585a308b6368432f91d71092183c0e3821d126e34bc061823aa707168c9c38ccb008a4e2c227806727054e2e804938b19c14e460e481cb043a01cc011538f807202e22d1c4c50b4616d4252900919c24e1c66591e300724e2e0728caca0134e2c8045375a6ea46d2804ca7300d634bc0e39009271b0a9406b50099ad619ac02f8a7300c232b421581c71b5a12c480480d6a7174e1c66584c52716072c0e3806d055a03429c5c5b5038a168c0e580bd016e0114252538984ae36829c3d38701d632b29c3c0e126fe33829c2c4291b414e0e3339170a70318d4343537f80c229ca206c5cd07161e3a205c6e5236e3d9c205840ca6fb065429f82a8a6f74df49bd84230872358a9becd4d1aae10b46a9537ba6f6359a9b6c64f007e11649b6537b8842362a9bcc1c903960f5401f8022a6ef067416d8a34a2bf457c36453758dce08ea9a1c04726854dce0249110a6e30154206536f85de04fa185c30b0eb93cb60e481cb0c5a3cb29b6c49707f54dae02a9369835201ea333c1c90396199a538c1c7136d220e2ec839911051aee10a8a708d671acc35d8630a6cf193c326852e8d3b1e1434e85b6a6cb176c04c80910b6e0d8c0ee5363a24e010499b417382da05cc011536189fe14c29a1c2ef26851cf62de92fc8e731ce439e8630a6bf0edc2fa817503dd4d7631086150e914d6e23384610ce245629acc3b702c207aa9abc5f502c607b29aac4bd0f7e21d29a9c5f502c607ba9a8c0ad00454d3e1db817103d50a06329919707fa02cc0ef427d85020d3413e4a71841a080c538534d87661eba9a5c437086a39d2825d04b1c92110c82f424184820c62414c77f10514d2639790e6a68f0e7c3cc53038bc24c0a99bc5e1266d494e92982f0a68b0df498353438caa08d299cc5e126714c86093860ca25b0e5c990448b8b7a4a9c24549b7936e44b46075341847e0c62414c8290f1d4cfe0938530a67b059c0dd52c9865a4b2299dc5d522254ce60929337873e43ca99ac39f224e12743cd5333813e121a98ec7a90c094b762e9931c936f26dc96e532d813e075a98ac26511994b7615f8c3ea25f141c08149b796564b744db931516e644bc556839103b617542b090f3024a2f4c61b809f020a4ccc5fd82c507061bac191873305c2206c4629105265a3102999c383265e31043549105118e202c983933185662e72997c3930f460b52996c7a326524c7c995c49d0c114ca61c99150a64f0e341a183caa64b0994064829aa6471cb427e92f7a5ee2312990c12503ad3f2606487e185363f2426040a7870e029c39a87e111964c1298fc7a30f32454493cc64d24f21b2a98ec7a322a14c6e2e4878ea63309948bd5317871a0f2a98aca4f03f62caa3e0c09f0f814c4e3bf8c408fd71fac40a53118b9e408a987c4870b1e17ea3e0c10503ad074640687c103a14c362dd85770bf54c2e32a86510f394c262bb851aa60f099413f53058d5a17243c85303873e4542980c5c909151ae635c919b23894bfe1cf81da86ab0df41aa8831077a0d4c1a8827f05c2206c4044355900e20641aa52fd88d6121a97dc4fd0ad2152297cc5f10c0d0d5613f835505c14a3e326928ea5ef21b428d52f5848648624dbc9b716554bce3bd85fb10ca22da95cc39d25714bc611682f0a5df193c1fe482990522322892d1250f194bb61208312936f08044db52e19f321202410c5d50fbe43cc02080ab022e008a3f3c38525c10c1e1d585ed029e1d540f2830710421f9a95cc5d325714bae32983faa5d3175487952e7a24a4a72972c4c921dd4b8e2818102936f26dc60752bb8f8622e295cc79f257126de1c792dd136e1e8c89792db155926de95d92dd136e0e3c8978aad03b617548798105024a0e3c16a8bfb17a60b1461b8c410e6a0e142e2832325c30b8440d88c50f1926de1c787a5187e26ec4db912f18822ab40ed80b50ac2175461b8c2f013e02c405590f30e5a171426f86a7020a045c3c48023118a231c4368859090e165428d85691872059c96fc34700fa06ea96ec20318794b6e89385e1051a4542969c22d05e54b2e27f855aa5931ccc3bd52c788d61302962d1af09554b0e30c8db6a58313cc30452bd89be3eda95dc1fb149d4ae635f9150a54f232443285faa53b171441c529980e245a294ac5f314514a4e33c9246a38b46b43a447c582861f123f4c5ef029e100c3f481e4a27b44f4170518d8d3e11ca882c5c50e5a1e3240ec72d1039439609990f2959b1ab456650d78ade) (ReplayFast.packedGroup 6 0x14c29ecc0eb1bc14f5e1759336a7ab16dc04c9286a7a70aec3d753d1872a4cdc17593cf8bc2449c146879ca5eb059497a53cd8c4618a436f53cb87660f2a9e4c5a7015602729e3c2c706254f160f7806922054f0e1ca812f0162075a9e0d20b03d54efe3a182f2a77b018c0bc53bb8072022a9dcc66f0eb94ede030920aa76b1a1437953b38a1216da9d8c6d918d14e7e3ba86f2a2af455c9cf53af85920de29d6c06302fd4eae15e87a6a5db05c497653a982fe4e9e16480f705e14e961c0878ca747058c0db53a1825a0bda9cfc6750ec94e7619c8058a7371a8c13f46d5845e0bc2133c2670daa0a6a9ccc367051d4e5e09482f08f371af43cd53958b3a156a9c9c6850de904560b384110abd044608a800102214e462ce85ad09594e2e23f8ff09083057c420538982b24b8a9c3c4cf080612f29c2c4ff24754c6e067931a9f334c047cc91eca70709141315381a6e244b29bac3eb26c14dc68818091250d4dbe3a182f4a6d704740978022947b0cc41938a3ca6d3175c92551ed8b921ab48f65365803e034a9aac46f250d4d1e1938b12a6370334011512183de44840bf5309915620d2982c6a916f134be1648022983f46e460f487f8bbe0e5c697888121e621fc0ab811d004509ce236846f04e54b760228466a56f43cc95b81dca5b70e9c1d18b12a5a701b423152b7808202ea954c1dd21e60104903528b85960de2136c379225209b4318528783de440c942c06901a949ee02283fea4b7006c0bf52598dce08a292bc71f0c6120ae233882b08bd492e1f584a4a457025c1394c8d8bb632328f6c0a523b7132c97e51158d5a44528ebc3b706f147361638936a3730e5c69751878d4e137c87e91798d4e4c6a88ac0a504fd43962439061905a2032814c125072e077a804c39721e51fa61d587e8830316b40c047cf80961f3a482c4231209128633584a09f7719849c04f45838a4d92772c05326d136d6217936a9b6316ec984415180b605420abc00b02ad0a0632982809b5b13fc99f473d898e1cf26d0c39d25b536461ca92d2895f11142574d8180663eea451c053114535ae02f90609ab710ec94245538cee154a13bc06304ed35061c493049a5f176c8724d1b876643fa681c381222933d681487670ede1db48094881838a220243fc1c710fd0b9e1c881da81f30b9c07c48fd8ca623f2670c39325b9332e2f093468833116c915407380e61062663c04b1dc933161d99352997717cc3024cad83ba4d8c05d4c8da1e607740489162991704c40ef4a71847e4862140c3f70bbe0a02410c39b1041269e6638cc50b6d254e1cb81da929b17cc3d28606926f05841db8312925b440c4db449f87024412248c491093e16da482c02d0c6e197c482807b0f921f1c43791b724b615a49b849058cbe00b431b857d0ae6473492d49038bd613f49aa854681f303e46dc48fd809249ea47cc06301ee06ac0bf44a1a496128495a48498c9a4a2a41dc2d30e8d200e12982f487cf0f9c11d40db80d2036a3fcc05f0ff1199e01b86432369197600c91da8b570d840ce85a3a4ae1fda1b4c49d09e50d8632192b685af0f243d4425981be32320dfc28d093a02f20cfc0e301d232ea02cc169036d013e0e281c7009e24b410588f8809f07d41008902807b1c1c32286ca804f0d8402c8d81009e32b42298d6b08ba368432f8d91083a07240e38027107646dc925876d1a0636d43bc80631a820c340d78178804f0d8402c8d81009e32b422e8da11b22009c6ad803d1a36190c01b841d0392071492d92a90a1633d401d813903620b5a027cd91009e35ac02a80271ab600f468d803706c210742d585b1033e340c2ad819500f60d8403a804f004e118c6b58d5b083a1f243e3886f236e4a147a28db123da36d20cfc0e319c201a4539404f804e356c01e8d1b006e0d8420e8d91009e4b3c0cf8cf5007a346c02c8d8106c211446d080271ab6190c01b841d06ee16d40e485ab0b621f24437917d24b646e4114888b0a160b4c0a980a51995067e02c8d8106c211446d08d91004e356c20e8803009f01340279008807b067c01e8cad0012010c333419fa712067c6568d9104b20b5a0cfc0271ab618dc10d8361083a07240e281cb005a067c6b583d70046364402680711006340c67a819500f61f24437925b250a142c9b78db0833f009c03a868106c21004231402780b2360432e80591b020d8422c8cad1b220da467a819f037e346c0e581c9230e009c2258d6b00aa115c6d0865f083a071c03d87c70dca46dc9b8924b0a76340c0378d2f1ece0bf412981bd02f90da60df8d1b009601646c083611b22115c6d081c9038a1dcc6d8852d26dd06fe02c8d8106c211646568027037e33d402480591b020d8422c8cad004e115c6d08d9106d21dcc6d84369837e33d402c8d8106c2115c6d08d9103920714296813f05d60b5e3bc8d40837f01646c0836108b232b422b8da10c72112c6b580550cbe364420e8c8b037e49643e387730ef21db48db8db11a8236d49b8924b0a760b5c9438d2e86c30d84538836919c201b403085a286d30da46ad80591b0224dc06f8cca8cbb24dc66545a39ad6168c6564369838e26dc1b48cad087636421b4c36100ce35ac2108d9086c321246d083611ab629c421c8d9086c3197466588491b420dcc0e48361038a072c1ea9187051e269c0118a731b22)) (q (ReplayFast.packedGroup 6 0x3932a3bc431087a40c2956c507255951d645d83f70f6e194c17b52698bc2449c0488cac8d9f193493486cea8e7191c32582f2a8e319241fe546f8b8216f42dd8ab0a8db15b42bb8b40a76715b42bb8c70825f0e5c097804503ad0b2e164837105964ecaa35c5df094951a629885330e820feaa33c21b043a098a878c345025a43c2535c0a314d54ab616492ac953f08541068a9e84db0e54136538ba716401aa32d069212e10c472c546391fa0bcaa30c64f07ed49ee327927aa4a70e549294a5d8b022972a2fc0a5014229d252ec56d0aee2972a2ac1ab03dd30762b6857718395106034806b278d50b61cb81c51a5f44a469783788bd317a443c54098c4218543a153bf843608849df53f98aee2d1a9dfc62f0c3a4efa56bcad70af22b72625c5bf0b7a16ec62553f385ea1c649b7d3f326dd496e009925aa7e30054004813ea7cb17b40a781e4a7bb135c9c953178c5a186c3a4528f99964a3c981525784022c1a121c16504860c628bdc1db0e91447632a874497cf4474a208be6a23b1cbca2f4dad8bb636b22d5c02d0b553cae2ed81dc9dff3cac77f87771e7d361e7958f310ef23bfa068c6d701a218c23c8c0b10246075a187c30f0f212b2601c91e4954b002c9fc4a918016002406948cda23a495c2db40d18cba007c068481b9522082c5e4479181fa1642390cac90416309a2c8c72105a10b86191902a852f1e444668da10f22233499b936319960e7c0e2878113e627dc5528a65022e0a5c614820116a251541604297970e1e444668aa514ca4ce45f48383224e027c99b810526061a8c6658727073e0b5434d8c0716a20b140e1940905662ecc1329307018645ec40288090b221f8c883881b03ca0a5c18082e0954b08440fd8c290d362d42466c791159607d4103820b16a2299461483b3072620a61a383ca8f23321464387911852082c108820107022b2c5328b51119a02d48b28c5518ea137c2e486a7257a4ec45d983b926a631a427a8c7d08d617ac6c384fd105123363c88c2904022d441088a6504162b2c6428c8713ee2e1c35482c118d23e6462a92a117d22a94a168d028f230ae49ee8c87190a2e1c35488cd05ce31d42e293170f2209941598bb2a62f0b9c3968c748f23321c9f293f10f21233653281fb16a20acc9ee83b3190a2e1c6438bb304ca4c5c5f488cd0e5e518462a53dd85722b2c1038a6503ea2d441d9932717d2321c9ee82b3190a2e1c35485cd176609943978790a8ab512c1dc945501f207ac1bc826f1081512e99b811728aa4d62552d35928c6512a0ecc5df02460762538c15b14e129ee552820b040229ea552caa503ea2c8aa31c22128c523061c08321253a23048de546386ba0b34440931aa62f0d0498b5461a292027ca004c8b8bb60e6c0588c8aa8bf1cb45ee545d813e449aa2dc93705424d623c5c6a90f1551661bd82e0a8af1aa468141d981660762a2ad3632635514e14682c0a8a30e043c7544fa72e4eea8dfc679237d4d562d39354a8130eac603478b8e5e1e2a374c6210dd14c1640c82e09907002c00d813c98a74cdc9b1813c8d374c0c665839f0f0207141d993cb224e4cdc19d80f905660ae434d4b85875e0cec1e54b839706314c5c286ab19052e0e5c186a726092e0ea048b82a89b0e741bc544b847e512619f89368b27175c25685930955511e32987488daf007400b80d08d071b5c34186f28ef71d542b4877aa88b006c00a80d4913f183c44f459387d613da1acc29b0fc2204c2c98358a887185c3a254418e6631ca845c3a921151c7638e8744a87f010409b543d8e46141c1685427a87a509c5e4543d865a0c8c5f8543b859e0c5216fc2c505bd50e69a9875ea86f189431586dea86b006c00680b8a867006c05c44c188d6132c2605429a8522ecaa18c2cd062d50be330823ca85b0e8c6034fbd885e19ac7de4731883a13da394c75f0cfd184e39487310c2550ae3388630a8534ec464252c98ad24b22a13c327177d05d61db8174a84b1c649ae875c94e30b34538515f8a061404168429d8c9a457a14cc29d06a60a62a11c03b026d508630a8744a83f0564168541d81fa0b42a0dc6470e895066229855aa82f4fb43d75415904a0cca9ebc39927ae0f2aa09cc070eaa31f2401c183036903767538e2b01ba3bca17cc80305f150461be827ea81f002409c53978026002405d422f845e4e5aa06c3990e7e17643ce515d87ea04d48ae4a3da81a28f45f8540d98520c94532540b856e1e9aa04c6ad18a1501e13780ad22fd09e613c878aa80b1aa43c8540387d6457260bcc171f32304a45cc64d0d91208e41188b8a8030e2435488ad24661e2a90cc06123c1194632886c8854f0a9c90c53ff89fe175c1f5852ea7fb187c36453fb82e205ac011528b8f064a2a8c2c5d723094fe600480d4a7af4f5c66553f787664dc29fac719226e1d0a36ac397025e1b528a5c6d9018e1eea2a4d14b0a914fce178865505e9165642a81130906165428b4791871209fc9198790a5db0edc97651d7858e475a9f2d3e5190d4fc604f914884fb0294356827ca7cb4f9462a469b8d360de29f7c03b02714fb62ee86bd0f394fae022922683e717d40f953e98766440a9f3c5d709494f961c48d41246644520bac5f502ea07ca9f1c6790eb94f863aa84fd0ad2053c2a453df857e1e9a9eecacb01422e1a9edc5af0b42) (q (ReplayFast.packedGroup 6 0x1dbc65b40eb81d606246b6867f0e1635d20c4c0eb0096195c1ea87850b660ddc2d485a1043646fc0c4867f0e1653820c4c76f004903ae02580eb0b52195c10d83d50b421e142d98377237e1dbca678d9c81d7012c07594d300ba34a43b78d730cea35bc0c4889511321b9418d88a319b201a46b284af01d233bc661828701221f3a0c4cfbb088a3592075d4d30dd619fc0758d6d0dda35bc33a94da81d7534c32b83d50f0a16cc1bb85a90b42086c8df86770ede36fc37680248097017412a8c971a4a062469b94d301d634e433886771a7e351430894d30cee35143388d3f00e2012c1ea821b0462225444c86e50636228c6698d3d095e33b407b802301220f92118d4d30ce234fc3b2865081d703ac12b8d3e81d7062469b94d30cb6095464b8d2500a601742188231051234ec32888950dca46dc11d8fa70522334c034920b01d63302328cfbb1a8619fc3858d4a851310c43c287810cd23eec6a182890e1a1942334c43100a62254372823b052214a46a287f919a601a490583e581d23302118c6eb0cfe350c3768d450cea535c6a44189831234e412b8d3f04aa325c4828d3c83131e143c1821b07ae062469f864b28550626692805d04aa325c0c48d490cd20f5c21e82310cee35141f2913f0c231bac376867f1a850f96029889906360f940d28d3c84631e143c1821b0c6208c467d41898f06155c33c875a80bb09541b583710626095c02e8c971a4a34fc67e80530cc206246a486111a4e34dc667889906360f940ca8d3c999f1e0c89f86eb0cfe44c46678d429a4f095464b82571a7e1e0c3c08d5d1a8e349c116911c9abb1dcc69e4d278b52086c1ea85a10f0a16cc1bb8657237e34e49a18ced00524df469e4611887a10c469b8d390cf2534a0c4c25500ba325c692805319fa095c69f926110020c6c30887650ece351c9a18ced0052062267dc7830f021d9c88e8d468c23095c02e8d3f04aa325c15d82891a8618443b2c4451a79184631a8d2519fa498437288950e9e198430886870eca333e3768d4480bb01746678cfa9a0b1c543d44cfb84ae33e63b88d8e999f1dbc02e467f8f0a1e0433f47658f0a474a33fc2890ca1017612b837106d60c4c12a878300ba19fc9f18cb68cff0f5c3c285b306ee16a42d0821b0cfe34b467d8d3300a2064c33c91bf29a619546938d3107ca34ac67c87c88cff014c33f86791b52341468a819310020c6c66784451b390f9621e83e48cff014c1eb87850f06086ca6986310caa19fca7187650f0616a42d7875d0ab919fe33f8d011ab2369c0c9802d00f61f246c78cf990de356a33fc67f19d7356421d8d8e8cff111421e8d5480bb095c1b8836b0626095433f94d329d6017265fc431087a353a02ec05d0f0632fc3ae8cb6997f33e46758cbe99f31e0c3ae8d0499d70c040c98ceb0fb634546b44ceb8f061ffc40092430636498c03d853b005a1d946ae4cbf8f06537233fc25500ba095c1b8836b0626196c33f8d2d192633ec6948d33086232fc3e391b724fd32fe0c9843101d201ec65f8029050e33ac9a194d08cff095402e82570cfe19d46d48cb71a0a35cc2188d150326200418d8ccf81d201ec3ba8ccf0052371c143934319f119fe12b837106d60c4c33f85a90b5e539aa76cd8f0862329a308cd2519fa34e43088d48a9d753a46538d65084a3552a74d4e9193610bc6a754e9884210ec64f53b98f064ee26a8cd511aaa10d46bd54e78ab61d7aa72cd3d085a34e2a71c7751b8d354621c843f1aa129ee0ee86bb8d7629eaa70cd4b0ede3732a66d4cf299a34f2a6fd4df084610b46aa54df9aca10e46a754dd8eba34caa6dc76f1ae5536669c805f1a4948163019204a9af1dbc3b68d3ca9ab18543ad54d38f0a1e0c10d83d50cae18c2a68c7751a61533e3bc876d1a9153363b78d9ca99735a46ac8425195553263738666a6cf0e4c9b3413982724c9c09f54c78722075a1f3c66107cd53161a6829aa98707bc4db54c18be60ecc0f754bfa97e530472b4f6585b60b747b254c1a07a10ec83f54bfa97e39c42129056a97f10842178e48a97b1b9c3ed54bb80c2022a8e8c66b23a1198e33187b2a9730b74823422b806e08aaa5bc5f1259552cea5990e6a96b175c297540f802a503a8a2c03725a245141f454b3a192143c83154b1871a522c1e553678f461e62880c5cf220122969b386c70f0a22929d2c8b327490d3e2bb872d0b921dfc27e85e5261a2214443811321f6145c3c68789069e11dc43c54af87261e843cd48b786420ef243bc877116d52b63389246a9571b0439d879ca5ef4a7439a92f6a79f0e749e753e18bda4f8299fc5db267d241602a89049b6b00ac6da4157838a055a9f2c3ab27c929c619f8a70a9530e449e5538982364e22a53c5cf1975154e0388552a94b00ac07a531f8ba64c7a922c0692489528e71e84351ccd5286179919705e1527e1c4878ca93b006c09c52ad82324ab2a4dc09306f137be07780e71bdd526673180e31e3d525e0379216a92b004c00480b6a4f719f431844a3894649ea138c2710d41524e71384231c5152467fa84251ffd523ea3b94799c7a51e4733548d87321e72a45c36506b60bcaa44c01b001a02eaa43c0fb027152162f0879ca907025c1bc5481a44e12aaa3fc43d207d475e0e391d6a8fb4dac8795477a8ee41342129074a8f751dc71e94798846) (ReplayFast.packedGroup 6 0x117c4db49a58f46241c33f86290c360f5c31683d50d8e271c22f89af136a269435389b723d2173c3a189ab0e5a408486a87792189271e3d186290c361b1c4e38d95038e07140139135122325040fa8910938f1e8c4838019003e334c68d8959856603524aac955138e1ab44ac49558d4e1aa44aa4cd38c52186c3638019003e034c65f91351282275c0628cd319be1de466e5135939e438e3538a04997f364c65f8da2920f241c6b0c3c90c11241e1e48d610cfe004487189af1f7636fc2f986050ba617542e8870f136a479448389a50d4e028c76c4fbb8cfe3eea871c019003e0adc06a8fbb9a3626da6b0c3d707aa096c2314d4f8be2156a6a6c67f137527ae1d990e28e631e043d4470f8c52186c24d8fba8dbb11d41f4467f8cfe3584398870f0db91cc64f5871513d60f541eb870f26f6358433f8d4d085a35646ca87309a9b474c4f58715083a27ac6b083d507ae35346a7913523a51c3e12f870ea3a73584387867f04be1b726b0c67f086610e421089eb0e1e10741eb83d504be4dec6b4906b1b2a46524f5c67f0e1e0f5412f89eb084210b482f49eb87ae0f5481e8439210d259e2f988a18baa181236ec3d707aa1b74819843f205d1b762168427208119fe38783d523a619fc12f8d608cff1c3c12f86dd0e2a43048e9842307aa1c3c36e867f1e0a093438082b51fae414425d89668dbb498c1ea83d726f6474c20e86dd084649ea36ed26307aa1b7233fc3d50cfe490c93186dd87ae4dec20e9135218119fe00c801f01aa474c211924307aa19fc9e690508cff0a4433f83d523a6108c827865f2486004420e80190e1e022c00f86ed0d2a09347eb805f04761ff445086dd0806034c4f5926187724d4a921c019003e0ad406a467f883a4984921849d0cfd49fe2cd90f2a48749fc92187050e124302921c3d92486126c1ed92610e1e49fc9a192dd0b6d3a5e2a18e96a5bb107496e84f6a687097c6c752dd8e1e006400f85f301a6097c76480df1e4549fe93091d3083a0f5c1ea842329be1c3493dc3d509ee365482b5243a4c2107433fc67f24861c2486091d308460f5482b526387ae0f54a6f8d8ea48718a430d86c70f02490a33fc61b0e0a19fc92152618e1e0f5c1ea825f26f5490e27c8d952581474e8e983d707aa40c4387825f20ea10d4834871520fd481633292b4a3a70f5c1ea9031083a188c30d91d320d210d43499074a3a70f5c6b28d63083a474a373c6e72355474e83f91359b2a13da6b0cd61207e108c84b4d618852107c826470f87aa0f5c89a913f083a188c30d869307aa0f5c89a8d61227e1c3ca5f513fa8ee10bc222843b206544d66b09135227e1c3c90283d707aa474c7d3c421085a38fa6b0cd611f4d48161eb83d528f144d61ea83d7083a188c30d913528f61a4c73351358c36188c20e83d7240a108489a52058c36188c20e83d51c7a0f5c71c842d0d2638fa8e9ce39237f10e4727513f87ae0f54a5f513588721a4c727511d893a0a3405d4fbb8ba61b1a7d3c3d707aa3e9c71e8e4d083e39627d3c3d707aa3e9c215843720613e9e1eb83d5207e10948344f858f0e1e9a6dfc01926c936561ec83db0bfa17fc2db4d7b8c46186c3494d619ac20f5c1ea8d7b1c72109c71d4d7b886610847254d61887635826b9c2c7072a4bc26b7c5cd25c210326b6c3b903dd35861eb83d5088210bc8174967852a259a6aec51507d1351601c92dc8223073c0cc81109a77185430f86ca9a4f18e4343478f87121aa42df878e991b0e446464cfda52a50e267dc64d0f26489267cc53125d614ca677ccef19f233ec21f8f7f03c63c4267dcf7d03c63c3a67cc42708523daa677ccef03c63c5c78a842d1e1933be7c28f7b085a3e0a676c5d326cd336629f8d06999f20443024cc19a961de46d54cb78316330264fc7750cf6365a649c5a90b5e15646498cb7193e329c181853d17ed33066d38d3f0eee363a65fc7791a85328e227918299371dc46d449058b52168490248a38cda19bc6df8d950ee2351244ac7810e2a0b5a1f3c05307cd1fe633782868cf71dcc3bc8d4686171e0c33d830a8f9f1e043d3476598661b6461f467f8f0a1e0438286c68cef19dc64f8d610882359233bc6771946109c6534677885610bc6bd4669995635a421794ec8ca332fc64f842319350a2621f84271ad1094e3c286770e021b7a0c5c2891aba351a02ec7850f060f5c93d4029848e094c014404b8f064f8a014c2570052012c02e87850f06086c0c5865107ae18c432a8da70cd2155c3ad46698ed636a2328c2570052062ca698d2d04aa35a4a658651050f1e0c3ad875d0a760bf41f2418b831600a412b8d2d00ba188c30a86510cf219d414380e919910a1e6d28d6904aa010c14382350cd2337c3fc841d0856532c44d8d7e8cd30a1c02183630b42086c034809128fa489a328c02904ae012c308ccf91b51102e15c87a887cb44d48e8418b8052095412b8caa83131e143c183d7285500a6014804b0f061e043bc87751b2e19543a1911d05de4f6a075c18b24f900a602580eb031200a4144c7790eea365a014c0290a5a0a22014c02904631de46954029846210c402a94d30cb61de43b78cf11b3a00a403d840b0f8d0a2632b87830f021d0a118c1a9033a33c20c4c04b04aa1de465340eb8cae0f5412a804b0f0a16cc1bb85a90b42086c0758c9f237e))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc1789197035609346ac8d011a5a190c01b866524b24ad236ec2531b4a019c0148d191a7e1e142d4836b0f020dc416e82db1b4e33cc8cb81ab1ab2093468081ef062634b41808665256a1fec8be866704ea22e46d18227199219740f191e119bd197658a86a9162d14466c783630b4216bc36e81ab19e643cc32e8d590a6214445f046dd830a34fc2d4836b06e234040f7824d062634b41808665256a2bec3ff820128290f966b480291a3234fc1b185a106e216bc6c783e503560bc467990f305b619746ac8531084214445e7465d99e600a468c837506c600fc9b6830b1b461264664828f039e09ec54143e59b1e35a40148d191a7e0d8c2d4836b06e216bc680855b036e530c29f8421049a35641898d2d232e0c041798da705ba2ef218ec0e301d2337c66482fb0c2a226a188c051112a0c4218dc29123150c4602883c912090c361e48730861716842d7919c860b142c36e42878452142c41d41d598c62ebc36c8c7e832b1d945ce405d8cde1d6a028c0511b56097402e40519b3e0c6c0288d751b3e10b402e830b1a6a0a1c30a81950ebe0bf41868cd907c906560288d7503aa37046cf842d0052348c32f805d0a76474412d8195005632e20eac0511aea367c3c185a90b5e075469a8fbf0636367a0eac31b085a273a0cac0291a461e143c08843108e45f444c888b1a4e09d437586ed0d9236ea028cd9f00a237342d4836b06e216bc0ca8d5f0622341c2ae854100e634d418e830517ee10e421d8dab03aa32e2188c0511b9a1db496a8daa832b01440ca867106210c6e3b68dcc86230c446e6419580a237340ca83118eda36aa0cac7850f06192432e917080a316a41b58417298601446d58d9f0cf21f5c3c2878300ce197465c86490876357a028c67900a2079c65c4051882e341c02e8d9f0052348c0158051032a111403d87c70dca0c2c0258d3505fa50ba02ec05d1a960c449dc8dcd0ee2367a02ec05d062333046cf405d863608741888d7500ba352c0148d2313ae32e401586470c9237246af92d10fee20fc6ad8d9e86230c6c188824f1b550c46200831b0f0616a41b583710b5e0c447df831686230c6c18894e086370bf46a580291a46275c65c836b06e234d418a8313082e35d47b38801063636d46cf49d79a96097c4eb49df8076018c0d5808a93af36ac3bc8d9e939f19d414349cb89fe14ba4e3c4a3288e1e724dfc00d249d26ee4dd89bf1d7e11e475849bf88fa11fc81f49bba1323b2c23d904e803304949784011803200444fb49a38e5a439a008c2150021252e4368856802300444d1491d8b4216a4303401f875e007a47ac335231d004615c801087ab16042fd401f866a4b32008c8f5057e24740088391068e00644fb87a72796252a008c2e707220f54008801f224e178499c80bb093a4c5c3ce491d803224744fb49b58b7e26be41c856d254d26ae2df92a70f1d26960d7855e87ab23d41ea8d4c91eb00644fb821311e9266e2d4836b125925ee2e284fd02164bda4b6c79f0f364ada4b1d0dd21da1db4868491d841a2472328d34b20950f5e32894ca87ab0f5c1ea89629297080c4a54963811211824aec8591111255635e930292770cd41e549178e8a4d22488cccb0e161e72486c7332235241e2f0839f26061e6c35f8cac8c5318a4a488e2e8e97132497e470f8f421afc99446df873e077a33fd1790d4e231c42c84848c53524c218843d1fdd188e3d782968c370e0489243d9870a4b9a12cc2c7066a0ebc189404f898e122a010c8870bf500666a6801909de18243d280210baa268c105891c804300646a684ef0c12180c2d487a5009d006638783d90f02008433f845d09d2006412c870f0cfe13a41ec85d3003e18142f98911073e368495b401987b21e04387867f09d209642e98011003e18142f98917003e006406986290c461b7c2e987810c36449c49a89070e961b2c670804e920f241c4864935926a37640718e8c926b03a406f8dea922f02ec6d080b884b300640088d9523c60962475c0df01c6375a1edcde901d23a2a12cca73033e096464743d993fe28144ef86290c36245c363870f0042006400f83db07b2034c4e7894b0d4e03140138f3519c636521edc5d50d02273c48e838b230d0f662f981c7122e1c3c26283d907b6007c2db836b139e4a1c7cc88eb12c60abc4d149178e1e188c010861b09d21a4a483c1f512751d2e36c804f055e25b2387c3d707aa19fc230825f004119fe6bd80208c5b17c42ac40218cfe26ec316802107ae0f54231845f0e1e1d2c4d184e9098a23ae50289cf13be0e042e486a708d645e47cc820b118e258c48e885926661f7a3a5c99b04220224475470f8ba61e04010804f93460f641ed804f040216dc2f9894a8c5b19fc4dd83d707aa13bc22f4021857e241c30d8021002218b44d28609135624d468d85f3076652a48f286050796174c2e7870f071e0e3409c874b12aa27e44e5891712ba028c3558db292ab186c008823512aa0f54a598fcb204a3d944bd4935803e269400c89071356034c314861b126a338436582af1b0e252c061896c926b26ac00f89a50032241c069893492833b6406f8f34926b18a430d86c7135e361c49a90e3128203144eb4935937e031449a49afa04a43643bc90c89357269430485d109d218147dd85f31b7d269633f83d707aa26942e8881123d2) (ReplayFast.packedGroup 6 0x210e20190d690831dfc2e287b890770ee487f482187721f5a3fcc3910baa0bfc87994c10eca346a3f8c53326e614ba3ebc5f321fe00440f747c78056014c74f823c810b021403f80228ecb024402080108e73440c1ad81dc8e6f174c2f9839f21e60bfc9b190ff03de024400846758cea454434b81408e6301b420a46dd9bde526236dc5f110d51a6602284a307fe194c3ce444d8d32025423940118022113235dc01119191ace008947c84db00441364677802234ba334c0112859198e008936a8cbb00449fd463180222102308c011289517e6008887e8b57004498d4511802220820b9c01102e512d600891608967004435944b180221ce2250c01122c50f9600891de87af004439b41418022050218ec0110c61008e008802286230f3c331430b86163c942599078861712c425a8f0e85531e9c14b425389fa01be2e292f680b700fc1fc405180a2016c188806f04631e0c2d485af1f7e5332037d16f00a3016c34083110052098c02d831100a200a41298715057601bc18e82a907ae08c465e80ed01e908c62d085b300a2094c38a870b056a0aec18e831100b601bc03082a907ae12ac2d785a922e608c433082bf0dd61e041b886391a4e225c8be860307ca022c18585311d1e26dc54f8229126e30ec6068b9b17f2230461a43e5810628321ebc3630b4200e48799226846308c469242a993be0aa218ec0510622016c129899b00df004415f82bb056a1c5438583630b520dac2d08d51007e180c18e91030d760774879919700de022c0ed811707fa1edc30e9350863b16842d48603007e0d8c1b58061063a277c0f7920b14f50c762d983630b4243cca40830a855316a41b594c280df019c03742879f86156a025c5a90b5e012ca73425380b60c4401483630b421e041b885af04a60a1c4ef82f1299a0a263a392230a610a1e14387850b6616a41b585a10f020dc42d78313051234f46958cff060234543fd917d235633c48cb8d550cce09d445c8d93044e269c0f789b70cba537c0f1806723c23372144c37100521e0c1b187810ef20a24178922100520dc41b182f10b421e042d785310e8d0a262d4836b232e34dc21c94c2850f00a468587791a2d094e188818b00b501be64f94e480b7016c12f806e831306241298b5f0d4e2d82129c6ad0d522f520c4cbd716c61aac5f5406f80b60144188806f194e325c38880290f060d8c1b5878106e2093c0c48cb32836223c178866f0ce2465c18a94e9192506266538777192d01be02d8311049e00a40378d1703120a241438d1e831300a46848d0b06ea0dac1b88441087610bc07a8d0d1a224afc1298649063a062466882ab1a3a0c54690829506062592143c0291a12014c68585b30b5216842d791c91a1a19241438d0f0db61fe4690428780523424685836b06e20c740c483151a420c0c4c3406f80b60144188824f00560a1c14482a9063a0f940378d9d1a920f5c699406f80560aa418e83e506e20dac18a802906c60bcc0378d3d1a560b741818bba80df19c43b8806e87cb351c6cb8d311b8e3b948e59290863b0dac1b8841706264ee2037c02b0e22351c692805300de1f24967406f802219043c287830f0221bc8be8845236a34dc13a864900de18c46a189ad0d5226c2154c02b055234f46cb8d6525a201540d185a2855300ac2d4836b06e20c7469c8d2529b20694a61892d136e0aa403d853b0a7a1f1c9228d49126e4ee218ec02b063a35c469483d7a5a21fc4772431d805601546da87c90f8e45f48db92d124ee34c43fc8dc68513016c028871106221e0444787a911460acc0ca428780b60a1ca75867725b216cc2d485a10b5e0a2407489a6851310bc0748cc2850f016c02887110ce2462417d82870876038c66b428781c633720d4c1a91f7901be32287030d91016e014831100b6098c2d4836b00de530c655866919d60c746bf84411b1d01be69f806f082e1842037c06f043a00a468c8cab005634fc3c08d6900aa19a4144818500f61f24437917d25a2369c1eb8d590c860a1c93e43d780521e0c1b1878106e2465c32982f10e890a2669f866919560a240148d191a7e0d8c1b883d7232e0bcc6d382dd146a06a46c743d78052346469f836306e20bc49bb8cf2851300446558d6900aa00a468c85a906d635641eb85ab19e603dc0748cc90082008c048892c80b70c44144805b049a00a468c8d3f1a5a46cc006803b007e33cc6ac83610fde1b948db83e5275a184429d84171ad2363c21091d087cb34b41b5837105fa0c547b384171ad1016e0148d19062234fc1b1836b06e234041f282d305e60bc48cb8d59049a190c01b83131a5a016c11487ef0dca344c3ed8da9009635a21f2cd01051200a468c83111a7e0f9416e82db1b4e33cc8cb803b1ab20934696808b00ce35a46c7842109410f961448311049a340469f836b06e20c4c6968301031e28c2144c05106220f946bf80291a3234fc1b185a906d616841b8851103560bc46798d8f0c060b6c2fc8bd10512105c6d4824d1a5a0c541818bbe8a23014418883e50b520dac0f785110dba35fc0738cde8dbb35fc03082b5241203b4664451186d616a4a61805106220f946bf80291a3234fc1b185a106e214446ac8d8f0c0606dc2fc919705e6369c16e84e517c914466bf84331b1d0f960148d191a7e0d8c1b8871507ca094c6d286dd0a22)) (q (ReplayFast.packedGroup 6 0x1241fe4137804604dc09e80ab1e551b261cd81dc801f003c3b24085801e021233ac00f0ce91b1e00788208d77003c3eb46b3801e1fe2008c00f002119a600786ba8cc7003c359465d801e2332328c00f0cc518c6007865c8c5f003c3184611801e18422fcc00f0bf116ae00785aa8c57003c9bc4173801e05ca25ac00f096912ce00784b28963003c25844a1801e1282288c00f0a210f5e00783d68283003c0a0431d801e0c72011c00f0045189659f8abf03ee306a30ec99b0b5a500a2d1c59b03dd14de27786088457169429b42218baa48fa10fd48b28aa0bda10ec7110e0e4c0a10dc3990e9103468258651215610f4732400f801e0afc37080d083c316fc953929c81a327cc36b8a0101a223c4108899e81a3034499d89ce81a3003c36b861d0c5e1d144cf89f701a22414285821a81a3003c36b899f13ee175406980d10c3a18bc3a281e10437175410e821b0c0908762ea87150c06086e4f385a52475034e2f880d3247d07862e286250c5e1d6c4d6861b044225ba069c7150c0903464cf80d113ed00762e7801c81a3003c00bc5d50be6005c65d401d8be6529c00bc7150c05003e4fd800f0dae2802007c6d701a21ea406889cf0dae034400782750c56187410f821b073602d4363828f119e187431586c7002e0e0404f821d0436007416991b926764efc12d88df0d4e137c8c3867f1f963fac73d803704560844029843d0b45007600b85d5003a1a9c1008cbb1261007630e862f0e8a439c108893703b6236a00bc61d0c5e2634353801d2372005a00ec61d0c5e264c3a189a2801f034436b82c101a6078447588d3129e1aa430e862b0d9218bc6dd800f002f245c4b8400f801e087c00b801d11da1e6c33448d391a61aa41008967123d234e30e862b0d9218bc6dd82010422234c3a290e7126e529c49248d3801e087c00b801d11da19a41dc88d291d7078406888cf852e1b8610a899e86a30cb41c08d0323620d4489e41e181a2276a069c0d105821b5c30e862b0d9218940078017003a02dc06987b113ee253c48086a9014221f446388f7119e1f5445583b921fe4d4c4c880c122b213547cc80f11d763b0c37a898d08622042069c9f70c3a18ac364894f12021aa40508ed881a3034c1e380d105660e4400e801701aa07c4488829681a31b5c069838f07220f1c159861d0c561b24007801d016e189431780d111d62502069c95f03c244a42d482b301a60074943894683c3034c0e3894681a71b844af81e1002e0074069821d043e25e2370c1e112be18ac312861d0c5e03444b4862b0c4a1b8406181f5125244a40e28918925324a4673495f8c5e187431583b30c4a0ec406883c30dae0ae4364894712d2030c79a86a912bd23b61cb812511da44b25e7c32d0c3527e61dc89f88bbb17743ce4bbb80e245625cdd27f03dd21263c9884896c7189c36546418c8200ac6da82dd21d12d860048414962f02542478e10916716fc39788b310712c5627493e695f70e7ca424a9f867a1d7a075c02d01d529ee006800902fd266e2eb899a94e700d46ae4965885e3e9a0c0c5a503011cde4b2873691eb0ebc47a49cb8b9e272a24ac5dd295508ae321822a889b12542264a63a78a44822fcd2a10bf129461c9931e8d670e5c35942cb86de0b2a3c5c3830f1528d62f59386940b0e2488a41818b620602117c345045d1c96167872493ff140c29849f98f0251324edc6d70f5124a636c89da8daf1b5c494899e8daf1b5c10a89f292db0c84162945892531b5c49489f30406251a491c5350a112446106891891b30e7c2f089108daf00742e989f9073e1b5c95c896c8f370ee490d46d78f3623c410886d68f371b5c1dd89f9073e2594502879b07724f3c160479b8dae08044a346d78dae1e8c4cf46d7933e27e4665839f12ca158449483b1077e28143cd89ff0dae248c0fd88d88daf18ac31286e10dae27ec90989da940b1874317933b22f527fe312861d001e005c4ff84e90d26022ca3349ff8c56187467082b90d9527e64fc894703ea24624fcc9cf1253071c3c08928939f27dc4cf479b8f3e1e6a4c1c1af0ab925be196832712dd088610e822104360c7c198832d062a23c44e7898293ef082c48c49e389de47a24ebc5c50e5a15a49d249cf86b60bc409693be93631d342e790ac8dbf178436f49258e5e24924cdc4eb2495250e22c8534926f24dc482c72f120924a61d983932251244e489819b034a069c6fa4913922638b40cc8df69227068c0cb8f46830f244c0c3818d032e3d0a0c3c9131bee061c7014913833606940c88df291c7068c0c68f6e86a7231c465880b0f8650441a983bc91bf263410888e2919f244c46788de922708441038900919f082c46748f7933623dc49448fb8ba24b1247bc20b11ed23ae47581f512861aa448f48eb92261aa447d43db91d60f6a4d6c3a7128d261e0e185ef130d1e6e007801d25721e6c05d49a789d218024cdc20103ea24024c3c46b25ad25fe274860892f350dc1554965838a1e041cf912891db003c00e80b7253e02ea46dc8db0e5e23b249bc97f0e66278a496c35b0625241639689789183132496348b98ce23ee2451c0a501462a2244cc899201e1da481048998ed61dc4862489789ce134c52c48958bee22545318a52912b134426d8a5090ff3e9c71c48478026002405c4845829e0c8c3aa83ab221d) (ReplayFast.packedGroup 6 0x1d540a7884305d23e42223c48113de0a744dc856f040e23cc26281c10efe17342238949294e23ac49489dc888f12044f7829d137215bc1e683d3079e0f442f684bf0a8a21e40a7884b1316236c223833d11d61dbc80b454587a60f3c2a24449921627a40e6829d05ce46e422487a311d6280c43088f3137226142b7832f0d0a1cbc2f688d310ee1df2224c2e70baa073414e86050c12218447989b90bc613142b888d310ea2144224490b890227ba484c5c9097d23fe2e184831296146246dc3cd079e243a40bc3cd07a6236a28ec5d109da180a240c5f10a3a205c2ea860511e2233c4e686b3140623ac2e4829d136e1a9c26c83cd07a2120442a88a927b923ae3d289fc919f174c3d186048a3b147440bc81703ea246a40bc1f71342252466288cf123514762f885d10c06147440b88eb11e307dc4d048eb8ba2180c30286b3124a02d40fb83cd125624843d185610722251424c849d12121aa482748178be21744302860303ee23ac4d081c3038a0a7402885d10be21e8c2b09229091e04142db84ff11e2280a28ec4ed13f907de0fb890a897f0f4c1e788fe83ef07dc4e688171222247c49b8a03266e041425f92a1122912fe2bc83cd130a27743998919097e147248fc91513d2205c48886850dd60eec97f87a9294e4c4448f856f1261205e2ea81f713fa273427691e9102d24de2bc88de9263080449f492987a60f4448c85eb10f2212a492c5d1199e180a48fc3cd079e430483f918920ad24661e683cf0d0a13342234917896a008c1fa853091df01442db4485a48e105430a800907f507de24281f713fa1e7c40b89671215205e10089488f37156c33c82fa890b1214105891b13ba280c7cc896122ca2452242c48513d11b1e1cd87df015643cc05886c68e77174c39d44858f3607dc47788170f361212477c475053a23ba485c20b123523be1e683cf20ae41fc1fc83f700124aba427c3cd07a64a7439a91c2902f1e7c4fe479b8c3a27a239dc79f0c09187614e85791371151630e854488930f341e780790891135e30b8472897f044c426448591be280a0fec03f00ce022a0fbc817097e121448581f703fa23ba0fbc911090a205c25f890b03ee1a141d3933b13020cb426b89e522ca256c355879b26121bd226bc685079a0f3c2e1857909ae111c4278856890b07dc40b8911122e242c1d38475053a0f341e78685090a1a8c3558afb281a258439d898519160dec19683fb077a20d442884470ade160c4f78dad11e5121640b81f7079a24644548855090924669ee8910922f0f341e983cf07a227a434285c30af2111c42688550226120428b86a30e4e2bea488c29d13711216a2e8484897f0f341e884be83ef07dc485490f8d0a111a485c20b123625243758475053a13cc7d044d7853a26cc26b83cd07a2120424186ab013e1f7c4ad49098b0615e446a81db1279219e5b083f8902f0a7426b84c9135107de0fb891a8cff48fc90f8608853b242c277829d13f912fe1c085c9121d0a764ee890b053a19fc4888909098a0f3c1e8891b0e6e0e841db83b9131625ac19380c70db212fc43387c3102e53148de4911921613a44e6867f14060e042e48910922b08444794911879a0f4426f890f8d4e4b848bc490b92120a747d0891a9213082c33f49058be61d3247fc61d10e2151a3f6c8c710b2122233fc7ed11fe26845018905053a17cc30488f70f4a19fa14ec29d1291241614e886190c22522480c5f30baa181a47fc9a1053a23fa3f6c29d098a13a427787ed134223fe4a488ed8f46174c65d47ed93421fb44e683cd079e0f444a48d1b10c203042e580a30906214c8aa84bd0bd627bc66288cf840e23ca430c6b312351fb61e683d113b226f44ea89390d4e1acc6b7890a853b0a7410089a0853b0a742e989dd11d61e1c3d1897f0c1218144e684c50be223b4430886703f607d406288550fda233a43dc4ef247d0a760fd829c908302b405980670045207e2e889a6853b080414e84ef0c121e944d0429d940608040e1881f11ee169c2f1884110f6431c082829d11e327a4371c77f079a0f4c1e885c50e5a1b8a14ec0b511ee169c27491b907d64da414e89b090f713a43bf81c307a60f4448d85cd10f222fc20686a326d220744f448419406080440f84e9246119fe4e6838b079a27f426f867e903f23ac40f8841099613544e24841937a137c4ea481f83860f4c1e8887b131e26f447288f111da207c420886090f71dfc0e183cd07a60f442e4887910a6120424186a7013e26642b0887a8cff028c33f48f78ba2459a478c2e710f721ec2e685c9121121ee3bf81c307a60f4443d87bf11da07d448548ed879e0f4406284bc91d717bc4ee481f8efe070c1e983cf07a227044e885c90bde031440f887a91bf0f341e9872d0b8a470c24f48db8e5a171428b48d387a60f3c0a4854691a31c9c67648cf919e27b448a88ef27ca0e4416a8988919f0f3467083930d46121404f8561121e23449f282d511fd161e2fa92ca8a430e348e7451d8a3a161c29046898d12031c0618b3a8d132e9c0628af48c3b0f441e987b889670fac2eb8127267e18748e385030a0212cc05680850d12119a466c6b506390ca61938329064628ca410cb0f04062fc23fcc5d30f391f5e2f9863103dd1e6e1be83bc8ecb0e7c934470784ca47b48308a048dc341e42a18f8e8daf))) (q (q (ReplayFast.packedGroup 6 0x213243ac3970b0d21a63598c2490c70e945d748618b56501a42bc20d158d21364268c7c90a7179c52b4851a292220451080ad0c622072427d28b0eb521361098a608faf134c3eb484b89a6318a40bc5e718c51fb6101821314391fa61578b808faf139c630477d858e516a3a7c32720591b8e3978bce8c3b49bc1bc460d865a0f622f4c01f292e23d22e3c5f30e75168e1dc883b03de05642d545878baa0bfc8798041076e1f5c04890fe8aff4cdc00791268a8f178438744e189c24ed2268c5d109da253225fd337022e449c9b1881d015a18ba259c3811f6d0fb61f6935a853b194c1fb41df83be083414e41f78db20eb499241df83ee077c4fa4447876617d422389ea879b447c4b641df92360f3425981de879f12642a24281873e12fc14083cf0dbd12260b39127016702b4059802287a7191c3228afa87a3076c1ad9352879b0f341e881de823f047c99b43d187a24bfc50143d18b0223ca1e6c1df079a0f442df854709a2176c8dc858111ba0f4c2bf856d1072183487988e111d2231c04f839b26ea216446b848911c90f4e26891b90b7e1dfc1e983d111ba15fc2b6883911c223a445f811f11aa070c2f444d18b0213422a3c1df09660b9c3be4519808a47c2259c57713d104c627584b2823f17d427f811f026214647a28173004610442c345198bea13fc2ed81c503da440c39c817306d64772268c57711cd12fe024919725de2bea1e7c4a315f5077e0fb89f503be0f3c3be44bd8bea27ac1d99127266e111e00781ee879f0f3c10988f2879f3314101894883bf077c4f7404f8bce013a18bc4d10bf5077e48d829d088e12f40ef8317266e17941e683d3020a049c30e89c10a32044c443874f0bf50c5e22384bd0bca077c1e683d109ba16f4893809f0dc5077e2d184bf079e077c2f28851079a0f4410a898f09ba17ec245888712a221541cd932d0905077e1e784bf0b4621440fb89c303ee265c18b89e10bb6077c2a386ad22ca255a2a3c3cd07a21fb4a2841df83ee027c05281df0736255a1e7c4bf0b4621440fb83cd07a2531c04f83cf1386151c42584828a8f07dc173881713c10f3e25f94c705ce168c428877f0a8e21442e383cf0e9f134c4de43cf879e080c49943cfa452166c1e783d109020ecc88181430182240c4de45c78bca531c04f83cd07a2213a2a3c5e5013e0f341e983cf07a2270426e848310a6218c43c85470386050c3a744bf8b4621441e683d1020a049c09287e90b8e027c25f85e5109a2704427c4dd0dc5008642a8020909b12fc2f28851079a0f4c28c8113110e213c2fd84dd12e912fe0fb89e1138612fc425c4cb13a51fa6092812703ee212c09381250fd20414428884d042a2652426c5e5079a0f4c28c8113110e13742fd45c7824a049c2d185c70fd327043f489748b8f049409381f70b8e212e42589e08b8f451c2cd81270bca13742e38203069e24f22e3c1f7076607bc0a181ad0b8e52a46bb871509e9168e0fb83cd07a60f3c4e489f109ba17942de884d020a049c4f28519097e21a404f80a510c6256c2a3839b0286085410181dd133a168c4a2484d83ee27c442b94c71099215e0fb89f10b7a179426e83cd07a60f3c1e8809f0906214c431854702860854101899d09022512428c1f70b7e17244e1461d83ee18744f085c31385212e3f4897c902f215c4368816908718bc240461d8b7616f44e044bd888e187414e8203097a0b9c14e8843042a24aa421c2e703ee0f341e781db03b24c841ae835b015a4e24317802303d601b403087ab207a395c24c80ef20e512f64f4829d0bca210c42585bf0bca177c1e683d3079e0f4495081d9042a1fa44b989272452451c08280ad097a25da425c94513ca212c426c2151339212e0ec85bb0bbe0f341e983cf07a248a48a38105015a276425ec5190c5e134c434921d22aa030425e484384060a7240ec3b90b5607aa3f4c5c5109d187622387e9295e0b9c99b8105053a17941e683d313d216ec28c8113110e187498647e983ee27d43bec2151341111e22388f28e9f120449e46e38dc617ea2d1c3b30b451b8e4ae848289131ab4244461d89ce134c4ea45c78efe24222b3c7ad052d15161cf85e10d321b7c02488fd07fe193c57d45178c6223e2240c3b30b4648a2224c1550bf5111e0fb821313e90c5e0fb88df132d0a764fa81f7890227bc2248317088e151447881f7053a0f3c1e889b9123621841c889dd018a1fa4481898b02920b5447944bf879a0f4c1e888fe889318740fb43179216159c2f686e3097e0c5c0a488f2862f23c42b386e30bda12fc0a7898b075e050c0fb85c70382111c19e82d5265e0d745018449062d12fe0fb85c7038223c41e683d3079e151c25f88710efe044c50188d10a2d1b8e2b481f68acf07dc14e8567125e15a4371456783ee159c4a486e38a8a23c40fb83cf07a2346ca6080c10286240c4ee44478a8a1b8c47887a303ee120414e89ef1372280c48d88eb0ace207422388da8dc723c40fb81cd0baa48a4082874f121621840e185ed0dc51d3e47887a314051516478829d0a8a26e427288ea8a8b131430444498efe1d3c2a24447a1f621320fbc1f7134211244f4891b088e070414e89b9090227bc30487a311d62774501856f0efe17344944447853a26e424089ef0b9e081c479856f088e280c3d1932f19761d7c4c5894913ba) (ReplayFast.packedGroup 6 0x2f2c3968bc6930324ac893497992f236b24bec59d256125e6975938492ef185433783ff08c50f961f2802292eb306c0638b9892e71cb428d496989ce25a2058c0ab01610c961928a3f064228e24b8c4e309a630ca4b4c4dd18ad0cae2698968864b0c941958bc087cb0f948bf40b1816205ca2c6c1670b1924ae055892a8b0315dc2c08a5e92df059c2ad80670369163e2dd858e92d716fc2de8c5892d31374623496188e6189c30f875c92bf332c57d86bf0f5d25361b393c507c905b62fa83b9220607bc0b685aa9293134c26e8c108b1f16f46264137841a163c09b885984062a023e0c5f71f09121e2bb84868b1f253415789488b1b0574011448789b616f439686a72376231446388c910da216443285fb0b1e163424387c11b61256e0ae8117036d25364a481370426080c4a6895b144925761018a2492b74f0c0928343255a44b40d9c0ab0046059c03e81b2929b080c1098137144a080c4a480b5026e25342a38b3505ce080c5a4820316aa080c57c820303ae2cfa4a6c203026e2d5c10180b5026e2cd44a4813705ce080c5868b490aee253459f49578046021499e49518bce131c986494d8bce131c0f04949826e241e10186c9842a2ca20ebc4dd0bce244442f930c826f071c2fa935f120e0e6c05a8137077209a488181ef019a15fc0b980b12786075c36480470b420a3c1bc82b125861bea170c58d00dd04de48382e10bea12f41d981ef02da27ac66285f7026e25344a4413787664f141cd80d526e2002c09b94c6929f1b6452d494d8bea0ecc0f7816d278a071c9e183e526e2451ca6385a105c525269d594a8928f02ac04e859f0d910b8610a82e123ed1f9e0368022889b3f0c2ae42e1a6a60d9448383d126be17d410a85f705c24f4c1a2831f042a02d41cd844d05761d1c5e68bf5058a312c6108c2d1856305435387e721ce0414a2981d685c300642fb82bb0f5e11343a38bcd17ea308417046c3865a40aa226c1c70bc2449c9818ccb089a1b0c8e2401987360062010c0210e7925167e19266920f241c49ec215041a2aaa483ccc5245d23c62f1890b0f460c2442b8c7c8613242c15f85e3127a332c48585e12652241c1739113061223c44a2893324f125162f1893d1b410176167805c92834adc0498379127f03e437d8afb0c322d8a49ec5e312161e8c18488f191e231f2483c309169a07ec53047d7802a002409e430992160acc483830912161acc2f185e1076648a43eb914703aa036449f8013012202b49e084f5035624f249fc5e312164d8c48383b30726234431792df004524f678d80e31cbd24a652e8c7c92373c94487c0e31cd5241e48586b310990c262f185e11216451c91483b3038a0e4c3c094af0f421c3c4838765272e0f2c049921d06f20c2438b47d78fae24a463d490b9216246c612490b9216243a49bc79f120d242e2f1890b127a24bc49b82c0927b243c2f1890b016a449c0558c2504224f3c6d093370be6071c2e987810f26298445a811708e646b42db92ff0a1124e611f833f287524de3cf896692674cd4304493189d20fac230492f87721cda495c0b1004524a626a8c5e924f0294355827e92431b64916491f8e3e03fc28449118bce031c484c6d9118123ce101820d14f123c61018b4c91af0ee4134839b0f22234440e85ab0c5e4f2488148d182b2045c5cd4863a23e51622f1cc8110c60acc2f148ad8c323eba309c5d10bfa13a447745e38c26178c43188d1115a134446b48ad8c2622b446bc1f5169922b62f188d10c2617cc4568c7f11ee2e0461c887d0d0a1aa427290fc91a32424456c2b910c5184e43182b30bc6218c4568ac70bc6184c43182e726761d1c99d82e711e6035c4688f3f0f4a03640ea8f36915b1acc5634863984a082c61286130bc6218c456891b0be60ee488181ef019a18bc0ec8ac6915b22b446b8ac72676247c8b2891111e122b645686c7158d247e1008b37165a3e6456f4863984a082c61285e30c262b1c431891b84022d32478c20111e1218e99d88630be64a5448c891b0b8a31c248dc8f30c361b8c1938bbc9233076c990891586b64dc2488c5c50b923122487cc2504162b1a3f4c3272379178e63e820d158e080c5a6861312160eec2f188e90fd1242e63e8215184923ce5f1873518e11e461cd879091e31b8c58248e58722242a456cc6317023e6462745e3984a178c63e484b90fa48cc45645e3841a2b1c101861305ce23c42f18af115be2d041c48265220a239446391491016027c45682bf1695178e10188f10c260b9c1d9890922924a849b885e3109623ca485ca2911ce4d62484cb81189e4c545d74903868e52a247fc0b3229123c65a6861305ce23c463184d30bce23ce5f193b303c231c2478c8df225a0494421c0ab108523ae272939291d3177c8a481d9245202b408b862f1039165e2cb92a491a3234457880c7166d239e2cd92a891cb2bc4596931515bd238609281b691bf048c05894c68c27184c53048dd89de1d3246dc7832325235e1d38b4c8d8f17543634613842221a20efc1df0c25234e0ef92968f67077c3d9400783be001a3dac1df0f690be616382f88697031c36c834a90d329844348207158d0d2e35384df1f6e1bc41a6834b221121a643488d291ab115c29747e9989e318c7cc87e891a707ec5a648d1818603145d1487791861edc87a486990d2)) (q (ReplayFast.packedGroup 6 0x110471f48dd9cb651942168e4a9197528c72c48a780920fea434cbe720551c160c28704907313f490893e0902706ec17581b4901752bc61447eba4224bea3f2c35d12591f86166811b25c51f562fa8a308f871f0c0d1818f1c091f0e718818d1ee11c1e9d88bb28e0b15cc49444a9895212ac1fa846f0045032606486d927ca1fac91646df873e178498586de8d974f848d293e48d2f1e6c9ab45c7a6ba4a0a2c2c819106228ea2a4c7e527c914662e190e489830cb48de4119823204a401144838bc2444c97f930324f2332a078ca6501e2295424184c1057a13245168a5b14d21c1c15b8a2e899317c446744c194aa120c26483bb098221a428c85f31a360af446e80c114b628b4527846b146a48548f645198a324682260c4c111da29a2260c5190a92130228cc483056e1acc4a38a5b145e14642c28a688a331e9415b86b301ae0e442b092b919c233b49cb85190c1213bc38293bb136e10544dc44c994aa120c26482b714b628bc2c2c707057a28b2264c4c914d2152647691a089930c2486381050ac2027c52f8a6914b6170c6708ced0d461c9c8ed894b2235120e52a848314d20ae451682b3262a28ba260ca2303ea2842241ca5511da46843d18da10ac233b4670864d0f46174c1c992b70d96024c34b8a450906299a259c579209d120e5b18a2d099228ba13ec4fd12e503c652580f114ca29548fe8483096647fc8dc85c9070228e4196883911961f0c8de827d171228b2259d1fd090647fc2e48a5f09661cb4485935f147e0e8c193861a896717542e48a5f0e5a127c462886d2236041487a90f32012027c1cd8a39145a0cb43568352890747fc2e38a68869b080450d429b82861522111c3a50dc503c652a8a4b14ca03c45338ba3044609f68fe86c7145d088e5d1829101b2137c4a784b3074a0a4452d91fd14d211ac06387df0736027c0558587147e0c9c111890b0162466406a806100da09f48de834d06f60a6c3f08a391026441c2c291b910aa229c241854525ca25ec340846284fb031c235882f106220d48aa88551156130497285850d021a142418a4f07ba118a111c53b0eaa1d7c81393d1069103c65328ba3174e03c45298a2b1f322962078cba701e2289c5248a4081e329545d38a2d070245e446388ab10161f543538bb9145e20ec26f80c10dea1a04052827d06a603c4111831f00ea0a841314bb985220b025d3ca6914960b0449791fc94931e1c5244ba3944a17be1008a4a8993296c1eac4c90bde0f525cdc5cf0a652e561af826f256d29161d883cb2552092c1554a33a082425c21d8e5a90ff523c89f887e94132824522810d14652e267cc8a5a96c71acc51248b38eaa22ca5b0c4d318851a6e3d0869a96970cdc9e34ae3866a4a02243cae3090e2b72406c26f10192d061be837b16c92cde19585fa965b4d8c9079336963f1d5458c41498296052458c48178bca205a460c8c103ff2c3c10981ff163e05b4596820d1f32284c9b18a68965b084c52d4b1f826e28b2524ca431f32292258ac6ab09ea42ba582c5e71835285657186ad16a527ae11f8262901b0ed48e744dba60a221a104c6ab09b60824406930683ff07fc460c21314a907fe0ff882d842628ba3dfc203042628520ffd1f903fe084c58784bd14d204dc58243d584ca0eb423586d91f9108262de8865105a4c3a0ffcb1523f2468c10481ff150227ac0608abf159e179c36c88c10f7e222455f84c70bce16f41ea4b15857e47e2587c21312b92c1698a8a2c959b1aac5664af58d5a3222572c265280929ae0528a6a8d3f1a7c2394a738d4e1aac572497b949e0f7c52f469f8d3e0de2470c34311c124e61da893880330d1400c448982ba1222290c3af0a411afe1f58b148ad715ac4bd41fd889e07f231fc63f14e506062d7818086a70df41a945f9838a17e21cec39d0d7e1e7256fc3a5074e2be2554c09d004529762f38aec94af04245e34a3b86fa46f24a8c49f229e2542518c17303d928765c486a7171509c62388270940b2e64501cb6f262a305236fc235008e010c36f4a018ce215624feccf5217924ee1d7893a93f700fc1ff49f987a61a4a4fbc5d707e614c24fad22326c127864f0855e93e70ebc46d49f18e662d1a4f7c4b5037927b6207866f0abd27a62cd927093cf186489b49e5a72252d24f0c5050eb9276627f89db13b2022a4eec6790ded276e01f803b0a612766031806725951c96282872493ab45bc7e183188e4b1d5c39249d3851214ca4e6d251108e27324e8c5c10b762b124e7c55f0a0a44c24a3c9cf0186251a4e7cb3f018e2be24dcd13f1bce25946f2459186f226e42c8855c939b50cc0bc49c9837a23f423149c5a5aa15624e1c61524e927062d889b8937b07248ba49b98b5e50f41bc4947818a2ea2135c26b128d26ce22284391c7526c62bb8c22933b26c44ce8b1e936303140638ae8935b19bc37b49a98242500a4d3c4ff0ab201c493349a38ce2157a4d0c3271811267e2df85c1155126760618b9493371cbc5f0479b82c617d43cd923c933309a44fc499789a6138c2738c30932b00fc8954993807e01240da43e587ca02bc01149918c2a0ffa4c5c06922d126060b3815d13011ade35b823915f5262604c84728653262c1948988931f098c448846293170ca44c5498d82ee05bc011498b86620cb4518498994760cbc5dc49859842) (q (ReplayFast.packedGroup 6 0x1e0499b85e10c220e7c08b92b704de0de46dc84be82070764081815910c218ba081c3b9103a07bc08b88d10b4a040a027c7c1089208540278cc526ae498460a8b6f17321d9498a8c2c809f085422487c1061217942b2804f046e05542dd832b0b0a17ec0f08885185a3164637915512220afc64441558f82112410a8309266e041402782370aca17942dd832b022705542fd404f89fa15942f285bb03ae0cac2fd88870226136c02781e1056630b2027c1d716ca2f6c5ec804f17dd136e1dc81c70f024cdc2f08611073e041495b851b04de1c9c1bc84bf99962bec385893e889316ec3e081d70bbe0854224853b198a4d4c9af880d13622c145b78c1b06b62fd4399838309a643cc16283230bf6041426d4449842a1f042ef85bb03ae0c2440b93b309fa12fc11b88e9103248a4082806f18de2434269844891d3075c25f82370b764cdc08288e9110e17ec27384d318da52bc60d48e98226243225fc8e9097e2f3440ccc2d1456306a2c2cba914562eda0aac15512190c86132837b0642161451d896d10621c9c403939b15f51dee399877a901b2f346628be28fdb0cfc9a047c1901a08343e0893d198a2b1a3e0c9d10fda51bc0eb893d15721f049ac833d02c220623e0c5650bca075c4838237017a14ec3af8565133e228c3e087a11dbd2746159893c8b8315b42e049b398463314638499f8eaa2a723f6c9d1041a2b1449e8cc51366267c3f64a2b89a607824cfccc5295e178c2f281d7120f2a5c568884503c11fb649e8cc5158e24f43f68161067a4d640eb88b3856620665529445027e06da3f6c93d056608dc3e0c5e514561fb4273873306461d54979477b86461dea2e0c3231165094e2b28252891715940f041d783ae1f048fc41d783ae17042dc82d32226080c24582371501122e0eb85b9222616f42e08ab910320acc0eb85b9222608542fb848a9033075c2dc911313a1122e40c899e83af075c8fc848b05a6241c15a82368917075c16081d70bee1ebc520933923724a84366890707724d4c4b484f5102e42bc10a8c2d183a30542458a1c920f075c4834a41927a075e0eb87c185a60acc24341d7871a0b4c1a18a4903ae08dc9e582b70f8120361068ac483af290495091b914921e1c10182d30566075c29d85e528da2b9c4068b3694930d0c16985f714924ce452c8237281652a252cca4904064ce45ab4a4985a6290415982369483080c3df4a31a29a4f82123c24706291b561cb83450daa00a49404a2b841a2a72406c88721f62d5c9808b348dab0d141cb82c714e2203497a86d50045287650e8b7a944702240dd49e994d6517c56c49e1808a4baa4d4c2c725ea0464406c1cb1019158ea3589e90ac5259689692a129124e5c0c143ab875628fa331c5031351055e2ef81570cc521fea47887f227e25948df4953885641d249dcf830a8641a2124c24905e51a2e345868f063923ce4f0855a905b13fc8ae47ed841a2b3a243c237161d08161c6893a83ff2d143c78adc83af08dc0eb87ed0bc64ce447941d7840a07e411b882d057e080c3df847503fe0b9c99c8137071a075c98a848683af2d4c5a381d7167920b61018237105a2cd495087be92a32cfc36c8b5491cb15dc5a2482d846e083a3dfc20d1501083e1098a24840b080c10a8237165107e65c787bf046e07e4102882d25420b9c1018aeb15de13742bb834f15e2297409b848b15a508160fc87bf046e2394102820f14da254c9508aef15d6254457648e584062ba20fcc7bf046e07e45db482d8406083453641f995f207e499c8a8a8cfb0ce40b48759063219f42af47bf8f7e08de10a8237105a2e3c5cc820d14462a2a2c0d4450b0120b611b882c91bf1884a104237846e28c451588e5046e292405a916517b62fb45ec81d717c109ae46f826b0c5e48724d5c5e515062a4c54a856d09ce26aa472c237148229244728a3094a71c8c16848e5846e28ac1d981c70bee0e4448187a70f024cdc2f09363224e294c472894094a70ecc515839111a202b4059862f25bd292615f8a40948b028c0508b5e948308dc10a8bcc9463083454b4a2b846e084c51c4a27954a52ea28bc517112f4edc90e481580d64d3a2c0c097004508de2c08215041a225c1d98cc506864c9c47885e5144615b415f8acf05722a2455f84d3018e1b6442d8815046d216e432885b21ee17ea11bd22d05320ea411b91cd1539288e1d991130b364e0244bcaab26720e5c95081db185a305461184dd262a0d3c5b781370bc5213607780e71d0a49547a04581841a085442691f70766084c50991b9097a178491493d70b02297c53081050f42214c52d889701b216ec27e930d14ce1b6444388890682044c4559011273e146a508c6d9183521368fb8213071a17dc5098a6923721604508884d1437111c4604a11a372297c2df8a1114aa13741a74a11a372297c39680b50bbe28b4804949f020a4c8a223c5df2452111c0ee49d78eaa302a4dcc327129d26ce2b68577158125ee5c0875516d1131e26385fa90a71794429497398de1b64644494f8eaa275a48bc4e709a62af2422c4d3157d20661cc873f282e220a16fcaa5240d09e61628383106209e440c82de90472114411877a8f97175c48b42798efe20bc41887cb21f609e24a5c15b2861232e49488ca925b0d7491a410386ba040a494c929136628ca494c433087e) (ReplayFast.packedGroup 6 0x80c11180c106121df424d878d041d030699b8105073e4d8c8938203042617dc29d80c1094e1e3405a80ad147e299c51281d7145a139c51c83830ebe47cc2b682c50226297c51084a1009a0d6440e80cf11f21b7427b8499093a107401286a51cde03ac82a435994b6299c51780d90db20ea46de8358894f030411182130bee0a0c25384f50a761d7c8f9856d213d0a0e15c80208183179429d8223266e04149b191270406084c141878d016a02b45338a250ada075c31884e71472487452d81130182297c3ce84a1145e145c03686d910b622bc37984e10d02293c1f584628507088c2f29127013e084c14184a714ce15b452a85bd14b617ec442888722aa2154488873d145e1aac3d642838a764cdc082839f224e0714101802105ce4ce408b833d12564ecc14193cf02ca27cc9ae875b063220545a4859702262c32111c203042630ac5258b290042459446b878d026e308c60d8b99182a0c242b2822310be24423d6c2af14591e761c888508937331424d448b8bca122a3c7c35f22fd1e3605a802084830cfc4a5892b02ca09023bec8c1026e008236ac52d0bc51b2615e80208d6b267c5634611a92a4eea2facf1f1dc2150c78645e780c605ea2cbc4e709ba2cc21acc0c704ca165c1ac45d7941216ec52b45c18eaa2fd20f5c41505d201b40f545bb820e042c55145938efe1cd4959458f87be26da2c2d1f314c10b861708237142d15de1938bc08aeb058c0da452d8bca26ba28dc2af0041033606687ca89c70ce43be44db867226a2254c5d7095109f62e2827c86a31cbc1a842238b7a088a1fac37b07e9130609286d482af46e40ab44a7912a03c224dc3911435121e1bd84c086430e9c19044478722111a195c1c7133107e60fc8b8c85c30b4c24341018202294a137c67912ed08ae54581e18db22afa010c2030656078401082e70f7d0216042910b0045082644c802483c3080c137820303c200845a441e186560afc10181e083ff008c2c692de83c3082401081d70bee1d1c170872d03c223943d390d083c3008419584a705c2075c39683890b7607fc4648865045608243a384e70d5215dc0f0909d218a0414366849b245108ae2dd8b090aee08aa170c20903ae1d1c19584a705c200842fb8b5316164fe42738733068e0acc57b826509c6178c4ad84db2139138e1c184e70b76179408985fb020a221c91488070bbe249c59944db89ea07648a480ad12ad082619582bf004208241018b548413080c27381d700420cac17084a709b60e0c99b81050aee044c1849127013e0d1c04482b303762be424482091669136e1018b0c894f080c01087be85c3008425389b683c30b840f041138b76179408944a784060cac15f832b004216ec2ba8b55094e222445584e316aa1a1415986f3098f254457c44bf9fae413468a8f76845708ac58044a784562cfa24ac7330646208a236c0c51831104e0b48b6a879b0f341fac3a3116d0f5e3548c58875b0cfc4f5432b8406008436441ff83ae1e3c3c681ff0e6a2c22190c3ad17310c5e851904108fe3b02168c15b0fc103360e580cc84df0084573422b8bce0c5a111c5e7098d083609f81c924d507ce0b0941e819b175c2db846f0f95013e27f85f502c6156c9338679038e1e048c2846d07ae4ffca5a879b092207cc1ad85dc8043008402780cd05ce0832066c02112160334027420d998a215a066c3d112790086010804f019a4bfc0eb896b04462d94106822a8447033402792ff00420b9c10a8c15185a3e6460d4021809e033417392ff0042040c098823712e208542f289b51859083626e8b7a819b0334111832a819b083449e8223017a008402781d71572033445185d90f423b1c3869328845717944d78b8a8447008449e94af03ae0834066c5e5152e2b442df8845135d00860668021009e0b9c1158223042a30aa115c21516dd088e273804f05ce17dc97f87ad0d9a2c5410a8c148043083406689690bca2a245678abf157215b42de88a30d560082066c04f019a0b9c08182c0819b083449e83b30446013c2eb85f7122e03349aa8a9d02c24d6419e8aa5244e06dc0dd808904be13dc253852d20090336111804f153a058451493590fc2169406780cd0f95088e106822304561704568422b83ae26aa111c2fd009e071c0eb85f70f02088c49e83b3072627449aa88290f26164ca4a93c102b208ac6dc949b0c5d08ae1d9800b250e05640af85a50f95088e3c0853b05fa1d7c02785d7038e075c4e88223127a0ecc1c9921d045607bc3ce94450b4a1ad4915837905a218847dc852f07d6125c4cb82359f12427c29f9070844727443c082fd0a761d7c2eb81c7127a0ecc1c984950f3a088c11a862f045609bc2d2915f2906440a137c5d7082606ac0d6852f07d6125c4cb82e91cc6427c07a90b320161904838422b85fa267a111c5d7001604ac1fa822b250d013e027826f04460c8463c8b7f189a4c545d643218f82013c13782230eca4cdc082935926ae0c242f29127013e08dc2c78c4d175a300c9d9832109ba0b141d48755064617ec90e87c511090c865bf8bad18060c846114223897e09bc11b804f18f231745d685bf0bce134c4d78223136512fe02787c104de076489380ad0c5e0854611889712060f240dd444989ba2d82137c04f0f82040c0eb815518f22dfc62e8f991899055608183b9038e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8a14bd29522ca0b4c3a3853b0ebe302c63c87550ad21ccc867428980d604dc06086b30f52259a09bc0c10d660b4c135813684a701ac06086b305a6094c616826b8baa17cc0e292ff224e4d8c3cf92b91202332c35c930284a7030403592950d66170429d875f05a6057c09bc137048302d4160415f8f52529c3a3898521d904de06086b305824cdc08b912725fe17543c0853b0be60b4c0e286b70156044e23985b70a121c6c9e7406b8042044c643802101824bfc1dd813106f60b4c29d815f00d60d3ca1391bd10661ef401092c918e901ae99b8105224e4bfc1cf878106f60b4c0e283b702c24d649e0806b0eca1af49f688b50e4e4d74937928306f20c64161831f026d057e0109337020a4bfc2f083bb02620dec169853b073a1c9c9ae83cd2506301c89383b7048104de43191bc826300843114113818203ac0108c870042044c4059337073e1784954820f07661e8490e81ad0795044e2f0870f026d03ae01080c105a614ec14b934d0f9e0aa43d7839f266e2344a1480d901d604c43af834f03ca23fc0af81131f36423c29f90ca80f7107403d41e5a24e0e7c2f081c5128104c68938161067a225c0dd40eb80420a5c9a682a901b250a41cf88d126c6449c99b87af016a02ac495826b09ea18bc28b806b01d61d7c1a78e7d01de42c2060c25303ca2b7c0608385065a0a248b286e31a060ef457385890b921aa44178b3516aa45540988947167e28d4595428995be0cb41ec8b4884a708040f2c1e5057e094a0f2cb2908ee094c060878705a6121c0f280d7133a28142ea812709da04c428e85a513ee48ec14483210e8a17043108f1f1e521b740f389b7084e3c4a190d32103b6049c16880b302ca06d4032892c83cb308c060878705a626143a38b99018614ec0f2875f0b82035c79e41e584a611dc06084870f0e0b4c4c2832109fa17b42ea80c3067e280c27686090b8a070c3bf870b253a22fc46287e310f221b40f28469028612941ee834a890f459461180c108ee171427e85d5073643cc08280b50bda070c60a85690b2611ac60d447784a6112615f820e86b3008406280c317490d3e0109412869720f428f42538696094c1a780c1218e0414173806f17590d2e129834f05ce03041ac80c10696431c0828561013e0b9c0378b7f04ca1cbca00434b85ce0d2c1accc7704ce431a1a5c0b5218e041403782e7069631321a7c25301820b048b28c230baa0e6c8798267820a01ba129c02101821e1c154406f89fa15a403740c184a6099c06042ff80422eca129c0c104a608045ab425385fe094c06080cf0f3e4ae497f91272606027c3518201166a2cfc5738b4908d6132c28c934485ff030414cc021050708045a8425384a62d5c10080c084a70304129826784022be2129c0c104024cdc08292ff074a0dec5a48b55090e1ccc4178835079a441c8aa88ab167e17ac36c80c709aa248448486f105321bcc13384c30d0618d4358805f113e08f210ac0c50429033e3cf89548183033c2ef825305ce45249148117016603045ab8bb7018631e43658283181503068a485df2452045c05980c10f4624ca170cc6d09ca30ca060c02105ce31d4060828382ca4b7a129cc2d0042033c1cf8c2905fe02d40568937058108de602822381861b2a10ac4fd0996170c4c385f519aa13bc2c74203804231a20e6c021052d033e01080cf0bd6035c101839105ce08540e68c8716ae316463c89470f4a070c23585c309fa33a416a87b90a92302a0e6c2e701ae17ac5ab8bb718b2322463c894701b2070c4b981cc842b0b4c15f82e701ae084c3d18ce119da368493c42138042036427a8c8524262eca101cc2d01ae449c97f809f0406083c3cf93030d462ca46118c15128e13f42e184cb19d2261a107c0211851080e06b85eb16522e646118c151856251c06c81c31422073627e85c308d62424672928c819f033c0e68c1b18de0e4429d91270f421d94a44939705aa060c4a38b3f1802053c77141cd839a151c63741cd983204de01092b91851033e0678c1b026e0b9c62e413798de0b9c1699337020a29440108c8518aa2ecc5c385c307060994493880910da2432067c2b9183503060108c07092a2d42010c215018207349178021057203040e6893c8183033c91780c10566083a060c20f0182033c109895d0936214c3c385e3040616fc09b8a5a8407080c170420fa3ee033e010820f055e033a09bc4d3135d033e10780210182033c15e8917004221642df8787026e178c2968236819f083c0608787004204dc2f191650f2202d411180cf046e0a0c0828253089216fc3c38021026e1b521a5c34b18b90a0e42194c68447008405a80c10406088c26e8b348447080c01080b5166a080c0109165169200843c38137069e178a107c0c11556008410788d704062ca2107c021016a45943c381370bc6080c5948c23182a08dc26e848a83af11dc3c4411380da01c490e40eb85ce0cf418c85c7279d033e46b80208183084c06080cf127a1b2450940cf8406084c0678c2d0d9229a2067c0cf0a8e008434d8a24819f4cdc0828a4b0042459499c878d026e308c4d88bcd1292044c18440c18406084c2fb80c1185a2b446448a6916ae146c273878d05ce126c5db80d912d6316463c84f518de205c1848973122213f46c2846b1b064a32060c213018224f41418a128183) (ReplayFast.packedGroup 6 0x175400a83090be24c72037c01506120174288839b0baa1e4405a81db0fbe48fc2f892b90d321adc3c08013002a0c240e284f308e60454208807f04de118c1e9865c80bb017415d811280bb0054184820f0532257c99b8117224e24ac1cd81db13024d7c9ab942500da157a00ac05d002a01bc15b83b1264e4ce499d87a680df017499d8015052214ec03780c102064a8489683b9222613042cd9103240e4954097804302621bac1a7875f0f56213485b90671d0a3f342788643083a1c4c15090df07ce3fb2081c021018201bc02e933b05a6005407592a1237213040818201052e304c5b688210e5a28c46a0410380422c8c1258b42818301bc02e933b002a0ac4089406fa672017600a82b300de0054081805d161a080413c406f80ba0304134806f04fa08045f78bd9161a2d9411192950aed01be134805d048601741348b5b1786029400a80c103f214ec49792ff266e449c3cf85450eca2bf45e38117272e01bc9818537178a10543af81830d4608520fcc05d018209e413e87a912ce07e213ec05d0182005449781f884f301745e6426980ba030400a86c703f22f32129cb0b15aa2c047cc8afe84872f2c5e18bc51f322d6a11fc5f30b45057e0d5831280df0ed42ea81c5073e4bfc66593030c9a1d2446d826912662e5202ec25300ba0ad400a405d818201bc3c387a912ce090c02e815f0eaa2c6460483a7047e515c601916516d1090e02e85c102bf030429d805d0ebe01bc3c387a90baa1cbc8768747024e459499094a72462181486985a50ade14c44db849908b252249cb880280df057c02e80c100de1ea4100896716ad01be00a892f25fe080458c806f1691057e02e85c10a761d7c060801504f2057c5f98243164d09e64978b2925fe2fd424a8c2284870c8c162846d060d08fe1d3860c80df1dec95d83f480bb01bc00a80c1047e01743c387470f520cb4397833f205501be00a80c1047e01743c387470f52261400a8c2b0baa090c3c38b6f18461aa403790e7020a1b34538833f21ea43cc059835d25e9090e1cd90f3020a01bc611423f8baa4bfc09387a90c0a1694298923b0ca6488c49c874480bb08fc060929504f22d5c02e9126847f080411f92ff185908fe13c8c2d224e030402ec6df002a14ec538833f047e02cc03e92f5048601741d6423f802a08fc5389337073e1e041da92950baa14ec0e292a9172a4adc2a284830556236c04a86d10a1216dc3f685530bfa09dc89984610df20eb213cc2ad002909ae0108c8684cf00845a840c18182094e1598014848f1cbc11bc385077a186c2c582788183005415a80c084471ab405283532601075e0108b868183030401087870acd044e3d881cc8183008400a828311ae0554643406b89aa029435585c30e96261c42e8357101e249a00ac06b01824cec5c780c100d6005408982e70d664cec0eb90c7020a158404f839126760b543d282e717c22fb42b4872d0b8a09f4572886d16ca231405a87890d4e2f62089c0c1002a01ac089933b0d660b9c0ebcb0d17c2088c5e04113a6764cbc5f7401581824cec0358237252a00540eb8113024e094a089cbe113722f0200ac06b018208dc99d801517de030499d826b0581005603580c126762fbc0608511046e17cc3ef80ab278a0dac00a9165016a14ec2ea933b038a1adc08941d7818201ac0eb4237818201ac0eb80c100d64cec0fcc2011619075e99d8bcc838715a48e0827c81d700845a7820104cd0306010806b018207e499c912d222646e45d8859b175603ac5798a29172226e49fb8b9681d7008499c8bb123722eac39685690efe444c2dc92a1173e44b404f81c30bda08045cb80eb17221b2c41c93e101ce21c42ca90fb03ad03ae1a191b9267204941cb82c725020ebc9f98246818301ac06082370f0e03ac1d9834b27be4c9a075c0210a7601ac06080eb0ebe0d3c11b87870f560d2c9508623041e0aec09b83450e9d08de010806b06964ce464340eb804228a42cd911317d10306010806b018203ac1738289046e1e1c29d82a9057a2594470428980420a245ee40eb846e0a4c12580ea846f00841908289267208dc5a740c180d603043c3828307224f7c16a428380420a0c10740c181820e4416a834b26724f7a1a5c02117d10a4e01082928643008406082e717ba4ce463940c184ce0304010820126722d3a149c293072e0a5c10081db16850a5e0108c1e852700840608bc8851300845df8223160d099e0108c2726722f22125c02104022c4c9a3894e81d70084591822317e10306010925680d7099c14480c100d603ac94a8253020a049c1254289818203ac359826704a6049c6114267818203ac035826704a717542f990f5122a43ca125c3850e5e0f3460140eb804203ac5d9413780422ff498a8b6681d70084075806b070a1e1c3bf80c105a614ec09b83bb0f56094c3af834f284e372c81691bd04b6092c4178e851fda03bc85b870121d60a4c8458c0684a74d6412981db26420d7490588152891094e01083bb0f0e1eac169874717ce0cfc3614137889203aa035c06b176e030409b86b3252a01ac99b92ff020a2e641bd8bad17261ccc1e6413780422ecc035c0c100d617cc144851d018201ac1298137052e0e941bd92950a761d7c2f98b8b181631643aa8265058a31bc2f5846b12320b4c3a38c7909fa1ccc2e18dc31b8a)) (q (ReplayFast.packedGroup 6 0xf360108af2876b00845c843a7804230121d2c021165d0e860108b12873b008452343978042304a1c2c021146d0e0e0108a6486f70084570436980422de21abc02116d90d560108ab286a70084633432380423192190c02115750c1e0108c50858b008459c42b780423212158c02118a90ab6a04888e854304b439f8532853334046c7853f1ad10a5e03092d285272a041058b288513084490042818baa444c01e427d8be223da125c7830f0a0c7211bc0990a5508760108a9b04162fc20fcc0211035079615c801903b1076e010872083b30084565820b185106ce0108c0706462fa20d6c02116a207d4565401980ba00541a28019024a0c24164912d0f2206ca0aac5d5201104560108aca80ff2614100806f80de2c0c3968b0a80df1cbc4f8403d802a0c2401e806f00d617c42ea86050a3a1ea2037c03d002a0c242ea80d3007a01bc00a83090baa01fa037c06b007a005418485f10baa01ba068c103022901ae99b806b224e045c068812f80fa02ca08ac9fd19ea406c3b890da82071c9c4468cf5217e1ddc80e40d1802a0c2401e85f10e7601ac2ea808900ff13cc91f406b802a0c240e2803d0be217543c0923f00ba449c9b1919b0b6e141427d93370e764bfc1cf84c501a201fc34083d30e921fe4351849d082607941d0806b03b20cb42bb40d1802a0c2401e85f10e7601740aa82c080ff01fc00a8309007a17c439d839f02061fe489385d5002a0c241b4923e80ff00f489385d5073e017400a8309247e040c3fc849d0be21cec3b286a3266e01fc0d6831f038a1e049b1919b0b6e13ec08292ff098a09f437e833f025e0e8403580d1022a07665a083bd106a22ac37a820116a904563b987671e52038c7374103807a4cdc03f81ad25fe0e7c89385d5002a0c240e285f10f0248fc02e9363233616dc28289c7020a1cec30287270f264d7408a833f11e60bec081892501a230ac34281db0af2308a081c1d9020630245a083cd17d9040e4db86850402076c2bc8ad71606040c58841db9cce038c79141d99856308c60a8c0f16de0f7c35584b2822b00f497f8015061207142f885d50f0248fc02e912726c6466c2db8727266e01fc27d81050e7623dc19f806b01a32d0410080d082070e0c1e640d196320f34586406b96522f346118c1516de30ac60d838300d501fe01e85d5002a0c242f8923f0e7606ec144848909e500f603f825f00fe0054184803d020603440ec8021039a1d1c5f38e8300422f9c3a380ef0e2642d2081c0d100fe1a440e6403d80fe4bfc01e810319964d7410e89f8820701fc0818afb0e061eba081c07f007a4bfc9ae871113f100f699b811725fe01fc02e9127073e178400a830901a2332c981935d0472050408a80b30079034603f87110f5d01fe00a830900fe040c0fc8237035e06c406885db270a13fc0ed93211b5a276c1ae865324460fec89788410abd03460108103046e06c40fc807f0e8e2f9c06890dd21a230f421f8439216a4194134803f235108de0fc8015061208dc0ecc127270a4c846d681d913c108de01080d103f2040c18f807f00ba0054184874717ce3a0c86e823726be4d4c1d080e901de3b7485a826920ca10f41258c0c846f0c7c19f8e8321ba08dc221843d01d242d483282691db907660ec81b523b202b42c641f9802a0c240fc83d1050507e6044802100fe2f9c3a380d1002a0c2402e8e8303f24d5c0b19261036a0b0409180e901de3b7485a84eb240d07e60108be70e8e073415a81f884f3177c05980230f1e07720fcce8301c607e210ac02116da305c6134103802a0c240818279042a176c09384ff2642276c4bc895b036e059c05942158042034403f874717ce085486e877921a109e6044810283f3035c79f41038042034403f8015061206ec0de8169024e509c10a40d18f5601fe02e8015061217841cf9337224e4bfc149807f035a0344665935d047209e40e640d18f5e4cdc03f81b125fe0a4c14080c10e2a090a03fc29325fe4cdc00a83090206332c981864d00fe06ac0fc407f80ba040c66593030d464bfc9ae872705260a04893809f266e04140e68955272e13c48b8829701a201fa14bc0210c5230345b8835517a1040e97f829305024cdc08b805d224e0e7c00a830902064d7c9ab81630f5e1d9435e93ed0166509403687150ac5040e8939363266e045c081807d0046025402e80b30eca1ebc0d592ff052617843c0801506120a5c14c88d926ba079a14cc55f284a236214bc0150612071414b86fd049a0c6214bc715018233bc133410380424bfc1498281002a0c240dd81690912509c4db84f102050a4e8939337022e4bfc02e839f0bc20054184829719964c0c9ae82390946050408a80b309060a4c0d8870d08cd0a5e00a8309266e045c97f91270f5e0a4c0d8827d082202cc2a2871508cd0a4e00a830901120a268939363266e045c4ab809525fe17843c081c503764a2413ec465079e118a13cc14112aa157c9cb9170846f00846068b7117a230ec5fc92db046d09a624c88c2849700845b88bd1187608dc5fc4243919624a41218a33086e4132121c44328fd0856010874710d107e69ae87490e32079c2af412fa91202ec04985908207232c494900d087a3fca060c021187901fe0108c0d065a2f4202ec2b900b901be302887b0f51017602e85d5002a0c24069805d00de) (ReplayFast.packedGroup 6 0x794013878707bd079614884990f0e01ac375933903ca0d3c3af81d7022a02841cb851b01b2008455292271db5146e06c80211e7106b699c81ac89334ce40d68787198a0f7e24c806a87530f7c05342d981321f9a0e8d147007903062c180a78182303c0538a4f05b2074217ad435287d0b6616c8011136d0b6660780c1a2860eec06082810a350b0e1dd8130857b258c15e87670ee6434a15ed0df0ed243020e8c2071559029e4db80c1002223b41d98aad1882074415e87a509a22dcca539327185e30dc0538bd283a30ae461f80c111da3104989929517f600445568b7301424cc435485cd071607041d4826515ca4c640e8872705b20b0c0828bd3071a0d0c17a451b8422293a28cc8a3151d145e4518ab101422dda288c18701e113ee2d38604870b0e1414f91d714f5125607994a0879b0a440134397818e080a1acc38d15c50d5e2ea90f521e64eec03081f080d71254035838286ab0d5c1058a88858b0d641e680c7058901ae135806b056d07e61cb820b06a901ae0fc82bf05a601ac0ec41f9857e07e499c81d883f301ac0fc4495892a182a1b4c09b06f1029645180a506d1125615f82b686db25bc49542a786da0a9a245c3b723ae07bc0b5894c88930ce4224448786460822241c4830916121c24a8e4c89cf2c7c5a644e18e662b0a26ecfe90275134e30c94d48987237c94143a5872e08041d244c1a25a00f2052c0a501420d52198c275066112f6332925c8967175c2dd8a8c894f272c024910088ff3adc83b847f206112961a082f0894713642728c5689433b3c076909c89371b0446644998dd604c219bc3371ae5125624584291ccd122e2418487087e109c7274487888611044a9448391ba5194222842f20d5116e22d8c2a890312040d3818f1f1d120680881911ee111ee2ce92aa88ef14f429f8f9488db0d6c9cc44699fee401c23d8eaa88b728445cc4447a5de0fe441b85dc881b167c8d743f592fa48fa09ec4ff0a0e04f21ecc45303cd0f4636c8c00879f3f5c82882951e090ed62e08c24874f182490f8602870f153c4b085b6850b0a141bc427f83f6099a080c10106f107461c381d104fd0e160e3829f275e16aa17fd0fd0819009e01382b305fd009e1598385004e23b457c40278566009c5db4139954a04e21c2c02705662edc15c82bf05660e143d181f503f62a2c24180f0870b0acc3d181f503f6174c5458a2f266a48fc00a8bae804f0acc15c802716b1068674881959d5606847654027804e0e14354878705720afc1598195074e035c1da856101b2251c79a8f3b0d9a127479086ef1e62097c0778df0876b0f641d3c7870be6346c00883b326e251145528139074e1b342e88604874f1aa476c8f63039e2a2a0cac027070a0acc35483a7118e22ac4758b9d175225fc7cc8ba0804f0e1415c82bf0566009c35483a7118e22ac4758ba909aa3e645d086f510221a04920890509aa1aa43c380d7128e1eec0ca8f1907d60e8441543a790fa1e2c54591b9171d009e1e383c907860e1415c82bf05660ed43c386cd0d52009c05e83a7079e0f4407843cf8be633145148cfd0bc600943aa8b92874f1aa406b83a707a22e74078808907b5009e35487870d9a0e2400885610baa4adc1d38095173a0f3c01383d783f603c2013c5d5004e005488980890376178c3a382090aaa155c12284130a9e263c9dc85b6879f131c95e8aea876b0ed415983cf0f0e174491f85e307ae00541ecca8b03ea2be21ebca2f03f62be21e8c20715150f3e2e891e8876b0acc1c28811074f0e2435488eb115243ec8828bac874318549fe4385857e0acc5da43319146028455c4323943a0c8c35583d686472bd462b4307950a1aa455b427994e62b643548b32843b28545984213950e2b3455a41e986e200a4178417181f208e430e4011857200443598447097a0ac40eb82031f3209aa0abc3d30d9a13d40ab80fd01d23b0a07ecdd701da3972008c6b303ba1acc008834f06120054008821324b60ae40b883b305664a1c2cd9229228e145c0f4875f01fa1b72109c309002a1acc1c183b3056607bc2cd9147112e1acc10983c9057e036401087c284271acc0eec2bf039905c60088309002a0ecc1c88a7b1102487447381ee80230afc1c88b850d660c2400a8171076607bc00880210706166c8a3889701b20f243e1401182e248741d981ef0b36451c0488481008216ac14f801082e31acc0b5817111fe077415982bf0426080a0eec309002a05ac0b888ff01e21acc2bf866903ba531c49592550e0a244c19a83d90e8e39b40cb8f5c83bb05c4334857f061200540b588ff01e21acc1c8800f03ba168419d821d07ea194210ec705241e0f643a3803b1cda068c80940fd8d661c5429487a700424cdc2bf936309ea03dc13c934f275a1d7c73e80e31e7100461d98391038a08749f481ef01fa00441bc85a1245108761d983910b3616a44de922882af311419184cb060d04de107815707a20f3c1938201043a079499c83a1002a4a841d38309026e49841da4157841e0cc418f845b01e20cb41c282c714322834976815688b7083c22d832d0695116e107831f04160454224c015024a016418443318662083a1fac09723ad0f9e22d803f07f90086010942887bb008438340f1804203c2154c02105510f660108be687a700845c143d18042509a1e7c0211479))) (q (q (ReplayFast.packedGroup 6 0x43ba255c20f0fd2292a120c20f048203c224fc355144a03c41c184ed077a3e8450943bd841e082c5254327841e292c1d1838301e212ac19383bd019e47f21dec38301e213a41aa8a250be6083c5258a6907020ef441890fb093e1d3452f44ab81e2083c2688a4a82e712ac0b9838306aa28942f9820f149603c42e8883b0c0e13b4268c20b058202d45094173841e292c0788173145a0df605a91fc82e70e0c268879f14d2083c525837d07060d5451285f301e2174441d9199220607c451783b7237a20c410590fb1426127c39c8881015a297c52d81732372031c2c2875f06923bf2268c20f04ea0d54512838310760b02255c38306aa28942f9820f1496440c1db8327147d10eea2b8a3886ab17bc107c20f06aa2892132c26510950d561c180c50955083e159838301e2134453388ed14d228bc52d914b057228b2092c2bf09de13ac21d820f042203c401e812506a910ee277820f09de10ea07fc0ff277915062e789f5220108d611a893b0a8214f47bd45bf9d7e374c1d58ec08b7b3ad42128ec08b7739d421c8e488b7310ac48545ab8b5616e478b841f1e2116e60ed84251e1916ae78a8f0f08423c8a2d3c5a71e0a3c3c2028f228b4f169c78084391e21169e1f684251e0d168e2d187710ed23bea2d1cf3d0eee3bf22cfc5971d923ae41f68eb28b2f165c75884051d6d165e21284391d5916567578ec108723afa2c9c9e701a115e6a0480d0802b005418441f983f208042bc4577812a15da2c7ce5307ce39822c5c019007a01ae950806a8b13162421283ed20b9162685f840520a90b662e784ff25960b642db45838eaa30222c0ce551cde15ee1f68e468af3082c53e4577891e11ca2b8c497104d017e335805f042e18f411386950fde1b9418887530479077e10b866500ae1a543fd860f03be4a8a2b7c61503cd10763ee841c8adb035c06a80692981159e2b38f91031a39ba2b3c1a503223822255c1f5142509ce139926f09551596103919e8ac7175400a90230611070e0e191048aab189c9154553871e0b522a4c55f08a60fd22a3c97d2045150e81184fb8b3a25f47e18d4e89f317c4304860508a64e521ddc1f5077507de10581f689e33d3c0e78eb289cb07dc1008a7489b32a8c1008a76899f386c75844cd8a823a52260c4c1099a411c1f6909c899b107c1f39052898341ec81c828520dd12f62e78cf889673f147d983ed1f55129682d828521790a1e2f8847b050e0fd2251c42b06d911de2cf84fa888b08040fa8aaa8777082c590436d880641f20d6d09521a60fb48334113835a044a1aac3bb09820d5400a91132542242c2ce859b00d64ab41b6443b8776076220ec41d0d0d029e21d80a6887b10f405344398872029a03bc077014d0f8e1f180a687c30f84053444389b2029a220c4cf014d10fe26680a6886f15e4053443589ca029a219c437014d10c621a80a6885f1104053442d8ae2029a215c56f014d10a621880a6884f10bc0534425885a029a211c42b014d108621480a6883f109c0534407884a029a202c423014d0fb621080a687cf107c05343d5880e029a1e9c405014d0eae22280a6874b110c05341db887e029a0abc1db02ad0cc64518330871312cc50441d1a05207421bdc38d09490a862ec82a086ab0eec01e405780ae12f21a9c54f123d07a61b181e8864319241f3431f8a3e523216fc00907d909b6125826c8563460ca5682428547192445342858866029a13cd26709fe2712111c57b014d086e8a8821b0f2d0876478890b2652178a10ac4ff134e499c0ae80cc83f32a9c0fa8b2483ef2c740fa8aa083b711dc7c68543217d055e7bf90750a8242120a7c21108b503ae34f85b68193118c23284e911f901e603c80a6818b031426280c914ce1e9430440c9818a135452d40c581d60bf40088a25075603c405a8a2d0baa0e4486381c502ae1e0467087a319da033c99a92f901f2299c52d830902fa03140a780c91dc228bc151828482af03c405a8a2d14d20afc53386a90ac20e2400882b3144a027c5179307100a441c0fb8a5a826f13b453340eb81e202d40758a5b145a04dc534914b056628ba09bca3f07221e8c5c240eb857e299a052c279043901ae0eb82b1014a03ac15384a3004e01ac1ea8352814b02940ab826681d702940ab82a705a6083c10080eb074a0dec09b822282af0a9c00a85e3225a4d5c93082de814b02941aa82a7014a076c0fc82151f32082c19040a5857e029405e82a70112055a052c2a707a60c7c15f80a489474c5401340a5814e029405e81f9026e13642788ea6863f0a9c1e986eb063e0d0c03581f906aa088c10a43d3814e029405e86cd07a613e42518ec28a3347d491f433186622dea070ca450a31037606e80e127b23a1a29dc75f01a105ee03193ad222e05ea299c1bd122603c2298c0a70ab244ec43f4511836a14421dac0d908b60ed4865452d8a5a06940c88e048a5b3e3c0c68e6a88cf1a1405342438486119c053447d88fa4e2a28fc5d3054d100e20180a689670614259451b9e92065c71944998e5a266a241c6b504160ed223cca7b2365038607280e11b9d11962328483014d0f7e2348ea508f23a9a1cbc87f014d0a9e3c381ad00d61bac1538131002247ba153c1ad04ce07ec1c141e5a88216020d6c3990f0206b40f28339076e475c9ac8161012e510415380d483cb) (ReplayFast.packedGroup 6 0xfca0efd4b91fe105ae7d484071f61014e029816b03be097c1278e2501c63bba0efc16b00a61a3c34684f308ea13dc12e864b0c921914323863309b2097c12781df1dda038c70f41df83be52b496a89cb04a238647108ddf1bfa143c21f4251814e038c77541df80ee3bac0718e1882d7014c347861505f605ac0ef825f049e3f642038e1e83bf05ac0298649049e3f5a0b5c6150d1e0bec029864903be05ac1278fd282d71a3c32386490c2a0bec0ef825d04be14c4213816a83bf185434782fb00a61a34279847504ba192c32486470c660fb403b82511f9e1ddc7ee4077814e01dc29840538d1a1a3c12e86490c8e185418881df05f6014c12f853080a7097c30a82fb09e6192c32480530b1e029c21387771fdd163e30a82fb08ea18cc03b816b8eee389a03bc3ed0a1e383c8a28e2880a7192427b861505f6191427985d108fa192c2c280531c7a384c726803725a21fbc37287db1ad6380c148928480a7185417d84f70bfa13cc23a864b0c921914323861700ee014c074858f1d62354c7d490310aee4b4417087ef0dca1f6c6898f7720aa05ac1a9458f8c2a0bec32584071f623adc96887ef0fee1b9441f91230c7e41e47a88665001e4ad47be41df8d1e014434684f709e6174412e864b0c92191c30b81df0b1e097c2cd8de719b63b9c7828ef500ee014c20380e925a23c3c74487ef295a15dc37286fd1a263ca22cdc59b014e1ddc778459b8eee37822c7cf271e16097c0538dec83bf1a3c028868d09ee13cc2e8825d0c96192432286470c2e097c06f80e303be38cc73685311bb632c43b894ad0aee1bf474041df80a213dc27985d10c2e077c21587770ed2087464a8dcf1c4e38d42bb83ed0dfa38a20efc6331c7a384c734803703be44cc73545318a62147a270cdeb1e4a029c78440c78d120a5406180c70b361382256c5d10ada11f604c809109590c4630a868f0b1e0bec346912309ee1914323925f043213cc23a825d0c96192431985c70b92097c23e8e371cfe392470b8e570d2a00dc96887ef0fee1b94188883f0b8a35aa2e4c25f1d05171e03a807708fa171c83284072125171e02986330b8e3fe47d6903d25a21fbc3728d131ece419c17e89e68b8f014c10c8407212240047da86650d2a4b443f787f70dca1ecc41f823b0b8b0fa439589728b1f1a3c34691230c8a191c12e864b0c9218cc12f8eff01c639fc7418e7b1c92163c70b459b8d522b6a2c7c03703bd16167168ff3080e3ff22c1c583084e029c81e45839cae0fb472445318a6239141f68e528a63109c05390388a3f414c83d84071cd9136668d81f10ff21ea221fc1e316910fce1f9903f1c76109c81743f387e6029c203906887e7392c1f68e5887770eec26c42e18bfe23ba072c68d0d1e0b8407280e78886315a072c68d05c20adc32486470d1e1854220843f07e6079c92382fb1396316c21b80e501ce378a072c2fb01ca3c121f9c25f0c92192c21f82e10d1a1a3c32382b70c8a131422080ef0a3e185430c83f304ba389c3b582dd1c8e2fb418f8c6b0e5a1d6c4e58c5a8a3f097c706443f8d1e0f9c21986450c92131434682e1088211d432586470c2a18cc28f843f04be383a28fc433050a110415b81e7248e45bc96a89cb18b6097428f8bed0e6639b228fc31f29162d2c6358bff0e5a38cc71083011c0d10fe01b825d04be38a41f982dd25a22fb43fb831f107e31ac39683e885c31a3c21f868d05c113ee78d81e31f0d0e966bc83a51b1513be735909b074a10cc21190bb20a2462483c44eb880641b21f9c3f320de3984203904689c3430c80f8fc71cee422432090e089a3414481b84271c8512ae3c98ed6893f138454a447d9cf64234203906286d30da42db446988d2394473483ed1c8111a6234904f084e40d2234c0a7080e41da224c5330f6e090a21dc17320b1086e31086151a76086a20bc0f5294a00dc71d43f387e640e42118e4487e710cc2c743df8e2211921dec9e70a9e155c29843898982105c0684381871204ec4c28f4886fb160c63f430788d211f41ef42478c2e0fcc239421384262a243558306820f2b0c083824197be042454a41758f3605d20bbc2410ba20c9c2e7824726be479c1d7838d066a51d41be8177077a0f2c2ff838104850ef63b083a384aa0d621c0c335071a0b1ca3982bf22760dfe12788f486fb0cd41c683270482173c123851f058e007c3ac93f3281e1d8410285ff0f4a090ca39869286ab3d6c0cc900e86a33ddc0c78ff2864f09040b4833909f606ea192c3a920ad099619c8259049a06ea120c247022a07d4120420f8b36167410742478bbe175422480f103f609069af8266841f47ac2ac417388720fb4840416b93ca003c29a413781420992082c5d11975033e246852a81670904516820f149605cc534838106aa289406783b7070617cc078820b03de4d7c9e28a1302d6298443a80b314724764082835103861a8c3548a5f026e12a2120c20f14960df40784173841e292c1aa8a25019e0edc1c1873723f9033e06783bd1425033e1c180f102e6299c120820f149628fc1d18355144a17cc06780b50bf229a45168a39064a091a0b9c355144a05cc12083b9041e292c51f83a3070617cc078820b03de284c2bf80b50bf229a421d8a2c848328fc1078a4b145e0c9c24f8a67086a0904509837f095620d44558a5b08ce)) (q (ReplayFast.packedGroup 6 0x431c2b080410baa003c0108011038a277c0fd817a83b310d42208b3a82f70ae42f882bf0c0a180c1e4919b05c213fc2a68353169209a411183970b0a39bc156876b1cd902ee15c8203022e03140fd820303b202ec08b80c5218e003c00882bf05660cec06c80d7098e120407b817b1cd6069c71841d98406045c06281fb056602ec08b801102fa080c06282bf01b2131c240825b0a5902ee1018117018a431c2b080410baa0afc01083910022071491f85f104fa466c30286cd240e02ec9cb83c30792024c0ec828b0b6e0de48b4850501f20afc159802701b2120413889510d16030c77b41d9857e0acc0fd80d90d9a02942638dae82e3329c0d38c96822f080c86385610082175415f8021072207140ec856326760b9c00a923f022e0f0c1e485f1233607fc13e8957012605c4044827e82e300540208171138206aca0c41ff8be20f0c170803d1382024c0ff405d80421e9a007c021001e0172056c2b301ad003e00780c50ac60f2405641718e8e466c0e292b70d9a13cc0498170815b003c0628075002a175491f856304fe17f43d28561218e01040ec82e7267600841c881c50376163405680930d9a1d1c020919b00ea13cc1e18171938216dc1b8802904de1564228840f08961964125400f8baa431c0088185001e05c42f8860507920aa44c582c484df279c137824b0eba1c7c075417185ba358403c800f00ea0acc0c28125002205f429481710a590b760078185002205f4154400f8676431c2b082a9001e0b12145c5f10ac2431c02085d5038a16dc145813c858b069407181a31de90aa60d288e284ff005419e929a8407008402ec2bf0551008601082bf039a4c0c893932b00420e445c28021057e07342b19337224e0174a4485e107224adc049928f272e03143cc87810022071407c817906f20ec41df848102e307ec263405d9b42008601080270522004406b4021879a1e8c3d082b7054e17843c083910022071416283dd01b209fc02e86df07063ba4173801503a2009c1e483c3266e0d2c77c82dd04063cdc9098171004213d43d18383063e005202ec05d07050c7e3d1838309120f2451140ada292499444080ad01ee483c011816700290a0e32789fa848f119c83a41f78a0e353a0bbc17703ee00f40b48a2283ef0cf43d44177839a00f40b484f9082505d60e581c9004504be853904708724272069c3a900b307dc272403d82ea00f48ca80d2807b05d402880d3004205a42f885ff08260cfc4ea80592596353c01d81770b5a141c106803d03a20afc09784f2841f1c54279417582d2083c27f817526220c7c141420f81a605a412383d90ac6408c2a381b50376083c193875927e245c21ecc58b09ed091e0b48543048e14c21d2d05320f6101485e43398756029c82f41dd8b7639c2069c0d30c1214c4069860903b90c7e19e81bb048f0cf416a824d0fc9034e0b480d3048e06ec19e820f247e14c2176c42f083e0a1471c424782d20a1c0b08283067e034c0b4855f057e008415b8265086a4012069c16901a60cfc4ea40d382d245bc069833f0631034e02881690eb215442a5917100260024176824301a606ec0da833d048e124424988fb0a61091e3db83fb048e14aa176c71104cb014c89d40d381a609946be83ab1941099621781db1951034e1d28ca480430084132932f07b2034a132c0210be2099417680d31a0a1d32069c02100a205a4069874685db008414085f104ca05a42e9879f0f261e5430184f3063e104c20b82ed06724d740f38d4e882f00fc22343398a0e0bb49c88039027e0cfc02c431f804209943cf85f10ba6180c279805105a213fc88680cc85db0084028816901a7204c069939c804305840b48283057e009c13382b709ee0a4421a80d70042036427d426584ca162c0e64265a622099419c84170e8d099694d81690a8505de0bb902302d20ce44ea8177247e157c3ab867d09c613cc17682650f510bb624d831e81a705a42f8833913aa156c2d6855f02ee150c33e82ed1f46136c069833901b209349e3825906ce1ea435084b089c705dc06941ada07a41fc21c90870b060984029900122761dc40d644178ba6408a1ecd2410be205a419e94b724ce06ec33c83d88143228c5ba80a1155d07ae031841683cb1e8c14041d9a67601720b0c3b703b2004408a820726be02cc0b0833d03ca0adc0e688f10566008406c820309aa288c27b81eb09d5079615f81d98c16079405981d9237200f2117c18f1c59079629883b7038e004408a8207016628a419e93590b52163c163838d0a42138c11781e48b1f004408a820701664d6419e816111650d4620283508b170afc298c1d90b164832287c2c7066a0e34a31835889b3277c1cb40eb86d203aa145c1c5071a0ebc16385210516024c95b443f809214aca38443b810608fa20bc5cf0116276453d431180a61a4a0b9c31102e610ec21290348623413c85c840520ed039e21a80e684a3084c0fa80a483bf3ca43b58f26824f0cbc54640e5814a07d40fd8213024e03c2029c24f0d1a44cc32580e500a603d412e86490c8e1a3c30a863304a2079c17d92d5082e077c18884d9087e3bcc78d92051dc1136670e80a71fbd10fe02b8e5f014e426a188cfd5208a015c78141df8ff645f411481df0ff645f411483111c56029c801431185ba39840718f1c84a30394324868f04be) (q (ReplayFast.packedGroup 6 0x178638189c301120c4203fc3bf03fe0c7c3a384f90bba4e8c0db81d9050601fc2efc45f0713155c068407f83fe1d1c03f83888bbb0efc0ec831f05060b0c13581ff08f608844c18345011209841a38cfb0d2e01fc21b812f20a610c485e44f9837a09ac385826b079213e22e7c3bf063e02242ed85cf0485176e0248a4c8b9f1c0c1a384f8886f10dc1dd41d78b9e176c20f81d68bb73fc41f68ffa8bb320dc06845d78bae176484d842520d917660ed842120f1175e85d9083083e42922bcc6790af1175685c9059050a428a2e9c1e71f8615e22e8d0bb080a41e22e7cffd20060f9c7f944bd897a40fc8188421209912f625e9069080a425a25ec3e7086241d20fbc5cd09fe06ac25e405d83ee01720f2c1e500b912b6256805c85c30b8402e443b887601720f5c1eb00b9158e2b1805c8a87150c02e45cda96e01722a4c54900b917266a7805c897b12f402e45c7a49a017216cc2d900b90416082805c8adb15b402e45418a820172064c0c900b909f613e805c850f0a1c02e45c5a49201722ddcb9b00b911de23b805c8b67207c02e44a7894e0172110c22100b9137626e805c86af0d5c02e45a991da01721fac3f500b9166e97c805c8993132402e45198a32017223dc47b00b91036206805c8b1f3fa402e43a7874e01722c5d02300b9161e4f1805c82ab055402e45378a6e017211fc23f00b90a06140805c8b0721dc02e4561925e01722acc61300b9147628e805c8aa3228402e45478b0e0172298c90100b914b639d805c89f7233c02e44f98cfe017227bc8f700b913d635f805c803b007402e4017802e0172276c8fb00b913ae65d805c89d31b6c02e44e58e6e0172271c6bb00b9136e4bf805c896320ec02e449192ce0172244c91d00b9118e4e5805c888f33f402e4435a2020172216d0c700b9104ea60805c881733b402e43dd9a3601721ecd4a700b90f3699d805c877f48fc02e43b5a65e01721cecce100b90e6e2b0805c872f43fc02e4383a62201721bbd2c100b90dd6918805c86e3294402e436ba52a01721a7d19900b90d2e87a805c864f3e8402e431fa4820172186d23900b90bd68fa805c83e307c402e42dda46e017216bd1e900b90b163a6805c858717c402e42b78b9e0172154c79f00b90a9e2f9805c85331e9402e428b8f46017213fc4ed00b909be274805c84d7182402e42698c0a0172133c60300b908c6300805c845f17fc02e42238bfa0172109c5d500b907fe2e9805c83b3174402e41d7850a3fba0e6c62d00b9066e30a83fc82e31d7c1da40bb80ba05c42d483770b6616bc2d0860505c202ec02e87810b52168430283770b6616bc17081250f5105c602e85a906ee16cc2d785a10c0a0b843c2878302e21a2c0c5c05d0f0216a42d0860506ee16cc2d782e1024a1ea4309819b031601d41e489c9196d062e02e819b0f0216a42d0860506ee16cc2d782e1024a1ea430983c9039a11640c58d8f031634fc3c185a906d61e041b885af0eee1dc46d38da91f7e075a0c5c36b0f020dc40c594cd0462075e0eb831302d206ac0f484c283af1e049fa89e727b604b491241cd9392329c33d8caa833701742d483770b6616bc2d0860505c20494229830d0376106ca668d8f193634fa0cbd41b11a905c602e85a906ee16cc2d785a10c0a0b840928613032e05c4229845d033607a401d81cd234e156c478829900520dc4179837506ee0dac3c094cd2812213a0e6c05d01e216a42d0860506ee1e042d788a50f520ae41018cbe833701742d483770b6616bc2d0819b0c0905c602e85b306ee16bc2d485a10c0a184c07882e1024a1e040e682d702e1073602e85b306ee16bc2d485a10c0a184c07882e1024a06940d1830d1a79066e17081250619065e02e85b306ee16bc2d485a10c0a184c07882e1024a00a41ba878103b2065c0eb82f5027622941478781040e073410981a51b25065e0cb819b194d076602e85b306ee16bc2d485a10c0a184c07882e1024a07640ff805d0b520ddc2d985af0b42181417081250f02102a0ffc7810d9a07fc101c207042507fe6c9819b19ed076602e80f10b521684014837506ee0dac3c085af05ea04eca11803b114a006c14786bb03f627a40528ccc83af33c40d28c90839b1e0410986cd195d05864958160836701741cd92e882f7118c1cb41618fbe0172098c93100b9045602e85f105b1044e3b88024818b42542138e8480bb14c415f805c80d7058c965405d818a02cc098805d022e04540b081f504cd017609882b3039a0f2402e811500d60b4c15b80d907ba07d41338cc50ebe0d3c0d9902680d70b0c062834b00d6044c1ce406b818a02cc1a582b900d60454013817b056e04dc0eb417b86960a9c13540c583f6099c0988011240501760e6805d0f5d003e1018117018a07ec05d8203022e0314010817b0bc610b486382bf001e004415981d90676088c12689df0632287c0ff422381b2131c73541d98bc610b40be81d91c06052c58c41d982fa0acc15f825b01b207fa0bdc203022e03140fd81d904b6080c08b80c502f60acc15f80d9002207fe263848083b30044101817b0176045c06285d5218e158400781c503b2014415c85f10082466c30285b7079213fc5a48223045e380a0ecc17b0176080c08b80c50baa0afc00792f907920764700818f1c55076600881d882f7080c05d8117018a) (ReplayFast.packedGroup 6 0x427c7aa851925220c0c0ce87fb0ffe42848be88251b020ccc13a832d0f260e820d6c0ef20d105ae1f98423086640c2015c25d00be095c188867100564604112816a8057097402f825704be0c4433886730cda0994015919704ba097c48981bd016500ae32d8469035a101c02a90571fae3ea42688d13043200ac31e8695077506b632d81ad206241e47d88fd9006e190c34a821725220eee3fd917d11a608a43a882d311e213a49ae4225862219c4339865b0c8e460411281ad20623f643c9864306060e8413a87c6844b00ac310840700aa415c7eb8d130f261fec3a283a122fa0b4c13a822480bf095c12f83110ce219cc33682651c5a16147e88fa51ffa4054808842320064b64754805f2302403a1c7cfe71fca1dac7e8432da132400c31e832d04510c8602b84010586076427b806b09fe276c2e684e900a20a520fbc94701ae3cba035c25f00ae10040fb806b198a0c8405685a6864301ac66282b3128d0a1e2268f588317062c80683ed1fe9062e2008405071d01ae12f828103ee00f402b840100d61b4c0c583bb03f210dc31284671b123634826828703563d642868513271a110420085a7096e12e43dc88a90de50a1e4e785c883170b0c0b180be80d707dc12d805708020b0c140808300d610ec0fc84370316119c85d81d904d20a1c0db83210b1a1ea43c9847d0b4e12ec312428780ae10040fb828100d610ec1dd843703f2119c82683e107c6096c8068083035601747c6813f05a609541268fc51fc652f4114406b80fa020c0fb805708020a041fc81ab050e0174279806b01ae0f921fcc07d010607dc12d8281274606dc06b815d03160f961f282c086430eec0fc843708ce0e947ac851520990a56161858d0a9e0a0a0fbc03f07fa20dc190803d00ae10044f389a501a1015e161808300fa022401e80570c5607dc28e8295081a0d1c19083fd106e164a0fbc0570112020c1fd83f90ade07da14ac29500fa015c31580890106103419083fd0c2a0a040f381f9086e091a206c31f070613fc279848d0ab10a5602b8089058633140b193530d2e150c1ad84ff082e016c28e87a883af1114149411b8ab63ffa02bc25f00ae0224161825b023610c42ca81d6841f3f8c85d82951e45075e218808900fa096c16182810b8a06ac0eb81d90a3a09a47e181e701a250249ae8793023211f49ab81f9086e119c7b5829283af096c2d1418b877607e402c843708ce0ea4826411b84be015c0448083022e046c0fb816d081a058c107854282db022416184fb057e331415c86cd04a205ca08dc05704be045c0c5824d011201f4161851d00d6046c20682b3004e14a406b85a702da119c344416d9fb60a54841411b858613fc2e3811b019901ae16181d904d2095412d807d01064e8c0b6806b02c64d5c0eb855f01aa3e8c23e4117822e0a022e2c08901060b0c0db858d0a9a168c02882828b470b0c218808909e614b42e9459589f6174a192c059077610dc192443181120b0c27f85c703562512206c25f01120b0c140840d077640c483a84670752016428e81f8881b0a0421b40d381a60eea183c1d909e5015e02b8089060e129425043078112103403f85c5060e0d1c15f80e71fe240fc3bc9040860f022423d8697081a01fc2e2831f0442020c21b903f01ce01644dd82bb0a0d015e183808908f61a5c161826700fe0c7c110805704be10c2252c47b057e087a218c40d0b8a07fc2ea8059057e0ae41914307811211ec34b840d00fe171418f8221007a1a0421884a500ae01641a383068ab73fbc21c8ffc8a3303d47aa82db2005141e05b80bd012a1712260c2c311e50a1614281db09490a16260841f050a40ca260c4c1208113e67a88f4d080a3d62226c44d07da10e47a9444d9e9e10947a5438f9fe610947f74317a09a3fcc3ba9052860f40144ee90a880af097c044844308ea016c03e8057060e1f342524307811211d402d844300ae01f484b904107da1f3483540578112110c23a805b007a01fc110838f00ae025c56489bb0b2a0c5c45180a3087241148218255060d015e044844308ea016c12a80f5089a015c8b784bd094a13061f6906a80af11d42608439062e42947f080571e2d130623a909b13763f7c78a8057817a015c13a94c8889b40fc82084a51f861db4824438f811201f404182c300461634283844d00b90c1e376828f071e096c15d8aa713420c1a252c4bd084a10e481744a185860e9c22fc71104d50a36324851883bf168c0ef8ef4850707640e58b5c843f0b0c1888265140106c627f85c6825f04bc25281db0862414a06ec31104ca268a03fc3bf04d607fc0ec807f03621c0c4e183110b9e09ac1df81ff03b206c42f0831f00fe176c38189c30622212436682c3051a037415783a681bb11840dd841b2282035c06e86dd0ee21dac25041b1877e0c7c03f85db04d6088412181b103560fd47d18283043e09540eb428388f60b0c03f81ab0ab60fd433c83bf03b207fc15f817713ce36dc3ae421f877e0764110900500b2132c31241d7835606c4161803b02da07b410f9445027d01fe0eb864d00fe13e42ee83bf03b207fc18f828324a61b3a141c25509f1075e27c85dd036e0efc0ec831f050607fc13585e10712117c0eb407f89f217740db83bf03b20c7c141826b03fe1d1c2f0807f057e270c2ef81e703af075c25e87770981))))) (q (q (q (ReplayFast.packedGroup 6 0x12c1ef890b067e06bc130875f028d012e01e94ad230600f4135804b04860f9c0d6886680130afc02f806b007a01cc20a9247295a460c17480090c2a0aec13181b907fa04b4663406b807a242c00a806b03b20b5c05080e7094618920a3c157046a10840ed80e720f9028602f845f08ca00fc03e806b007a134c1fe875f05a2012c254870b04d501ae02f845f08ca00fc035803d002a0fec32982bb200a1104050406b809601ac12f82250b7a107c0ed8eb880d701ac0a38eb5084e374a0a3c42f083e3742035cebf1d6e108c6ea405f807a0ac40ef825f02d5012e01e80150096051c02f81df050a102416b821d243209ac14c86250856100c83486ff00d5051e025845f08c901ae312842b0615012e01e80150576525420a403d8586147402583ed007a071410983b703a200642c182412336051a01ec2bb07da00f4025806b07ee279c02583ed00d60a7445e82bd0532230c3db805b036a058c0a580590886228c2df414b8e2a0af2035c3830e2a0c7a025c1e700d60fb402587150295012e035871507da01ac13f804b0ac6150c0b182bf0649079e389806b80960fb40f3806b02d645dc96a8221058611ec4b781bb068a4fc2035c3ed03ce14e403541e784860fd40ef404b856e13fc29783ed007a0b0c02589ad04f1012e1f682c303ce14b402541e7836213642e6404b836204b415b84ff0a5e237c1f6803d0586079c8b8838f0486004c0b389a704fe012c91284d70df90fe62788425099d0a36232846100920a321fac40100ad0fb613e8125063e02241fc83f5082e0dac1f689e70486264c1ff4417824a08840eb43f9824a08840b181d7857e075a1f6c125057e12821f3c70b09d90f9615f80e708ca49cc121886711221bac00a83e70dba3ee41f686150b0e0bd402483e501db03b40748e6287e71ad410585c087db2a444c88fb887cf219c4238d45132245621f2cea31bba3b4c7498ea11da21984257863908390f8e0ff83be87c30a2c13543bb8776132c26f8c6c8777315c26a8c46876f088400a43a18a021c642dd434d869a290a084c10914dd0d2e0f681ef07722a92120c04500920d2a083c24105a6042c083438f871e0e846c580a71aad0e861d5843d1aa50e3e6548ca50872326219cc2b7024227fa199c4c703ea08ae1158ace865b0afc07342fb8a3606646fc407780ee0c420cdc19b05f506ce01c91e503664952176c58920f90b9e1738e55084a39ca173c42707564212170c199031e3d4413b8f7c844b089475f412f941604bc54c42ad853209aa142c2b703b2230a140c499093d09ee27f821e828307fc0a0414785860adc27f814683bb19c4188414b83ba0ce4860843d20ad051e1708268825f052c0a38a7881cf0054241836b03ad022e14081d680cf04bc03382990516270c188808b05da079c121408b80ce0a6414589c306220a12033c12f0e16039c033864522760c442798671138611ec0b581ff043e0b5c478823503ae09dc99b40678e160b9c42482ad04f6039c09782ed0486019c7e1808a85db1c2c27942e7855a1c2c27981ac855b1c2c142c12f09e6077a13dc70b025e13cc0ef807f056104be4ca827b025e0f242798284854739bc85f842920f90a164ca812f28c20adc1ba847b095504be3848703025d09ee73c89950a65089e4df91b283f310ac85f418b88ce07e208dc18b023504be2328243035a5182045c08b025e020c07880c1213e1d9c84b42259d6e1084764406b83be05ac16182c508be01aa0f0c2c3056e27620efc285097905ae1f982ed07e605ac71e83e71c9906b618f84850561067624883b709ca1ea206dc21123f5031e27581d6818b00540eb407780560a0401581d7005603141538a2904be09748a084828057031c02f866d0cde097412f825705720acc01381bb005613a4252816309920ab41d084f301ae01dc26380c38186077a015c0c704be09740dd82b30572095c02f866d005606740d680db05160e741da85a904d612740e98934835b067420583a100ed067607384f307e501de26884690c7611d42568077121e138206dc0db227100ae159825f04ba031c062805f0c42075421585850ed6147c0158e710516506c06dcb1b2811031e337805f0ce619b430a825d04be095c15c82b3004e06ec0de9197114e012420581d928e20e8427482e70bc6036c27682d727d6031c21584ee818f25cc215838f018e077a06dd197081619bc024947109d2178c292866d0c2a229c01382b304be0974062805f0ce64b64246819d04460f0c2ac80510506138c1b780db062a267c49a81f5098d067608280d7033a0df449a875507a106765c283af21f103d61058ac4818b0cb40ce866f018a097c2bd8e54818b0cb433781ad01ea0314196825f0446089424680510cde32d421f92d90cde37743398e230cda39f41128497004a11d46fd834b039e078412b8e1483c318f4113827b0fde1fcc372889d1ad60784357422588320a8c11240c5833a19bc12f80c4865b067407a866f014e109c81d92d901d23af20cec66f04be39bc83e819d01e9089612e853281eb19bc07a822520fa108c12f8e6e844b03d4337841f085e06b612f8e5481eb19bc84f9071084e097c731405f8e221c4c135402b84ba017c12b825f062219c4339826501ea00ac83e819d880e415496c80e91da103d60b59197035a108c07a8fdf294a) (ReplayFast.packedGroup 6 0x112c85440278566011c2ce85a504d20f1c1e184fb0b6216bc015800901b2009c1ee92871172025c03b837909ee1c8c0a54027808e167401585a504d2012c3af82b3004e0ae41e481bb037a060407b847b09f600240c1809300e209bc03b404b8566009c15c80470b3a169413483c9037600ac0de818108f613ec004836b02ca464402d807709ee024a023c02b008e0cf400a81bd075e012c02d894b076a0dac004837f00ee014c15c824f004e0acc18a871d00fe024e36680d70412030c052407f84de04c416f813e808f012c0158009002a01dc02384f709b60a9c1e481bd037603dc0c1806905720acca4a8092808f012c015801500b61a04004834705720acc0dd80bd01ca0a2c1e186cd008e02ec11782230a5201fc0e393d507b901de004807681cb00ac00a82b9056602f41a381bb037a09ac07b802b002a0024294807f07ba0ecc1ec813880ff074c03f405b81ca0ed41b5802b00b60054004826504de0acc06b82b9017a1b3419183da81cb00ac3af405b8cde00ac004826b07c209943af84d325061d6c54f8461075e0dac31382cf037a06ec88682b9002a012407b88ad1e5a0bd41e382570566236c17980d724de09cc09f80e507b5012e338802b068e2eec0dd404791e2012c1be89d706461ad417f80ef01f900ae004804700b6087c06e83110a9a00aa02dc0470992016c15b8125063e13fc2288457032e073438c846280b70d1c02d409381b201fe199893480b7002413e84c900b60ae4366405b8572011c029800904fa02240dd84c900b60d4c2828743090d016e02d8089037605740de827d035a0b0c03f80bd0082466c1e6815280ff1324004808904fa331419182b301ae0f6a02dc00904fa02240de83bb0376132403f828d0aae0ae4191900702264262023c04700b6158c1c880190426002419092b70736024c21681ab068e256c1e681c5035a0b0c07c83c30b2103e6264800902ed016e02384c900b6015c20082c3056e049427f886b0b9a06ac4e9405b808e015c2008009064205b400483210112016a023c347008d03262af817b13ce1b5a023c1ad058606f40dd8167008e04941c681190192076413e82830b16153407c817b06ca1252064c1230012011c0928129037a03240bd8891291603e4a5841238012011c0928129081e06ec2ab816902ce06f406882ef0259011e02381bb037a03dc0d684c905861d1c0b5839b076e0064091919b02a60d4c068416b8e8e03dc09f8049071205ea023c1b70376059c0de80f7035a0b0c47f827d008e04ac0b54047827e0124023817b22de098a096c2b322da098a094c4f3089103e60de81bb02ce0464094838d02d206b407c812d04fa0a542ec40f983960b0c0bd82430a9a155c11780d101f20da20dbc1bb02d206f4096817b0aae034407c854d02ce06b416182b7070627bc0e581b907860e0a096c1bb02d206f447e804901a2153c0db82b7025a0e0c18783c3037616340e581ad058606e61e38368836f01244f383fe835b168405d83be82970ae434586cd04e1051e0ea875506fa0f445c94125a1e2049209bc9c304da1b32092c1b9026e01440a38125025a06b41a281b700c618ac0a58223091a148c12a93a0829706e40d6814700120c848c1814b056e0dd416b82b301ae251c2d541b9824a051ca0682a1092e11ea0d6c12d037a0d0c09b80090f5105ae14a8214826f0d1415b858b1106178c1ec814b025a0f340048b1b230604dc993836502af09541bd414b868a097c58d41258296097c09682b70b8e169413485350e7e002409287a8826f062c3128403085641d2092c14b025a0d140db8063067206c48c185c70b4a049409b83a3030504de09685350e7e06c41e6800906d60ecc22382b900e6009c1be89d7133e04dc4bd414b825a0d140de4147801213cc00482b706ee019ca06812d06ea11ec1a194690b8e00fc58d4127824e31b40a38b3f002216a455f8c6f0572009c09b8b7c828f07d40078abe824f0afc00480b30422306a092c90b09f6178a069cf73034e3e4202cc4f3002f0494004827f01e201e4069801700b103b61ab803b13be52ec1a74059824a002415f871501da096c12a82b5144e0024092827f01a60a9c078852d04d207b41cb81f1056e277c1b282f100b103b6092800904fe03c406087151ce102ee1b180ba81a70afc0698b29001209fc10880f081a7002413f83d68143036415284b080b31d1c103821100b101ae37486d080b3049c1c0403d85c604ea00ec01d007a3a5c75b403d8a7a133200ece9b1da214fc75e4009803a002429b803d06d61d7c09282a7058a1474044871107c9012e07691d51bb9007601e801503ad00260048713009600f4004801d252609fc2429183057e039c21590bf20aa10f4737404b807a01aa00ec03d00d6012c00e803d0012005413f82bf01ce0164312842b00e6100c83a875f20620cfc069811b0eea41fc1d282a90e12130c23f812d066e02f2025c00904fe00f400a804b003a00fc1fd865309a610ac15e829901ce0db4312401d86d600f43af832d0096002413f8073003a016a039c58905da40ec21c9084809700f4025836b057e1d7c073805e809700f4025806b857e242a025c00902f609fc45d803d002a0afc025805f07e60eb419f81f680bf0b9c151404b9176134c3af88a7075a0cfc9c181b880130024156803d04d6)) (q (ReplayFast.packedGroup 6 0x160bd802b0ec201842d38065009a12cc83a904d1f1a3f8c10b8643006e1f6c3fd880110de45f4333822904ea0b4c3eb850b07d211d4078944f028a167c04780068007029c0ef809f121605ec00b8005050e00d483a904d07aa100c1e9808d09660b6c1b087ef0fe61fd437287d10fb209347f1809d1a261f6c11e82ed1f1a0bf40318479002a020c0018ec90122056431240918522008c0489157041d027683a8d6b1fc500d604f85b88067140c2e340058ef2029c04f817b03be005c0578033206202347d891ab05b61fbc3f987f50dca1f443ec80ad1efa018c0618fd90cc2000c2cb93bb002a1dbc0c5809d05d9000e01a8017039e044408783a90006001411d831b0151030e126817a815b1b940bd8d15049a3f62046c25502f500ce20280af03be027c485817b002e09541268fa9015a3f5c8d5803305fa0c0c18087ef0fe60bb47bb86e50fa235ac1488479010602348ab83ce811b05ec0ef8479002e027c160827500c6074c31784f32416023423a859f07f202a2053c17b04b6029c08d40af9e9a10147a840ad880a197c1ea8fa91fae1b9c11e409f82f60074059825b0236027c053c1a7033213e204fc17b003a096c08d80b313be104c0d3818f1f1a0d44170409b9216102c2f14097821604345034093871a104c1ee80692751022e2c080a7080e41f2021c26f05ba010c283407f879209a203ec207050101cea07876080cf06bc00c404b88ba13ca015c1ab0033007404582a71ada007400482c100320a9c1a780611ada035405782a71ada0074004801903de00ac03986c50f51006615381ef06b60d3c0158019159201f40448067009501f61538d6d003a00241604019842600649544073803a0024160804b84aa11b201cc2a71ad900ae00e8563018e09ac0448009060d009e011846f09e500760158027003a09ac47883c307c200541a3800900720a9c1b5841307ba028416b8447058a06ac0ec81b30776012c8588f571d8a073c11582af0661012e35a89d700963a9c3b88ebe80970e2c05181cf0386313201cc01d0056009c00a800904be0224159918301b201fa00ec01d0b52009c145834707260f2c1d880d7005600541ce81bf26da097c0449183012500760138089005602ec04b81d9003a186401c81c7054e104c1ee83b3020a014c1e3837903e6049416582b326a900e600480c3003a00ac01391830bc6005405682b300e600ac061865309a6012a00ec02b004e030c8c185e3002a0d1c00e803906d602b4159800900e600fc1fe812511be10ac77b80d90d12119c19990ba80e703642d383330d12119c21590ba8073007406182b30071012e1a380d08073009c126802b2306002406c8728803b00ac01380c3012e460c2f180bb002a002403e809b009600e401f83fd11361234092801d00c618ac15980d900e60ccc2158ecc80e7076415383dd076604142db8053078e040201cc0270056460c00a80730b3e1ad401c81f5163e0a9c1d9823f26e1012e01383470186026c03e802b012e460c0ec85e3075e0dac4a580ad013e024c247849d049a50ec18a88f500960c64439831d0e8a0dbc11181ab0d42248c34e409f807e226c246824d003a21cc0318aa88137025c01585e3004e026c056802b2306030c00a8347001244643af875b25060ebc04f8093091e093406f82ab066610ac2e88316813f0b3c01f83fd049a057c1d0407d812e00ac2f180cd00fa02b404ec36b0ebd01f60618097013e009c01585e3019a460c1a38009012600fc1fe848d092e037c04e9119004e1a8418e83a100fa12d206fc02b06ce0d7c1b983cb0eb61c7c2ac40cd81860d1c06680df1e5d033601380c30056460c05d800900c24dfc02980ad06d6104c0ac82a7076604141e3837901de0df4039803f07fa049407280cc81df009c061802b2306049c201842b048d0396280941c8187097c013409b8766111a04bc00909e5024e2d380df0b3d01269618dff13860122042c46703f101fe19985d680931d6c068404784a23b2a013c347004e00ac02381bb05d205ec0de804900fe465c1598263048a034203fc65701e60494936404780560054013804708ca05ec05d826f00fe0f241e183c7044608bc4e481bd0376012407b8093027e0fbc04b926d0109025e02481c707ba08dc2714085804e011c0bd807f079206f40158015037603dc024846504de0f1c111822f1392024c09f852507860a2c05d80090a7602140e5852b01d6229404a809b061e08241478250812700ac092889107fe0bcc28786170596262423983dd0026060a03fc027008e1194137817b00fe04941a1932711222724a45407f804e00ac03f836b0b520f643a3875f057901fe23b8027008e1194137817b0056005403f833d0aa60b540de81bb017a0d7c024815b010a02b404e407f80561d7c013804708ca09bc1a389c901a1011e1a3804680b7189ca214053812e0a7c2b64047808e00ac9398027037a06ec07b80710836456402581830b520f642bc404b875e0c541ae82d4808f00ac9398015004e0f240de81bb01ee01c420d804703b209bc16b824305be060c1f588f5027d011e01583c9037601c48ac861f0c42106c0de80f7078e0f0c1459273004e011c12180bb044608bc0258183038e0f744c485b70a12049425a86fb2905012e01388f511be0342023c009079206ec1dd841b004e) (ReplayFast.packedGroup 6 0x52a036c459019501860d8854103fa13a202cc05b1311008e06d806100da01e40608289004606140768091017201642984091a3720e7c2a38329069238b2036c2890046061406d91b90922053c05c83290692047c2b0890b0ebe03642b99015028e4042030c28900c2124406d4061842202e41448207016a2aaa011c01d0046018406d4029872a00a4119812c80c3031c06d810d0a8a0a2404883990a8e449c9b180a702aa04740b080fb00c215840e2878103fe0c9c055890b00da15fc9e78101162e04d448d406d8ebe01841a780bf0ace01b40a386e081570c9c0aa811d02c202ac3ea80b101ca016207dc0ab0ae6030418487d501620396208829713da1302053c0db051215840724091830a02448f3810d038a1e040ff8185224e4cdc0538c83291203ec35b847301dd024606d85610122029ca22834e821b036c108810d016b158405a80e4821b00745944071821a20da00ec1f5040207ec03880b3003a2aaa038c11700e10546116837a8117022c81d8581084e415209bc47101dd03fe3c080b8809703fc0e64027804e012a00bc017026d011e00b80468093005c0244147802e051a03fc02700fd037600b80dc829f005c0ce414d802e0eea0a5c017040502be00b80ae8293009c0f54145802e0df209cc027283104d600b814e8263005c0b8412f804e1372096c0270915029600b80a48253005c1154127802e009c1d34123802e116a08dc017098d0466013820c8227005c4564111804e13ea087c0170311043601385228217009c9e24109804e298a083c0171bfd041600b83708203009c7e040bf802e009c05f40fd802e283a07cc0270ab903ce00b8c2a81e3005c36640ef804e16da075c017159d039600b82c081b3005c06c40df804e09a206bc02704610186013806100c607b2062c0270189034e1598a26819f009c2c740cd804e1542065c0270589031e00b87a90921031639882e903d9020e0b180828187009c27b40b9802e1ea205bc027061901160138045092602e2020c017008102be0ff821a815b0adc3f840a9803a17a2050c017014102460488b2c814f0244629409f803a308a015c02b27dd02760ff8674803300640da400980120c8204ac0bb091102460f2856280770ee41c24017804e00ec00b800904d6099c28e8299042647ec078403b801200ea047c027056e016c2938f32811b0b4c00e813b0e8e023c0838091040e0a040464091811e081c561408f840e2b1439a810b05a61d1c00e813b011b15f47ae40418d9a080c7484027804e003c1538041004f0a9c16180c5004d020e00c81ba804f009c038c1fb0165009e153803b1651008e1088b288027005c22881dc800f001c0c8818d1ce1000e15b8125058613fc18f80bb0106023403880030b6e009c13e802300260e1c4d3402381ee45a4011809907b9009e27f82b7058616dc07b8017011e269c013408f802e0b0c4f383bd019e0fea001c0710106023418f8017024a071c4c59299011e09ec001408f856e0b0c092827d01e2478c03f819f194a069c64a40718106023418f801705860e0c27f82b7036210d43a0808f039607242da8023134e01c437b861f0cde15c400184f500fe14ca047c0bb071a0adc2db848d0a660f0417280ea811b0c7c00b812524a204d40e381b107e21032041c31f017613fc161838d056e0cd41d782c70106263441681350a65020e0e5836880f71404292875b0cde05ea03ac38d07ba014c8eb40658ebe015e126825880ab0a2c4414015802a00b400e81490612081c0974015803a05f43af8015005a0f24069404d812e0422025caa5288a0b640cd40418aca00b201dc211016500de0438081004500d67af8199203100c6153834a805b00740594015802a3e2c00b800704de00b47cb803103ba3e02018c0151f16001c13780311c16109c7c94031805a097c7cb402d9f2600547c5800704de10e421283ab1ef23e047058ca300ae07f2003c0071c163e4c0168f970ef2096c7ba400780ea14440168f97002a3e2c03a800702f63e4c47e87731f3900b600a8f8b002e012c70580151f16005c2798f93034a03c400e80151f16115c7bc802d08a23e0402a8f93002e093c12e825700f63db47ba8f690f9206a4321917d0522462c8da402f8082527405b4015898a09aa003ce0b002a382c1378511000e03a474e4007808209ac7058007002b0eac7c940079a0e09bc00a8f931f3e1dcc7ce800701e2158c3bc8847017250d47ba915b012a0bac16183830a96054a003c0071f2500562288f970eda3e4a003c1a51c15001616185b280070014001842508523292002cd8b1952109c6b340039ac60eac64e400183be05ec04f890b04b6046c0018255085605ec015876100ca277c12d811b000a001c0008d15097e10147ec40079efa10147bb40018ff645f40bd825b0236277c002802b0ec201842d38065002600ec00b80070b2e44740b98015080a100c7eb8fa9005e00040f18150805f05ec015888b04ea1844076818f0699005631a817b00561d8401d90311ac63ec401b866725a208a483f8275074a0b4ca27919b0fae149c2ac40078ff645f4437880102f600ac3b080610b4e0194026808f002a40c47ec8fb10c6e00c410c8229000e0b4c0a287d7060a03c200ac08f0ffa1f4c3fd917d080a100c7eb8fa9043218e401787b5236a053413a8bb90195))) (q (q (ReplayFast.packedGroup 6 0x6140c381110006003c4e6800b056e2d242be802113d203c402340038006003e0ec800a8007008c15c8017000a244c0118111085a000c04680bd0682029a001c02307ba071c0888017000a061c48982b70196037c05d83c50006003c2dd805901dd003e15b80230766001c0c285ad09fe0422001c0bb056e008c1d9810b038e001c00b8185000629ec084925b231a19da003c007056e002e0028017004601fc48940078046001c2d4800b0e8e001400b800f002200540d182fa802b008c002842d00f900463a38023000a10b400b807d0a35003e19d80228017008c003935f08260f742d481c7000a06141c6833506b20b1c0f48521007600a42aa936e800b0014003c0070ac9001601180050516005c0c281c700220f742098069001e006c09d9111019602dc00580bb011e035425380ad055e007c1e48014803f106c03d401b8046104c07b83dd00d200440c2801b02fe007c0588aa5234d007e15980228037008c20983dd00d2004400b81850006469c0058958802b03c4011801102960822007c023082600440c28015001e469a00ac01500a2008c20980f707ba01a400b8185000601d40bf4015804600440c284132222003e0058092800b00140c2812f000f003c01140058046003c0678005000e008c19a8185281e1c5c2098014800f033c00f8023071a4f2c0028185281e485c010802f000e006c0578015250602a2003c4db000d008615c8022803f008c1c693cb000a001c0c2840b0572033ca07802f242e136c00dc01d002e27a405280f11d32375c0c98eaa800b0014003c0790182005c7384005819e008c1c68185281e001400393cb040a45a2003c185281e008c19a9169038e0f741d9809500a600f2002c005000e005e00b801b0042007c01a8087030a483c09d813d042604e41df40178046003c0118341071a006c01a8021003e021c00b840b030a00ac8d3948705920174019813901f23644179840f03fa1154802814d0eba044c021401b803e008c00b801b0682095417b4021803a010400f8b490046005c205809b001e008401b820714de15ac53f4037871a0be400a402180460104007801f002e061413b825b02760e340198014803f005c01a801f006a020400b8041030a008413b80f722d2118c39283ef089e00dc27440218042032a019c2c704920962010c01d006a117400b80230082116423180150676034404d857304de102c15c806500920294129832f201d007e4a180ca80370074011842d00822d242be801708160614037804d1eb9005e00e8021006a005c00f87190082008c0c28341006601143a0804b006e006c09082c90cc64e3c0a880f100b500de27f82b70102021c0ba803700aa0c74125813680ab103c3ac81790b99012e099842c808b008c007801f0066454c32a8023004200d44f38359010e06148d38056806700740118021071a007c0208055051602745a482b30afa046c8664021806a005c00f802300420adc27f8033010e171c022828b0046003c0c28017006a008c00f802111be1c6415b84ff010e00cc2e3875d06760ebc8888893049a0c4a022c035030a166c06691110271005e00f801709860444011403388b2488c14580d6802f007401a804b0046007c3af83af0e3201040c28055058e1d0419a88b104b2179c13b801b0392140c0198663085a05440f48017008a016e4f480a50341012e011801f0ebe1c64010804b11620962025c023003e00843af804104ee0e8a010d35d0121007e0208023030a012c00a83af003e179c166833b049a0c5200fc021004601040258015003e04443a34021804601040258015056e018400f8063038a0084216839b00b6032c05d85270aee03ba031c0410ac9018601a8041030a179c13b806d0065012e01a804b09d2114c065404b806a01040c2806100c60f8c229804b0abd018e03080350e8e15240118041030a018c8b5916902ad018601180610e8e007c0b78023066a0e34007825500564a02030c035004600841ce83e30c9a114c2af81cd02de1c6c01583a30e9100d60208023030a0ae412d824d04be00d41d78061231e0c64a1d822703c203443a3935d073a126c0824061803a00d40c282550046003c020806b03c21d6403983590122102c030820714dd02463a3823907260a2c0a0406b804601040c282b3044e01ac00e804100460acc08d825b090100d600e8023030a0104159801503c2046c06c8023001e0614039825f04b602442338034802b005400e84e6812301040c280fc80c300740c2807300822d2406082d3012e1ccc3a38f5c808302ac04880230826004402082d3030a021c88885a9011a032c03084591286178c01981070ae64eb415c833b02960d52020c0910081024e1ee82b30ad9024606180aa8083008c20983dd038e061404882b700820e341a08255274e02c4049814909fe0c7c01b80bb013203ba058c0750176032a020c09100460f740088ac9082616a40c280b10196021c22c91110a6a06c40198107275a0ae419d80408163008c2d4809107ba00445648413030a277c0a482b9067603c4020c10f01c206540204091812202ae01183dd030a034a048c02307ba004456484130b52061404391a701560ae41a080f1012206841aa857d0a2d02ae01183dd00222b2415c80a7804616a43a3801101e2043c070807d1da9024601185a90022) (ReplayFast.packedGroup 4 0x240078015024a0ee411f84b1001a04ac1f8829f0a6a1e547b04011800e004404240178012001400080031216082c60a80a30906002c3af8c1b08d617ac00b8c23003603644ba8123003b3ce476d8aa523c9006e00380090026001409280b9047e003409583f10a6a1e4c6dc802506561aac5b740178006000400280090026242c1058c150b960704241875f0ad213f46cd81310b320a6c01c400b800e0014004875f1216039c003801300060f64869856901ea027a004c00706d6004a001c117000d00060098015002e002c13780510002001c1b5800300124d5c0b1804f24c215d406e802701910026009800b000e000413780c5002600141b5875f022e120c03b805e80070014009800706d6045c000800b04de000c241875f018a022a001c013000e045c0008017001609bc02881d90d2e058c02780830aea16b401883450231000600180b3000a004c000800b04de045c1b580090906242c062875f00ee0212000c0030026005400d800b04de0144059836b00ce00240a280c50ebe01dc0008103219e123401f807080370014001800b04de10ac48580090165005e009800503b202e42754015838e004e00e8005000e045c1494011802601da007c00501fe0252005c005024d001e00180b2800b00b4001c01d000e008c002842d002e)) (q (ReplayFast.packedGroup 2 0x4d5c009400180020014004820b01e5002600180ea800300140038013001200040018483001602e43af81271216004404480170142006c01c800d02862b142b484fd1b36366455c8abf0b8611ac2f587ea8037000400181291cfa038c074801c802f002400180051216049c3af8483002e0042006c013000e) (q (ReplayFast.packedGroup 1 0x400a80110229004e0048019000d004600480310025003600294450002001c9308012801700040098083000d0026000800702c6004a002c001000e) (ReplayFast.packedGroup 0 0x1000e0d140054001802600340088003027e0034002800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30689 : (runProg 6 (evenMask 217) (s30689,get4 s30689 0) p30689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30689 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R Z7704 u64 64),(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z785 8) 16),(R (R Z4730 u63 63) u127 127),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1765,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1765,Z1765⟩,⟨(R Z2482 u108 108),Z6771,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u84 Z177 84),Z3739,Z7782,(R u84 Z177 84)⟩,⟨(R Z1121 u24 24),(R (R Z5072 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1945,(R (R Z5862 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2628,Z6881,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z452 65),Z4146,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1368,(R Z5239 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z6272,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2876 88),Z7128,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z563,Z4463,Z563,Z563⟩,⟨(R u29 Z1504 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2261 60),Z6610,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7369 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7724,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4933,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,Z5736,Z1820,Z1820⟩,⟨(R u113 Z2512 113),Z6815,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3821,(R (R Z7802 u64 64) u108 108),(R u8 Z261 8)⟩,⟨(R u88 Z1180 88),Z5139,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1968,Z5998,Z1968,Z1968⟩,⟨Z2731,Z6957,Z2731,Z2731⟩⟩,⟨⟨Z495,Z4195,Z495,Z495⟩,⟨Z1414,Z5261,Z1414,Z1414⟩,⟨Z2162,Z6396,Z2162,Z2162⟩,⟨(R u113 Z2934 113),(R Z7151 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z581,(R (R Z4551 u63 63) u127 127),Z581,Z581⟩,⟨Z1553,(R (R Z5558 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u109 Z2316 109),Z6654,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3305,Z7493,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,Z7742,(R u65 Z66 65)⟩,⟨(R u84 Z970 84),Z5003,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1836,(R (R Z5788 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u49 Z2531 49),Z6843,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3874,(R (R Z7822 u64 64) u108 108),Z300⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5172,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2001,Z6060,Z2001,Z2001⟩,⟨Z2777,Z7010,Z2777,Z2777⟩⟩,⟨⟨Z511,Z4240,Z511,Z511⟩,⟨(R u84 Z1450 84),Z5292,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2199,Z6514,Z2199,Z2199⟩,⟨Z2992,(R Z7172 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4595,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1639,(R (R Z5597 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u45 Z2333 45),(R Z6700 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3337,Z7544,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,Z7761,(R u65 Z115 65)⟩,⟨(R u84 Z1035 84),(R (R Z5046 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1866 u108 108),(R Z5824 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2579 49),Z6860,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z357 8),Z4083,Z7843,(R u8 Z357 8)⟩,⟨Z1330,Z5217,Z1330,Z1330⟩,⟨Z2047,Z6150,Z2047,Z2047⟩,⟨(R Z2835 u127 127),Z7060,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z544,(R (R Z4367 u63 63) u127 127),Z544,Z544⟩,⟨(R u93 Z1487 93),Z5439,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2240 u108 108),Z6572,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3049 u124 124),Z7285,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z724,Z4655,Z724,Z724⟩,⟨Z1726,(R (R Z5637 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u109 Z2365 109),Z6737,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3458,Z7606,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3530,Z7709,(R u65 Z19 65)⟩,⟨(R u16 Z790 16),Z4910,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1787,(R (R Z5704 u63 63) u127 127),Z1787,Z1787⟩,⟨(R (R Z2486 u80 80) u108 108),Z6777,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3761,Z7787,(R u84 Z187 84)⟩,⟨(R u88 Z1134 88),(R (R Z5101 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1949,(R (R Z5871 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2660,(R Z6894 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,⟨Z1389,Z5243,Z1389,Z1389⟩,⟨Z2133,Z6352,Z2133,Z2133⟩,⟨Z2880,Z7133,Z2880,Z2880⟩⟩,⟨⟨Z567,Z4507,Z567,Z567⟩,⟨(R u29 Z1509 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2299 45),(R Z6629 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3179 u64 64),Z7375,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z7730,(R u1 Z37 1)⟩,⟨(R Z907 u20 20),Z4956,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1824,(R (R Z5746 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2516 113),Z6830,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z272,Z3827,Z7806,Z272⟩,⟨Z1193,Z5146,Z1193,Z1193⟩,⟨Z1973,Z6006,Z1973,Z1973⟩,⟨Z2749,(R Z6985 u108 108),Z2749,Z2749⟩⟩,⟨⟨Z499,Z4210,Z499,Z499⟩,⟨(R u60 Z1423 60),(R (R Z5267 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2179,Z6416,Z2179,Z2179⟩,⟨(R u60 Z2950 60),(R Z7156 u108 108),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z585,(R Z4559 u103 103),Z585,Z585⟩,⟨(R u29 Z1564 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2320 109),Z6668,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7524 u108 108),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,Z7746,(R u65 Z70 65)⟩,⟨(R u84 Z1018 84),Z5010,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1840,Z5796,Z1840,Z1840⟩,⟨(R u113 Z2551 113),(R Z6847 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z320,Z3878,(R (R Z7826 u64 64) u108 108),Z320⟩,⟨(R u93 Z1286 93),Z5185,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,Z6080,Z2033,Z2033⟩,⟨Z2782,(R Z7016 u108 108),Z2782,Z2782⟩⟩,⟨⟨Z519,(R (R Z4251 u63 63) u127 127),Z519,Z519⟩,⟨(R Z1462 u124 124),(R (R Z5297 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2212,Z6528,Z2212,Z2212⟩,⟨(R Z2996 u124 124),Z7245,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4615,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1650 88),Z5603,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2337 45),(R Z6708 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3352,Z7559,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R Z7769 u108 108),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),(R (R Z5056 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1871,Z1871⟩,⟨(R u49 Z2590 49),(R Z6864 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4099,(R Z7848 u64 64),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1345,Z5224,Z1345,Z1345⟩,⟨Z2067,(R Z6167 u64 64),Z2067,Z2067⟩,⟨(R (R Z2839 u103 103) u127 127),Z7091,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z548,(R (R Z4418 u63 63) u127 127),Z548,Z548⟩,⟨(R u93 Z1491 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2245 60),Z6580,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3055 60),(R Z7319 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z768,(R (R Z4671 u63 63) u127 127),Z768,Z768⟩,⟨Z1737,(R (R Z5646 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u45 Z2386 45),Z6743,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3464,Z7625,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R Z7714 u108 108),(R u65 Z23 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4919,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1800,(R Z5717 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2497 49),Z6798,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3767,(R Z7793 u64 64),(R u65 Z221 65)⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨Z1956,Z5964,Z1956,Z1956⟩,⟨(R u84 Z2673 84),Z6912,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z482,Z4176,Z482,Z482⟩,⟨Z1406,Z5251,Z1406,Z1406⟩,⟨Z2151,Z6368,Z2151,Z2151⟩,⟨(R u88 Z2884 88),Z7139,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4522 u103 103),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1529 93),Z5527,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2304 45),(R Z6634 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3183,(R Z7381 u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R Z7734 u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z924 84),Z4979,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1828,(R Z5764 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2521 113),Z6835,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z290,Z3854,Z7813,Z290⟩,⟨(R u88 Z1231 88),Z5158,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1983,Z6018,Z1983,Z1983⟩,⟨Z2759,(R Z6994 u108 108),Z2759,Z2759⟩⟩,⟨⟨Z503,Z4218,Z503,Z503⟩,⟨(R u60 Z1432 60),Z5281,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2184 u108 108),Z6440,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z2961 60),(R Z7162 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z605,Z4582,Z605,Z605⟩,⟨(R u93 Z1581 93),Z5579,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),Z6678,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3316 u124 124),(R Z7532 u108 108),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,(R Z7750 u108 108),(R u1 Z90 1)⟩,⟨(R u84 Z1025 84),(R Z5021 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1850,Z5807,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6851,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4051,(R (R Z7831 u64 64) u108 108),(R Z347 u72 72)⟩,⟨Z1304,(R (R Z5192 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2038,Z6116,Z2038,Z2038⟩,⟨Z2786,(R Z7020 u108 108),Z2786,Z2786⟩⟩,⟨⟨Z533,Z4327,Z533,Z533⟩,⟨(R u29 Z1473 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2232,Z6540,Z2232,Z2232⟩,⟨(R u60 Z3002 60),(R Z7258 u108 108),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z696,(R Z4623 u103 103),Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5612,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),Z6722,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,(R Z7581 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,Z7774,(R u65 Z129 65)⟩,⟨(R u93 Z1088 93),Z5062,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),(R (R Z5842 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2604 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R (R Z4118 u63 63) u127 127),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1354,Z5229,Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6208 u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7118,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z555,Z4426,Z555,Z555⟩,⟨(R u93 Z1495 93),Z5468,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2251,Z6592,Z2251,Z2251⟩,⟨(R u60 Z3062 60),Z7349,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4703,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1753,Z5658,Z1753,Z1753⟩,⟨(R u109 Z2409 109),(R Z6747 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,Z7689,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,Z7719,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4926,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,(R Z5730 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2508 113),Z6808,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R Z7798 u108 108),(R u65 Z233 65)⟩,⟨(R Z1171 u24 24),Z5132,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1963,Z5990,Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z6927,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z488,(R (R Z4186 u63 63) u127 127),Z488,Z488⟩,⟨Z1410,(R (R Z5257 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2158,Z6380,Z2158,Z2158⟩,⟨(R u113 Z2921 113),Z7147,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4539,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1533 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2312 45),(R Z6645 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3207,Z7390,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7738,(R u65 Z62 65)⟩,⟨(R Z957 u20 20),(R (R Z4990 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1832,(R (R Z5778 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u49 Z2526 49),Z6839,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3864,(R Z7818 u108 108),(R Z295 u72 72)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5164 u63 63) u127 127),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1995,(R Z6028 u64 64),Z1995,Z1995⟩,⟨Z2771,Z7003,Z2771,Z2771⟩⟩,⟨⟨Z507,(R Z4223 u103 103),Z507,Z507⟩,⟨Z1442,(R Z5287 u103 103),Z1442,Z1442⟩,⟨(R Z2188 u108 108),Z6500,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2979,Z7168,Z2979,Z2979⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4587 u63 63) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1593 93),Z5587,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,Z6684,Z2329,Z2329⟩,⟨Z3325,Z7540,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z7754,(R u1 Z101 1)⟩,⟨(R u84 Z1029 84),(R Z5032 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1857,(R (R Z5816 u63 63) u127 127),Z1857,Z1857⟩,⟨Z2574,(R Z6856 u108 108),Z2574,Z2574⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4066,(R Z7836 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1317,Z5213,Z1317,Z1317⟩,⟨(R u8 Z2043 8),Z6136,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2797,(R Z7030 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z539,Z4356,Z539,Z539⟩,⟨(R u29 Z1483 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2236 u108 108),Z6548,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3045,(R Z7272 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R Z719 u80 80),(R Z4643 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5624 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2361 109),Z6727,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3417,(R Z7598 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3733,(R Z7778 u108 108),(R u8 Z159 8)⟩,⟨Z1102,Z5067,Z1102,Z1102⟩,⟨Z1936,(R (R Z5852 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u113 Z2615 113),Z6876,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,(R (R Z5234 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2082 u72 72),Z6228,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2871,Z7124,Z2871,Z2871⟩⟩,⟨⟨Z559,Z4442,Z559,Z559⟩,⟨(R u93 Z1499 93),Z5476,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 Z2256 60),(R Z6602 u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3072 60),(R Z7361 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z781 16),Z4716,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1760,Z5667,Z1760,Z1760⟩,⟨(R u16 Z2453 16),Z6761,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3498,(R Z7696 u64 64),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R Z7705 u108 108),(R u1 Z9 1)⟩,⟨(R u16 (R u8 Z786 8) 16),(R (R Z4731 u63 63) u127 127),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1770,(R (R Z5692 u63 63) u127 127),Z1770,Z1770⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6772 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z181 84),Z3756,Z7783,(R u84 Z181 84)⟩,⟨(R u88 Z1124 88),Z5089,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1946,Z5864,Z1946,Z1946⟩,⟨(R u60 Z2633 60),(R Z6882 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,⟨Z1369,Z5240,Z1369,Z1369⟩,⟨(R u109 Z2116 109),Z6274,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,Z7129,Z2877,Z2877⟩⟩,⟨⟨Z564,(R (R Z4466 u63 63) u127 127),Z564,Z564⟩,⟨(R u29 Z1505 29),Z5499,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2262 60),Z6613,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7370 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,Z7725,(R u65 Z34 65)⟩,⟨Z883,Z4935,Z883,Z883⟩,⟨Z1821,(R (R Z5737 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2513 113),Z6816,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3823,Z7803,(R u8 Z262 8)⟩,⟨(R u88 Z1182 88),Z5141,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1969,Z6000,Z1969,Z1969⟩,⟨Z2734,Z6969,Z2734,Z2734⟩⟩,⟨⟨Z496,Z4198,Z496,Z496⟩,⟨(R u60 Z1417 60),Z5263,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2170,(R Z6400 u64 64),Z2170,Z2170⟩,⟨(R u113 Z2939 113),(R Z7152 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4552 u63 63) u127 127),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1554 29),(R Z5560 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),Z6656,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3306,Z7514,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,Z7743,(R u65 Z67 65)⟩,⟨Z979,(R Z5004 u103 103),Z979,Z979⟩,⟨Z1837,(R Z5789 u103 103),Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z6844,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3875,(R Z7823 u108 108),(R u8 Z308 8)⟩,⟨Z1254,Z5176,Z1254,Z1254⟩,⟨Z2002,Z6068,Z2002,Z2002⟩,⟨Z2778,Z7011,Z2778,Z2778⟩⟩,⟨⟨Z512,Z4246,Z512,Z512⟩,⟨Z1451,Z5293,Z1451,Z1451⟩,⟨Z2209,Z6516,Z2209,Z2209⟩,⟨(R Z2993 u124 124),(R Z7181 u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4603,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u88 Z1641 88),Z5599,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 Z2334 45),Z6701,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,(R Z7545 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R Z7762 u64 64),(R u65 Z116 65)⟩,⟨(R u84 Z1039 84),Z5047,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1868 u108 108),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2587 49),Z6861,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4086,Z7844,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1336,Z5218,Z1336,Z1336⟩,⟨(R u8 Z2048 8),Z6152,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2836 u103 103),(R Z7067 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z545,(R (R Z4368 u63 63) u127 127),Z545,Z545⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,(R Z6574 u108 108),Z2241,Z2241⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7286 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z729 16),Z4666,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1727,(R (R Z5642 u63 63) u127 127),Z1727,Z1727⟩,⟨Z2382,Z6738,Z2382,Z2382⟩,⟨Z3460,(R Z7612 u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z7710,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4915,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1788,(R (R Z5707 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6778 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3762,Z7789,(R Z189 u72 72)⟩,⟨(R u88 Z1135 88),(R (R Z5114 u63 63) u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1950,Z5935,Z1950,Z1950⟩,⟨(R u84 Z2664 84),Z6896,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z475,(R Z4159 u103 103),Z475,Z475⟩,⟨Z1395,Z5245,Z1395,Z1395⟩,⟨Z2136,Z6360,Z2136,Z2136⟩,⟨(R u88 Z2881 88),Z7134,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z569,(R (R Z4511 u63 63) u127 127),Z569,Z569⟩,⟨(R u29 Z1510 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2301 45),(R Z6630 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3180 u64 64),(R Z7376 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R Z7731 u64 64),(R u1 Z38 1)⟩,⟨Z908,Z4962,Z908,Z908⟩,⟨Z1825,(R (R Z5749 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2517 113),Z6831,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z281,Z3829,(R Z7807 u64 64),Z281⟩,⟨Z1200,(R (R Z5147 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1974,Z6008,Z1974,Z1974⟩,⟨Z2750,Z6987,Z2750,Z2750⟩⟩,⟨⟨Z500,Z4211,Z500,Z500⟩,⟨Z1425,(R (R Z5276 u63 63) u127 127),Z1425,Z1425⟩,⟨Z2180,(R Z6424 u108 108),Z2180,Z2180⟩,⟨Z2952,(R (R Z7157 u64 64) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z593,Z4564,Z593,Z593⟩,⟨(R u29 Z1565 29),Z5567,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2321 109),(R Z6672 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7525,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R Z7747 u64 64),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5011 u63 63) u127 127),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1845,Z5800,Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z6848,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z326,Z3879,(R Z7828 u108 108),Z326⟩,⟨(R u93 Z1287 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2034 8),Z6082,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2783,(R Z7017 u108 108),Z2783,Z2783⟩⟩,⟨⟨Z522,(R (R Z4252 u63 63) u127 127),Z522,Z522⟩,⟨(R u29 Z1468 29),Z5299,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,(R Z6532 u64 64),Z2229,Z2229⟩,⟨Z2997,Z7248,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4616,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1655 u80 80),Z5606,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2338 45),(R Z6709 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3355,(R Z7560 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,Z7770,(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z5058,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),(R Z5833 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2591 49),(R Z6865 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4108,(R Z7851 u64 64),(R u8 Z366 8)⟩,⟨Z1349,Z5226,Z1349,Z1349⟩,⟨Z2068,Z6184,Z2068,Z2068⟩,⟨Z2840,Z7097,Z2840,Z2840⟩⟩,⟨⟨Z550,(R (R Z4419 u63 63) u127 127),Z550,Z550⟩,⟨(R u93 Z1492 93),Z5454,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2246,Z6582,Z2246,Z2246⟩,⟨(R u60 Z3056 60),Z7323,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4680,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1749,Z5648,Z1749,Z1749⟩,⟨(R u45 Z2393 45),Z6744,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3465,(R Z7626 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R Z7715 u108 108),(R u65 Z24 65)⟩,⟨(R u16 (R u8 Z795 8) 16),(R (R Z4920 u63 63) u127 127),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R Z1812 u103 103),Z5720,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2505 49),(R Z6799 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R Z7795 u64 64),(R u65 Z226 65)⟩,⟨Z1161,Z5123,Z1161,Z1161⟩,⟨Z1957,Z5980,Z1957,Z1957⟩,⟨(R Z2675 u124 124),Z6915,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z483,Z4182,Z483,Z483⟩,⟨Z1407,Z5253,Z1407,Z1407⟩,⟨Z2154,Z6370,Z2154,Z2154⟩,⟨(R u88 Z2885 88),Z7143,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z573,Z4526,Z573,Z573⟩,⟨(R u93 Z1530 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2305 45),(R Z6636 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3195,(R (R Z7382 u64 64) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,Z7735,(R u1 Z43 1)⟩,⟨Z926,Z4980,Z926,Z926⟩,⟨Z1829,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1829,Z1829⟩,⟨Z2522,Z6836,Z2522,Z2522⟩⟩,⟨⟨Z291,Z3860,Z7815,Z291⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5160,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1984,Z6020,Z1984,Z1984⟩,⟨Z2763,Z6995,Z2763,Z2763⟩⟩,⟨⟨Z504,Z4219,Z504,Z504⟩,⟨(R Z1434 u20 20),Z5283,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2185 u108 108),Z6444,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z2962 60),Z7165,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4583,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),Z6681,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,Z7533,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R Z7751 u108 108),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z5025,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1851,Z5809,Z1851,Z1851⟩,⟨(R u113 Z2556 113),Z6853,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4054,(R (R Z7832 u64 64) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1307,Z5208,Z1307,Z1307⟩,⟨(R u8 Z2039 8),Z6128,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2787,Z7025,Z2787,Z2787⟩⟩,⟨⟨Z534,Z4330,Z534,Z534⟩,⟨(R u29 Z1474 29),Z5308,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2233,(R Z6542 u108 108),Z2233,Z2233⟩,⟨(R u60 Z3003 60),Z7259,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z714,(R Z4631 u103 103),Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5616 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2358 109),Z6723,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3385,Z7588,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R Z7775 u64 64),(R u65 Z130 65)⟩,⟨Z1091,Z5063,Z1091,Z1091⟩,⟨(R Z1920 u103 103),Z5845,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2605 113),Z6872,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,(R (R Z4119 u63 63) u127 127),Z406,Z406⟩,⟨Z1355,Z5230,Z1355,Z1355⟩,⟨(R (R Z2079 u72 72) u103 103),Z6212,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7120,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z556,Z4427,Z556,Z556⟩,⟨(R u93 Z1496 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2252 60),Z6596,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3066 60),Z7351,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z776,(R (R Z4706 u63 63) u127 127),Z776,Z776⟩,⟨Z1755,Z5661,Z1755,Z1755⟩,⟨(R u109 Z2412 109),Z6748,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3491,(R Z7690 u108 108),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,Z7720,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4929 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u103 103),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2509 113),Z6809,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z7799 u108 108),(R u65 Z239 65)⟩,⟨(R Z1172 u24 24),Z5133,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1964,Z5992,Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z6930,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z489,(R (R Z4187 u63 63) u127 127),Z489,Z489⟩,⟨Z1411,Z5258,Z1411,Z1411⟩,⟨Z2159,Z6382,Z2159,Z2159⟩,⟨(R u113 Z2927 113),Z7148,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z578 16),Z4540,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1534 93),Z5546,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),(R Z6647 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,Z7393,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7739,(R u65 Z63 65)⟩,⟨(R Z959 u20 20),Z4991,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,Z5781,Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z6840,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3866,(R Z7819 u108 108),(R Z296 u72 72)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z5167 u103 103),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1996,Z6030,Z1996,Z1996⟩,⟨Z2772,Z7004,Z2772,Z2772⟩⟩,⟨⟨Z508,(R Z4224 u103 103),Z508,Z508⟩,⟨(R u84 Z1444 84),(R Z5288 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2189,Z6504,Z2189,Z2189⟩,⟨Z2989,(R Z7169 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4588 u63 63) u127 127),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1606,Z5588,Z1606,Z1606⟩,⟨(R u45 Z2330 45),(R Z6688 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3331,Z7541,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,Z7756,(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1860,(R Z5819 u103 103),Z1860,Z1860⟩,⟨Z2575,Z6857,Z2575,Z2575⟩⟩,⟨⟨(R Z352 u103 103),Z4070,Z7840,(R Z352 u103 103)⟩,⟨Z1321,(R Z5214 u103 103),Z1321,Z1321⟩,⟨Z2044,(R Z6142 u108 108),Z2044,Z2044⟩,⟨Z2803,Z7032,Z2803,Z2803⟩⟩,⟨⟨Z541,Z4363,Z541,Z541⟩,⟨(R u93 Z1484 93),Z5432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2237 u108 108),Z6550,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7273 u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2362 109),Z6728,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3422,Z7599,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3735,(R Z7779 u108 108),(R Z165 u20 20)⟩,⟨Z1114,Z5068,Z1114,Z1114⟩,⟨Z1937,Z5853,Z1937,Z1937⟩,⟨(R u113 Z2616 113),(R Z6877 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,Z5235,Z1359,Z1359⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨Z2872,Z7125,Z2872,Z2872⟩⟩,⟨⟨Z560,Z4444,Z560,Z560⟩,⟨(R u29 Z1501 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2257,(R Z6604 u108 108),Z2257,Z2257⟩,⟨(R (R u60 Z3075 60) u64 64),Z7362,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4718 u63 63) u127 127),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1761,(R (R Z5671 u63 63) u127 127),Z1761,Z1761⟩,⟨(R Z2456 u64 64),Z6762,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3500,Z7697,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3527,Z7706,(R u1 Z12 1)⟩,⟨(R u16 Z787 16),(R (R Z4732 u63 63) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1773,Z5700,Z1773,Z1773⟩,⟨(R (R Z2484 u80 80) u108 108),Z6775,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3758,Z7785,Z182⟩,⟨(R u88 Z1125 88),Z5093,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1947,(R (R Z5865 u63 63) u127 127),Z1947,Z1947⟩,⟨(R u60 Z2645 60),(R Z6883 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z459,Z4150,Z459,Z459⟩,⟨Z1380,Z5241,Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z6288,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,(R Z7130 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z565,(R (R Z4467 u63 63) u127 127),Z565,Z565⟩,⟨(R u29 Z1507 29),Z5501,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),Z6615,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7371,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3585,(R Z7726 u64 64),Z35⟩,⟨(R Z904 u20 20),(R (R Z4936 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1822,(R (R Z5742 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2514 113),(R Z6817 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3825,Z7804,(R u8 Z263 8)⟩,⟨(R u88 Z1184 88),Z5143,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1971,(R Z6002 u108 108),Z1971,Z1971⟩,⟨Z2747,Z6982,Z2747,Z2747⟩⟩,⟨⟨Z497,Z4202,Z497,Z497⟩,⟨Z1419,Z5264,Z1419,Z1419⟩,⟨Z2171,Z6408,Z2171,Z2171⟩,⟨Z2942,(R Z7154 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z583 16),Z4556,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1555 29),(R Z5561 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z6660,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3310,(R Z7515 u108 108),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z7744,(R u65 Z68 65)⟩,⟨Z988,Z5005,Z988,Z988⟩,⟨Z1838,(R Z5791 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2549 113),Z6845,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3876,(R Z7824 u108 108),(R u8 Z309 8)⟩,⟨(R u29 Z1255 29),(R (R Z5177 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R Z6074 u108 108),Z2030,Z2030⟩,⟨Z2780,Z7014,Z2780,Z2780⟩⟩,⟨⟨Z516,Z4247,Z516,Z516⟩,⟨(R u84 Z1453 84),Z5294,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2210,Z6520,Z2210,Z2210⟩,⟨(R Z2994 u124 124),Z7207,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4607,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1645,(R Z5600 u103 103),Z1645,Z1645⟩,⟨(R u45 Z2335 45),Z6703,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3341,(R Z7546 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R Z7767 u64 64),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),(R (R Z5050 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u108 108),(R Z5828 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2588 49),(R Z6862 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z360 8),Z4087,Z7846,(R u8 Z360 8)⟩,⟨Z1337,Z5220,Z1337,Z1337⟩,⟨(R u8 Z2049 8),Z6155,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7087,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z546,Z4374,Z546,Z546⟩,⟨(R u93 Z1489 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2243,(R Z6576 u108 108),Z2243,Z2243⟩,⟨(R Z3051 u127 127),(R Z7291 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z750,Z4667,Z750,Z750⟩,⟨Z1735,Z5643,Z1735,Z1735⟩,⟨(R u45 Z2383 45),Z6739,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3462,(R Z7615 u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R Z7712 u108 108),(R u65 Z21 65)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4916,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨(R u49 Z2490 49),Z6796,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3763,(R Z7790 u64 64),Z194⟩,⟨(R u88 Z1137 88),Z5116,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1951,Z5954,Z1951,Z1951⟩,⟨(R u84 Z2667 84),Z6897,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z478,(R Z4160 u103 103),Z478,Z478⟩,⟨Z1396,(R (R Z5246 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2145,Z6364,Z2145,Z2145⟩,⟨(R u88 Z2882 88),Z7137,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 Z570 16),Z4518,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),(R Z6631 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3181 u64 64),(R Z7377 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7732 u64 64),(R u1 Z39 1)⟩,⟨(R u84 Z920 84),(R (R Z4965 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1826,(R (R Z5752 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u113 Z2518 113),(R Z6832 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z282,Z3830,Z7810,Z282⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5156 u63 63) u127 127),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1975,Z6010,Z1975,Z1975⟩,⟨Z2754,Z6992,Z2754,Z2754⟩⟩,⟨⟨Z501,Z4212,Z501,Z501⟩,⟨(R u60 Z1426 60),Z5279,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2182,Z6428,Z2182,Z2182⟩,⟨(R u60 Z2958 60),Z7160,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z594,Z4574,Z594,Z594⟩,⟨(R u29 Z1567 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2322 109),Z6674,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3314 u127 127),(R Z7530 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3653,(R Z7748 u108 108),Z88⟩,⟨(R u88 (R u84 Z1021 84) 88),Z5017,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1847,(R (R Z5801 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z6849 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z340,Z3881,(R (R Z7829 u64 64) u108 108),Z340⟩,⟨(R u93 Z1292 93),Z5188,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2036,Z6084,Z2036,Z2036⟩,⟨Z2784,(R Z7018 u108 108),Z2784,Z2784⟩⟩,⟨⟨Z525,Z4314,Z525,Z525⟩,⟨(R u29 Z1470 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,Z6534,Z2230,Z2230⟩,⟨(R Z2998 u124 124),(R Z7250 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z671,(R (R Z4619 u63 63) u127 127),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5607 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2339 45),(R Z6712 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3357,(R Z7566 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,Z7772,(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),Z5059,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),(R Z6866 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4114,(R Z7852 u64 64),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1352,(R Z5227 u103 103),Z1352,Z1352⟩,⟨Z2070,Z6192,Z2070,Z2070⟩,⟨Z2841,(R Z7100 u108 108),Z2841,Z2841⟩⟩,⟨⟨Z551,(R (R Z4420 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1493 93),Z5459,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2248 60),Z6584,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3060 60),(R Z7331 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4687,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1751,(R (R Z5649 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u45 Z2395 45),Z6745,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,(R Z7632 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R Z7716 u108 108),(R u65 Z25 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4923,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1813 u103 103),(R (R Z5724 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2506 113),Z6804,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R Z7796 u64 64),(R u65 Z227 65)⟩,⟨Z1167,Z5125,Z1167,Z1167⟩,⟨Z1960,Z5986,Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z6923,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z485,Z4183,Z485,Z485⟩,⟨Z1408,Z5254,Z1408,Z1408⟩,⟨Z2156,Z6372,Z2156,Z2156⟩,⟨(R u88 Z2886 88),(R Z7145 u108 108),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z574,Z4527,Z574,Z574⟩,⟨(R u93 Z1531 93),(R Z5534 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2306 45),(R Z6640 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3197,Z7386,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,Z7736,(R u1 Z44 1)⟩,⟨Z934,Z4981,Z934,Z934⟩,⟨Z1830,Z5769,Z1830,Z1830⟩,⟨(R u49 Z2523 49),Z6837,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z3861,(R Z7816 u64 64),Z293⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5161,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1987,Z6022,Z1987,Z1987⟩,⟨Z2768,Z7001,Z2768,Z2768⟩⟩,⟨⟨Z505,Z4220,Z505,Z505⟩,⟨Z1440,(R (R Z5284 u63 63) u127 127),Z1440,Z1440⟩,⟨(R Z2186 u108 108),(R Z6448 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2965,(R Z7166 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4584,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2326 109),Z6682,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,(R Z7538 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R Z7752 u108 108),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5028 u63 63) u127 127),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1854,(R (R Z5810 u63 63) u127 127),Z1854,Z1854⟩,⟨(R u113 Z2557 113),Z6854,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4055,Z7834,(R (R Z349 u72 72) u103 103)⟩,⟨Z1309,Z5209,Z1309,Z1309⟩,⟨(R u8 Z2040 8),Z6131,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2791,Z7028,Z2791,Z2791⟩⟩,⟨⟨Z536,Z4336,Z536,Z536⟩,⟨(R u29 Z1477 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2234,(R Z6544 u108 108),Z2234,Z2234⟩,⟨(R u60 Z3009 60),(R Z7265 u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z715,(R Z4635 u103 103),Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5621,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2359 109),(R Z6724 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3395,Z7589,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3721,(R Z7776 u108 108),Z141⟩,⟨Z1095,Z5064,Z1095,Z1095⟩,⟨Z1924,(R (R Z5846 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2612 113),(R Z6873 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4120 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z5231,Z1356,Z1356⟩,⟨(R (R Z2080 u72 72) u103 103),Z6214,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7121 u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z4435,Z557,Z557⟩,⟨(R u93 Z1497 93),(R Z5473 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2253,(R Z6600 u64 64),Z2253,Z2253⟩,⟨(R u60 Z3067 60),(R Z7352 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z4707 u63 63) u127 127),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1756,(R (R Z5662 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u109 Z2421 109),Z6753,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3493,Z7691,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,Z7721,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4931,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨(R u113 Z2510 113),Z6810,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3813,(R Z7800 u108 108),Z244⟩,⟨(R Z1173 u24 24),(R (R Z5137 u63 63) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1966,Z5994,Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R Z6931 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,(R (R Z4188 u63 63) u127 127),Z491,Z491⟩,⟨Z1412,Z5259,Z1412,Z1412⟩,⟨Z2160,Z6388,Z2160,Z2160⟩,⟨(R u113 Z2928 113),Z7149,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z579,Z4547,Z579,Z579⟩,⟨(R u93 Z1535 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2314 109),(R Z6648 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,(R Z7396 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R Z7740 u64 64),(R u65 Z64 65)⟩,⟨(R Z960 u20 20),Z4997,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,(R (R Z5782 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u49 Z2529 49),(R Z6841 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3868,(R Z7820 u108 108),(R Z297 u72 72)⟩,⟨(R u88 Z1242 88),(R Z5168 u103 103),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1999,Z6048,Z1999,Z1999⟩,⟨Z2774,Z7007,Z2774,Z2774⟩⟩,⟨⟨Z509,Z4227,Z509,Z509⟩,⟨Z1445,(R Z5290 u103 103),Z1445,Z1445⟩,⟨Z2197,(R Z6508 u108 108),Z2197,Z2197⟩,⟨Z2990,Z7170,Z2990,Z2990⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4591 u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5592,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2331 45),Z6695,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3333,Z7542,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3679,Z7757,(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z5036,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1863,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z6858,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4071,(R Z7841 u64 64),(R u8 Z354 8)⟩,⟨Z1322,Z5215,Z1322,Z1322⟩,⟨(R u8 Z2045 8),(R Z6144 u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2810,(R Z7035 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z542,Z4364,Z542,Z542⟩,⟨(R u93 Z1485 93),Z5433,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2238 u108 108),Z6564,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7275 u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,Z5633,Z1712,Z1712⟩,⟨(R u109 Z2363 109),Z6729,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3427,Z7602,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3737,(R Z7780 u108 108),(R u84 Z175 84)⟩,⟨(R Z1118 u24 24),Z5069,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1940,(R (R Z5856 u63 63) u127 127),Z1940,Z1940⟩,⟨(R u113 Z2617 113),Z6879,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,Z5236,Z1360,Z1360⟩,⟨(R u45 Z2084 45),Z6252,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2873 88),Z7126,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z561,Z4451,Z561,Z561⟩,⟨(R u29 Z1502 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2258 60),Z6606,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7363 u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4719 u63 63) u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1762,Z5675,Z1762,Z1762⟩,⟨Z2469,Z6766,Z2469,Z2469⟩,⟨Z3501,(R Z7698 u108 108),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3528,Z7707,(R u1 Z18 1)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4904,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1774,(R (R Z5701 u63 63) u127 127),Z1774,Z1774⟩,⟨(R Z2485 u80 80),Z6776,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u84 Z183 84),Z3759,(R Z7786 u64 64),(R u84 Z183 84)⟩,⟨(R u88 Z1133 88),Z5098,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1948,(R (R Z5868 u63 63) u127 127),Z1948,Z1948⟩,⟨(R Z2651 u20 20),Z6890,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z471,Z4152,Z471,Z471⟩,⟨Z1383,Z5242,Z1383,Z1383⟩,⟨(R u109 Z2122 109),(R Z6292 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2879 88),Z7131,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u16 Z566 16),Z4474,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1508 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),(R Z6625 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,Z7373,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7728,(R u1 Z36 1)⟩,⟨(R Z906 u20 20),Z4955,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1823,Z5745,Z1823,Z1823⟩,⟨(R u113 Z2515 113),Z6829,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3826,Z7805,Z267⟩,⟨Z1186,Z5144,Z1186,Z1186⟩,⟨Z1972,(R Z6004 u108 108),Z1972,Z1972⟩,⟨Z2748,Z6984,Z2748,Z2748⟩⟩,⟨⟨Z498,Z4203,Z498,Z498⟩,⟨(R u60 Z1420 60),Z5266,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2172,Z6412,Z2172,Z2172⟩,⟨Z2946,(R Z7155 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z584 16),(R Z4558 u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1556 29),(R Z5562 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2319 109),Z6664,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7523,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z7745,(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z5007,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1839,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1839,Z1839⟩,⟨(R u113 Z2550 113),Z6846,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3877,(R Z7825 u108 108),(R u8 Z310 8)⟩,⟨(R u93 Z1281 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,(R Z6076 u108 108),Z2032,Z2032⟩,⟨Z2781,(R Z7015 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z518,(R (R Z4250 u63 63) u127 127),Z518,Z518⟩,⟨(R u84 Z1456 84),Z5296,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2211,Z6524,Z2211,Z2211⟩,⟨(R Z2995 u124 124),(R Z7241 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4608,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u88 Z1647 88),Z5601,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2336 45),Z6704,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,Z7557,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R Z7768 u64 64),(R u65 Z118 65)⟩,⟨(R u29 Z1057 29),(R (R Z5053 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1870 u108 108),(R Z5830 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2589 49),(R Z6863 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4095,(R Z7847 u64 64),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1343,(R (R Z5221 u63 63) u127 127),Z1343,Z1343⟩,⟨(R u8 Z2050 8),Z6156,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7088 u108 108),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z547,(R Z4392 u103 103),Z547,Z547⟩,⟨(R u93 Z1490 93),Z5449,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2244,Z6578,Z2244,Z2244⟩,⟨(R u60 Z3054 60),Z7312,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z767,(R (R Z4670 u63 63) u127 127),Z767,Z767⟩,⟨Z1736,Z5645,Z1736,Z1736⟩,⟨(R u45 Z2384 45),(R Z6741 u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3463,(R Z7616 u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R Z7713 u108 108),(R u65 Z22 65)⟩,⟨(R u16 Z793 16),Z4917,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1799,(R (R Z5716 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u49 Z2494 49),Z6797,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,Z7792,(R u1 Z195 1)⟩,⟨Z1146,Z5118,Z1146,Z1146⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨(R u84 Z2670 84),Z6907,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z480,Z4167,Z480,Z480⟩,⟨Z1402,Z5247,Z1402,Z1402⟩,⟨Z2150,Z6366,Z2150,Z2150⟩,⟨Z2883,(R Z7138 u108 108),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z571 16),Z4519,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1528 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2303 45),(R Z6632 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3182 u64 64),(R Z7379 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,Z7733,(R u1 Z41 1)⟩,⟨(R u84 Z923 84),(R (R Z4978 u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1827,(R (R Z5760 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u113 Z2519 113),Z6833,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z3831,(R Z7811 u64 64),Z283⟩,⟨(R u88 Z1229 88),(R Z5157 u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1976,Z6012,Z1976,Z1976⟩,⟨Z2757,Z6993,Z2757,Z2757⟩⟩,⟨⟨Z502,Z4215,Z502,Z502⟩,⟨(R u60 Z1429 60),Z5280,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2183 u108 108),Z6430,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z2959 60),Z7161,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z599,Z4576,Z599,Z599⟩,⟨(R u93 Z1580 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2323 109),Z6676,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7531,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R Z7749 u108 108),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5020 u63 63) u127 127),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1848,(R (R Z5806 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z6850,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z343,Z4050,(R Z7830 u108 108),Z343⟩,⟨(R u93 Z1293 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2037 8),Z6096,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2785,(R Z7019 u108 108),Z2785,Z2785⟩⟩,⟨⟨Z531,Z4326,Z531,Z531⟩,⟨(R u29 Z1471 29),Z5305,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2231,Z6536,Z2231,Z2231⟩,⟨Z2999,Z7251,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4620 u63 63) u127 127),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5610,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2356 109),Z6720,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3359,Z7579,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,Z7773,(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z5060,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),(R Z6867 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4115,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1353,Z5228,Z1353,Z1353⟩,⟨Z2073,Z6200,Z2073,Z2073⟩,⟨Z2846,(R Z7106 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z554,Z4422,Z554,Z554⟩,⟨(R u93 Z1494 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2250 60),Z6588,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3061 60),(R Z7346 u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4691 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1752,(R (R Z5652 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u45 Z2397 45),Z6746,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3488,Z7688,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R (R Z7717 u64 64) u108 108),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4924,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1814 u103 103),(R Z5727 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2507 113),(R Z6805 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R Z7797 u108 108),(R u65 Z232 65)⟩,⟨(R Z1169 u24 24),(R (R Z5126 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1962,Z5988,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z6925 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z486,Z4184,Z486,Z486⟩,⟨Z1409,Z5256,Z1409,Z1409⟩,⟨Z2157,(R Z6376 u108 108),Z2157,Z2157⟩,⟨Z2893,Z7146,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z576 16),Z4535,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1532 93),Z5537,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2310 45),(R Z6644 u108 108),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3205,(R Z7387 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7737,(R u1 Z45 1)⟩,⟨Z936,Z4986,Z936,Z936⟩,⟨Z1831,(R (R Z5773 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u49 Z2525 49),(R Z6838 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3863,(R Z7817 u64 64),(R Z294 u72 72)⟩,⟨(R u88 Z1236 88),Z5163,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1990,Z6024,Z1990,Z1990⟩,⟨Z2769,(R Z7002 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z506,(R Z4222 u103 103),Z506,Z506⟩,⟨(R u84 Z1441 84),(R Z5286 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2187,Z6496,Z2187,Z2187⟩,⟨Z2978,Z7167,Z2978,Z2978⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4586 u63 63) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1591 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2328 109),Z6683,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3320,(R Z7539 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,(R (R Z7753 u64 64) u108 108),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R Z5030 u103 103),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1856,(R (R Z5813 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z6855 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4063,Z7835,(R (R Z350 u72 72) u103 103)⟩,⟨Z1315,Z5212,Z1315,Z1315⟩,⟨Z2042,Z6132,Z2042,Z2042⟩,⟨Z2794,Z7029,Z2794,Z2794⟩⟩,⟨⟨Z537,Z4351,Z537,Z537⟩,⟨(R u29 Z1481 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2235,Z6546,Z2235,Z2235⟩,⟨Z3041,Z7270,Z3041,Z3041⟩⟩,⟨⟨(R Z718 u80 80),(R Z4636 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5623,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2360 109),Z6726,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3413,(R Z7590 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3722,(R Z7777 u108 108),(R u8 Z154 8)⟩,⟨Z1101,Z5066,Z1101,Z1101⟩,⟨Z1930,(R (R Z5849 u63 63) u127 127),Z1930,Z1930⟩,⟨(R u113 Z2613 113),Z6874,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4122,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z5233,Z1357,Z1357⟩,⟨(R (R Z2081 u72 72) u103 103),Z6216,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2867,Z7122,Z2867,Z2867⟩⟩,⟨⟨Z558,(R Z4439 u103 103),Z558,Z558⟩,⟨(R u93 Z1498 93),Z5474,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 Z2254 60),(R Z6601 u108 108),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3068 60),(R Z7355 u108 108),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4708 u63 63) u127 127),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1759,Z5666,Z1759,Z1759⟩,⟨Z2435,(R Z6757 u108 108),Z2435,Z2435⟩,⟨Z3495,Z7692,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3574,Z7723,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4932,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,Z5733,Z1819,Z1819⟩,⟨(R u113 Z2511 113),(R Z6811 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3817,(R Z7801 u108 108),Z247⟩,⟨(R u88 Z1177 88),Z5138,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1967,Z5996,Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z6951,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z492,Z4194,Z492,Z492⟩,⟨Z1413,(R Z5260 u103 103),Z1413,Z1413⟩,⟨Z2161,Z6392,Z2161,Z2161⟩,⟨(R u113 Z2933 113),Z7150,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z580,(R (R Z4550 u63 63) u127 127),Z580,Z580⟩,⟨(R u93 Z1536 93),Z5554,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2315 109),(R (R Z6652 u64 64) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3304,(R Z7397 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R Z7741 u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z967 84),(R (R Z5001 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1835,(R (R Z5785 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u49 Z2530 49),Z6842,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3873,(R Z7821 u108 108),(R Z299 u72 72)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2000,Z6052,Z2000,Z2000⟩,⟨Z2775,(R Z7009 u108 108),Z2775,Z2775⟩⟩,⟨⟨Z510,Z4231,Z510,Z510⟩,⟨(R u84 Z1447 84),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2198,Z6512,Z2198,Z2198⟩,⟨Z2991,(R Z7171 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z618,(R Z4592 u103 103),Z618,Z618⟩,⟨(R u88 Z1637 88),Z5593,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2332 45),Z6696,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3335,Z7543,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R Z7758 u64 64),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5041 u63 63) u127 127),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1865 u108 108),(R Z5823 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2578 49),Z6859,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4078,(R Z7842 u64 64),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1329,Z5216,Z1329,Z1329⟩,⟨(R u8 Z2046 8),Z6148,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7036 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z543,(R (R Z4366 u63 63) u127 127),Z543,Z543⟩,⟨(R u93 Z1486 93),Z5434,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2239 u108 108),(R Z6568 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7279,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z722,(R (R (R Z4648 u63 63) u103 103) u127 127),Z722,Z722⟩,⟨Z1723,Z5636,Z1723,Z1723⟩,⟨(R u109 Z2364 109),Z6735,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3456,(R Z7605 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z176,Z3738,(R (R Z7781 u64 64) u108 108),Z176⟩,⟨(R Z1119 u24 24),Z5071,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,(R (R Z5859 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2626,(R Z6880 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1365,Z5238,Z1365,Z1365⟩,⟨(R u109 Z2110 109),(R Z6268 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2875 88),(R Z7127 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z562,Z4462,Z562,Z562⟩,⟨(R u29 Z1503 29),(R (R Z5493 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2259 60),Z6608,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7364,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4720 u63 63) u127 127),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1763,(R Z5683 u103 103),Z1763,Z1763⟩,⟨Z2475,Z6770,Z2475,Z2475⟩,⟨Z3503,Z7699,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30689 ok30689)
