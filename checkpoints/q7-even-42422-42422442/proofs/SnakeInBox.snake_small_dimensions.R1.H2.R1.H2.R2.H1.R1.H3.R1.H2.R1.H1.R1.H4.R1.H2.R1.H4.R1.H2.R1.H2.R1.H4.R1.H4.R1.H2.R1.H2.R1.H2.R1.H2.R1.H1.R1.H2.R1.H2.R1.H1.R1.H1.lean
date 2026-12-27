import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s31150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248919773) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 918844288233209928) (lf 1351843) (lf 1351843)) (node (lf 516123) (lf 1080958476085788716) (lf 516123) (lf 516123)) (node (lf 778333) (lf 108862657576996) (lf 778333) (lf 778333))) (node (node (lf 22541666230281) (lf 3195173) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 8265060158517142978576) (lf 128104447402121) (lf 128104447402121)) (node (lf 614467) (lf 118757658787848) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 15839461484) (lf 1990851) (lf 1990851))) (node (node (lf 9961376916589078724614) (lf 3391835) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11142328850567594852366) (lf 95668115193886) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443769540) (lf 127557845606504) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 1099005864776204392) (lf 1925227) (lf 1925227))) (node (node (lf 30238650327059) (lf 12885450816) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447589) (lf 131955086458956) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 8560027917512914272268) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792662171728))) (node (node (node (lf 1335443) (lf 16510730430) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 95667175669776) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548349) (lf 1008901980485746734) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 129753513033766) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111941) (lf 3457327) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034107016) (lf 123155503644696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 918844288368394372) (lf 96767089795094) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241445) (lf 17181884534) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 3309929) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 117659019165736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710733) (lf 14496628744) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016382146554406048989228) (lf 140751985492038) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532435) (lf 15033983072) (lf 118208171532435) (lf 118208171532435)) (node (lf 11437512784544503578662) (lf 8264925058224903012382) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 114912724066449) (lf 129751902421006) (lf 114912724066449) (lf 114912724066449)) (lf 141303419314385))) (node (node (node (lf 11074084997) (lf 3326211) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553314) (lf 711647911599128592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228243487) (lf 8265006136212335362102) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818524) (lf 13289062470) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 13624254603) (lf 3408193) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 6715389545532692463640) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466154191170060422) (lf 1769627) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 140749300858916) (lf 7986798631) (lf 7986798631))) (node (node (lf 792713258540826760) (lf 3375481) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132503030833321) (lf 11677630510) (lf 132503030833321) (lf 132503030833321)) (node (lf 130306155323533) (lf 1153029265873731592) (lf 130306155323533) (lf 130306155323533)) (lf 15906676941)) (node (node (lf 101715094462613) (lf 783718705078321192) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 8265105202209998159902) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262509879316) (lf 130851816718356) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1108019665060905138))) (node (node (node (lf 4764852231) (lf 3408145) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 8264925050528321617936) (lf 1384489) (lf 1384489)) (node (lf 21475369022) (lf 1080969471202066496) (lf 21475369022) (lf 21475369022)) (node (lf 876647) (lf 17181474884) (lf 876647) (lf 876647))) (node (node (lf 112711552835723) (lf 3342663) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511117) (lf 8264961083723387158552) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147973) (lf 747687706351681572) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161893) (lf 14497022128) (lf 7584161893) (lf 7584161893))) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 123157516910646) (lf 12282405043) (lf 12282405043)) (node (lf 16040681671) (lf 11812306956) (lf 16040681671) (lf 16040681671)) (lf 16175194287)) (node (node (lf 1269907) (lf 1008913530458210348) (lf 1269907) (lf 1269907)) (node (lf 106115288703129) (lf 8855337967672552390696) (lf 106115288703129) (lf 106115288703129)) (node (lf 118211661586583) (lf 12349259798) (lf 118211661586583) (lf 118211661586583)) (lf 16577880247)))) (node (node (node (node (lf 1106053) (lf 140753864851644) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 112163272949836) (lf 1351717) (lf 1351717)) (node (lf 94905178124558540946620442) (lf 7084369475098456277038) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 129753378816036) (lf 778323) (lf 778323))) (node (node (lf 79791760533807327459983364) (lf 3162407) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168319113) (lf 8855446040869469945872) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663171) (lf 10403020812) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 2097368) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387271) (lf 3408225) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221931) (lf 109961766567966) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443769480) (lf 140753461272686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 972886384317087812) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517438318590189256710) (lf 13423370312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702591025301) (lf 123159664394326) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716465226405969936) (lf 101166882062348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 141303419363565))) (node (node (node (lf 872488965) (lf 17248952545) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 109960827043856) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559221) (lf 8264961099116549947444) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 1507504) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261243017) (lf 3359031) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154468875) (lf 6641539518842936737816) (lf 3154468875) (lf 3154468875)) (node (lf 1630279) (lf 11007123492) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 972868789983297572) (lf 16443547845) (lf 16443547845))) (node (node (lf 1224988445433233416) (lf 3244397) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97318524526761) (lf 98967589650476) (lf 97318524526761) (lf 97318524526761)) (node (lf 59928551661581) (lf 135249057988616) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177963) (lf 1108004269548552272) (lf 16175177963) (lf 16175177963))) (node (node (lf 118209782145159) (lf 756694358199435294) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 8855247890182446678046) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178546321) (lf 792723703900438542) (lf 132505178546321) (lf 132505178546321)) (lf 9445818464107210014928))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 7379454313390888255504) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581247) (lf 918834385179476022) (lf 1581247) (lf 1581247)) (node (lf 123709890961617) (lf 15839199340) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856059428) (lf 6641611576436974796824) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 40136939708425) (lf 15838961772) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 7305793448880598712356) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248256136) (lf 3539321) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751733905) (lf 100067638165556) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707854109071898132676) (lf 972891877848776712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8855504637150434525356)) (node (node (lf 101715094446217) (lf 900812289283219496) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 8264916056523206393896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 792723704303091732) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 64329148440629))) (node (node (node (lf 9597689991) (lf 3162391) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 8855247882485865283600) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744817) (lf 8855355999663247949896) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892581) (lf 130855172161606) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835717) (lf 3539277) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 8855301930079440338968) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906183) (lf 101166211096614) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807456308923179341512744) (lf 134152768061556) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 810731505810817156) (lf 13087522846) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16308953267) (lf 12885590080) (lf 16308953267) (lf 16308953267)) (node (lf 130855844004038) (lf 114358605185036) (lf 130855844004038) (lf 130855844004038)) (lf 16040943791)) (node (node (lf 10551816850382935736334) (lf 900827139535339566) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 864792845495992488) (lf 8265105207707556298792) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1108004270019068054) (lf 130851950936086) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1112522164304265398)))) (node (node (node (node (lf 1597573) (lf 17249001711) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 6420151563962208682000) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548443) (lf 7379562416274619760686) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 17181212708) (lf 680011) (lf 680011))) (node (node (lf 79791760605869320014209028) (lf 3326247) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521225897) (lf 95667712540696) (lf 128105521225897) (lf 128105521225897)) (node (lf 46734412128261) (lf 936833944040112140) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 17181769832) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745239183) (lf 3514795) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155279) (lf 123155906297886) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679563) (lf 7305586267904576503816) (lf 1679563) (lf 1679563)) (node (lf 1071986469458493610) (lf 1044953873959944260) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118207768879251) (lf 1335380) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 8264898036627138740254) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432081) (lf 90169483231246) (lf 14027432081) (lf 14027432081)) (lf 141303419363537))) (node (node (node (lf 1409392645) (lf 17248952513) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 123154966773776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548469) (lf 8855337974269622157364) (lf 1548469) (lf 1548469)) (node (lf 1843421) (lf 1769648) (lf 1843421) (lf 1843421))) (node (node (lf 7379454317793297612932) (lf 3506487) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 7526983234382605828120) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 1441915) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 882802294994272292) (lf 1892455) (lf 1892455))) (node (node (lf 79724190736521) (lf 3244399) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783081) (lf 11543412780) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827939109294114897932) (lf 7305658325498614562824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726061) (lf 140753059381352) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026202252887867526) (lf 783715955963707422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 7379562407478526738462) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 11812372500) (lf 5839167571) (lf 5839167571)) (lf 1990771))) (node (node (node (lf 7231862348606289805445) (lf 3227913) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127004935774343) (lf 6715389541134645952528) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819226783) (lf 8855446061760190873654) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430691536) (lf 2097336) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 24740152582149) (lf 3227973) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390292645) (lf 7895990173451506008088) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 16375832692) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1044953871812460580) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 7084346957107568115856) (lf 12080283700) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8707854107422429315212) (lf 140751984984072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1648379043718709350)) (node (node (lf 828746454143238280) (lf 1080971124227833896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 7527082322370501181480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 118759068172308) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16443547829))) (node (node (node (lf 10134610055) (lf 3424537) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824421) (lf 7379562399781945344016) (lf 97318121824421) (lf 97318121824421)) (node (lf 869299194305118384) (lf 8265105227498765598796) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 14497218640) (lf 1876131) (lf 1876131))) (node (node (lf 918828891648401546) (lf 3391829) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707709976289488437388) (lf 7896125281440327368728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 12349472923) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 1044943977013116998) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 98966046916740) (lf 11678277678) (lf 98966046916740) (lf 98966046916740)) (node (lf 64324987297813) (lf 112163608428616) (lf 64324987297813) (lf 64324987297813)) (node (lf 130855441318030) (lf 130851279847436) (lf 130855441318030) (lf 130855441318030)) (lf 1958063)) (node (node (lf 86441664369572064459407374) (lf 1080959579020197934) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845361676440) (lf 8264952087519248678956) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622509721) (lf 7305658333195195957270) (lf 123709622509721) (lf 123709622509721)) (lf 25233899636)))) (node (node (node (node (lf 1597575) (lf 17181884654) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 8855121781696298680336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466539) (lf 7527172397661583638574) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 108862791794726) (lf 1810643) (lf 1810643))) (node (node (lf 110511187370119) (lf 3457325) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 109961363914776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907840344261) (lf 101165002874900) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 134156391448686) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222791) (lf 3309923) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 98967321215016) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663115) (lf 12349145096) (lf 1663115) (lf 1663115)) (node (lf 62129722662957) (lf 972891882009526342) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 100615582834823) (lf 14362001475) (lf 100615582834823) (lf 100615582834823)) (node (lf 30239992635415) (lf 8264916051025648255006) (lf 30239992635415) (lf 30239992635415)) (node (lf 16175079633) (lf 108861181181966) (lf 16175079633) (lf 16175079633)) (lf 132507057856689))) (node (node (node (lf 4630683653) (lf 3195139) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 6641539514444890226704) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592303) (lf 7379562420672666271798) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 16376004724) (lf 6376054815) (lf 6376054815))) (node (node (lf 1006739467) (lf 3440955) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 7084306412609045069848) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 13154607172) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 1062946280089419812) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316510998665) (lf 3162487) (lf 97316510998665) (lf 97316510998665)) (node (lf 132504104607919) (lf 98967723868206) (lf 132504104607919) (lf 132504104607919)) (node (lf 130305886871693) (lf 936845488643768328) (lf 130305886871693) (lf 130305886871693)) (lf 132507057823917)) (node (node (lf 13745439023113) (lf 918841536971112478) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 8855301933377975222302) (lf 135802102669463) (lf 135802102669463)) (node (lf 1089988771729391762) (lf 114359142055956) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16443662515))) (node (node (node (lf 2617319431) (lf 3293453) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 6715398548333900709904) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 175926223028284) (lf 918839882737614912) (lf 175926223028284) (lf 175926223028284)) (node (lf 140752589619408) (lf 127556503011396) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 9887797105876965343236) (lf 3211591) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130303739125901) (lf 7527082313574408159256) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101532530700077023300) (lf 2097179) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266164902) (lf 8560172046994641551398) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 918841536031588368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497287824) (lf 109963377180726) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14027415695) (lf 6051198665889813790732) (lf 14027415695) (lf 14027415695)) (lf 16175194347)) (node (node (lf 972878684850651272) (lf 878307491996762156) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719529) (lf 7896071247040891846696) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804250415303) (lf 140751985082388) (lf 135804250415303) (lf 135804250415303)) (lf 7986896951))) (node (node (node (lf 13355901063) (lf 3440927) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824393) (lf 8855301925681393827856) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620231119024) (lf 10402988040) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 134154378182736) (lf 1892515) (lf 1892515))) (node (node (lf 17043571204103) (lf 3424599) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026049777679) (lf 8265105198911463276568) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668971721) (lf 127555698122856) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 17181638832) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 30238247673875) (lf 12215148598) (lf 30238247673875) (lf 30238247673875)) (node (lf 101716973740181) (lf 131954818023496) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535388905489) (lf 6125057699778824273932) (lf 44535388905489) (lf 44535388905489)) (lf 62129856913489)) (node (node (lf 104464276209806) (lf 918841539252813888) (lf 104464276209806) (lf 104464276209806)) (node (lf 499739) (lf 8265006130714777223212) (lf 499739) (lf 499739)) (node (lf 123159866687640) (lf 91270471270436) (lf 123159866687640) (lf 123159866687640)) (lf 1007723))))) (node (node (node (node (node (lf 90117) (lf 17248919741) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 963880284506996808) (lf 1368227) (lf 1368227)) (node (lf 1007679) (lf 8265105209906579554348) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 114360215797796) (lf 761939) (lf 761939))) (node (node (lf 40133852274697) (lf 3227941) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716705222821) (lf 8855355968876922372112) (lf 101716705222821) (lf 101716705222821)) (node (lf 680003) (lf 1044920334828765192) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 15973679214) (lf 1990819) (lf 1990819))) (node (node (lf 9961448974183116652550) (lf 3440987) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11142328850567594819598) (lf 98966650126366) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7969930299079227113608) (lf 130856380489838) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 140753059119208) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836371475) (lf 13087801408) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447573) (lf 14362001492) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750363153) (lf 8707601870102859120652) (lf 53331750363153) (lf 53331750363153)) (lf 1657386792662138960))) (node (node (node (lf 1597587) (lf 2105585) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 98965710602256) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575925) (lf 8265105211006091182126) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 130853024677926) (lf 1663131) (lf 1663131))) (node (node (lf 92919001391241) (lf 3391797) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 96767090581526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 792724804888477732) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898509) (lf 3342697) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 123156577386536) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 127552476479496) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429734148749316948012) (lf 1153049061244076102) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 118209782145171) (lf 16107462768) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 8855220868584682405918) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085556881) (lf 130851414065166) (lf 123709085556881) (lf 123709085556881)) (lf 141303419314353))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 8264852992934283558928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 8855301946572114755638) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 13960151120) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476787339) (lf 3440961) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723173) (lf 7084324427007554584600) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 1769595) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 118759605174308) (lf 6912794663) (lf 6912794663))) (node (node (lf 936828446616682632) (lf 3424633) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106114751766673) (lf 117659421818926) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306960629957) (lf 7674737322161552801800) (lf 130306960629957) (lf 130306960629957)) (lf 15906676909)) (node (node (lf 101715094462601) (lf 878297596123529256) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505322663) (lf 8855401012569777553438) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 134150351650836) (lf 1761367) (lf 1761367)) (lf 2007157))) (node (node (node (lf 2617434119) (lf 3457297) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 6715425569931664982032) (lf 22542605918217) (lf 22542605918217)) (node (lf 21475369020) (lf 8265105220901695832128) (lf 21475369020) (lf 21475369020)) (node (lf 843811) (lf 114362497499206) (lf 843811) (lf 843811))) (node (node (lf 95117487743109) (lf 3457353) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 7527136356769936703512) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 101166076878884) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161865) (lf 127555698294888) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801122309) (lf 774708756306296856) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170899) (lf 131953610063926) (lf 12148170899) (lf 12148170899)) (node (lf 13624729743) (lf 12349177868) (lf 13624729743) (lf 13624729743)) (lf 16175194287)) (node (node (lf 1269899) (lf 819750800632234030) (lf 1269899) (lf 1269899)) (node (lf 101716973658265) (lf 918826688598081576) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116066455) (lf 108861718052886) (lf 135804116066455) (lf 135804116066455)) (lf 16577781975)))) (node (node (node (node (lf 1138821) (lf 140753864720572) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 1080976073842098252) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 7527091332868290822190) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 130852890460196) (lf 778315) (lf 778315))) (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 86871619387416) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728707) (lf 9396248588) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 129757942218856) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956871) (lf 3440993) (lf 9731956871) (lf 9731956871)) (node (lf 105015240155303) (lf 112160789856286) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443753096) (lf 76974940848136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 972891881875308612) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517546404981246148614) (lf 13691543628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 131955757547606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 140749300662284) (lf 14027432137) (lf 14027432137)) (lf 132507192107185))) (node (node (node (lf 1409359877) (lf 17248952513) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 112159850332176) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559213) (lf 864790090139303988) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 13154779204) (lf 6510321741) (lf 6510321741))) (node (node (lf 6198790635083801870468) (lf 3408183) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7181033515) (lf 6715326495137909162008) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504451858498) (lf 11141341222) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 8560036937906308562980) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080250851340) (lf 3309933) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 106114751783085) (lf 100067101294636) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 17180983304) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 140751985573968) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6715326495144419672198) (lf 878294296917508126) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 7084369466302363254814) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353681) (lf 140751985033230) (lf 132506252353681) (lf 132506252353681)) (lf 9445818464107210014896))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 127005338443943) (lf 8264898028930557345808) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292335) (lf 8265060179407863906358) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474265) (lf 15973417070) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 24740152582155) (lf 3547567) (lf 24740152582155) (lf 24740152582155)) (node (lf 11068532857727317475340) (lf 6715398552731947221016) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874311) (lf 15972810779) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 972885282657959972) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489248239752) (lf 3187075) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132504104607913) (lf 105565196386356) (lf 132504104607913) (lf 132504104607913)) (node (lf 8117504253868195217548) (lf 8560226073697495678984) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999)) (node (node (lf 119307280490633) (lf 918826693899681832) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925142) (lf 7084333443002902364200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617996332616565440534) (lf 7231862348601457147924) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 7852564533))) (node (node (node (lf 10134560903) (lf 3211543) (lf 10134560903) (lf 10134560903)) (node (lf 1333122667058085924) (lf 7084369458605781860368) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 106115557171377) (lf 8855446071655795523656) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925349) (lf 134153707094086) (lf 1925349) (lf 1925349))) (node (node (lf 774698310208405636) (lf 3178833) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 7527172385566955733016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502125705) (lf 118758397141030) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404873) (lf 17181376688) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 83572884127876) (lf 11275624488) (lf 83572884127876) (lf 83572884127876)) (node (lf 8929043885775664726162) (lf 117660629778496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114362766901390) (lf 14496661516) (lf 114362766901390) (lf 114362766901390)) (lf 1958119)) (node (node (lf 10551960965571011592206) (lf 918841538044854318) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495992472) (lf 8855446054063609479208) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108004270018969750) (lf 135249997512726) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 7986913385)))) (node (node (node (node (lf 1138823) (lf 17249001663) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 6641512492847125954576) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564851) (lf 7527136368864564609070) (lf 1564851) (lf 1564851)) (node (lf 1007699) (lf 11812519974) (lf 1007699) (lf 1007699))) (node (node (lf 92918464454791) (lf 3457321) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289417) (lf 98966247473176) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681079912863791333380) (lf 10403037198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 130857722298476) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480971) (lf 3539297) (lf 10671480971) (lf 10671480971)) (node (lf 131403519221903) (lf 131951999451166) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 90169080578056) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1098997069488488516) (lf 1941613) (lf 1941613))) (node (node (lf 87421443301511) (lf 688195) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 8855193846986918133790) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 91268994875406) (lf 15101206729) (lf 15101206729)) (lf 141303419363505))) (node (node (node (lf 2483134469) (lf 17248821441) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 131951059927056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548461) (lf 918833285667848244) (lf 1548461) (lf 1548461)) (node (lf 1810637) (lf 15570698344) (lf 1810637) (lf 1810637))) (node (node (lf 7379454317793767399558) (lf 3522871) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745452171) (lf 7895918115857467949080) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504384708614) (lf 1507355) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 891809494249029668) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015053) (lf 3285391) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524493969) (lf 117659287601196) (lf 97318524493969) (lf 97318524493969)) (node (lf 114912724082885) (lf 101166882029576) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 140753864687732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026205551489900678) (lf 878297595452440606) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505339063) (lf 7527136360068471586846) (lf 135802505339063) (lf 135802505339063)) (node (lf 5704933395) (lf 12349243412) (lf 5704933395) (lf 5704933395)) (lf 7986913395))) (node (node (node (lf 1105927) (lf 3293449) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 7084324422609508073488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564847) (lf 7527172407557188288576) (lf 1564847) (lf 1564847)) (node (lf 123709823844560) (lf 108864805060676) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 42332338626565) (lf 3293509) (lf 42332338626565) (lf 42332338626565)) (node (lf 97318390292621) (lf 8264925054926368129048) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 16509747227) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 101166882275366) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 10939924496) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320616) (lf 123157382692916) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8707854109071898083468) (lf 1153049057083326472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13503521126143666995246)) (node (node (lf 972861642219094152) (lf 783720904101576748) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719541) (lf 7084369471799921393704) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 118759605043220) (lf 119311441748167) (lf 119311441748167)) (lf 134706416615604))) (node (node (node (lf 11208351879) (lf 3490073) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335525) (lf 7527136352371890192400) (lf 101716168335525) (lf 101716168335525)) (node (lf 9445602264933595545776) (lf 8855401037858544992332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925351) (lf 127557308317776) (lf 1925351) (lf 1925351))) (node (node (lf 918828891447050372) (lf 3424597) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 8855355973274968883224) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 12349472891) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 1098987172541661254) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 98966248267908) (lf 13087653934) (lf 98966248267908) (lf 98966248267908)) (node (lf 11363716799950764785700) (lf 13422461000) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1712209) (lf 134149814779916) (lf 1712209) (lf 1712209)) (lf 1974385)) (node (node (lf 855771350710796430) (lf 1080971124630487086) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516157) (lf 8855247897879028072492) (lf 516157) (lf 516157)) (node (lf 119311441666201) (lf 1153035863883120662) (lf 119311441666201) (lf 119311441666201)) (lf 25233899624)))) (node (node (node (node (lf 1204363) (lf 140753999085758) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 86871082516496) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466523) (lf 8265042160611307880494) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 114360350015526) (lf 1810635) (lf 1810635))) (node (node (lf 110512261111943) (lf 3506477) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 112160387203096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125907571875973) (lf 140747420688404) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 135255903092846) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745353871) (lf 3342691) (lf 11745353871) (lf 11745353871)) (node (lf 131403384938639) (lf 100066832859176) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 107761266884616) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 8560226107782356140102) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118207768879239) (lf 15033172003) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633258023) (lf 8855211861385427648542) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101206673) (lf 114358739402766) (lf 15101206673) (lf 15101206673)) (lf 141303419347153))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199943) (lf 6715326490739862650896) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592287) (lf 7527136373262611120182) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 16510222454) (lf 1843297) (lf 1843297))) (node (node (lf 2885787659) (lf 3473723) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 7379454317788934766616) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 13288824902) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 1071953479344177188) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697043081) (lf 3252619) (lf 114908697043081) (lf 114908697043081)) (node (lf 132503030849681) (lf 100067235512366) (lf 132503030849681) (lf 132503030849681)) (node (lf 121510062301381) (lf 1044931879700856840) (lf 121510062301381) (lf 121510062301381)) (lf 16175177933)) (node (node (lf 153933305790484) (lf 963877533244899358) (lf 153933305790484) (lf 153933305790484)) (node (lf 100617327796375) (lf 8265042151815214858270) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 14496727060) (lf 64327135043605) (lf 64327135043605)) (lf 16577880275))) (node (node (node (lf 4764803079) (lf 3162383) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 7084333429808762830864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 175926223028284) (lf 8855355995265201438784) (lf 175926223028284) (lf 175926223028284)) (node (lf 843877) (lf 129755526299716) (lf 843877) (lf 843877))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 8264952076524132401176) (lf 103915728511141) (lf 103915728511141)) (node (lf 12101532530700077006856) (lf 2097307) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908841) (lf 140751985229862) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 963877532305375248) (lf 1220629) (lf 1220629)) (node (lf 8855301943827363070096) (lf 112162400469046) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16040730823) (lf 1153002877862707212) (lf 16040730823) (lf 16040730823)) (lf 16175194343)) (node (node (lf 1269787) (lf 918828892922937388) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 8265006128515753967656) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441649815) (lf 1153049057888632852) (lf 119311441649815) (lf 119311441649815)) (lf 7986667575))) (node (node (node (lf 13356032135) (lf 3473695) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289447) (lf 7527172381168909221904) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620096901296) (lf 738675560167014408) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990891) (lf 135253889826896) (lf 1990891) (lf 1990891))) (node (node (lf 25840603766799) (lf 3490135) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142112669538808283150) (lf 8855401009271242670104) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311039013001) (lf 936856485035114564) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 140753059053672) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 30238650343447) (lf 12214362166) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025331) (lf 13690896460) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192781) (lf 7231862344203410636812) (lf 62128917192781) (lf 62128917192781)) (lf 62129722695761)) (node (node (lf 855771350710796430) (lf 1008911880586788928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007677) (lf 8265042159511796252716) (lf 1007677) (lf 1007677)) (node (lf 119311374549144) (lf 11812503588) (lf 119311374549144) (lf 119311374549144)) (lf 17248985325))))) (node (node (node (node (node (lf 155653) (lf 16443613373) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 1080973869248479267) (lf 1400995) (lf 1400995)) (node (lf 417835) (lf 7084360467899201519662) (lf 417835) (lf 417835)) (node (lf 761931) (lf 14496858148) (lf 761931) (lf 761931))) (node (node (lf 40134926016521) (lf 3309861) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121808009) (lf 1008885487811330064) (lf 97318121808009) (lf 97318121808009)) (node (lf 1614019) (lf 140747891343368) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 16376332404) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387275) (lf 3318163) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510375) (lf 100066161770526) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 17181638779) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 140753327554668) (lf 7315742763) (lf 7315742763))) (node (node (lf 30238650327047) (lf 13423108168) (lf 30238650327047) (lf 30238650327047)) (node (lf 101716973625493) (lf 15033172052) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843385361) (lf 9002749775282748817420) (lf 62127843385361) (lf 62127843385361)) (lf 1657386792527921232))) (node (node (node (lf 7158066364012550996100) (lf 2105569) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 100065222246416) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 8855446057362144362542) (lf 4362575917) (lf 4362575917)) (node (lf 120960373571738) (lf 135251071254566) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 110511187435657) (lf 3424565) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154485291) (lf 6346391613663047041048) (lf 3154485291) (lf 3154485291)) (node (lf 1026930679425286276) (lf 101165137092630) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 7231871364596804927524) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 3359083) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715618958) (lf 131952670539816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 129751499767816) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 1044953874765250640) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118208171532423) (lf 16107044931) (lf 118208171532423) (lf 118208171532423)) (node (lf 11437512780695877238806) (lf 7084360459103108497438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 132505178579089) (lf 135249460641806) (lf 132505178579089) (lf 132505178579089)) (lf 132506789224625))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 8855148803294062952464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 7527172402059630149686) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818512) (lf 1769656) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 13624270987) (lf 3473729) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 7527046284777389129752) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 15570526312) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1062950678135930916) (lf 16040927463) (lf 16040927463))) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132504104607917) (lf 123156980039726) (lf 132504104607917) (lf 132504104607917)) (node (lf 121509793800333) (lf 972886380290555912) (lf 121509793800333) (lf 121509793800333)) (lf 130307497500845)) (node (node (lf 119307280507017) (lf 864783498371137576) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968320663) (lf 8855446048566051340318) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 135249863294996) (lf 65426781003847) (lf 65426781003847)) (lf 7852679253))) (node (node (node (lf 4764917767) (lf 3490065) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241189) (lf 810727103401459728) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691389105) (lf 8855401031261475225664) (lf 106115691389105) (lf 106115691389105)) (node (lf 942187) (lf 14497136710) (lf 942187) (lf 942187))) (node (node (lf 112709673787525) (lf 3391821) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 7896071238244798824472) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013063) (lf 118758262923300) (lf 119311039013063) (lf 119311039013063)) (node (lf 7584161833) (lf 129754721550444) (lf 7584161833) (lf 7584161833))) (node (node (lf 99516071190675) (lf 10940039198) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 109964048269376) (lf 16308936883) (lf 16308936883)) (node (lf 16040681615) (lf 107761535320076) (lf 16040681615) (lf 16040681615)) (lf 1958123)) (node (node (lf 1302559) (lf 864786796906020910) (lf 1302559) (lf 1302559)) (node (lf 106115288604825) (lf 8265060171711282511912) (lf 106115288604825) (lf 106115288604825)) (node (lf 1108004270019068102) (lf 114359276273686) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16577781943)))) (node (node (node (node (lf 1204357) (lf 140753327849660) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 83572547584016) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548467) (lf 8264961095818015064110) (lf 1548467) (lf 1548467)) (node (lf 1007711) (lf 134151425392676) (lf 1007711) (lf 1007711))) (node (node (lf 79791760605869319544422404) (lf 3227943) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 92369177608216) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 738675560435449868) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 130857453863016) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938927759) (lf 3473761) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 10603888670) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663051) (lf 78074452492296) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 8560226106682844512324) (lf 15906726059) (lf 15906726059))) (node (node (lf 87421443301523) (lf 13690830915) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 131956428636256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 140751985016844) (lf 15101206733) (lf 15101206733)) (lf 141303419363561))) (node (node (node (lf 2483101701) (lf 17248821441) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 9664364560) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581245) (lf 7896071253637961613364) (lf 1581245) (lf 1581245)) (node (lf 6241820749) (lf 13288996934) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379382255801213173892) (lf 3424567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 7084261376612771282968) (lf 11745468587) (lf 11745468587)) (node (lf 12027664485213765386246) (lf 1441819) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 1153012775078117412) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080250851336) (lf 3162479) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 97318524526737) (lf 105564659515436) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827885064449117683724) (lf 792723703497785352) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 1153049061915164752) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7895918115861830975622) (lf 774708756708950046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669491) (lf 7527091324072197799966) (lf 135802102669491) (lf 135802102669491)) (node (lf 8855446076609772716176) (lf 90169885884436) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9445818464107209818288))) (node (node (node (lf 13221666949) (lf 3178761) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 6420241635954756255760) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292319) (lf 8855355989767643299894) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474257) (lf 16376070260) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42332338626571) (lf 3178821) (lf 42332338626571) (lf 42332338626571)) (node (lf 11068532865973856059404) (lf 7084333434206809341976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453641) (lf 15973179502) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 972886382169604132) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 109963242962996) (lf 132503030800529) (lf 132503030800529)) (node (lf 8707800064226900869260) (lf 1153035862943596552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856929839)) (node (node (lf 119309428007061) (lf 1008898686447255592) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 7084360464600666636328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 972867689397911572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 7852433461))) (node (node (node (lf 11208302727) (lf 3277079) (lf 11208302727) (lf 11208302727)) (node (lf 1333122667058085896) (lf 8264961079325340647440) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 141300197728433) (lf 1008918473160163404) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990885) (lf 135253218738246) (lf 1990885) (lf 1990885))) (node (node (lf 918813498284261508) (lf 3211601) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 8855337958876459368472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 1044926383417786406) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 891820490170613828) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 98966248267922) (lf 11544059948) (lf 98966248267922) (lf 98966248267922)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (node (lf 130855844003982) (lf 127552744914956) (lf 130855844003982) (lf 130855844003982)) (lf 16040911023)) (node (node (lf 10551960982613777399830) (lf 963877534318641198) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 833265998702641304) (lf 7084333445201925619756) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1108003719927611542) (lf 17181098006) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 206716105818216)))) (node (node (node (node (lf 1204359) (lf 17248936127) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 7084234350616960499728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564843) (lf 8265006131814288850990) (lf 1564843) (lf 1564843)) (node (lf 1007691) (lf 12349390886) (lf 1007691) (lf 1007691))) (node (node (lf 110510650499207) (lf 3391789) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160329) (lf 100065759117336) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115941660810297348) (lf 10403086356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 135255768875116) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222795) (lf 3162467) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 94569274638376) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 91268592222216) (lf 13758980235) (lf 13758980235)) (node (lf 62129722712141) (lf 140751985475652) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 100615985504407) (lf 14362001443) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 7084324430306089467934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948553) (lf 11812323342) (lf 16174948553) (lf 16174948553)) (lf 132507191877809))) (node (node (node (lf 4630618117) (lf 3162371) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 6346391609265000529936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 8265060178308352278580) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 15839133804) (lf 6510338135) (lf 6510338135))) (node (node (lf 7379454317793767399556) (lf 3359035) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772016811) (lf 8264852997332330070040) (lf 15772016811) (lf 15772016811)) (node (lf 14430052551) (lf 1507483) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 118759068303396) (lf 7986815079) (lf 7986815079))) (node (node (lf 97316511015049) (lf 3457393) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030849705) (lf 123156845821996) (lf 132503030849705) (lf 132503030849705)) (node (lf 130305886871749) (lf 882802293115224072) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 140753998905462) (lf 16175177957) (lf 16175177957))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7896071241543333707806) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 107762072190996) (lf 16309215443) (lf 16309215443)) (lf 16577896691))) (node (node (node (lf 1006706695) (lf 3326217) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 8264916043329066860560) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564831) (lf 7896107289032050409536) (lf 1564831) (lf 1564831)) (node (lf 140752589652184) (lf 114362363281476) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 42334217707533) (lf 3342661) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577771) (lf 8855220865286147522584) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 16510050422) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1044931881714122790) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 9664225296) (lf 12013723795) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 131953475846196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027415751) (lf 78074720927756) (lf 14027415751) (lf 14027415751)) (lf 1648378493627318318)) (node (node (lf 972878684850667668) (lf 810742501865848876) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974313) (lf 8264961092519480180776) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415315) (lf 1153035863748902932) (lf 135804250415315) (lf 135804250415315)) (lf 2023543))) (node (node (node (lf 13355835527) (lf 3359007) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 864770298930003984) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231151800) (lf 8855446079352376918102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 129756331606096) (lf 1990887) (lf 1990887))) (node (node (lf 918828891648401540) (lf 3359063) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 25841409253391) (lf 963853888913047576) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502109321) (lf 14496956571) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 140750777352262) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 11363716799950764785684) (lf 117661166649416) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750395977) (lf 135249326424076) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946281)) (node (node (lf 87421510402190) (lf 1008906383028650038) (lf 87421510402190) (lf 87421510402190)) (node (lf 499763) (lf 7084369473998944649260) (lf 499763) (lf 499763)) (node (lf 123709622395033) (lf 140751985098774) (lf 123709622395033) (lf 123709622395033)) (lf 25233883240)))) (node (node (node (node (lf 1335435) (lf 17181884606) (lf 1335435) (lf 1335435)) (node (lf 95119098552453) (lf 92368640737296) (lf 95119098552453) (lf 95119098552453)) (node (lf 1400987) (lf 918829987132964910) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 14496874534) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325701) (lf 3522861) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 10201235480) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125907840311429) (lf 140747421474836) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 17181818990) (lf 16443580645) (lf 16443580645))) (node (node (lf 6420178585566483398790) (lf 3178857) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 105564391079976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551710789) (lf 108860778528776) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 1153035867104346182) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 118209782161559) (lf 15033720928) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633159703) (lf 7527055295275178770462) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948497) (lf 14496677902) (lf 16174948497) (lf 16174948497)) (lf 141303419347121))) (node (node (node (lf 9463472261) (lf 3227907) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 7084261372214724771856) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 864791189650931766) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 2097328) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9597722763) (lf 3350935) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 6420241640352802766872) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909063) (lf 13959913552) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 1098975077108449316) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844559501) (lf 3277175) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751766697) (lf 105564793733166) (lf 106114751766697) (lf 106114751766697)) (node (lf 130306155323589) (lf 7674728314962298044424) (lf 130306155323589) (lf 130306155323589)) (lf 16175177901)) (node (node (lf 153933305790472) (lf 1080971123556745246) (lf 153933305790472) (lf 153933305790472)) (node (lf 135801968418983) (lf 918821191039942686) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262509879364) (lf 127553281785876) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16577880243))) (node (node (node (lf 1543626759) (lf 3244303) (lf 1543626759) (lf 1543626759)) (node (lf 8486322021408760414342) (lf 7379481334988652527632) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223028284) (lf 963875879145603136) (lf 175926223028284) (lf 175926223028284)) (node (lf 876645) (lf 130855037943876) (lf 876645) (lf 876645))) (node (node (lf 95117487743115) (lf 3260743) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390243469) (lf 7084369463003828371480) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 2097275) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584161895) (lf 1153049059096592422) (lf 7584161895) (lf 7584161895))) (node (node (lf 29138736029715) (lf 1080971122617221136) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466419) (lf 12214501430) (lf 1466419) (lf 1466419)) (node (lf 14027382927) (lf 90169349013516) (lf 14027382927) (lf 14027382927)) (lf 16175194343)) (node (node (lf 253979) (lf 963864889196724268) (lf 253979) (lf 253979)) (node (lf 101717107875993) (lf 900812290088566824) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804250415255) (lf 90170020102166) (lf 135804250415255) (lf 135804250415255)) (lf 13798700558169410289718))) (node (node (node (lf 1122313) (lf 3522847) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 8855337954478412857360) (lf 101716168335497) (lf 101716168335497)) (node (lf 565315) (lf 747682759421771784) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 17181573200) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750411) (lf 3539287) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328850567594852390) (lf 92369580261406) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035209) (lf 140750776918086) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110232232) (lf 140750777417798) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 47830836387863) (lf 12885426211) (lf 47830836387863) (lf 47830836387863)) (node (lf 99517816152213) (lf 117661435084876) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 7305649320498383061004) (lf 53331750395921) (lf 53331750395921)) (lf 13577312605488510992464)) (node (node (lf 303139) (lf 1008913531800387648) (lf 303139) (lf 303139)) (node (lf 516147) (lf 8265060173910305767468) (lf 516147) (lf 516147)) (node (lf 1008925627905540248) (lf 12349374500) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17248985309))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 140753864851676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1080973874818842696) (lf 1466531) (lf 1466531)) (node (lf 417819) (lf 7527082325669036064814) (lf 417819) (lf 417819)) (node (lf 1007709) (lf 127554355527716) (lf 1007709) (lf 1007709))) (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 8855401004873196158992) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 9395462156) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 16510550134) (lf 1876069) (lf 1876069))) (node (node (lf 9731956875) (lf 3375457) (lf 9731956875) (lf 9731956875)) (node (lf 97318524510351) (lf 105563719991326) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262138234951729288) (lf 140753058881640) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 109412288176133265261412394) (lf 7674737355146901635140) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 47832447049751) (lf 13422362691) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 16107044948) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192721) (lf 1153011673955860492) (lf 62128917192721) (lf 62128917192721)) (lf 132507192107241))) (node (node (node (lf 1089541) (lf 2105537) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 105562780467216) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 7527091336166825705524) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 17181229094) (lf 1810525) (lf 1810525))) (node (node (lf 110512261177481) (lf 3522869) (lf 110512261177481) (lf 110512261177481)) (node (lf 7181017131) (lf 6420178589958019465240) (lf 7181017131) (lf 7181017131)) (node (lf 1026932878448541828) (lf 140747555692566) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 7305658340891777351716) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 3195245) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 95669054717996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 130851011411976) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148748914294828) (lf 1098997070293794896) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 118209782210711) (lf 16107724912) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503480342) (lf 8264952079822667284510) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085524113) (lf 17181032462) (lf 123709085524113) (lf 123709085524113)) (lf 141303419117745))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 7084306408210998558736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 8265042165009354391606) (lf 12953575583) (lf 12953575583)) (node (lf 193520556802128) (lf 15570763880) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068316684945203691532) (lf 8855211858086892765208) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259987013) (lf 15570264168) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1098979475154960420) (lf 16577798375) (lf 16577798375))) (node (node (lf 936845489248256140) (lf 3473785) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 132503030833297) (lf 131953073193006) (lf 132503030833297) (lf 132503030833297)) (node (lf 130305886822541) (lf 1153030365385375752) (lf 130305886822541) (lf 130305886822541)) (lf 15906480301)) (node (node (lf 119309428007063) (lf 900812295390167080) (lf 119309428007063) (lf 119309428007063)) (node (lf 7010591510958326464662) (lf 6641602578033813061672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 17181081620) (lf 65426780905495) (lf 65426780905495)) (lf 7852679221))) (node (node (node (lf 4765048839) (lf 3522833) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 8264952072126085890064) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197744825) (lf 8855446067257749012544) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 127556637229126) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552868493) (lf 3490125) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 8265006119719660945432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 1044925283906158628) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047028777) (lf 130854233178222) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516071190661) (lf 10603749406) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 112163071557696) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 108861046964236) (lf 16040648847) (lf 16040648847)) (lf 16040943791)) (node (node (lf 52228882882575) (lf 878307492130979886) (lf 52228882882575) (lf 52228882882575)) (node (lf 7084382990303170461848) (lf 8855355982071061905448) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 972895731106496662) (lf 14496743446) (lf 972895731106496662) (lf 972895731106496662)) (lf 16577650871)))) (node (node (node (node (lf 1335429) (lf 134156258083004) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 5829855753602429288464) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548459) (lf 8855256906177794457646) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 135250937036836) (lf 778267) (lf 778267))) (node (node (lf 79791760605869320014209030) (lf 3309863) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101716705222793) (lf 94568200896536) (lf 101716705222793) (lf 101716705222793)) (node (lf 46734412161093) (lf 882790748511567884) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 135255500439656) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671497359) (lf 3490145) (lf 10671497359) (lf 10671497359)) (node (lf 131403519221927) (lf 117658348077086) (lf 131403519221927) (lf 131403519221927)) (node (lf 7181279307) (lf 6124994647185017716744) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1153035866970128452) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615582834835) (lf 13691805772) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 7527028273677414498334) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948557) (lf 82472901722126) (lf 16174948557) (lf 16174948557)) (lf 132507192074417))) (node (node (node (lf 4630585349) (lf 17248952545) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 117657408552976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685058221) (lf 8855301945472603127860) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 13960085584) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379454313395251101828) (lf 3473719) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 7379409281792660979736) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 1441947) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 101166882258980) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1225023080250834952) (lf 3211631) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 132503030849709) (lf 112161729380396) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827939109294114947084) (lf 792724803009429512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 1099005866923688040) (lf 15906726093) (lf 15906726093))) (node (node (lf 7896026205551489900690) (lf 878296495940796446) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 8264961087021922041886) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 91269397528596) (lf 1728595) (lf 1728595)) (lf 9445818464106941382832))) (node (node (node (lf 13221798021) (lf 3211529) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 6641602564839673528336) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564855) (lf 8265105215404137693238) (lf 1564855) (lf 1564855)) (node (lf 141302345441489) (lf 16510287990) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42334217674763) (lf 3195205) (lf 42334217674763) (lf 42334217674763)) (node (lf 11068532865973856010252) (lf 7527055291976643887128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259986953) (lf 15972917358) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 8560181053094384680996) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 112162266251316) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854109071898132620) (lf 1044953869933412360) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856897071)) (node (node (lf 119309428007049) (lf 1080956280485314600) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651826838) (lf 7379508369780556333096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248573974) (lf 8560027921910960783380) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16443662517))) (node (node (node (lf 13355786375) (lf 3293463) (lf 13355786375) (lf 13355786375)) (node (lf 1333122667058069512) (lf 8855256889685120040976) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 141300197695665) (lf 1080976068271833164) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876163) (lf 17181491270) (lf 1876163) (lf 1876163))) (node (node (lf 7527046280383705464964) (lf 3244369) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 918817892505059352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013061) (lf 12349472795) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388457) (lf 1044942877501489220) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 810731505810817156) (lf 13087637548) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412517) (lf 131954281152576) (lf 64324987412517) (lf 64324987412517)) (node (lf 130855843971214) (lf 129751768203276) (lf 130855843971214) (lf 130855843971214)) (lf 16040911023)) (node (node (lf 10551960982613777399822) (lf 1008901984982138926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864792845495894168) (lf 8264925065921484406828) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123709622509769) (lf 792723704437309462) (lf 123709622509769) (lf 123709622509769)) (lf 206716105818216)))) (node (node (node (node (lf 1335431) (lf 16577847487) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 7526956208386795044880) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564827) (lf 8855301942174068244526) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 107763280150566) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001325703) (lf 3440941) (lf 92919001325703) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 105563317338136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681115943859833552900) (lf 101165002088468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 17181802604) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480967) (lf 3195235) (lf 10671480967) (lf 10671480967)) (node (lf 131403384971431) (lf 95668786282536) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925323) (lf 11812274184) (lf 1925323) (lf 1925323)) (node (lf 62129722662989) (lf 1153049061109858372) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118208171548823) (lf 14362632278) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 7527046288075924013086) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 12349194254) (lf 14027399313) (lf 14027399313)) (lf 141303419347177))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 6420178585559972954128) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 8265105214304626065460) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 15973351534) (lf 6510338079) (lf 6510338079))) (node (node (lf 1138699) (lf 3391803) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 8855148807692109463576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503794375) (lf 1507451) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 1044931881579905060) (lf 7047274567) (lf 7047274567))) (node (node (lf 114910844559503) (lf 3482023) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751783057) (lf 131952938975276) (lf 106114751783057) (lf 106114751783057)) (node (lf 112713566560397) (lf 891809492369981448) (lf 112713566560397) (lf 112713566560397)) (lf 132507057823949)) (node (node (lf 1253401) (lf 819744752982736926) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 8265006123018195828766) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 108861583835156) (lf 14430134419) (lf 14430134419)) (lf 16443662547))) (node (node (node (lf 1543577607) (lf 3244301) (lf 1543577607) (lf 1543577607)) (node (lf 6715398561535624495238) (lf 8855211853688846254096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 8855337980866691924032) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 14497120324) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 42334217674757) (lf 3162439) (lf 42334217674757) (lf 42334217674757)) (node (lf 130303739125925) (lf 7084360455804573614104) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 16509788278) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1044936279760633894) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 13087408144) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 105565330604086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040730827) (lf 81373255860236) (lf 16040730827) (lf 16040730827)) (lf 16175194347)) (node (node (lf 972878684850667656) (lf 864785697394393132) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107974297) (lf 864783493069537320) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748119) (lf 1044953870738718740) (lf 119311441748119) (lf 119311441748119)) (lf 7986896983))) (node (node (node (lf 11208417415) (lf 3408159) (lf 11208417415) (lf 11208417415)) (node (lf 101716705222823) (lf 8265006115321614434320) (lf 101716705222823) (lf 101716705222823)) (node (lf 1153027620231151792) (lf 1269883) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 130855843250256) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3408215) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 1080947480969510936) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 14497022107) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461608) (lf 140751448440912) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 17044108140563) (lf 12080144436) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973740197) (lf 123158724870216) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 17181016076) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946257)) (node (node (lf 104464276209814) (lf 900827140743299136) (lf 104464276209814) (lf 104464276209814)) (node (lf 499755) (lf 8264961094718503436332) (lf 499755) (lf 499755)) (node (lf 123159866687688) (lf 1153049058022850582) (lf 123159866687688) (lf 123159866687688)) (lf 1007731)))) (node (node (node (node (lf 1597579) (lf 17181819070) (lf 1597579) (lf 1597579)) (node (lf 125905692598437) (lf 94567664025616) (lf 125905692598437) (lf 125905692598437)) (node (lf 855787295240175770) (lf 8265060175009817395246) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728715) (lf 127554489745446) (lf 1728715) (lf 1728715))) (node (node (lf 110511187370117) (lf 3359023) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034123400) (lf 117657945423896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1026932878649893058) (lf 10403102742) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241477) (lf 135256305746036) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3211625) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 112161460944936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 114358336749576) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144620) (lf 1044953874094161990) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 100615985488019) (lf 15033172035) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437260579116744491030) (lf 7895990176750040891422) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132505178579145) (lf 127552879132686) (lf 132505178579145) (lf 132505178579145)) (lf 132507057660081))) (node (node (node (lf 10000343173) (lf 3293443) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 7379409277394614468624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 7896071254737473241142) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 13154844740) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476770955) (lf 3375425) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 6641602569237720039448) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430036103) (lf 1769499) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 1107982276363206692) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559497) (lf 3309943) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318390276241) (lf 112161863598126) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912724033677) (lf 972885280778911752) (lf 114912724033677) (lf 114912724033677)) (lf 132507057627309)) (node (node (lf 153933305774088) (lf 774711505823563816) (lf 153933305774088) (lf 153933305774088)) (node (lf 135801968418967) (lf 8855355976573503766558) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544200348022960848916) (lf 129752305074196) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16309182643))) (node (node (node (lf 2617368583) (lf 3375377) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 783705505637187600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223028284) (lf 1008911876090396736) (lf 175926223028284) (lf 175926223028284)) (node (lf 942181) (lf 135253084520516) (lf 942181) (lf 942181))) (node (node (lf 112709673787531) (lf 3293511) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577765) (lf 7527091320773662916632) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502125765) (lf 747687708499165220) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274537) (lf 107764488994884) (lf 7047274537) (lf 7047274537))) (node (node (lf 46732801122323) (lf 10939990040) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 16040730767) (lf 91268860657676) (lf 16040730767) (lf 16040730767)) (lf 1974511)) (node (node (lf 1302683) (lf 1008900885470511148) (lf 1302683) (lf 1302683)) (node (lf 106115288703145) (lf 8265042157312772997160) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116164807) (lf 11812388886) (lf 135804116164807) (lf 135804116164807)) (lf 16577880279))) (node (node (node (lf 13745036271623) (lf 3178789) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160359) (lf 918813494458548240) (lf 128105521160359) (lf 128105521160359)) (node (lf 581699) (lf 101165472743432) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 15571026024) (lf 1925283) (lf 1925283))) (node (node (lf 25840603750407) (lf 3359067) (lf 25840603750407) (lf 25840603750407)) (node (lf 11142328842320922066958) (lf 94568603549726) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107668906121) (lf 140751448268880) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992018976014504) (lf 140751448506448) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 47832447000599) (lf 12886237248) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322573477) (lf 123158993305676) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418129) (lf 972867688861040652) (lf 62127843418129) (lf 62127843418129)) (lf 1657386792662171752)) (node (node (lf 319523) (lf 1080971125838446656) (lf 319523) (lf 319523)) (node (lf 516139) (lf 1008900880974118956) (lf 516139) (lf 516139)) (node (lf 123159866572952) (lf 107763145932836) (lf 123159866572952) (lf 123159866572952)) (lf 17248985277))))))
set_option maxRecDepth 524288 in
private def p31150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97284dc47d005e12527e1c1c11f8542562429094a1331b0c80c501da03a233a84ac04d2129425e0ff86c3048938663658e18a12b13cc252509391be223c1215091917a2384815508f839e0a3c059508d88aa18127aac00900323d52170c2e105a6107a845cf9d11b105be0048015071205ba447c905111d20de41b88cca1130b8c2a380eea10f175c3125085a0062472807c48709c6403a841c7b50d521a1283cc47d00ca131c2e3907720f2062a840c5ff096a17e283fc6a9202141f62428f54800b015c0c580050119419e1ce9066a0f711fc258818920f321b446e50778d7e171c258507592420234429c90510a541ce0e2806b01610f3e369806f09810f361e68413079d41c601e8131208141be34e86faa0cf07fc833485d92762172836c00d001206aa835c009035941a6810808ca0cf1ae4031824490db24cc4364395852a13fc0594391872a10341c85065896a17927cdc07b1f35418e2cc8656a0c31d7c40c4fa388a63e8a82fc44f103906ce01e80ab002603ba0d7c1b3002a06ba82ecd191c8e09a46fe505b8402011c1165059887618dc7f250578a2215aa82ac65509f6195a44cc937113103162b78569018a047244ec8cb1139414e1528300846b1ab411a5051817a03aa0fcc411081607e2827c113004941360cf815507260faa825c44b078d41260a881aca08f2cd406a8b7e924722f44915045906e247210ac1fd00660b1410a5043817a0472820c0bd01dd40fe7c2841f0f7a0daa81ec7b50fa53dc60ef8f710c4940ee101825f8daa097a81cc61b0ad140de19e8476915b2514456503585d20bc415780ec9f4b11447d25033817a03b2818c1e301d940be10282af0049406602d901891af11142384837906e235c257502d802e1a12815c6c3095f11fc257449f890a127a814c47f00ce12c2813c361083d4096026816aa047080c3688684a0432224426501f80d23fc2440c881203b2534427501b9112247280cc47f095e022c80bc8d712962132479c94511e540563f58e3aa0271dc408e856aa023121427a900f80861292806c6850f761892805c1fd00661a3c10c50098d8a1bda803c00710fe252c41a445b8872116a4a1c7f1108b21144a1449388fa124a255c47f0955401643f90039296235a800cdfb1c6609947094fff83fa08527fec07b0ad53fee23e868d09a2124a7fcc85711053fde288854a9feb0b5420f4ff38f6e18927f8c2ad018604727f7c15102d507ee0cb81fa81eb115440f40f181e2002c07a4fed8afa04aa7acc44d1eb13f967f286409fd71f9c40e4fe983ba10fc0bd81ec9fcf190c7f2c45f1fc7243c48888c68c0b077c0fb4531889220b440e86cd085a18c4406870902e514b629686050a613f86314863c9fbf20b47eec449103d3f6e2e68fd991f221e27ebc633101911ee28b8765103e10543884173901620343da86a30d0905b60b6800d02e511e610080410d560e1c1448232816b11ec2058478816702d400480b29fab01ac0594fd3809a128241dc84f1073001c41d88389f1f0cac7c74871928a21c27e8c45310413f0634f849e9c33080c1da827f04b9366602b805900b601540298fc11b32378c7168e19061a080c7208277076a095a7e7c68f04293f06093805700aa3f046f2855d1b1d3f06093805900a63f047178e1b0dae3f3c7214fc1824e016402d805500a63e9c7e086d71f9e15746cb4fcf840609dc1da825c9f9b080c365827b04b53f2e3da83b90fd13f261b4841e9f8f0d841e44fc585720d5a7e1c15103613f062ae8d929f7b12147de4fbf890a080402780249f7b129c2c584a4925b252c4964fbb8aaa178431248d3920a234a7abc7a51ead3ee64a68880910f1ed43f448439086221a063c1e3018d0c2e1858305083d3eae31785110b1a152a425c87d0c86212c48948759f5621d27dbc25f0da21b544104fb58daa09727d9c20304bd3ec60aa81aa9f5f0ab419483229f5b1dc408d83229f5725444834fa98abe159c7314fa79c5e36542ae8e2c9f4b077c08d81f89f471dc440f4fa184061b5c12f48579276215a7cfc42d08ed24a649d8928914f212c4534f9d929a233a7cdc6d704b923d64a888f4912b253c44a48fb922223ea47cc84511f13e6647d891111613e5e19884729f2b234c48288849f2718cc2a84f91919e253448f4935855a0c7a37fc6c70de91bf637e86690dfd211e42389349f1f10ac2384f8d87ca11c27c5c3e11e7d3e261fa83a29f0f10641934f85840a081c20f4f83855a0bb27c0c23701ee0c9a7bfc4330e8e203a7bec6e50f053dee3f58e7e9ef310dc7ad4f7781ee2196463812b109321244324f7587d638a27b9c21b085e0b9a7b8c15703ed3dbe46088a3929e228a7b6c489091618927b5c5b10b813da62d885cc9ecf03a411282ee9ecb0d847b1c2ad085e107a7b0c42f05de0bb410d83589ebf0c0420283a29ebb08e47094f5b86be0e8a7acc1df032a07da7abc29106b13d5635484a49ea721fc444c94b11113d4607d8d949e9f22fc22d48c99096232248ac837122a199a450c9371141227e4a8889e9e9b05440124f4b83be07e27a4c22105393d1e0ee843b08be07bc7a2c8bf1e87254443a4f4187be3cfe214847088c710bc174446188c60fcc2304f3d83ba18dc21d81ec8c8f02a40ec46458c8e18043224f3b886e118279cc711083a189279bc5170ad1) (ReplayFast.packedGroup 6 0x216c6be4dcd80d6070c4888d7f017204040f281ad209205347598dcc9b0301ac48d8d81017204040f281ad209205346e78eb380622102758c631100d37be35284a69b530eac0d8485b88fa02e483d803510b6233248dc03d220d216e42d883502020534869409ba0ee381c8418da92262420c04d8ebf1d4644c4130891a9b9313d4764491b80ba130c759890312363aea04dd13121060a6475f8def1d46380c26186b90136098489c83971f863acc75a8dc9205613d446c90031d623e7448e868d0072440c24a877b0b763b0475c87fb1d7944e626190911d653afe2758eb49d773aec75f88111d8142162578779210944de48e9135a00640aa83dc03520f544ce34a84948207102c1e84007800e040a898d1270bf63812897c44703e544b606080eca2571d8c37e478d8f1a1bd2894c28100da02ba543ca6f030e2a1a893ce05039e37f2003c85d000d449601a86b720f6422c2584837806a41ec35b8836a24709e40368fb6a24323bc468511f80be07fc6d68d5d1bba053c01880b91071447635290f0a14b010c03790a4a2371e8c37e511980de24f288bc6c50add445634f90bea227145406351118a4a124a32dc65b0925443e6c881231ab944367c89102a213440c3468039123e3e7424a51038d1a1ba2873c6cf098142962608669217d424e0e18dfca1070a3c6fe488f911e425a83dc5251ff541de1498dfa9f9f3f3c815504d8c3e15aa4a5c79306a505460a8894b20913f3e470889104853ede18789518da2096a4a7c4551e95252e0d8844d1e95251636b84c0927b1b24260493b8d46429249bc151209924ce7b690e684bb09dc12e492580ca41ea48dc6bb212524661018fb6922300f4884490f80d2440a1e1c69b0785241624290829207019c83b48cb83fa3f3a298c5311fbd07a60ee81e883df07740f7421383fa084a10cc1fd043108460fe8210842f07f410b449788fa125a0f8c1dd03e107b60ee81ec83d707740f5424783fe091a11fc1ff047d12c623f84b0848707fc121424183fe0902259c47f096522ce46588b290fb232c43e48679196219a473c911121d22f648888e690e724444394841917a210242ac8bd10a920fe482883e91bf241446f486f920a21ba42cc90510b1238e49b88e2912724dc4494863926e218a452c945114922e64a788b8907b253c41e48e5929e2392383c9510e0d22ee4a888ba915325444544901926624f2477c93b11dd20d64a588348e0f249438346679236199a47fc9190ccd185e4818616917723fc30b48b99202185a204c8b9081122de45d8408907b22dc2044007907a001a41ac835000d20fe41f80069083210400350a980c242a20b7c1cd02dd0e560e78394a12f019c84b43cf890e0f3a11ac201046908563498214a057019c81541fb83be07ea7e9c4851fa53e3e2228f8e9f8312147e0415983c2056215bc205056d096e101825a84b3080c12c4233840208ca117c201045d08c6100823084af080c12b44a1890a1282253c485094d130624384c086d7081c1b545b9891616e2116c201045907d60ef81f483e7077c0f944a3890a128a7dac0771f692536369894c9c3301dc70c470d840a1c327e6c0731f993fae2278fea9f4301ec7d04f7f8c663dfa885c419082a0f22884c28f220f04e40554fd583860a3c7ea42f18a321892175c2eb081e0bc2882c61b0ad9440e14781350155440609a811ca1ff04d484750fd89d6121c2ec83cea1f7186c2b550af8d4a42ba7b2c44b1ec943e60aa81b0a1ef01b413e909c912322f444850f581720402879c3a9083d43c6288854ea037406c3745073808613d483950458d6e41127dac203078a3ed2842d0850dd143be30f85ec876f080c1db86d504b143b6288856884bb080c12e825b07520c2a84ec203213943ae2de90e9921223c64a788f09f3709dc7cd50e79fe618940ab85b8a14f054c312449588fa1252122c1ff04891c3638690a6a1cb10c420f50e384ee0ed41f7509383fe42a417c9092a1c30484045425f80ee080c1e2825ea1bf1adc2574f9b84063e6a08ac11500493e6e1da8f9aa13b1b5484e492390aa248c37450dd9246215286dc7711fa1436680e808ca1af18bc86a50d1839243424a6c48700f2178c2604927929a249a86ac5110c49434e0f281ac90b7252c42d4931927624c21c1c1c70705072e0e590d1807e02c284ac69f212912962428049094922d64a888b50811433e0db85faa13f1b2484f50cd889220ac23b50cb8612107a864c6730ded431e1708142876707fc1cb83b307a6091c1798350a17b42f485450c58d361c243c387488cb7196c25744ad88fe12b2861c431071542460339091212d43061018f9aa123424444850bf890a129285ec10310ba236a85dc69d119f1b1c37b4091919e2534033809090d3252c43450b98c3e1792857c485009242ba1c1c5dd077206ba1bcc38306f2107a85bc5110ad90ece1d683b305c142d63de841e83ef07dc82150b3829e062a7e6c30d1f9942c633b8679004941de23f839d20ee425c447c88f11bd42be2a384a2a15b151429b8624a13f1a7c84f50ab8bbe1892854c6bb095d429e18382d501860ada1e1c27b0f321bda1dec3bd0786107a48bc94d122e199a852c749100a3fd2851c20304b924e64a58938a1431b24270869f0df5024646c902a811f023c0008090a13f138437a509d876e)) (q (ReplayFast.packedGroup 6 0xc9a8e8c63123a147a636a825882b316dc0ac4fdf86ba107a419c82d085a18c440591a7106617c47ef51e7807e02ba419c42d106637c28f2c58d0ca5478e216880ca3c310a41f08474a3bf01cc12b518f8c62463a8eec19d0795476e37287f4a3b311248ebc82708e93ba677287fb1dd1031e28c80c6a3ab1a9c1184f8b888a3e2a8e9c833101620348afc6a322be1d228e8c8331019473e3dd85b8a39b18c4419918ea39710a423a51c98d4e08ba8e3c23905f54716297860b0c79470e20283729f170cdc7c551c1854a0b32831c5110a9120be4179062914f229c4a451bf8fb60e8a8dec1750b9946ee129904a8e7320fc47f472d8e721cb4342494192821fca8dcc3d908e146de10d8363071546d61a290cca33f18c42198825089e203440e881f0e62467a8d9c44f23631d7c40f51ad81c646b28d7c2ad065a04443b88453064546b606e8024a3571a9485f51a98fb63de28d3c8250ca907c621f8639030e1f6c0f883a3234b22b443c51a38da209628d0c5990ca5467e36681729dab098c76a519d919225227efcfdf089220743668886a3371b943c25199843646548cbc7fb05d1465610d838ca2fb10ac195917ca3271f343f8519184720e828c7c59b0cad46360398024a3171f343728f00915f228445751898e7a203245bc35f047222dc45082fca2ff10b48bf517788a245da8c3cff30fa546161c9918388320ba28c0c60b0a5d45fe19b917d888a11da8bdc17f074545e61af88b4a2ef04347a5517587ca0d2405a51738d9609628b8c6ab045d3cfe22183d31e7d45be124831c9fdb1a841174df188860f6c23a4d3181aa03ec0f78fed1a23218c43d4d0f9be2344403380651a1d34466f88d3100c634426f8c05700b2016c6f8511989da44627a6c0711e9945b63618242a1cb1f4c1b090e4a2d7454420f431b80e60c6a8b4c68f005a213c4268fb91112232c10b8553084e0a948b3408f811a366404751678d7201642a9824506be10f418088a1116d459680c915b8afe456a8b1c38502d944ce2dd9132a2c3047c80c495180e625428afc67b0fa545760238230a2b702442494d7f89de35fa7cccf990b9944e60259138a2b300241194ebb8d5a013c75d515780ee0ed48515155809212828a9c6ad009e129a8a8c70f056d453e017808ca29b19ec33587d2a1ef0c3487b50e180520154870514b89de42fa8a4c283070e08ca8a3c0290d66049c3bc89239246022a8a2c6ad009e42fa8a1c5330a7644fa8a0c555227f174c3124d838092360a89ec46f04ee0d6a842c6b3210944ee026907c8ac7158c312513985161a8489bc385046544c634e86f4a24f1a6424951118d324442890c6bb0052049c80c511f8f4a1bf2887c5130e21443636486f8a20f0d841e550f7826e0d5287ac6bd0485434e89a884ca1271a7c27986faa10701ec12e50778d7a016409282f901164084121507189f21bf2824c6c909d21bea80bcffb04ba19a4119823106ee0b44185841f075e095a7fdc2db070208b27e1c6d704b53e46168841e9da300a40908ecf80aa42a480b80889d9b01b40584ecb89263e443744ec98d5608ca761c42f1f053af603581c301610a36146804100da3af246ac6a10461210e46a8843042d3b0689b86e88f1b1b143c64ebf8d323ffc7ca84949d7b1b2c3508ebba146096c1198f6504613aae35682329d531e9437c4ea780861282752c2dd0461383603581c301553736020822c9b933ee410b4d8780de13b40574d85808613dc0574d838a7e12826c0c03b0d1e1ba448f8f9d1f72124c7ff851b057241c26bfc53f0b59154e35c8267048515362a6861b0aa50c6e18d86d11f65254618d89509afb00940cf811c91db443483d40038006364232dc0350a4a196a475c6411172242232dc58911da23ac7ce90030cb535ee1b0838a9af31b5412d4d59856a1a12123c32308320acc01281590137187c2b64003800644c470182471bfa026c03084c321ee383c35f84af11b23e7413e806d1c0e381427a81cf1bfe41ec6ae891b1bf5216e311856a8f0f422c85443b3895215ba05fc70f017e0ada0d9c4471e9505be362869b0f0e1bda001cdfb1b2244c4001809b89fe3812001c09b0006091c8938df91c0a381c89884f50986380c81588d91f3a37fc83d816f027235720b7d1310986380c81588d91f3a0184470889109ea37fc83d86c308fe37f40d9803f015605bc6548d5d1c1a1fac7078e1108de0eca0d9ce031f3a447c6d680391ff6146c29181b2906f148c7fd4247a26238142758e0082a344842c44003813644c42618e0300d6424c48d910f1afa01846bd80031d5620dc6bc4003a26212340308e0308fe01ac48d910f098607fc361902b11b2236c4708f9d10ba22446c082470d1a216c08080031ff612542918d8302a235642dd8d870ff636126bdcd7b1d5213d47524d7b80c211fc035891b098607fc361902b11b2236c470885d112236046bf84f51af6091c87a4d7f9b9a3b0a6becd7d1d4e13ac7544d7d9b92424c03581ff00be35fc2758d7d1d9d35fe02f81ff1da2216c6bf4dc99d7613ac6e44ebb9d9a138c7654eb98f1e40220d9ce0905c606ca1d9c3ef07660fc275ac44f083d372e7b283ee848f3e7402f81ff03ca06b40d79049029a0e5c12380fd1072372c6bd80391ab1372e83d80311b953ace237879306b1373e237835a9afb) (ReplayFast.packedGroup 6 0x1444312853b0ad9150e29a85430c490e9e3519022874b0e9c1fe83a48aa701642a9449580761a6424a523f99120484649523d86e2085a919c6a5246548c60339084a45f0a0c39b50c985060e3a80dd01b048542762c59056986732bc664804518653e5634c8f9490871a6401d8842a05b02b405781cf0531373e0338dce9f2b00ec7ca4843a2660dc44214ffd80761a647ff49c383c2078c4e089c300493f3e39f80ec9f7f00648164f9589263e547ff4dcf8d863f3a681ca2302c22832680cf53119533e66648cf78d4a012467b48819102232a67bc547094d33b620b841b0c421f043fd881c99d31a342494ce78fce17b2641c4dd245d31f663e8cae85cb011c1724c7f8d363efa63eccc918fe105c6418c7d0e962082641c7990d3609844674c7d84c205bc63e8d02990324c43aa4c7f999231f40018c7f24a6320263fccc91906098463f91d50012105c84e8fb71041320e9348c7d19063402671c2e30a8203c2641c269195131fe67b8c7d80060984311861d19d2320c67186a723aa0b7c023804f0a96432463e924f19cd31f663e8c7e99cf188c6748ce304c24754004925e99c7320c0018c7f19d209840018c8319c6493c3118ce719ca13a42b54ce399c631fa641cce9000609843118c831b9e33b434d8cf89b9f0984208861d0d4e0b7c39b880b0f3a373a676c2610c4631ec927925f0c463ff463d4c3383c630ca641c26119d248f491882e304c2320c00491d519d2000c6768c7aa4630984641800923aa33a40019231247e31ec03d807320ad48fe1308ce9247b1a6c824923ea4630984641800923aa33a400181e301e633b463d869b219133b60398142990733a40018261082218746418ced23aa0b7c0238737249a202c237910d86a604440a150c98f3243248864ced990633a4130862319da33e6824923c99db09840018c7b1f6e33a4311924f0ad9337e02692309907000c34d86a719d931ee66f8c7b190533b66768c7899d349242cb8cf924d21e7c1308ce90d4e0b7c8388261198a099c6558cb5213a1cdc66a87eb19a133a69348ced24d209846744cf9a4d2098400491d519f133a69308ce8a4d3000c63c5249800631e43cf826124920b7c1ad8cb508de336a924c26119f333b493084f919d33394671cce904c6338a676cca904d23312673ccf904d2338a66fccdf19da098c6734cdf84ce09a466f4c7d99f2099c6744c7b98fa099463d52478d4a127a672c7990d964922619c2e301d50b9635382e504610f0e36583c2800732d400181cf1981000e657826119ca000c0f081df193e01ac0d681ab07720ed46548cf50f3230ca672c04123a930ce37e862109da13fc2f24003800600f4657803f0082010c1308ce50c4618742a58411083632246548cb9192a32f42928cdb0ff60e4c6198cd099cb04fc67280b2a21b1e6434d874899d71e6434d910c99cb13ec660400382ea0984311861d19ca33ac657890f24d202c448d80ab216249ac92680030a96491c3a4832d0dee0984858825b19ea32a2923c1e103c6491a001c62109ee13d464784e30bce080c67a8002a4d707840f1867d0cfe0092934c06f195e243c672885a99eb32ac1328cc499d709848ea8cae99cb339409f8cae99cb098405980ab09f613f40368ceb19ca475467a4ce599ca099468051d585be47528a4c6ab229141e60a781b920f148e63549238a4cf3d4c7ff5265899212ba931c04501d549863d2829120e104ee09d803d015d497e7db856ca4bb188c0f181df023a0c4c2b4524f861a01cc7db924ea4b7098c04552598d7a1de4268826511d930ce1b885bb1865495e0378043191e138c33884a2a4ab0ed412b5069a0d2154a880c1e303be01a48808caea4a732ac1338cc4a4a31a2413386e8a49f188c7e18568a49b32bc3ce8cdaa4973d1422e4fc380f63f0a8a3c4d70d1e09a48a3489991322312890c4cd2241147e28f88baa4931a6c37c52478cde19c401252298d4a010c2789228a44b489465c52459f2a124a921c4870ad13efe3cb86f6991f07840f1848500860092646c1e103c632347df8c8ea4830f8c14b523f8c4648f60b78568a4771b2c37b523989de127a647c029005e323a91bc6cb246d48d691a8570a46f09fc37b523583c6077c2cb811c9ff33fe406d4c8d805a00a4646522d8d4a48b2043c84f010d48ce277922c8963016c25850238e12408a918c1e102d548be3529228a45b14f424f522b844a0b9a914c53d0945489e26190bea16307840f190b0a44b32ec2638cc4a447124c80e808aa44318dc8ff50b38b860e5c02b81b92165487e365825aa43b121c2b84cfb88761172648cc910a4e148c6474c91992214a467d521b82fa07aa75dc6d700f63aea39bc387045d1cae39587370d09486622e9217915a230a90ac20504060c720d2c1a1034a0092909c5ff0bd5484639a87290d09483e3e787d10d0948363ec87c50fe1069e22681a70c09482e33a86690fa54826226819503e5481e0cb8604a40b21d432252038c8a4806095886790ce244a8ffc1ef059f21d432042cb859e0fdc16550efa1de15c28fec58f216d3c3628885509a973c346a584c91e3547ee1998148a3f344fc2b551f7884a4702192c77106430c9420a8320a3eb09241e651f38ec247ba8eec7e723b947c636d87eca3df114c40f51ed8c62209432b482f8c6220ba8f5c32304ee))) (q (q (ReplayFast.packedGroup 6 0x231444f886311262e345b08b45164608e4372826d04d608249a3904f26923d748ef92f2a09f11548278b7f0afe4aea827c74705d20a8c82782faa2e71b947ae91731c654d1e064812105ce0a8c17d52b3a566394295dd2bb02554ace977836d023e2e345b08b4508c222fc4628f43113e22a4431937104c2086c9598b1126924d1c6fe81e902ea4dd49bc8b7f0afe390c09685ad267b01f499e53798572146c3a38e490d264dde10992e30e494dd6155874d06014ace10d842f03be11549ba841f06ba0d8c9bb8b7f0afe4de417780c9025603dc0fd81f525662e229bcc99d13421fec9bc537788aa26744d0874726ee0bba9bac455133a26849ba5371968a2d845c6835926e22c8a9bdc0fb1e8d4de622a933b22224d361b1934ca6ef03a49a6537588320e2c0b2816726994dce1ac8e28a6e308e43728ed322e63b8a9b6d36d07ae4d829b6d36b26c20f8c08f936d06a2208c08f843126ca4dbe07890471ac14db69b083e3104610bc15c877306da1cf44048387071249e44d0899d16462d845a2934904724bcc8ef8e211bf236bc3af847b0d2600dc711920f04321c0c358892d10fd4bce97991731b254dae4118fa2a6d3047c3af881f08164d9407890471ac54d9e9468b34a6cb1cec7eb5363a2a638fa9b0c8231ca14d7e3a587d5259d49a67d1835898371d7c9344bbb983603ec5dd535d80d201c40e9535b8566107a9acc4b50add4d5e247852ca6ab186430f8550a6a71d8407a528b8ee24a2a9a8c2b1083d4bee0ee8f43113e4bec45a4849909204b29a7c069015d4d3608b8f4aa6974d1c5a24bc5978a30929a4cb1101f62d12827c4552575045e08b904ea68f2c4499b8b88a68b0d0493b5343880a0bdc1d05341888207ba08ac11902294cfe0f083631ec54cf62f981d6a67708940b38390a67317e4722533781f611049605319a4f6065498c825aa66b365c8ef8e14a66703dc0fa5331a322101417d532fa0860024820532d80ee096a995c02303594ca62ef85689e8b3d140f4532788320c7a992c7c30fe14c8e21d924b25094c866578f62a63f3d140f7531d887210ec5d0531b8e120ba25e2c0fb17894c6603981f4a62f24640398f4aa62b05fc0dd4af984723b4a55acaf9030e2ad2989c419081e0e32988c16500494876244921c9ee318147b881b0a61f2b84627817d175d4c361b287c0a6170e341c7804b046127864ef89e10d0921ce43988c6a517114c96782ad02364a2c7d78fb5064d4c2628b8710a60f0d8c0125305885e3d8c7c283650d094bee17d839903d14b263f292c89093212446347bb8c3e15a228ac31f25f60c8a289c5130a2a0ada2efcfd10c4a1b4c3dd85df0fd14c0e22987e50fc23562980ce731c06099470d52ff9b2636441328d9e9ab33e146ac841ea5fb10ec21b8bae91ab011c46a52ef88724bba97dc07321454be66ca92f797b6305462091df1eb94bd610d829aa5e736446cf826904ca343496d8d92a5e3358471781231b294bbe21b8c0ca5db049c6b052eb86ca107a974c18703d14b9e33686690fd14b969548392a5c724a444152e1883e3e141588684a487122492152d3885e4b4a96fd24b1fd124b649687509f2310bc1bb8f90a5bb006c0d84f539ea6085a805c2b91c7a39f470882e3051e09dc1488d771a56389c748900b024221fc6d390030aba40ac73752db80da095a137c863112604bc13780c904120bba96cc40505f94b5e0ba83a2a5ab030c15b52d385d24b461bb841ea59f115441052cd8eda1a12965c37705dd4b263f08684a58f0ac488752c587721812961c2171ea60912960c63903dd4afe2c590f0a57b0d6471e52bb81ee3d2a95cc0fb02f607a295bc767221d4ad6226841ea56705d48df4ea5808e3a92958c1870c7207b2957c42f04360d0493b8392a55b232423052ab8e960bf2954c41905dd4a9e17582ef055a0d62952c35d071d4a8e18092a1913e22fa94fc7590eba1a1294ec21b05414a6e15682e89a631104698515b8b0a456a822c4c52089196e262865aa02f09cc80b5297a52a4a5a918c4cb2461494635c9250a53318a42e050838dae420a85ec06121794216265908491db134447651258996449288ec5112239499631a8f68a47b1a5c91e521b80b649928eec44f23b9465631c921a811f00a40475111885e4652844c03322213afe01d8ebe9b5305546d447f980924222383c7f90e0d4a4e1949292a4e718bc9394ce3827a338a917c6ab245d449e01d912699cb09ec672516d80ce45b239bc6ab0e6d476621691d8a26700e489951a78c62469a7fdc2831ff5474621691d0928b01ec4a24235809e08d294bc0f524fa3d6436687e8a52b111c903529388a61db41258934a52318ac2bd8642a387470c163504b8492412a947c5110b1a15b2946c42508b14a2e228811b03e54a2636985df0981447688e854a9fb73f6c0f65287882a102c19f82e89a2307bc688812ca50b18e40be81ec9f133e2422c5283868611da940c8311f3d49fe0878f4aa2df112c8b7527d88aa207293dc195089a0f1a93cc75f01e949de20c840d24eb086c174518d863e0c8c05e918ca30710bc8c1838ca4e714442c6854ea4e315fc095503b80e640ea934d2690ad949be3a38fd6a4db212c0f7526b8b1e43c2934d04300ea15a292fc62b0c85494e21b8458a49f01b413c80aea49b010414291d4a493) (ReplayFast.packedGroup 6 0x21fc49c8c67119e2c8a633c3971f860edc1da923b1c5a38ec6ef8e330d6e171c3d987dc919f37ec709900104c6233c68b83d1007e3832358c4bb0ff638f225dcbdb184a12ec71c8461118621c45918b85154202047188d17037e17fc27a85bb1c5512ee0358bdb1c6a32bc21782b906da047c1c483871b620ba46fd82eb006e08141588693043221fc4419003125212ec81a851b0c661c943818e371eda4f5225dc011007a483c68b86b11c6217fc2fc84c30b8612ec2588e2c984b119c5b64bdb80d6119c0eb83d717b6305461287430e7a319c37293611c65309623381d700d60f5c6128c149d4743042b84c1598822f6c60a92f725f23d7407d8257176e064c0fa4d2d9a5a3adc76a8d3a9a5b34b413382691d453096156845318494dfe25a85e680d701ac59153618dee1b1c86d406ba6c23e949b093dd196a3d940358461118621c45b08b11154205ec573c081037901ae9b08fa508ce4d849ee8cb51eca31049d58ae7176e4dfc0bd8de100d63ec29eec46727b7075c5b65361823e119c714936106b14f661328e14a7572f6c9d58ae68edf1dbc851831ca6ff119c08f8bdb15ce31049bf8bb6a37706648dd4d2f88320dfc1744471a4fa03d4366826a88cf10bc233833d07be34bc238539d8eea3b8a697c3df067a10bc2098415233202d2233c467104e45f2612c42f25a60ba430e8387101d119e59191d907a6119c232846f27264764233846507a63092233c82708ce4e7216bc42f06ee0b5a696cd2d04ca34ba233d1d908ce38f29ebc81f103a1d9496453d58ed6483a9e9c42f0fa21d0c404537f810205ec6f0937f1a314c2639693090d094f463b883269a87131c6a153cf8ace17aa9e6c3d5262d4f2e04181bc85af0b5c20f53c9810231e27e7cfcf05cd4f1e30280711e954f167098d9505f238da9e1c03d01554f0608b81f2a77f186c2b853bd8a2215c29ddc06b03554ee680486f7276f1b1c41053b59fe2410c17653b3896a15a29d8c0fb1b2d4ebe01e80aca75b01a408e800b121d30962378cdb08de0d147138f911c2209941318e911a561bf427e84f709da39f47308e6f0d3200ec8ad8c25047231429d5c0811a31206e37b90090d8e206a9d4c069015e002c08e53a789fa1bf2950c74b25414e96836806b01554e8e2dc8624a7433a0474187751cfd4dfe217806b26fe02aa98ec605263a3d2a9bfc22526fd363e03980771b1d4e7e3a5881ea73b10bc23b539b98fa107a9ccc44908e94e5e0388ff0a72b089c8c15393a34647a440d539180da428a9c7c33d01694e3612783c8a68f114c9a3538b8e26153a7b1c4511ec54e260bd83a2a70f05d43025371889e1f9c9b8538580ee43ba9c1d04d0bcd4e060bd8ddea6ff00fc1c5531788aa4c5a9bec41907253d7e07a927d0c0a3d2c3a587d502ea03dc7af53778fce20829b8c75f10414d3645f84608e4f109459a472388264d3232ec7270cba1c8a9a2c73d26894db618d85688ba312a42e852a9885e4aa41c5534b84360d0417553478eda1d9c982531d831a045a98cc5110aa24afc8a24c718afe31c297dc80f241e4bce15a93088f771eec2f352d78dc61fd2959c41510414a863ea8820a3ef145c3b28710a37b03d422a8f4b0abe39f244cd28d113247da43bc4b50a050c567a180fb05f74bec30681ee84df31f459141d783ae0f5c1b0936d04de10c408f91dd05f60c5459a8b891622109421d863908be22fc7a181ed02ea412c290c35b1c510c5622581df032a49ec20f831503e90bee65a8f6484df075c9b682fb023e0d5c1378e3c85f7075c218826f24de0f5c1b0844f23ba26844ce8b8517122dfc2d8862d19b6107c15882fb26962c4466c8e3d19ba21dc31c82e105aa22e46bb85211d2d0bee1eb8361032a49ec07a927d03ea1b544a8920f222109be1eb836123ba09bc17d8b3517122c449a49173884a18e47a342fb889e0f5c1b0843103be065493d841f03ea08dc15180f7168a2cd421c842505f6413e950845e84df0f5c1b091dd089e09bc98e8b1126922d145c2934b171218e47a385b110f621e41fb88a111f20bec11b83c9078e1f548de426f889e10c41eb836103be065493d8f85083e0f2c36a82b1263244443fe8f6d241d09ae7b6817283af4db413581d707c611844618845171a2c8c37290db0faa1fca0ebd36d04d6075c1378fa2861308841c5426f88c222fc4608895171a2d8459a8437084a0df47148b35023e32d4218845306b609bc20f82a305660c2482787130ff60b24104838ca09f413c1c5816701d641a67248dfd058a358a1becb35023e03c45bf80d51ac509be1b18365083226842188453196a3e140db826f0ff61cbc3a0837d0d0a0e443b6824b02ce0454193426f8c66146c659826e86fb0984179837d249a09c41438db31c2a3464723805900561b8c834504f850e3924382ce4b0eea391a137c431101e09841b6835d06fe32dc7248dfd116a1c1434982bd26ed075e9b6826b08a626844ce8b61086e118465a88bf118a230c7b188a9108a0d940eb8b2306524a4c93b87310e861a120ebc35d108e2e34156842f0dca413c5bf857f23361c4c137807d010a2ddc7238e4309f2436c0eb87d525ad413e7bf87c30fde1f5486d426ba6da09ac08f8357209e0f8c5c68b61168a45cc591504f823e0d5c714426ba6da047c95983e306b210bc9778461117e)) (q (ReplayFast.packedGroup 6 0x186c751cea3064d4916350869d0721405625a9382978305fc0bd8bc08cf719ec33987e89fb722cc4a44c158daa1fa218bc811062d234e1028203063d1dbe1c592b504610c5e18b83c88d2b1da4966453d8dc62dda13fc27f09e301dc18e4309808a011c1c8428988320acc0758045061109fe3b7832283af1fac71940c1886201ac7ed811f01820f4c1ea8351195e0f5c1b0844f083e075c6b090470c6609fc407872f25aa0adc6ca800b002604840558d1684ff01ac7ed811f01820f4c1ea83510512075e0358fdb023e03041e983d506a20f5c60a93611a2d03060358fdb06da047c21893ab03ae4df41ab80c11ac2411c28d863307de098413f8d170242049c0148d951c5e13c4405880f1c721cbc29e8e2b0d2a4b5480a8dfb042e22144699127098648a62ff8e30a02b32bc1bb828b083e38cc409901489e301ac0608fdb023e4eac9be8357051335841c38dfb1c7a1fec71a82c5166909fe03580c11fb6047c9d5937d06ae3584823863303ae0fbc130851b08620db413e8289052a384c6fd8e3300661a3c10b888511a609fc405880f1c721fac71d8e31102243f471b8e2d246238bc9148e2b098e449a13fc11f275601ac9be83571fb6075c0608d61208e0fbc1448dfb06da0a54719868f04c200cc10b888511a6146c3e88b8d0dc638f467487fb1c5638d402190bf0ef613c471740c19fb64eac0eb811f00d60fbc130937d06ae10c41b680f10182345c9cf93691bf609fc01686330a36203c71c85470a821a5c71592451c5d09fe0358fdb023e4eac9be83571a2e37ec01681d707de09841b687c30ff62db471a92ef26ce1a4c4618217108a21fc80193b704fe3e847198e2d0d6e016c26784aea76f0a6c36d87f4a6d3047c078863308620e1c110880f20a215049b4539f8c66146c218836d1fae202c2a38541070e38ac7178dfb005e1a64922c4d3248a085a060c11f00d603c49d581d726fa0d5c01e905101d6004c06080ad0b1615ac2758e30a6fb01ac08f882326fa4e7a9d5c4311fb601ac08f83df104e11249d584769a2b348c68a82651a254eae8d88354a73f10c40359365271b411c6bb537d88624d9407853798c661cec93553699b2a04947175151818645429b0caa101022c8a9a5cd6108de35da60ad3c3007a004c07541d79fb601ac08f81d707c60d4460a53458c663f5c3978470a2f71f6c8bd530b8b6e1892955c23725554c160d385f8a5f30354938515da56a45741c552f78bf2379a95ac38b0d560e3a3acc07903611cae288858f0ada1d6439552af86c24ad291dc38d083e082415182c8a41b0e34353930a8e730a64150806d1f6508f6319873b101d08ee11e823b0e7140d603881aa8e0b11243825031a1e21524805c04920a13f6e035811f23b238a41ab882326d13d8628889329e97410c00490509dab148c8934eb78dc61e12706c441113e4e7c1804c25904e09bc7ee49378fb616c40c385cc907720ec0464915889220ac239475d8d461a743d4472b8b1e15b43ae86850e561aa42a44705905646c2376cd191c2a099c72344678d8a4eda035c06b184a1d0c39889a108ce0ca4657845325264c12233c46716da2d1421c8c250e7a2e343828f7f16fe15fc9ee8aa1133e266c389806b0436098421782b906da2e1437683d516c23cec45f88c511863d0c423884525721e043c2920d16221d2c3a6874f0dc211544108915278e181443f8937036217741098e048ddb309439e8b8d0e0a3dfc5bf857f13424f74550899d0e621d0c08f806b0436098415c836d22220e441b2836302d600fc34280271a3237f47218211010601fc2d6887f096e1bb48018e4121be391a612c7051efe047c23393dd00d6086c21782d9184a2db45508b7f171a2d142bf84391c1a0f542308b61117e23144618f4310c621c495c8b1108aa3d2c30280f702ea04ac0dd80c902b64df47b04e0d843610bc888839126260d8c177804502d5309610d842f06824abc706934a8e0b1c143fd87470e7a047c035821b06da2dfc5c6857f1ca239f42d684c320151c163e193dd00d6086c21782d9184a3adc38249439286230a382c42f00d6086c16c870504c20db46fe8e49133a268476a4f5d889e0d843e8920f25924e3276ad3790e021c0c907876b1c951c163e193dd00d630943828eb787aa4bbc5b08461133a2a844d08b45117e230c7a1884525721fc458887d504de4b3a382c11f00d63adc5c6899d13422dfc2bf8e491c8639142d684f904de1c1275bc21b085e4d141a0934b071638360229034999b16b473e4c67a1e23ef42a84bdb8fb6233e2d886618c723f6a16cc2ad06520ba2137c76527a901ae233811f00d60b6433087130e7a0d641378f6527b60fba358c2631abd198616c806b08ce10bc15c836d0d620bcc156832f27ba0fbc1cb8f650c3a332440783890fa20e1c64a82ef19521a4c01b821910fe220c4448929119e146c39286610e0633341879009195633d412048cf823e40c401e8b2327922a82358c2d908ce10bc08f8359119e1ac249cc63321e1233e233806b05b2047c1ac93dd0fa20fbc1b0842f1046203430e844f20be3e149a889a125911ac641188088977410c004903285b30b645ed806b08ce32bc6e542d989761cf43a18467195e2f6c035842f05720db408f86b11c720fbc1b0844f083e0b5c16c8dfb0726358434b80330432) (ReplayFast.packedGroup 6 0x2d4c2118b45087211644618845117e227c1a08b8d12622dfc2bf8f7701a6033403f819507ba48640aec7d523262e1203fcb6d00d62d4c211843908b223144239327118621144388863117e227c4cf899b08aa2a844a78605034e03dc0ba8b8926ea04b403f81bb02ba20fc42086670fad4c9e3a786dd0f051f5e3f887f50d6a1f5c37088fe926311547b047b98fb61fc2094c129126204aa11dc7b904761a1c3e952fb8e621d0c964521983ea03dc90c447188aa077c7c2847110193d860d3860503be3dfc3198f60a5f3204496392c8a4334b3c90c83cca58b11240688827164640de2159036a5771f347b544718e6211c28bcc43d22f148ee34292c90ed6208290cc2370e960bfa3dfc7bf0b6e0daa290c73d0a4220228dcc369079145761af83729f1b0ca4124844b12693e0600d800d01d9331e2d6856a9263161441d488d888646e23e3d31905dd15061af8540854305845c2421d843a027415042998402080c14c46bd8abe07ca1bec03d01d90afe2238f8c83cf10ac23b40d1966a1f1c179806b24764864591899b133e2d4c5b6842722ba2c440ee843b08be22fc46088c511522254431884708a6208c86d8771171a1f541be8b6106be3de41d08185030208dc0f380d1019620e444582430d721af43bf8ccf057d079e7a18c33171201ac5a9835f03ba109c66380f703ce0c9c190893105462232663d2f902562dfc2b985850a224ecc5bb437da4762db40358b530f8e2c8c8ae8427162210ec22f88bf1e86436c4ce89a104921f9c5c4928515420f741be41fb83ea07ec0ba91a9171124c621f8f43115222d40f783a105463e02446c2cd196e333c1488775198d1d5645f88a91ef22d821bec37d1c2a0e5c17990db0ee2392c35e8241111a24c43aa87010e064b243a08e48a5631f9c86d486590ca118215fc2bf11693dde2308f77129d48ee41392199f461f1a8fac7b90fa547ae38991e2a2bb3e943e3c7c7166938369b2840b23611f1e5a287c722ba0a940358b1116a64d245b68441084e3d1c22f8639117e2e2444f831506022d843a587cb889e4dda3e3c7050f8d11ce22183d908e51f1e216915d13422c444ce8b4526922e3415288270892383442f881f103a4be43b5876516fe18cc0b946678f8e1f2c333515da2ba2cd2818c6330e761444818515da2ba46964119278a2bb4574035811f06ae11545918b53168a2db41528439251a38a445f894f113e22a407b83010e964b3c3ea91a507ba2d849c38f78a34b4b141f5516fa66604aa8aec42d104e077c2238f85268a4d2c223842d23ad0c5e124916f0642106418b515198662e22823c1eb02ea47d48258811264d3efe21d928c9ebb0d9c8254319863245427a9c367083d0c1617480470d4208ca181c30522150bfe18183ff05fd3ce690c8f789d57032495d4c33887e4ac24fec04f1d55177e0c38639074646940f6454188b23dbc1b9452185da0ba4125c0471d9106b600e800f01d903069ec8e4680d70304125844b06c210c4035811f26fa06b41e983d506b632bc29086331c7a150471c880f0e82177c4fe8e3a8bbf1fac9dc8e328a830d842188caf0fa21fec1c38e351bf62cd41628d6127064c0c86d4521823e092c0d683d500d64df41e9835b26dd06b6060824b08960d8421885df0a42412c12483c90a8206b41c7838d04423fba0d6c36108621f3c3e887fb0ffa1f9c3f2881113fa077c31081e10c4606b479c8fbe93fb3db49814541996a10c42a0863310163f5c3978e290182092c29083612096177c2258f85083e0c1c7ae894f1fd6006499545418182092c08f806b08620d8422585412719148608f806b26fa476429049fb871e0e340258fee8bbf47649ed45418a8203ac9b481e322b9150602380450715092e0608fa5049514e68438e308613208c9a9424b818201ac4fe92fb08a614e43198b1116da10ec9b388bf1e86092c1f78b61154205ec3b8851103d203dc2b891eb083a177a125c06b04960db406082f313fa4bec1848b1116da10ec9b388bf1182225445487270a7218cc2298431196a39442a0880f0e2627ec91d8b6115420d740bd90db0faa0e8a4fdc06b16691506319806b0ff6392459a82c5263237f2184c3091ac514e603592fb13fa092c06082f306da411c1be83099ac20fbc141827705220a3c1308d5d1abe35b47a98d0a8513049468b424ba79210c4060806b023e03c431989fb101e1c4c3a0872f0a8214e4125830905060a2420d8c3307250c2608f806b01e218cc21889fb101e14e42a080c1195e0a263b893288497114c9c18289196a0c249758f8520a21a54342824b064d27ee06087c313f611849eac8c3108a436c3ea87f093f74bec5db89fb18814f264fe92fb00d610c408f80f107de4d6c29052fb81824a064138fa2a3df111419c928093fb4f0c9ed49fb93f627f406087cf0fa24bec34a87fd23dd4f0e1f091d8a76f10c49adc82326c94bee06092fb1f4545769ad915ca19343241c94fad88a23eb29d5c571096a16b297dc43f13f627f421887cf0fa21fec62f869525f6436c3f187d518c6061c467520d8862483440752639fde1dba8aed26322b94e7e009800901dd432e222861d21963f729c1c01f002203aa633c6330a22319a9b4c28901d6078c20f524f807a493a9a5c11f01e2411c9a553618ede01041c54f538aa61a3c0168f52a59b)))) (q (q (q (ReplayFast.packedGroup 6 0x49029a2c441087e3022999c637087649b2995c4412441464621e9190a3ff18dc21d91fea61f187c2b852ff8c6a3f92424c84908c14b7631a85c8a507004c96e5219832e4c7434086770fd147ee19f80a30282157c0a550e5888207748724eb78aee3ada8b5c6810cde1f4a6f8c0a323f5375e226927e99c3043c4a747d78fae2d4a45bc44925051f5e224916b250610b47d18b45089248647d18fdd22d61f5c3a5910116463ec49c98f791622110459a820b084e0a945b0823919c222da40dc3ed08e91f5e2169219171a2c8c7f58df1103605b43eb85f90dca375a941c42b25054b161ed91d8a4d30a9417e51eb8c3a47ac63e5219a2d60d242248f9ea2d700145185101888e49fa872cf43115222d40f482f5073d0ede1db91a3103140d61af8d00956b2ad49874fad88923eb27fac5110b1615227e5c3d907be0daa79ccbc5083d2f069949034956b2f0455a4ec980360d9c8b54c7b87d639425e2c3bf24311ac621b8f38800b001471e41e79ac2345c0908d9482ab3b2411986a71011021622481e6800b0014130811f24d2439435882d105ba4b14195842b08920014130806b178a0fb440e8261089201ac63d8fcb19b6107c3de836b001a08cc334806b0f7a0dac3f481550b6e02145ddc5f326fd021600a800d04c2047c0578d2b010a2eec6d34fcb8892047c99491cb1fba107c2af8c89220232f40938c7898f711240ef90b5252d2f1687286b105a24b14215844919b6107c1d6881c8d634b14872832b08561124002826100d6034440d8c7b27260fb47ee881d1f961ac497f8bc50dca381c70f82631a2a073c73f46b1823e4ca42af84bb23964c04358871305aa4e6a7e5c449103a3f74366842b03be181494a92971f961ef47fa880898f7112440e92c507b60014130881b21ca0344195842b089201ac1db83ad07723f743028c7b25fe2f143728b5302da1f5c6de4c7b823e4eb42af84bb18f64c0420f82d50d614ca600d801502391ac608f82ef203e345409386b11ab940f681e881ca58b0014130811f258a49a297cc5670abe140296cc00305dd4b1687292b988564e62937c40b1015206e224842d10361a7434d8808a43305548e5c7bd06d5177e21f85dea1cb3e8c0028261023e0d5471e500d87ca4e3a7efc23925b246427d8c1dd16213d760c78f5c9f5b0f7c8e54fa780ee3ec2688c0fb1a213de68b891c910113dde1058dfa86eb108c1ba4f6b82ea3de27b0c0f706293ba617183569dcf1b4c8064eab8b62123c2de4d9f82c23daa680c2a5084e20f239cc35f27110e8633486a70e710c569d5856c82ef225441e836f059100160028b2281a310cc9374005800a4b1406883151a020ca45b6877108a60ab449a823721b601ac0bb92fd08ba22fc45484330faa367c6148caf1fbe0e826cfc7d500d605dc3aa8b609a031dc47c6475586be10dc929921707410c560688005055a0ca47d6417788462d4a094c433083d001659180d10866001203fc55f21e1001696280d100d6047c03f899b133e2d4c5a28b6d0872108c18a845f117e23147a18863108e04a45889349195e4cdc6ca81e910462e343aa8b7f0afe49c49938e2f025a3e9c06980cd0b5a366425984c311b22374470883910da21540c0817700091d563a38f7f0c6614449da8ff300e601a43e9821f0d3a0a6a094d2c516da2d140358b53084610e418a845f00fe034422a8823171a04a45bf857f129e18147148e2f02ea157c96787d507721d52094c06b08aa2d140948f611ee904a67bf87c30c661d1c4118b8d16da01ac5a9845503be108c21c845f118a218c45f889f133a26842888ff302522d842a0820905d63aac2b9854904771aa43e941299efe18cc0ef85111fe61f0c3a383dd032a08ec90c869d102204a2481c55f129d0c5603f8e3c82533ba49ce8ee680ff4b14068806b023e0d0403f899b133e2d4c5a28b6d16224d245c68439084604a45bf857f12062d8422c88bf118a3d0c18a886303d24ae41549271025a015c0c080d31076130c2d68e4305221b8c739490381a20d045c6807f168a4d240948b7f0afe01ac5a992c516da108c21c8b1105720e5c227845f1e8e22fc46286391e86227c4238b8903d21f9c68088210abe3ea43a58e7b05fe1e0c3718902825301ac5a992c516da108c21c80d106822e34588899f13360ae43a38f7f0f86117c7a388bf1182231431c8f43113e228c4318b8903d205d46cf8b6106be150418a92b9030206141ba820905460aa401b82ef019204a26cfc5110c660e5c22787e7104234043a585670abe0c042f68549054618842da86a921c9364e07082ee9a03365c6d2828f04ee0a441418d0d1b26367c6c88059005a1b046808244926303ec64947d9803a005c08e423ba5f207ee227923b0eca208203fc0d106824b1403584551336267c5a98b4516da2e3421c842308b222fc46088c5118622a44518863108a01fc5b0835f04762dfc2bf87d9036e07ec07b9271025a034c0668d99170a1f341ba815f25ae20ea3ecc4230872116445f88a908aa01ac4a7860502ea3de41f587d51c86157c967423b96a62d841af8b6d08462d1421c84591186211446088a3117e22a444f899f133611540ef8f7f0f8615041ba8037126207ec07b9375170a057c3f887d50fb24b3c3a582ff06020a8c154823b083d24c65a987d785422a8203fcb6d00d6) (ReplayFast.packedGroup 6 0x350e24384851e0e350c78d544f8986513aa31c8232361518641191b299cf121c245819d19cd512e41184870032122400f91f30ebe15c4a2592790239517e2fc8e88a8971674a25545d84c6380aa25c4870912512aa2dd2051fd134462208d10a8b310cc39e8808a31310cc8c4545790460342a27c5ff0df54fb64138004a537209c3eb40b5904e02d2903c73d253547961a483df016946d622a9206871f10c41c750cd8992348a78fc34f21993c662c893dc9e171224242874701ce3e4a503c4871cde513c2638e90940328042bd8a0692b3161c4ac4f0999b63db2770cd2b04c6389a6a7c62f23c934de244848b03be189246ac34f01691bee37d88d51a6e0a541498ee09a6f39fc69b84c7090a395a18bc44f062d34de2438e648df7121c73284c30cee19bc37d8d369a7f10ac8da4d37890a39fc2638e56895f1afc25748d5890a121c69b8f1f098619dc33786f5090a121c69b8d3f1e3e1e8446a4d379a7e353c78487a11a6d3c26242848711a934de24384851a6d353e33786770986121424393ed0dea353a6a2c4870916179269fc487090a3c2469f8d45098a3522784c487090a3c2c26684d31e113c2e24384851e16132478c54558b02161c4c4944d12ad514e31b843f1de151463268624a89f130c33b866f090e5144731944f1cdd5146a2884c928a639f4695866f0cee3aa471e5453898619dc33786f50f421e8c7175451898619dc33784851cc23954a27c7a10de9350e26a8d4293d726e499589eaa893512465e944f1cf951362cb944ca89f192c7b6544d890e1224087856a9cb7149c72d544b8ebe15a2a24c64f19b619247b644978b76125a88fc4fd223d43ce1d790f2a88f19a43398748a88b130c34d86fea88701b4868544180aa049426b808aa87f1dec5f0543d8d1e1ba269ac0b9024242f2348ceed1a6900d6348803497271b9c3718b92a00f053c8034091898a024476a4c6b8ae615ba5efcc6b17d61b8c5ef4c6b8dca1b9c635543b89e64512a1cc1cf0161406e13380592035139e273813f271950de03081230cb5124e03090de806b00d424954358d6e486a89bc0912265012e0259136a86704fc0595431a006486aa17c02f106d426e493871ca0531a3426a909a82f305e441c488f911e40a2a16c04705ba50ae09990409dcf121c77350d9a1b2426aa14c029024e022a249c5290925509e2619144a29f13548a7427580da010413a80aea84b05ac8f08170895f01942e384b2800313142918691095e000424947218eee1c0c1628720929711bc4a5501b8d72406aa11cd1504d2099c6fc50e58876108c1af845921ca22faa10c42b068a11daa0fc439283b117c1fb83009fcf10ec31b8fe684970e1c12548d59e4235442648f14850f0a1c46a525b805a496a46ac2dd11a93aa627e8ea8a0531b0c8144ea985263aa2a0dcdfd1c2a098c68c4d2580760862634c2c51a492a0e6348a7d0aea2a0a634c5830afa31a253dc5810b0e29eaa0cc42d1011505e0bd843f059d4b96217821b25c94b2e1c9842f08324b2aa0ac5930ca5504e3c09411908e2432a07c73b1046201aa06cfe30c894d96216883126c94bce3b58568a21f1cbc88752e98846117295bc8271fd53bbe31a86409ddb3bbc26a84cf1dd9456612c82570cd2456249bc639126d493e21f92e89ebb0f747ae523d8272493a91bc2b5256d485601b923ca3a71a7491b47698ed24bca8e1c02d1c05459e1339166848f4854123516984ce45a28c6c63123a5234e469918ca333109c8e14d7d885e4662038c0711af9502e84085050bfd4e5634e939480f3176c03c54099a7e13446a75407a69a3cf29f5c0fb26554e2621d9284a68303ec9a0407980f213029bac013001203aa778d3890c853bbe77784c91de14c269ba84a09a771a1415893089a6f34fc9f58d4e9a6b34ec69a84c71a6d501633484c0a8073e941a854018862203a9ffd0b90ae14ff632293fb9fc611829fcc5291ad14fde0a9816aa7df08049f753f58a0a121424c8684a7cb01cc9f248d78852235a9f9c57d0b062dc236cc4b70db14fc626a8f0aa7d31a9402852af83be4aba78fd3e91e22132478f53ef840a0ba29f6d3e91a7e4fae2638d44a7d3133c26a8f0898b318ac3148c58a7cf18ac3148c1ca7cb477c6bc910694ff18ac3148a7ea7c718ac3148b7aa6eb013c9ba4d2f885e34ba504c62b0c5228229f0c431241e203a9efc62914594f763198548a7b705ac3b753d986c60d949d1425f84be17929e4c441059d486622a92190c094e6e2098392852f080414b41eb8c6e212c0f5521988aa4b3c9038f5927364862072c0e500494eb61b0844f078d4eae2208bca818303046fe539d8016002408e539b8d0619e43f452e1885e4b82988c04526210a5e10182969923324466453999bfa0b147245185885e46129c7cd971c86048c6b14d0d9a1a4e3c6b481211a3d4e3e09181251a154e360378041015d4e2643a81ec9a1b366c6aa81271a190a266ca82891c5d0b3e31b82cf03d94e1e06a8b0aa63f10ec98f52d187024b4275ac3611d694df60b38165022d4dde2ee8604a6eb10bc024804d25c94dbe7bd8e84a6d313ac72252ed9c5e4bb468b4ee39da634cc1338ee283af075c71c534d9e864d3233ac4c10cea16e29b3c16502ce04529a5c0d51659250e4a18460a6933d0c7f453079f0a4c1c20f52418436)) (q (ReplayFast.packedGroup 6 0x41ae0248cf7094e3d36354880e802300447a6504f80224b8269dc0111a75411600893e0a05f00449be502380224d9a80ec011260d404e00893109f8b004497d4fb3802248ea0fdc01103f51a56008869484df0044137472b80221caa7cfc011253d3e5e00893c09edb004498e472380221c8a612c01118493c6e00893d6822b004408a41178022045a785c011268d35660088d589e1300449644ee180224c0a469c01111a53aee0089022874f00441d3472d80221cb20d2c011034936a600892109a9700449074d45802246b26a1c011233d091e008824680e300440384d3d802240ba298c0110a6105ce00881728d0b004434240258022009269bc4d31da9339e171942a998701648b489f8997f1ae4a1e4c6b8872413a5c9c33b06412a0e092901884e309c475d44e7850a139a505c6c300ce456c822943c9413071c27792390bf614ec2999086940f50c44264a03805a015c046428180da0a040e549ffa1124074a1449f980b2496a4fbc64f0bfd27ce1328059005a154c92d88cb05e6047c7e249ed861a49524f5c139211d269e68088c0934309f4a1c498f8f9a085a4b7d0051ffd1b5e147943280f31b5c03c440f83ea178c2b7438b8832103c1c54969817242f2072c20b0595037e00880df01c919f66f08d19037236ca245ccf70476203a244c0110d4e408a243c00d20d5006659a871b17190046008896909122684008867d087618dc00c8a0b0c8a241c7a1848703dd006600c8489134219f47df896f090e47fc7858a08890f03dc4c740198912268431b867d0876006424388bf118e3d0c47381ef091619124c4c43b059d122e07b8c6a802300442454983821a482233ec67d1305122e245898892af22fc67d448b8cfa260c245944b13ce269a245c48b12ad27a63ea926493cf161c9fe49d98b0e19124e8c2ad065a0c8a245c48b131312244d0448b8c76513c4c48597091526f6227881e937303dc9e249038886240a4d7ccaf083d26ae2248820931f006490e49739c4a3a6c17c8da492b705eca29495987a64762481c3d3220d23567708e108d0336a420f467d904e19f2008c0190022486233ec0191fb919de41391748cdf239c77745c5904e3f7228ec4451f2d122e00c9242891300642438489234e122c3278568891700648d3848709123c24324856880331d7c00c448587c22352011c8271f3d007e29285231add006600f89a10032008c5418a0a8047007c4d0801900462a0c4b4801f134200642b98487091212143b8905701ee25cc22092210c4e1712011c01f134200642b9848709121dc42b58ce1141203dc011857b13d5008e4de932b13e5007e00c857323d90066011848b003218c44f4841110190066011848b00321d2c4d0896f090a19dc319801f1cc2281c4c440238916008c00c851d0e9619bc3258633134225bc33bc9a712062572337cd371eda332433788251342191448988c90cee27fc4ec871b13f119de4c78677137a1c6c4d7467788764a344b7466f803e256c4c4448b8e961c4c2458825134225744d3448b803219bc784437b8b1a47b2011c74b104e008c24589a10cfa1a04389842d101645ac216844923b245fc8f2837b1a8647ac33b46818cfa209c8f1467d80321a04337c67d0cde1bee31987488d0318740118827089210b48ec917f2832350c1bd916a89174734011c0190cfa19bc01191d109161d22011c51d104e00644ac842d08921bec23a842d0892008c34083db07ca0f8423b835522d60dac865880a8df719f433785ff1d2e1d242c586fa92b3209c00c8713085a3f5c4b78903934e1c6c4c7467792ba2742245c48527063eaa00fc0110912121400f85490aa21684075401989160064717448b803226e44d089ed0e9619dc337848709120cfc1a1832d0dee15ac07b81351e3634f4322895913ed00664dc89a113da269c28e874b0cee19bc243848b003204fc19f8343065a157c37b894f1e3626243228d4b120e24344088f43108e17dc3c185ed172605d44f34019920627b42cb89b9134219dc33786f513da147424380190916280c32289071e861dc46a585f70bfe20442f68ce702ea071c0e28fb313ce3b8c14f89aa9407209c04249ed8a3a51243b889a70e9625cc4f68449104e20743ea89a10c8a25744858713108a2806992941893db26844ab89830c8a241c489889f1192507c07b80fb129e25a24f4c6311ed926ee41380d09373512428e49b39caa4fe473a495da82619124adc6770cde121c24286f52449256648988c9120e227ca0f89e88df7122424293830c66152a28ec51d198218cc7b645c58a963db40998cae8a3b469c4d086fb0a3a28042b991a7134219dc3378487090a140c28086f7014e282c4ac895c8a3b469c4d08a090ee21d2c24384851ce232fc7328e571986157c4a78d9d0c8a3a2448388111e863514743851d136627b42e3882713cd14768d389a10c8a243442389071e86256c4de89b9137618d42e288eb0a3a1e024add1a713421bec31b844101f607b42e38a030b2e256a78dc487090a165c2824d4b9a9639f42cb898892b315ec4ac49e78c6e3cf40f6844113cd3c1e2638e729a8719f400f8477083e0d0c15b4a0b8ae6350a4aeca0b0afa51344ae4d4b890a281c7304d43890e0064244801f202615a2541d455134d29ee541857b14f534f624384851a86352c26384cf1a79) (ReplayFast.packedGroup 6 0x18dc92cc0fb048131fe33c840b0ce2080c1028201067e31fc177813912d61bdc4ea5207838e0fba6e0ce931cee1dec7464daf840608047118e0b04ca3a3263fc33f1b5e04fc63f4daf85c6481c19f881508d215bc0a1809b001e005c409844f1b5e02c41f793689b5f19e433886f7002e029426092591c8e392c72187791345355e10182011b5e37046ab8daca4b3070c0e785e89aaf36f46ab8db924b236d2903c33f081604d4099820504020bbc63fc96b0cf2080c1008c7f13a9425e2378e269fc70bbc3cf82e69f9f1b946c34fbb87aa504a769d3fb1ddd24e6101820113a9110e49c8d6f08863582765c637233d387e0ef8e1e97b7061c5ed4eaf8c522642754c633281d387e22a8f8492c7257c4b189909b0f361c22e4d918bb215ba6c3d19d0fe526be2248205040e10b44d74d6784c234ce33c86710ded34562688eca997f3abc69982631da51a461018201053634b434889c698d31d1c21993ee93bf111c4ef49dd8c5e4b824ebc42b001e0814100801d068a3f3c9f749d5a846345470f82631c0d27367dd93fe932f028c14b496382c225d2447c96d01aa262a445c00f003a03ac06881ac90533a1c2e38de6823b0cbc90340ab884a116a040c11d010202aa1eccdf9111e380208ec11f001e00741cb8081023a0f541ee80eb07b120167f1846087b308046ae8671001e008434181691aae00dc1ec83710fa635ca1ecc2031abe08046ae82611ac20a441478d6d1a161a3c35c805925850476040811d015702ac6b1423f9052273208ec081023e19e43388203001e005c10080ab1aba357c644896b28920994131946706b635b46858d871b0a3aa43cc8d671aca35a40488d6e8157047c007801d01d50206040896b100a25c422780c9100a258c7c2823f023e080408e894f13aa0f644cb80c9023e222c6ca828f01560d5a4eac94f1b2e265e07d8964823b113c100811d273238a44cb842d06ad265e3ce91b0823b113c00b801d023a181410083d907722074967875f06ae200c49c4963823e077c3ec8caf196a48fc1478c7892af0484695488b9b220b146d048058896020410182050ee24ac4193831f01ee2014198896a900b3e944bf8965048218e44cb4241a63e118211fc081137e08fc1ea83dd07b227544b189d7084609047d289ad12ae3d0c9c492b113b9090604089bf047e0f644eb844f07aa275421183dd12c60e5c4e9843908b222fc4618f43113e21c4120894f0c0a03dc0ba83b9279606f441081270e963ea484882fe8483274c08f89ad0fb203ec8ca8d9513ba4dc41ab423f823e08fc4e98241089a26b43ec93b0848308fc1018e15040237f465a8081137e047c103839707920f1c7c2824110fe3ee4444891f212e39044a688051c520d5c2368e50900b130c3b986f3197e391a120c033048108fe1008dfd0066080c70a8cb5010226fc33c86710d06081c1cb82f30896412c6ac83c9047e222c7dc8241842a3ffc7248697100a393211fd097048208fc72086b91b32253472384ed1a31277e2168f84927338d4221c2c51bf5030665482c5199102ae3cf8d0c8103047ca25811f0102500c1308203001e005c1038201289d02064ef80c101aa0984064811f0406080404083db06b602ac634812708861e943cf94231d160b14703444384060804a2e8e1a8157098408f800f002e02bc4c5859f0e7624e2040c261023e003c00b80ab28625194221846b12be020463c8f8498d3080c1008d151a261e64634543187a650c24efc261023e003c00b944d28aa26b406089df0156258c0408c7928ce275ca1c9464a8cf110c2358f84a8cb09841f849df823e080c10283d707b627541a8835b13ae112c21d842308b222fc7a18763064e03dc0f786371f4620a44ef545584c2047c101800f002e081c1009403289f506c93d80aaa80711340ef8261023e3e142359402a89b047ca25ce292893080c70982011bf6080c80082631a2e0e5471840c184c2032408f8203001e005c100801d0182506c6c38d85015e38a471f84fd271e390c08e8525062643b44c5543988ae50c6a1c8261023e003c00b80ab286234aaa1cc203040201f4040941b07ae257aa18c2030402345c68a87a306b51ca6394881f08161054406861b0e2150ae3f18818a83f1d84410541384923f1a75dc3231d760c729fcc013001203b284ec4b521394f860c387db087e3d6a925d24b03d94f5e1f2851ca21f0ad488753c18c6e4df29c1c59121e14df69fd919ea6cf05f41675347821e07d2995c451021a07ca992c42520b1497e2be925ea63b160c32253118afa18ac7f34f41888a0cc47a053078bfe3a22981c86702594bee8f1881ca5c3163432b52c98c6a467a94fc7cd0b81499e3f187df0d093f8e7f1864093a318dc9a04489855a2744196831d1f061224173525b8abe03d292ac82d08922072439c1bf10e61172295c48f0a55490e7a18f3ca47718c432a52238862202a90ec631103a478c40f52198ed61d9434243b5876a4b6a908c02d04c601649338244a41f1b1c3de8684813f027c04c8024a3cb00bc26980592445478e366880d0e1205ca884c3f11c51372601b86e92212247c0b08dc8940706e450151cd8e121b3c34251ad9cf636940928d28a33f18a432051758c5e168c32b4ef18c6e3bc28b5c5170eca15b28adc7a10df9432e368830f21e6096285eceb50fd1))) (q (q (ReplayFast.packedGroup 6 0x1a6469249f58e664b1a4f8c43d1ebd05de213817693df4f1c7b849e580b245a24f1c43d1fbd277e216918c93a707847644541886e150244cc4391131270e923930893733e7c69d49b788364f62358c4230d6126d62278fb287431a6c1d04979887a4d0a4b6c69b27291ce621f873888e310cc2384723840e1c8a4a9c44f1e35205e7e8910f24cd1b0628885910ad916ae933881c873710b42248399904e4bec2e2431188764eaa17ac825243906b60d68caf05e906b621981ac85eb081410381ab02510b0610282070892107a14cc6790ce216ac14c41378406389c1008e1105f238f46d38347069a04d409981371a5635dc73e826300b2451c4df8e91058a1e6474b40d9903a20643a580818102167c0d5895301b2205440b8ce1089e3a8416082f51d220c44695896b051e3942188c2011c221b0400b802100b200b4188808b20322134737888920ce37b474485db03690c4626784d71cde156c73e42f59a660a4472842c18402384433c867104c2099437b8e9081b303641308d331b5d03662cf81ab1d3a31fc1888d27027235c409f8e77073204d46d180b90402382c0198953073625b46678ccb010210d417a8979058222d44da888310ae03624bcc033136d0e6633f867113710c4674e82011c16167c0d58c7f12a602042058679001e0074188897908d225fc2cf81ab12a608047058e9d18fe0c4413182f512da333c665843507310c461008e0b005a06ac4a982631d3a0e6c2cf8c7f010219fc3388da3026e04cc73b8d71062202ec4dcc51b0a4e1d2474943118b3e06ac6d1831112da227c74e8c7f199e332c2348435060227941ccc3990b4e22d205dc2bb017626de7fc8ffe87330804705802d0356254c1318e9d073625b444f859f18fe10d4205840507ea117c46288470732368c1808311026627c44e98d71058a26d43bf887f1112154a1ccc2011c163a742cf80810cf2003c00e839912f335c4079813d1cee00b4131839b0a3618cc4bc91e5101e3a4c72e89b71d1a370426b944121ba49424dbd131213e130c84c8e68873303dc03e8e9d0402382c1cd859f0192050c2b9839887371a4c34b839b1d250bd615d82f5137e0ccc4e943998402382c01682631d3a26d41cc8783134526d610a82171d260dbc1cdc7fb1d310e6635c805f10fe22144448853048a43841cd83990986133c74d8de9129a39a24bcc51b0272151c6938e5d04c647924b6c8bf08d211844bf49538406389c40a8e22911f08044b683eb20d1169e212896c8533169c37a41ab88aa06aa14bc69923c906ae234897f1c7a06ac1018e1308a6113c40988251362278c71d89ef073a501a0d5c2031c2638f414c84350b3e113c4098825102a38ec4dc8e3705ee06ac44789a8835732b465882031c26005c010829708c222fc44789b707360e7445a8ddf084606ac1f189b4911f118445f8f43048207a431b839d13e9222e2fa86588533080410182611a66400214bc6790ce20a6414b80a70de9167e040895288d310b4224882719b63e1214ec35f06e906b639e93ee810302047d2888b0b3e06b44d189650b0e11a414e888e9263081410092c288d3167c31b81ad13464c7c4c5429d911610944b6842101020a740d686790ce2080c10080d10e8e31a423482d913863e12447ceaf1fcd222e498897e810324c4040897e8fb318dc4e88587109502062cf8081053a24c40d6897112ca047c3ec8205040e18dc07d937b192636546d38421083e11a41ab40819c3e24c44bf81ad12e210e408f8421086610c422f8357010225b44ba88c1195a32c481a89788b3f0a744ce41ad9262047c0078205040e080400e81ad023a03ac445888f1912358419a859f0862275e229841e911706b4100811d023e003c00e80eb26f1167e08f800f003a03ac04083e91ac50476219811c835b047c0d68823111506b686181ad053a4de4447898b1ac226742be8d690f4e49e20d6c11f0b3e06b486189d726f2223a4ebc11f0b3e06b43ec8d5513ae25920d6c00f003a03ac0d6834118d1167e08f800f003a167c07594570359167e08f87d91262003c00b89df21860d4444792f103ce167c05750c3840a0804219873d05dd277e08f87d91aaa275c1008d5d0fb235541018d5f136226a417c82651ac235c43c78d6c93af03ec4b84931823e003c1028207003a10b4498936513ae03b44d7888f1912107c2328d62938f080c1008d5d1abe35546b68d7105f209944e04931926226bc198842d088a3e1433c8671040608044e1cca912d61bdc67a49318892209c2168f85023e277c3ec800f002e222c8f5847708ea48fc63c828f138624c44d449858c3e15842f2495f884a4dea419c2070402430a14ec82505391a463718d86853b18c432a895f053a073c728429d92be20cc10082030cf220bc33886310cae164c37a89d50d220a744e789c70dc63a42348c201040619e441786710c62195c2c986f513aa003c97084a3023e005c32a895f0be213043488683004216e40db81c71a1e26149cc8c79197232ac65d9225198a434c8a7539984060814103841f0c4a10cc2ab8559064e0d5a4c2c63112be19c4341840b10161f4c1f1896a92bf18c432b8593023e003c00b80ad12be26140418d2a93bf077c4ef52c38e8e0bba234cc7f08d24b0a9b4c42326214b0e22992c2a63f4fec94852c392fe25c44b2899d12a6) (ReplayFast.packedGroup 6 0x19a41d884cf09ae39b473d914309810ec6015804d23563a547e9805319aa09f613e9025057b14cc29d90a684fb34a402c86b9005a08ec015913b1d3e1a2c73d81f70ef646b449142438056013400a816a82f31ae40168dae80a707f411d802b009a09f475e90d1039238946f5805300d201bc0598da51cda38ec23f9433027239ec6ba84cb092602e40198abb11b205e4848423b80560984727823b1c1e09a41328d2904fa389211dc6ad009500ae0158e4e84674514707402b9c760af4747802b011f1adc62a8e6c80573a1c71d82bd1d1e371466a82331c4a09dc1d88d29011e00ac707804f0d5a3fec13890171d4a08c4736807300ee35d416884cf1b4a37ac8658121037233aa047ce870466389471d8277076234a415e8e8f0d1e09a40478d7508123edc74d82430476137c2778e6d1cf6016c8424243857a3a3c7438e3b04ee0ec469482691b8a090c26b886b1cf63ee429f921524723a7a11dce3b0466389413b8e87076234a42048fb71d360af47478269011e35d48578e950e061dd43478dc5006e07f44e4943d123e3ee448b9215042e1ec474f836d0475102615e8e8f04d2371401b8e8700e601ec03b8da51cda37ac2678a83140639ec42784ef1f723d5420443b1808613d40e78ecc811f38ec1198e2504ee3a1c6e2808f1d3e41fc69483b11906280c8708deb1b4a363c4f643b19c760af47478dc50486135c4358e7b1f72360a047ce3b0466389413b8e87057a3a3c6e2921510fe21a404782431a52010c1d84243898609dc2678e6d1f3643044a290b31bd5023e6e29215110a214c0fe82331c4a38ec6c28d291406023c7508deb036e11bc8714233857a3a3c6e281ff0466383c1328cf71b0a34a402c8243009235d45048e9f242a21fc44288532852438473d8da5226a387a504c243009235d40ff82331c1e0af4747826519ee361469480591d0e371466a8c832852280c73d8a091bd5320e4278fb9042a3a544f2c7fb1d41090e0ff82331c1e0af4747826519ee361469480591b8a00dc7438cd319ae090c6ba8c831d3e1aa485f84df09de39b473d912115062794a144c8380b20af474782651b8a3a1c90a887f110a214ca148e7b09de320c252424383fe08cc70782bd1d1e099467b8d851a5201643478e871c76371472e8e9f242a21fc4428fb91112214c48f824313f21ba4179811f0ee63a842378ee91d2a1dec73d864f1afd397615e8e8f04ca371401b8e870d52129c85f853f09be39ec7368daf83ee2a0c6d24d859b8a00dc7438e3b008613d483f828f21fe073c83980b113d6272474f8da51bd6014c6ba92150172401a67bc2331c1e3a1c71d82bd1d1e33dc6948043051e0ec267bc4c3057a3a3c132823700b2133c26b8e6d1cf6320c024855b1aea360c43f888919ee090a6c1ce87042a36ba641cc831d2a36141628d831ae9361615e8e8f04ca371401b8237119621fc44482430ab633de2ae89728467509c11943b18986073c058943300de39ec2658e6c84671ab474382bd1d1e08cc13390111a5108ce71d804f0d5a0a0c1188cd504663e4423291d51d2a3a946ba91491d3e3a1c15e8e8f1b8a0ec469484f5211e073ca198347287e39ea1d8c68b1d420ec4047885312421ba43ba88151d350ec60db81b907de0ec46f54c558d721acc7128e9b00f61fe613b8fb68a6f39ec2498da485870b0c6ba42bd9c760af474387f90a6e315488b909299d73b3c74d4c558d3e4122541c4cd15051b0e88d8ea0857b0af4707943b1d0d0af66e282bd1c4a15167e68e3a858733dc74a42bd9c760af469482630a8a39b427085670aba3a6c73d82c3026635d42448e950a6e33aa2a2ce3b006e15143618e7a8ff3498472746c39c9e498474345458d8638ec15e8d2904c60b0c2669160858738ec0fb8e8f058614de1488e4e894b44d473642c383ee3a3c16184f31d0d0b0e0fb8e8f1c760af4694826305861a7c5248127094a35d2204d2151d3d0b0e34f84cd1cda412474342bd80d204d41498d8483ef38ec7348d75009202f409987f91d2a1dec0fb8d2900d20af42618e22857b01a471d81330092099435c868f0dd2247489a8e5d1cd907de7348d751c7604cc05e87f91d2a1dec02482650d721a3c07b8cd319aa335c02c802d09ae494480d8e4f123e247449082f31f72222442988cb042e091404682b905860af41af843d2082102441e91670a6e151445688c124623d6c22c8e6d02ea05fc03a81f71d0e119426f913f18a939a607b8cd319ae39a4694805909ae049c661d147198539a6132868f1c7601a409a80431cd239b403390851d360c4c7468e99121e393a74cc2651cda019c34790851d3638ec0548e4f1d663a82746c0431c4638ea734c0431c7604d40348e5d89c6388e6d180ae9c3f15747364e0b9d3637a62ad8e7a9b83156c74d4dafa4663a52496c2851c75000629187030ef21acc346892d0002426c46c492d8e0624b44664da3851e393a69dc32f1f0534c601790d89a4f003400481b08913149c349821525c61c82129c44b055a0c741298433091235140f08f52891310cc22582ad195e3f24244475588461d522a0c4230a812f6e21f8bda9a4b108c9914ccf83be3d8a24bc039092d332e31b8d30926310cc498472990461ca2658c207241d32b6229941e850313fc140427d84fa510a649c293223d124e265849298d3)) (q (ReplayFast.packedGroup 6 0x3a3a058c91f109e00ac72f804b1d1e1a3405886e90d6e1acc73682431d3502c6427804b1d1e1b7411d8e6d04863a6c3bc80b0848700ac72f80531a5200bc0258e8f0ace3694a208de8847723640158e5f00a6486c694405380a638ea058c9f71cf5014e0298e2504f2448c72788211fa20ebc96d405f86ce0562029c0531c1e010402f82611c9e08ec736806f0162073c743423b8056397c0298e0f00963a3c71d924d1d2a08ec6ba8035119a400c7278e87211e43fc09f85368477393c71d89eb1d0d017e0298e0f00be08ce74a8091a49a38ea02fc0531c1e012c74786b90056397c346805f0dd2247c7ce80351aea0244736892d271a04e471d40918056397c0258e8f0d721a34760805f80a6383c020804b1d1e00ac72f877b1c7639ec14284e7027e39b4057805f1f3a00d46ba82dd26e9017e03388d921bd014e0258e8f0d7200ac72f826500a639b402f891f2206024474a877b0eea382a048c04b1d1e099471d80531cda01bc04881cb93ca3a7a048c02b1cbe210c7438dc51c9e0a3c0e5405f80a639b40378e3b0056397c01d804b1d1e09943468f9d1f7233a424a88cb042e024448e888900be39ec83d8d75007a04e471141f7a27e3a1a02fc2370ab615746d2805f011102461b682b90a36012c74786b90056397c88187730e361f34048413b8056397c01d804b1d1e099435c868d11b2237c7ce8fb9124233a424a88cb042e440c28d82b90e360db43e6877301233a548af8e9e80a738ec6d180671c7600ac72f804b1d1e014c73d813f21be00ec13286b911b2238446f8fb911222484465916d22060ae4179877306a9014e71d802b1cbe00ec0258e8f04ca1a345058a49027204d46ba8da520f6422c249404b9c9e3a1c0258e3b0276014c0488d290056397c27f839524c227ac87f86fd1cf61e3c5c98799003e25cc2a68c1882f31e1c74d413b8276014e04880528277130c0bc40918056397c727809109a63a1c73d92611c75049e148869d1d71049668088ab1eb50246727804b1c4a01640158e5f005e3a1c0928e0f04c638ec14892611cf627fc6ba81271d3641dc6d28133027641247368dcf01220bcc74a879905c60d5209dc02b1cbe1a6434d8e951a6e148c3bb870302632344494871c824f3a1c727804b1c4a04947078e3b24c239ec148802b1cbe05bc3c78e950dfa34dc27484a5119904967278e870d420a2c8248e6d1c76393c89c8dc505161a840258e2500b200ac72f828724c235d473d81271d723a6c815865b11b21ddc7ce8e951d4244cc091c7fb1d3d036e8158e6c8113389474d897321e9012e025827b1c75012e11d80db1cf602240258e4e811315148d6404b81b634a470c8deb00ae00ac72f84d3024604946e280390112213c7ce91331d3e474c0988d750496383c69b804a826300ac72f9089006a383c74a873d0e6d048e06d8d29024a37140dc8e4f1c3237aa06dc02b1cbe04946e2803919aa0a340368e0f243e0bcc0988d750a8a369405c813b1cf614940918e3b22463a6c0fb80db058a3a5467284c309da25a473641f78a4a1a6442c88571256234439090891d2a130c672413b992638ea098c06d007a04ec0fb8131225213fc743413b89fa04ea0fbcda5007a01b490f86cb2722112c0928e7b046607dc73684ed247a44ac12341f780da3a1c27f89a1016204946e286cb03aa07dc27f906f1d3d08ce0368233038a3a1a119c91b1c7507de0158e5f098a44cc46690031c7642a40a8d1231d35049611981f70056397c11d8e7b09a601f43658cd51c9e38ec7e68da5235a049412c83af07520f0c74a81511d363a844a590c71d6508ee11d87a11d4108ee8388e86846734a41408e86824b04940158e5f09a60c3c74d815107863a520a8c5231daa1ddc0a841798d8638ea025ce95078638ea015c02b009605e2029cd29052638ea025c053009634a427a8e8683ef383c89c8e4e809700ac02581799d1e4254743404b80a60b0c0258e7b03ee454c707404b80963894029802b093205e473d81f71c1e090c72741f7809638941198e6d0d6e09a40168a831b4a01cc11d41798586014a025c0530586014c0bc84991c9e00ac0fb804b1c1d07de73d817904fa2134444855305e6214c490884f1f72393c13386b900a6130c03e802d119650f40fb8e3b05721dcc3bd8ea11d2a11bc2a3814306ad05e613380531d0e137c27791531cda39ec0bc8e0e84fb014c261807d04fa383c4fc82bd058713bc74342bd9cf607dc8d6427d9c9e00ac356804b809609c61418e3a846701ec119423b847638ea121c273009508ee015804d19aa08ec1348e4f202e383a11dc23b1d361fe4727423b846639b4743805b00a613bc73d908522421a24161423380a6130c66a84dd1cf608cc74d86b30ef238ec1388e0f04d200b4a1e892110a651046d2830d1f8609dc72742339c9e1fe471d40538466393c029823b1c4a09dc71d423b9c9e3a1c0298e3b051e08ec015804d19aa07347e991ab04fa3a5211dc0530056335471d828f1a52135c7438e7b039a409415e8fd280a700ac66a80531a52090c712823b099e135c7438e6d1cf625142e9855d0ab649247e9423b84863894101823b005644ec74f804d07623a1c7e990bf23562f74334866b0bfe18bc3e69045179d090e01582430763073474342439d0e090c0298d290056013466a8fd3217e) (q (ReplayFast.packedGroup 6 0x3e747dc8889205209f411d812306a60a0c707407b8096014c01580130076141472f8d29005e00040458567235901b613b846f227a0fc46e583588077004c69480530056397c0258e8f00762134801943500da39b201dc053007601b62728e868077014c2cb85951c7600ac72f80131a5200bc000804b1d1e39b402d86b7229e437c0db88d911c2237c7ce8fb9112224846749103007636948708d7500f608ec036871b1196383c16e83550506393a036c06d1c7501ee0258e8f1cda1adc000802b1cbe004c694805b21be237c49091031c763a6c3ba806d99c63a5201dc0131a5200040258e8f0056397c8818ea11f3a40a4017855f1d361dd474a81230ff6383c74f91331c9e458c6e240139c7600040158e5f00963a3c34680131d2a01b473d877b0a4601ec68a88ed007200ec6ba8dc51c1e0b741428dcd070a393a03dc04b1d1e1ae435981511c49004e9268e0f00263a6c8918e250276014c74384eb01b5004e0158e5f249a383c000805300963a3c34686b300261ba448e900300da39ec4768d751b0236948548e6d09d63a1a036c08900a5004e0258e8f0122014a000c05300963a3c0008e9500263a6c03d8d2900da02463bc8e7b011313ec743407b80f63894130804b1d1e33541348e3b1c9e0224707406d80023a5403d8e2500a609840258e8f0056397c03680911c1e38ec7278e8709d613ec0e78e6d1cf624446ba9089286e23346d29003061a437c1da80651bd50246000823280f7012c747826704ca34a40488e0e8027012c7478e3b0026389413382651a52493470740139c7609840258e8f19aa393c04491231c1e09a469440019c760984029802b1cbe012c747868d0002389413382651a52383c7278e87008211e40e784eb09f6243c74f8e6d1cf636943bd8523092650dc46c8d751f3a0b7482d8497070a3712000c0530056397c0258e8f0026383c1348d291d0e448c27584fb1d3639b40008e7a8027393c130802b1cbe012c747868d19aa004c7db8e9b0eea1c0c80b80471aea00d42948130802709840158e5f19aa004c004807300f636947368e4f1ff602c416e82d11aea432c0bc803481633fec116823106ee19a4335830b04b20adc87940898d4e0b7c8ea822f001600241c0837704ba0c2c33982b721e6095a03cc02b1cbe012c747868d00ae50b4673914f1c1e01146e48dc480a7393c0778e6d016207dc0158e5f00963a3c346808900a634a40e68e9f00f23e740e58e95006a35d412386e91242214c48e888904862f840178ce90a363ee41258e0f1ffa085c71d82b906da04f413b85ad1c4a277c4f9424b8056397c04480531a52073474f80791f3a072c74a80351aea091c121827117c1091e0258e8f04c209a4727824b1c1d090e05882631c75072e0e581cd816200ac72f80791f3a44cc7438e4f1d42371432781cd0bfd07de0258e8f0d663702058cea100a634a40158e5f00963a3c01780791f3a33a473d85251aea20dc74a80b10112146c814868d03ee3a6c35986e91242214ca208da50246383ca168e3a82473ee40158e5f00963a3c34682170f9a048a058c04b1d1e098405841f78056397c0298d29005e01e47ce804b1d1e39ec41b8e95011203bc73690290d1a33542b387890ff636948d68e9f00aa29f489987cd0292393c6e28c31011e200c1c2892321062752044c04b1d1e00ac72f80531a5200bc03c8f9d19d2146c8148fb90d1a1dcc37280891cf614943bc88371c7635d474d8e951d420b8c38487fb0e923a7c35387cd042e383a044c04b1d1e03bc7368cd51d42022471289450ab6155474d87751d2a20040fb40899d0e014c6948059046e012c747802b1cbe00bc75086e501de39b432785ff036e15742ad808d20420222077c04b1d1e00ac72f80531a5200bc03c8f9d19d2146c34686b71c7603bc71282671d0e090c881877304b6091c73d425b805e4592123cea10c9e45842d642438d6e016c48e89212006214c258914f0b86433a077ce4f00a634a402d804b1d1e00ac72f802f00f23e74674868d04ee03bc74d82471cf6421429288370485091e0778e9b04ee012c74786b70056397c0298d29005e01e47ce8ce90a363ee4123879f04f635d413e944721ee455c6d28deb1a6a3b4417981b904b60d4c6e28015001211bc232942484fb012c747802b1cbe0ae416f8e0f04d23ff213dc79f04ee04f417185ad288e0d6c9cf90a307a6277a123c04b1d1e00ac72f80791f3a3a543ba8703006a35d412382638f4e3a82123c04b1d1e014c694802b1cbe01e47ce90290d1a11f45f08a0504d2245c70787c504963a7a077c27700a634a402d804b1d1e00ac72f802f00f23e74674851b20523ee466a86d112a21fe418782591b4a004c00483a9075e437c4708855048e39ec3ca82631d2a00d46ba813d05c203ba131c02b1cbe00bc0258e8f0d1a335438491d51276383c74f8269131d091e0158e5f005e012c7478525106e5104121cd751d2a02c613482e51c1d01e60298d2900963a3c0158e5f11b224bc71d807904c2099c13486e50dbe393c7128e0f048633547e1908305e60c3c16d83811d3647243a987031d2901e603c8e8680af016402b8e251f3637aa03cc84f0056397c0298d29005e3a8405881b7011a016402b805b1c4a37ac03c8e6c8487486c736423b80963a3c179830f0aa63892047c04b011e) (ReplayFast.packedGroup 6 0x72131ce3f1c8e131c720407580ea24f200fc131003d097602184f72229096e318922d101a201c20584310d5240f212cc50d0ae1094e3af859d068e1cf43d6423f889210b4319823e8497163482b424788263e1a121c58d21d9003e0078252847f003c1cc423b801e0e6a119c00f0b5508c60078816813f003c04f422f801e4732116c00f2431081e0079266840b003c8f14203801e0bd206fc00f01bd004600780108403003c4dc41fb801e41120fbc00f27e9076e007902e839b003c81141cb801e404a0d6c00f1dcd06ae0078fc4834b003c4da4179801e07ea0b9c00f0d2905a6007826e82a3003c395413f801e3e7a09dc00f1f2d04e60078f6c826f003c6124123801e254a08ac00f0229045e007811681e7003c78440ef801e09aa075c00f0e59036e0078c8e81b3003c0d240c1801e36a205dc00f1a9502c60078d448103003c6a14071801e01c203cc00f1209009600785308043003c0b9401d801e1a1200bc025001f003c130801700f2208c6994017802e003c10182012001003e00b89af003a005c657800f004202047c2843102d238f42188975002e08043ff8dfb1b620dc471c4081802e02c40d5401d92d6020400e859f002e080c10080a305360a640a5401d802e06b4007801d01e603ac2d191ec812303ec6aa408192fe0244040896b002e02ec4cb859e81770f8c4b2899d12ea18dc211845d118e239c8cf89908163208c03c409199c2167a040c081002e26bc4bf40818876259421c897122ee167a03cc0171c79015e37d880a80a7105c40f401f803e359200bc01700a611a402b80d100f23e8c1a94079802e014c02b86330a22167c2c880210d06336c03c80d90ad6189485585b880f3005c2cf80570b2239f466c8cdd040238441018e27023e03dc09a81331a5635dc02c8e5105223a4426b8cc280af005c234805700a6167c03c8ce10b3e036c66d8f8501020804708867f0cf219c40078683003a1d240798e97101a35dc313863112fe0b1424489e10b4e3f9c4d64079802e014c1008e1108d2167c33f8671001e0074205843324fe1d240798e971aee0b144ed81370a4e26742cd8e7c802f11a403c85110b3e164400b8133012220542b6409180f2167c00b81330a2216440488057023e19c400780b11f0a200c9ee90bf00421a0c84e85b9215902c628d86710406003c100885b195632a465e8c7901620a5c85f8cb88163130c1018201195632a465e8c7913f2213c4288f9d11de449c2c48cb919f213843bd8cc4802f25fc00b8815082e167c03c8633270616447fb85110ce2003c0108683217e4ecc2dc8542802f167c060833300f218cc9c187fb100616447fb80b10a36024402b8f850b4e077c63c80ef002e32340ed859f023e19c4101800f0402117c6448cd1195632a463b88bf0d2e02ec45a836f042e2214429922713f103062cf8079016216440488053221902c6073893080f3015c029859f0182048c1a4834308da02c403c41238b3e20940298057024633844ce898b026f18ac4bf85a7134615ec7f389648247036c2cf40c18b3e19fc33881228123015c029859f0cfe19c404880c102471d2406dc33f12d503062cf8139026a04fc82b80c10c663fda060c671201d02462cf8139026a04fc338809121e2153480790fa8123167c09c8135027e081410080910822216c92b82ef1922322406089da8123167c0298205040e024463f81288123167c09a813f0ce2003c01080911f0a20542b7900f02460a3c05180db02d620ca091c05712d5036e2cf8139027e003c01082930146036a048c59f027211a409f805700a619c4101800f040e102c21880910162029c14782930146128c09188110792223a091c00f0042036e0b489631aad02c64e789cb0e3626fa048c46900a6167c09a809106a60a3c724405788d2167c058813900ae036c09b405780a6015c09180b0826326cc00f8e5a8247167c09a8261024604c209bc59f016204d41308053026302441a941238b3e31fc10282070251036e102820108224b62058c053040608046b389d480af09840298203040234cc7088e9104ca389a029c59f067625c402980b10b3e080c1008e271c2204dc1328e9d0f1e3a42029c0b100a6167c2ce834d0676080c10087930f3a1e8c88280db02724e0c4e38057260103be21c843b1361015e2cf833b131625c4293805681b71e8c49c80b19046167c1a6833b0ebe036a029c59f068e0d3419d8201026602c402989bf01b638446bb878b058a3a5a06dc9c1026e3a72058c0b10b3e043c07b834f068e0d3419d8053137e26a4188928d117e3d0c0f78637047d02c62cf834f069a2714029c59f026a080c10080528123080c102845327a1023e79d817b1e8902263af91fc80f710bc75a407999920b0202bc203040238247108da104ca0be4745878f1d25014e4ea87a311a9012e10f82d88077369c4ab8d76805f18cc407402b8bde194a009c3c10776107a003c05d0172001a000ce4f00963a3c0158e5f0002135469484d11cf63a1c26181cf0dae38ea000ce4f0096014c01580130076141473d8e3b1cbe34a401780011d1e023c02b807b123e24847ce885319d250bc83d808b0a363a546ba857f00f246b203dc0131a52012c029802b0076141471d8057011e39ec72f802f00023a3c88187730ef21dec74d8e951d4211bc03d884f109a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c28a80eb0096080238cc191002d1ae604f85068d2f17cc51f4493892634fc27344938b12139c8be86970c76162451780d109261ae4587859f16851a5e51784e70b1203d43a5927d0c7603442498b8b0c8a25744868713108e50643c187b50dca4a5c590833d0d2d0e2e1c59197072119ce10d8f7305d61fec98945cb8c76517a2c4c82709cd124e2c4849318e914c6805906289cf14c441784e6896f12dc97944e789ce0dec29845059e86108c7a744e78a620d345c58b7d0a6220943398b6b0a0a28bc2bf85310c62172c2198081132a2d0c587880d16be03ec389808f09cd19ce298863108e2172e1ab85ca89cf09042308601117e23142738f4310c6211c06680d303d20604339470b8faa250a36ec015098114c62988b8882a314447f981508a6314c436e870b0e2f1cec319858f24d6418c024905101111c2e29894570dbb2dac298936b145e469436e46fb884a3f92379ce7d0f3e38f236ec6dd0afa2df2370c36107ae333c9048195089a4f9493d45318dc22e22107c719041e0b2a106c20d041e14c2375d3fb0c851b865c586e116d51b7635c8b430dba2c3a374cd990aa51b864f38a2e8dbf231c47389d88dbb03ec999460b884a161c31580d50e361b7c948860b0a5e23a4464889d0db91b7e21289091226225446486dd859a0ffc94646d182ae1d62361c7cd02c24a62166c0d50e360b3235cc62b16f91ab694986a18e861cc400e4699a00a31a234bc5f91df11a5655a8de08d1703a4204468588660f541b0911126a21f443e781a486eb1f340b083748d074b9c33d81ac8cff1b8438b87848cf30ef43de8c148ce704b43c2919b1b321b8c2a9467193a23d0c483863724bd199e07885a31aed0afe215833d057d196e3c1935f0fdd185e1f283548b9728bc07885a31b1514ee28890db239e1892298c5310a7513b621584ec8b57467c62e43b788de0edc84b459ba836166c37645a796862d7c11c8b2085b70b4416d841e8b472df406a8b328b3f18dc42589d08b371a849dc45898b0e31c212dc25b03d21f5443d8f431032228445f874b2839096e21d817b03d221e47a188ad117e3e22047c43b011d001e12d80068aa7096c41d454784b6199a2a2c25b108114fe12d88348a77096c47f453784b6245a298c25b107d149612d88388a0b10ec21c8b9e89ef49cc8d58faa803f007c4d944ed868a2452275ce6109d3193c72b44e781f604ac42f88611e8623948c0934089c31bcc3d744dda53a4f3497a44a588720a94951928c89474cfc7b281b0892f0d7c8c84495a5d642f2249c5870afa31ca244d4112335120e2fc8e308903092418b80f7208d11fe4e88587240911f622a81df085a17144139297063242d493e4479a67604e2234d1df04ae01dc89740238892008a204c6331efe14443a386250f6e4d5487886a91f7a00342dc440782c24a7a09fc73d03be3dfc31993790a22163c9ee8ff30d5203a409f8201217e12dc8764403a8b21cf49e987cf027e080437587a888033f743a58f7c871b089c1c643f9904a38f21e4c82323110f0e967856703e90f06354849e876b1d9411943b1904649bc8d843af889e1f8441043a98b6a4c32077c81f00a6102c07786250e1620321cdc7570e510e663f38cac871f12d4288858b0ad10e06133824086e302747ae8097002d0a1e7b7829c850b209c8bf427d9022081205ec0bd03a64d7401e801684cf03dc84e425b84ce266412d899f08fa120c23f848104fa259c0ee8637050a26042248287256e209c4bd881d1326505c4b083710c2e23cc2de91e10f9a25da1b8ccfd0bb23412143c62704750a1612d899f04fa259c31b8285134a208c8d8840b26b64f8c1b8428584b6267c14286451226232413e896704b6267c21d863708be0fec1c78380850b09f44b382671332096c4cf857b0b0226344c3909d01ee0e3c8ff427d84ce096c4cf827d0ae646944d285870af616044aa898d130e043c143905684fb09f44c0825b27fa267a13ec2671332079423f81b3211a09f441589a508ae099c4cc825b133e11fc14285871f5226ac2ee85e31cc909f693e85dd0bc63c82133c25b090611fc13e899f0c6a0e644b3908d1eb205d44bd85cb04ce23f42008407116646fa1ccc39b1302077413e8267030e4b144bd4267873626041cc825b133e18d413e8267104e476468281c7194d0e6e1cc825b133e18d41b8439984b6267c1c7c62913250e16411906084fb09f44b04381890612040ee88ea86e3120c240864106e2241c1fd83f911750dde3e18f7e86e3120c2408fe50802100c475427d932609f412d848308fe267c4b38635233e241c47a85cb06df05d4846434f84720e9213ec25b090612040ee863902fa09f447e88f910fa07b420186170c52267a1a6c8251f450d1e1a18f3e861f48b491c8806850b25544c0910112cd099e241847f04cd096e142847d23da209412d8e60861b439c12542f58942127c0049404815b010c03780ac85cb20948c742d985b2253a171c16110e50b66412925b23d90b1620b841104050b0e229820285830d841eb91dc84cf099c47b85ca801f0cb400742bda7660a664089064852f16d411642938fce17aa146c0a502850a1e25a8998850b164c8f64281889e080a13ec48308fe05f42e5427b8f861fd2138c361071d09be2b28ff284d710f48e342678902120c45c42658e5e) (ReplayFast.packedGroup 6 0x204c8e588110ae24d443508129040e203c061869d00f21ae203fc433096a00c40c8807f08a6436c3b887e30fbe2f140d486a103c618743b4809f0e32203c103849b02ad01fe0188197033612d403f8813178a204406281a90c4648d20d4c7df0fc61a840cb819b032210cc25a812926a23fc41578d3d040e4efc04f849b101e055e34e850680ff18ec01881970336064425a90650c3218842da836b00fe055c41089cd082a4e7425d817103520fa49b941a9a73a10cc054864703524ed417386a1051609cc36c41a99eae0a0c2838def05dd055e83285b50c421864219855f0ed6205411686a10252203c69e869d052d01fe310904d018a4e5c40a812880db18ec2a9404184c2390c14782830522347c70191c31ce6220404640378b8612ac25686bf00ca0d02018c16d0b8600c41cb92b10f96069c3f3800104de130c25a8433008220cc01b909d0b1614443a38f7f0c664afc03f93dd0352122c3db85ec80831dac15c8db70d7e12ac46c88dd124e3ee448087dd0cca197c3d887b3045a1a846e18dbf0d3a1aac354871f1b7a36b46da86e51ff900de9f1815700623fac1378433096a130c3f380010f961dac22781a725620e5c0b682b9008217b42d786190b6a08b43508687101e1f0c34e86ab0d521e4c06484bb209a15cc27d8645121223c410f82f104d200dc03642f18b8236b475f8db480db12d42f6904d09f600040368268843f09841f8905c80db12d42f6904d09f615cc30c8433101e1f0c31084c300020ae42e18fff1f722104322890b108a01b410f42699c0237746ff8e0720f2344a10fc8d90fea1ad42558e2c80db01b43c48d0f043e3ee47ff83d8843f213c46c808d095a06e46f14041a7c610cc3e5876b089e069c95881a900824e5c25d939d00e2078c7e4822d0d424ed437782ee808310cc25a844f0f964ac402084f909fe216c686828906b20b4c3788fc9045901060d181a902ea18ec7f58433096a1f2c3b5844f034e4ac40208d3d002e078c28c80c71f9204a4009856b210e35fc11686a1075615cc27d87fd0dda1abc10f8afd06223bc2020c5d71fd610cc25a84c30fce00043e582b909620da43e087fb0ffa1974134804105e109a6013940b0aae421c63c8cb9198a48fc346804704d1197602484f509de3432258c027086612d4261876b057208b43508687093608a435787fd04d20bc6050803d254d09a62e1940b0aae421c65d8c79198a32a435f84b104d225ba0abc63b006209bc21984b50f961dac3f392b102da41942f586190b6a055c0d4822d0d42203c34e86ab0d524be42838501213a0a5c03e85731a7a0bbc064878905e10a5e25a800b093608a43bc837d01420d64175426f80621f9c31d87cb0bfe261428b87470c660a5c13792130bd212fc2ad85670b6e4f742a78049031109be3198747034e1f2c95881a900fe09ba14bc16d05e101fe821807e84df068c0d487470fce1f2c4c2876b089e062413780e90ab63e4c2f2849d052d145e31d85ff0aa50bc64198dba84df062482b80e91a1a4bc405980ad04f23f542a691b90e6506263c380e1002d00c62e18839098612d41f58e4100620bcc86d87710fc61f7c72586a10d76392425587031902236a018c7f902da0fac6d98833107212d47208cb50f3a130c2e1883b1bc2019425688d9124e00c41c7909d1efe18cc13785168063170c25a8e410986378403284ad11b2249c6d9814f211a10cc65a82b90c764f8c17884bb2652358c018818910221f8c3ef88132076472c72586a126a23854724820703fe1c0c3438525019a1c920c4c0f70b8612d472084c31bc2019425688dd10da23644938db3029e17b430f85b50a2e20849d984350ae613ec0fe867d0311145e15c855f0ed6390c350857d0b0e1972178c5c3096a39042618de100ca12b4470885511b23e746d98d97108220442ea83150ade145c27d84f905e2081c68c867d004e08a441f48418b8612d472084c31bc2019425688e110aa10cc6d985ed21de18642da904d0eca1dac00e86a109de13ec27c880f1c7e346433e86ab007220fe82e808c907712d472084c30b86177400086bf09562364493883f213a20ea41fc5dd196a0ae45e092cf0abe159472190870afa161c400865d8cba392241dc5c3098612d472085dd00021afc25588d91f3a175c4a78d9720da0bc49c7912d0ad50bc665a84c309de13ec71f8d19226604847268d630ffa0bc407648398c7620de1f588358bfe3912419cd03145920ae15689d6902f29ac5318a3b100f10ec97447ff859e10ec2208a5a8ff30fac72245538b5a154a3e2c5ad14f63caa3ddc2f91c39154e53d8e7083fb18dc93640559c0607f402a91c30aa51ae63dd85e70b5a16dc35c47af87d6390a3d5d0ef0ae21f7c3f185170d4207ea3d1c0c901ee480a3d0cf0b11a51bbe10f8358868300042ee8dec81d70d043af906128561f7c07582010dde1eaa3cecfeb18f51e66744872b8e5639f23cac5870afa316a361c8c10c1223c4361479385de0bac953841907a209dc1e547338e8a1ccc00e47878f0e005a3c5d3030c891e263228867025d1e1e69e91128ef342e42838cc68eef16d43e045638ac617b23bac57d26651d6621192528e33066c38c47538e861f4a39bc73d1a751cb684085ec8e5717cc2d647218f9a0d7c8ed8fdb2321145619782ad08a61d8465687cb0fbe)) (q (ReplayFast.packedGroup 6 0x10bc86d92b10ee2208c3ef87e30d421da40fd80bb040e186c113804b1d460bbc08a80490d5e118437e88c72766239c100c5730c89019610f849d00ca208c830875f0263176409840658016127410f826f082e17cc1d58e6106da0ae42e190610ebe17643ef87e30bba3a7473782011bda1aec113806509661a64708441784de087c9b880eb094d09be411821f843e03442a4421f8a92002c7bf87d104c618cc24e821f27be14440b4826f13ea208405d8417097a421c3d580f723fe286a2a4c49d043e002c31d85490be616b453d83ab1caa28b4515848f14511526005849d0c76152401884c3210239bc01b88d91f7213cc7f584a689e70db415c8261043638441098ffd0d1e39842798e908a9318ec24e821f0016420406c8549087610e451b4549a7be286c8ff82cf01ee05d42588811277e1eaa258c5ed21de18642da81690ed61a84a0040d98bfe069c4a7908d0226177406c8001259e08940b4876b0eca0ea4350801d09621bc41ac9207230512762a4849d00163a248da8f7f0fa2098c2a6cf7f0fa21d1c288816913ea09cc25e85eb0ae2066c9ce904318cd1526744849d0a33002c31d85079efe1f4413187cf0e8e09bc288816902f227d41c78273097a484c5e08570897710dc21c8a58895f41b47f744a787de394224ece8910463a2400585c300da130c25a849d1cca2044245ce830d76122a24ec00100da130c00585c3096a399435f848b8956084646c8fb904220f661ac8e3084230db415c82610436381463482130422395c3438027094d0eae24f86a913850dae3a1940084c7204413143418ebe208c2c781310a9a42843d443118d9217aa178c77104621f447bf42978fc617643508f37207207ea10fd3fb043d0a4e1b682b9211a177406c8e65044a44d4702887f04210a2e2ff8e708513161c2be8b8084e718cc0fd421f84e6087c005838f02d23dfa139c2730c8a15f45858ecb16f509ce32285870afa46945c0421f843e18a498e8b72843f1914320857d0b0618dc10f8b09001609be7bf81690fa24b3c131c9f5040d087e98e8b70838f05cc11841a98c522da20c4c4c71cdd05c621986190b6a202c3a9880c826314442c7856881d310cc3af88230e524dac40c881f2312516474485d9040e105481c93bf0d5612ec7f1400b80164dc441180eb07d2394205ec8230f3902de0d38c7a80f305b44198dc680e715f42cf40318c7601ca00fc4ad205612ac0308e270d76369c18d8e9c801700c400585f300f1002e00580d1003d00e621c92e8803f00c4005801f0c7629ec395401f81a218ec3e2400b801600c405e801f0a221d1c7bf863300720784905913120fa3c340708017097e28a405b81cf04c5007e0058a7b0c8a03a4005801f14f6191448988c903122424478863b0b5a32f405e813127be436c0b887cb031639e43fe81a90bda00d42d785bc8353158489f418b8f9a288a0c4ca7514ca201c52041718002379440b839d00fe386c2f6861f26da4132098d3df02ea177486d87ff143503a63ea80e8817b10cc0188cc100da14443a38f7f0c6600e47f987d30d561aa409881e102e2062478685eb017a20442b841318322066c38c8d3d1b2503a64858845145a464c511407394f63332022c6370c86514c483924314d501062da86a08017002c0688041003e002c288851b006201e42f982b90e8e3dfc319920b229a44c483e81e11e1a4f740b880c901c215cc38c8017097e01142ea8811040e18949de86ab195232e4912807319ea3e52022c645097e17cc86d804503a201f43c44045839e011405bc0b701d2131c86640e99cce135468e40b79ca639642678d1a808b244c46489071e86118460889d117610106005803981d2144421987471efe18cc7c99319093a0bbc3e9841d1fe5007e8da8030803703d422a86bc801700c403c85f30572170c31d8a7b0b5a46d43cc84330036398c00584a11caa00e46f28065006a1f8c40887df1e6e15bc73b86a1040e40cc35d8e75003e1a1c259870311b2249c39240359bca398c219800121b617b425786190c3e16d482688d925e61a8425d8f9d1cea203c6b4803522623c1a005ccbd0572003400592b121b6472c415400b8be6002c01cc1c71c85006e01880790c7617cc53d91b50f3216b465e93e30572176c2e985d91bca000486d800b094201fc00d80f70ace12ec2b187cb104235a44008435026207f45d6401b8be6128472a85d90002176c6f28cbd036e170c6cd804100ba03b400d80b70a3205c489f8db90ffa053c01c8e790f66011203fc397073a3e8470d4045831621ac4378525127e198c3ee40419a1a073c9c7400ba73a01fc72a800b1a1a4bc404e8358801737946cd805d001606dc022837d0512074468f83590522010426a8e7280ff45540218d0c80f301fc068807f0a2200c40d487471efe18cc905914d03c2062410f85eb02e2204403c93bd017a3c320c4c511096a12fc137907d031215742a441e183c24c2a137c0e90aa209a6021804d03a506a603f8511006206440cd84330e8e18cc0d4821f0e3234f407087c6843f3dfc8a6920b0e8e03a47c9849d00f21f4c3db85e4835314442f085e30c4a078c20b8719104203a42ad90f082af14442b4911d045901fe744806d096a00c403f80c3833a0a4a03fc06d096a00c431d843300fe4dfc2f586190c3e18842da85b70fc6) (ReplayFast.packedGroup 6 0x249427d81b91a2d01160fe9333268900fe03f802700622f0400f93e3273a4ca40b5932f096a00cc2e18e2f008a01a40628811063617ac27a84ff007d01169768d171b62377c0e081b90af6285a018c02700fe12d42618033003e03c4031804509f6036414c93a5277609842db81e10062155c13140458ae612d426185c303ce4f7c7168d951ac2345c03084ad0172236c470885d10aa0404870804504c205d41f784b280c7007c042807f096a00cc178856f21f60a5c2ee876b02d200040ac81d6804f208c013403f9c2638b47198ddf1ac238ac0319124804f253c042807f0066007c22a931701e2423408b8171004e157c96785dd1c61009e08b8027211a12d426181c308ce05bc050803f03d7491437b416fa5da05bc130859a838710c40ef84b5043e177496783190aca05a49759087045a2004115849b0d5d05c601384b509860fbc13080a104420a6c0b792ed09f238c20b7ce131c5a426468b41598eca43140fd407f904601fa042c3eb006638a203fca7b0c7616b47178033803e208c1ab401f8016007c13d917c80633e840ac85e6803f002c69f800b04f6112440e87df0fc605bc0198503010a007c50e80310be64784215847523d61a840b8807f10124dfc85d81c313a900c6068803082df09ec019800b089205bc8ec41c985ae0e1c404416f9fd605bc40f41c1943229bca0b8a4482df0fb49e9805082b33e8412f4121a372442c258401f801609ec8be801e81d335346f981b91ba9007e13d80d1003d00ce005833d006501fe19e842b05be0b4403f8809083e08a411291f4803f002c00f827b1fb901fe16f82d10242055200fc00b003e00ce13d8084803f00cc2b3855f04f6002c215833d003e4a5403f837f00d2407c92e92b907b60f8423281c301d104860f5880880ff002c1a2833d0066157c2b3801f00fe17cc245401f803e002c13d92b880ff09ec018401f80161194019833d12a20d142af827b08563fac40e805107da1a1c113801f02de42ec03f8069121e244401f92ca80ff235403f401f84f6002c19e834500fe0fb41b689d500d2244400f407f80fe39f2063c4490465027e158931a80a311241da4033806609ec042800a8067002c04f803304f610ac2248feb103a1d9410380511f02478466d903e80a3031c13d8feb001611241a2842b00a208a4113871919b603a40184051818e09ec7f5800b08920d1421582ef0d4a11d48f08cdb00620144074c0e91775027e005833d04f610ac2248feb103a1d9410393d3103500ce20a803305a60abc20c809e80a3070c0e080510e31027e13d800b068a10ac23a8d770062369c0908d2b0392070c0ac809e806713cc1b682d105a60ac420a800b068a09ec7f582330d0e007e15c85c31aee38440188033098612d410c8e6f10fe400c00f45039fd60622280d20b101113ce20a800b067a09ec2158feb10350a6625a861905324efa259c18901b213ec27c8ee289631a8417644a786ca1a82245c5090a061a7c804438b896a0bc21bfd3a9252a02ca1a0c7cb0fce4f3a06cc4b50bd603649bf430584360e2a178c56f209a0a4a0d1c4b521f5017e0d1805e852f15bc2b5881121710a4e40885ec822f18140d0811684f7209c0054263a78a384c6e78e2c84230c1417641eb86fe107a0c4cfa123be468c12b91e9270903a63df841e802734f4009407f8b0e15f45f340658736081c00e875b103100d63b5942a8017002c01a91f300c901b60c48e9080cb002c01a806d00ca14442c7873f01d6306c1a0406d80ca03a40054065a34a002e00580351f45002e01a80d1001500de60b89d11771002e01a800b0062130c25a8e6f1d1200dc46c8fb909e64af201ac03500ca002c217851480cb01940368035001629e41788a730af619144838f4308a60ab4032800b085e3e9486d92b10ee228f43ef87e314d618dc350843f0ed207bc10381fb01ee012c966406d806a002c032842f0c76436c3b8882305e21f7c3f187950d421da40fd82070c36089c02583150f464a9a01ac82300ca00d452d807f236a28f4220863700160b045358a7927be29d48cf87ff2442242c0ba80f7108a07ac53885810dc601b413d8f7e83d717cc25a937f09620366408930e80db18ec2d6829300d901fe28c8065006a285453c8a5b27be18ec0058a730af6191425980d9120e28f47a186370ffe11047f481ef02ea12d453580f70fce12c201ac501236a019400580351efe1f4413181eb094e01fa0f5c5f30a9901fe0058f7f0fa21d1c0b489f5104209cc20a84bd082e4ef43d18c66806b002c28080650b861e5401a84c30be639c425a8e6500fe157c245407f8986170c6ce8061042212b201ac63b0a0201949f1879500160b042d683ab00da3954283863b0b5a002c14980f7006a20443ef8296806b18ec2d691b500ca000403f8e63006a05d40e281eb1a3e13245d84293852620446c8429380020a4c03fc5db00fe3792283cc3d1876123c61c45018c76002c28380650c76002c3ca8645120e3d0c06c83d9960e274459e42938ade43ec8b5876b02d207ec1d486a081b312cc261894f01b242340d081a7262e39c470e855d0abe044c08b92cf004e0a4c13083d8896716b414544a78b0e160c62b449d8e963d8210fc50100861422032c21f1f46019220bc42f1ecd09be39887431e16081c7e8421f80ca002c229933f055a))) (q (q (ReplayFast.packedGroup 6 0xb460828299143504262bd93fc820b0a6400f862b001618dc082857d0c86241c7a18fe905a20c5408483a10c5618dc2be8643121a211c431890911ca18ec1bc43a18afa4ac49fe8bf485a318dc31581050afa190c486884710c624244728299001618ec8f782d106f2002c14c801f020a18dc315857d0c86241c7a18fe925622caa168d1ef021318ac31b857d0c864ac416841058532007c315800b076a15ec1d08109003e18ac1cc941702090e862bd86370c5647bc1d08640876b18dc3158643120e3d0c7f48299003e002c1da92b10209042631b8a57021229e2082c63714d610ec08243b58c6e18ac32189071e863fa495b8a2487434adc168437981aa1c6c297812b0f02143424e42ed8896409a084c43b0df5041652886fb14d5035e0828109002d001e06b800685330c5414c81b305da0de41c5835516250e2e48988c9070f118458343798c5618dc1bc864086ff1dc416943798c6e241c4898f4311923fa45ab8fbf16550d562bd864486a33efc594426f88a60cb499f8caf08a60cb4156826f1d86118c07182270f410cf63158640862b4dac00542f1884a2bfa177c3f11ca10bb6958800a85af15ec38d919a85a7044406c42d1920e3d0c7f48b6285330a1400541b3a35e002a0b7c3d302dd06862248605034206cc0ef842d104e008c8ec85c5103a0c643ef87e3083e2f147e5814f06a909eea08863c82671c6c2bd81331136470209ac43d047249a2099c62b11ce22f48e240c58472082c7564079885a3c7a018c4b506323cdc96a400b826a2cfc03c8135006209ec0058a2b27d62c2c2238289170219142e2882712161d2c40e884512ba1f543898a00806300c49f38135001644040188b9d159e505c95b8c0a806300c403cc6270476002a018c00b220204d4585800b026a01e413d863b279205d42168827047617140628619006217fc2f3855b1e5501e6005813504f60a64a0b80790ae6160495b8133188901e6005863b00f2209c9834299a82e4adc62642978c8a480c484895d01ee23943a5852f0a1a0c52145c2631aed09ee382800a84c7035457f425f8b2e4052129c3df0741024e0498148844736743dd8e8283831dac99641a381621a8417682eb056234f4114801c818b165c25a8441018a488407b90fa826b002c31d8827260e002c95b862b04461c1403c85730af615f40e08133a56e209c7ee823b03460144224861d085a041c08582330632008c0998135069247641f6808525a240741bc93e88467209c45b407980161c144138fdd089210b4119801f01e239f48ec84770abe0d541478fad007601e2119c5971cf908ae41386a11401088e0058827089220749bb8e88844315ec2be8a18843f1654201403f904600fa028c0511fb9086621791b6842f208c129421587763e9a102c4330e6d075e00f84928387138c85240ad89c602b20b8c44b1f7505be19588d682d711544f841178876492a019c40f259d002e019800a804f18a437d400b801605bc0138b810b022dc2022c439086e302a018caeb0b022bca013c033096a130c0b7800b0b8600c400f83571c7a38b401383970fce1f2c71d87650d7e12ac46c88dd124e24043ee86650cbe1ec43d981a51c721a743518e331c6a1dec38e4031806205bc022800b0ae64f8c08b816b1615045e21c843b173900c68d2845519c2007c1ab8031129e03c40d38117004e4c5c0b88e5082df00cc005857b0aea2de40b7862b001615ec2be80450386007c522932514ad070e022800b0af605bc0e1843908762e8a0e1c04502de18ac005857b0ae605ac589416fa34a002c2bd857d19c228ca0b5c63702d63f94910842101ee068c062414f90460e6c218814f0176186440487350182081c98640c5a4420b3c07b8175018905662a288e0829f10c405d880a808b002c022814f182615ec60b4045904601120a7c14f001605bc7f58b6f02b215ec5d98c3b18b2505a0b7c57302de2ee462d84410aea18ac0b58c5682df15cc2c0857b1766314c2208c5902d70b3c910817501ee0e2a0accae30af62ba20a7d1a500162dbc2bd8b66820318ac3148c6e818b12d406c904d040a17b2022cfeb0c76011205cc9130143232405540338ebe0e6c411881928561f7c10380c10141002e9fe8b3d001602e400f80330f964dc43a58357018a04045398f510abe38ba080c6370c56190c2cf890d14a629e4423807e818b2ecc5dc80c5172902e605c8b3c818b1c6c4ae40b98016031458384410f961f9c7f5863b18b207f416780f702ea02e41c5828a81b3165c9ac40c580160314300862b15c62ecca2d8c3a818b2c1c31b8643120e3d0c54b8fe916ad02e62cb855b242502de315862915dd00c605b81a7004d002e00591a519c2069c4a78031004e496a005c45524fe002a050c0bd010b10c43e8880880ff1c6c3c0406581762022031c72d0bd101862cb93b2807f41843ef8064806700cc013801f0ebe4184a1587df007d011683087df0ebe50ac8d8840b01820194404875d0fa2165441b403f98f60db473e85950ebe3a743b98e3d0de60d443d2847b1d2e0984748801d0e061acc34482230ea238444978fb9042a085c6bb802d273e4ebc6954033803e0d5c0138e3c80630d5c7174027904601fc013803117824e7499480f7096a130c01985c302d64f8c01f85730abe01147168db11bbe38dc718814f0d76) (ReplayFast.packedGroup 6 0x156470d8d6903fe40ac03380cd01a60562114c7fd10024b941dd41eb823e145c2618b570f5e1fe41f587b9262a0e9427791371c7d01c601b862b001e047c0eb857d0c6a18fc4858871120e23d4945863b0016047c0eb8249086618d44a7908d022605d4038851704522b9c0f542298abe17e473841eba11a05d41cb82b908aa077c96783af0faa0efc1e28f690b9e4d440d282290986126c8488e171d7e37e201bc16f160e07ac007811f02de18ac082857d0c6a18fc4848895120e3d0c99b936707fe10d41f9803726d62cb41668b6e806f2fb41669463006d07ae0b78b070c56003c2be811f020a05bc21986350c7e241c7a1936702fa465421a80f707b20ab43b890db064e3ebc7da822b193e0ef2082c00b05a1003e007800b02de04140f5862b0c6a19044868847120e23d45138b2d234a2dbc2bd934702ea1c6c03f874b1d6e043c9678b650faa165c1d985ce84ff18ec124c82328bd04160b78105001e18ac005863b16d618d43208907121a3d0c4238b07144e031c8ca8c3301ee2d5ca2f8823165a2cf45b7857b0e36466c58e83d506660c5a100c429035e121c1b083d300ee498a0f5cce1145d06f608881bc820b003c315800b020a28bc0788a270c6a1904483890911e2209c0b68833145a32746ad8c9b0b62147c2df410599c204120bfc455278e42344a781df085a17148ec83190d010416007862b001605bc0bf8b6b0c6a0d54320890712123d0c44a8b0726ce4654a0b8b4b165a2dbc1ff80f716ae1c6c08281bd86660924192417f8c7618ac4118b6b06aa3a243b0833b0bfa0bbc2d484e082df002c04fc8270b9501de1a48472801f003c03b816f144e0c741008455085e18ac005809f065a0cfc98b83ef03d618d4320890712160e844548871108a05fc0de8bcb087a1ee41d681ba837b0cfc0de807d0b3507ae6328bd90af60de4322409f840211540ef800b013e0ab4086827f03e9027e005831d04021154217862b262e2dac31a8641121621c40f5821b076a06f40dd807d02b6137423383df013e02ec19e918487bf115423392cf110e19ec9738cb107250ed60ba934683d718ac31a864112162114438890711520fbc1d0817f03d62f2c21e93150f720eb68bd815b0f864a920f5c1bd037601f40ad81ea8743310c1d68bd2867b129c1c9431da34a080214bc82328b20e6c93e80f50d9a02ea100c00b235e0802115c3ef045605fc18e422b975605f46f042018c5608041aa862b052e15ec6324201835e18ac100822b02fe208c6f6431d87de37820b7c00b02de0c740ef8449085e18ec41385c524fa1b3409b9419092a17e416a8ef883d73b8c23381ea863b28bc0d7833d02fa0c7219eca3b02fe0c764138dec82df002c19e4077801e002c0b78076845730240638baa840330fc3159417176901de3158a2704020ab4229832d16ae505c58381df021a07d418e807721f204a2100cb6b040218ac31a864116ae05fc485884510e2241c4548355262e11541f581bd00fa08ac617857b0fb60de43f98bcd0db60cfc14f422b82fe1f6c11542018c5618d43208b5712162114411820128b108ae7ad843d167905be005863b04660ed2007c00f045605bc5138f65065a32ba1a1c597075508ae115800f00160d0c31586350c820d84217844f28c20e840ef9351049e2dbc1d68b1c877731845eb83ad8af60de2127c361089e0f5412743a18c560d521a1d46118ca15ec1a1424fa22202ec3f2824f1f8d0d0e322863b2672113c1ea837917b108ae4ac800f8456002c1d08343144e18ac31a8641120e3d0c00780f7021a465458343a1845610ac1958caf10563e3c1d690da868746bc517433d8c760d0c241422b801608ac19e83a1144e18ec1dac82702da20cc2fc8dd8874308ac8808b4b0c5618d4320890911e22da43e68d9e867b28bc8808b6a845718ac19e822b06ab2c1c0638b3c845718ac31a864112162114115433d87420cf431b8bb50e0a0d545e143a1921621145b5822b889e209c091881d0cda19a43ea822a86f3242c422890d108e1b947be92a10fe50c56366849485670acc17642d1945e16240eb8666852f2ed44ad8c3e820b2cb42138105163909fe27884a284031f0c3dc41b3821a09fc995409582160252063c44126cd002e00580c7153505262c08644806710ec96f400b829200cc0638a2b00164ff42b993f305123e943b18b0b26b218dc07b824082930b440638b668067002c06382d102922d9c23088c711ce04343b882010065052600580c7256206cc58582d1018e18dc5b38b5b165e10ec21292de820b082c16440c780163e9408280c705a22ab40058149003e283c552860b26d62ada0a4c105062a031c55b82d1155a002c8d78aa5084a4ac486d877105a62aac3ea8aaf086e1a4204ac0950291031e0828315018e088400f86370c56190c14b82d1a502002a063c105062a031c16881b306f10dfe05d920c86f318ac31b82970c85031e005833705a2114c31b862b0c86243448588270b8a02d44238845103a1d2c3b38aa30faa031c1bc83df010a1c4c3be86e515190de654e919315250b4600585750af60dfc5764299884a4c4214bc91311922a3c7df8a9685170f7c28e41058532002c08282d105164dac2be801f0c5618ec1bc80d507421c6c14b43a1a7fa2ee21bcd3fd17290a2e16881050532007c41380f10515)) (q (ReplayFast.packedGroup 6 0x22fc46287cb0fce227c423874b02d2000475b82fd0efe068c3f58b77212212d473541b384fa207206cc1b303b2115c28d80130876108c22e88c5108e22fc4548d250222436c3b887d50e7231445fb8c4f0e363adc06c8c4683b30db422b851b002606dc0ee81b307d610ec211845d117e3d0c0ec8b4516c232dc0f541d997de2fdc7f4817b0499072e6118c4f180606bc55a8ca503d507062829284836706cc22b851b00264ac46928b8883672d1421d84570a36004c97488bf1e864a145c487e7170a066e21d92e9118621c446088a3117e227c0b08375037610141ae81750181064e49b8fd9249d0646209841906ca3aea0c7cbdb17fd06360e885dd03b10506009936b0282004a077c20b17a9026e411859d20c2026c882856f0da603ba0c4c425054a2d840c48b89104600fe8d8840b104616743af803f0eba1cd4404418983ba0d7c0c387db0c724f840f888ab116203dc2ce875f107a23ec2b786130ba105ae5888b61170a2f6c5c4414182822d120aec1df129e115493e80f525aa0c520a0c82328c205043938b1102d62d820a0cb4528c205040ae8b52829f208c0a74141a8c24bbc0a0415d83ca208c10e814f806a053a0a0c823166a1c9c0ee82a501562d8445f875f20c207ac17d8d090faa0be43aa40858736208c82f87e50109004e0098b7e81630cb415680b0824310cc15682e91f06114c99f822711a61db43b38f0b0c3a07ea009c01316d904361b084330fca03cc05d838c81bb0ac48fb40b1a656260c228810d031a064c0d980b10281004e5c6828d235e004a04ad3d30245004e040801316c22d146708b1102422d4c04a8b230dca08e406e8b89031205742cb80a50be612d443b850909161a7c124415d970a2ddc1d586fd091e3b6206ec1870fb60d3c4548940812b10cc19f80a307c60c5c182929d0ce649044b686cb01ba072c37a8597012904866708b1116c22d1421c843306da108c1af845b117e230446288c31152228c449884527c22e240908b61168a2c8c1f481890dca08e41cf8ed704da05d499e86fc82432e14051833f19c22c449f08b8906be108c3e6829d06e6056c10491930faa04840e98191033602c48fd92b305cd04862f9853d0fe9004e2278b450026048c40e93d30faa2d4c5c2842308b646748c9401380262d4c1eb818f16461b9409087d50fe64ab44a44121889e3f1c88381c11041004e5a284330846116c46088c311e221140ae876b170a1f340098b8902420af68ed8b22802718b43e692bb0fea056c36d86e516460cfc05183dd19e2004c0e8415d889e0574410428d851a2e320a0c0a306660502146c28d1f4a0a340408b3521b6118438d87d5022223144238eb716ee165c6f882d0851b3384040828d1621059e2bb9356810f1494043416582ca059c00b428d857a2d1459a82a5084a2d8400c843b1f7e226445f88c50192211c17d80f7051a0cf675b8b7685f73d0c17d42bd85de006459a80c91f7e23144238eb716ee0a3407b82bd033a17cc1a0428d8b2e0a320c7c33f031d0c963b28169045a081c1d4424d8c1a4392124d3b31e6e081c85c41218fce06741ee91dd079a0d9c12680b10241068e372824882431f9c2278433067e0f7409091dd049a0da40d1431d8be6097a18bc33f07c63baa155c3910ff64aa214fc50f0e9a1c541558706843b2c445c48b61033318e40c387db0bbe0fd408b418f849e0d841588d7c8027063c0cc821d00260a7a114c46704521bda177cb6d00322cd444c8b4485a32db45888b8d166a2c8c21d82c3884a3f3a15ecb6d16222e248b98b34856f2a2c0c38a94844b089400b416b88b622fc44f88a902d500ae01585ef0c32186c15e865884070d4c0538142834310c4101417f834205fa049c10b012501d603a856c81032a84417808083d710e41af89a701550206550802501022a8c54b8a9b151e0d3438d8825152222648c781ea84931dfc2938f7c845720cc6d9422988661d0c34e880e809710cc3a1804a83ff0fc417683ee8103209404083f918f610cc3188825101a0b7c40591ed234e48cc39882c3057202ec3e781ff05ca0d6413084eb1c4e38447fe888510a63944148828f1d2234ac02c914e83ff0e9c36a881883d7283406a8a8e81a749f406987e8826b0d3c45781348183113c41092ab07a102163f080f3018202120d8c431255e209c2e283d324fa1c3c3f280f301760214353931282df003c005816f16fa2d9c31a93e3100905669a69388829b10fc3ed86608213058458640d381ea1d5c9a9927d08aa077c3da87bd28b2107c15b92d501a503b61f58de080e310942bd8fe680cf18dc402403793ce2d8a007c00f001600dc3158ed2806f042413f8b8a801f019c01b800f00e215f44a780f72696480a038c62b001e00dc03380710afa18d431f890711ea115408f800b0c7603c441385c524fa17e43ea8f2b1b1a1af406a817524ca2cc2069d28303e901c608f800b0c7616242d180f10bf23632033c037251601c498b863b0016003c2be811f03ae092431586350c7e242c438894f211a46f428b817509862b9c03388110abe3ea40008e1b0fb64242033c00b00e200dc0b7863b001e047c8468455278e06c40a6894f0226349c00880ed03ae15f41248517098605d48de928b262e18ac31a863f12162114438890711ea22a496787d524ca173c0f5822913de) (q (ReplayFast.packedGroup 6 0x18c00981b700822ad2031c061002a0d1c030801500c6025206cc61d0366014a031c0d9002a004c030844f0286107434282b1010a0d840db813702961f2c3f380e7064a05a430c8227230a018c17580e31fdd052e00981b7090504de22781b70e8606ac40087fb026e000411485f926dd050e00a843300f6050493a814281b32c440098015067e036403041458a52149c72b83431ce1050e042844f002a18743118229198a2f7c2cb814101ba12dc0fd41418e621d0c0d58ced0349039e3e5832502d20daa06cc08506c210cc5b68b7f171a2c8c21d8461117e23144618f43108e21c4422928517120af43e587c30e960c947be82270e8615dc1c9940116ee056c30c84b5037605d41494061802a08cc03091af0029018600980d9036e0fac0a040418e86081c03085ff242617a425e804080c312d42f6861f0b6a08b403040d996da039c06c8013036e2d4c2fc816d0542004c0db80151ba6374419f83f081cf004c0738b85168a2d4c3f3819a828306dc0a58b52826f1fec3f387770349039e0e08013826e050400a82330025024e07387470125050610b8014826f18cc00a807981ce1d1c9c14015802a0514218935b00f204dc00a8145036e02140a780d317ee300c0c78b98826f01e40a2801501020504418848480f3005403c813681a7208c04280d2826f05740db8145028605e400a813701a710c407a814f0eb6034a0aec14302f2051400a808108620e6c9a991b502b905e60bc813718822edc0a28015029e318c62f8193031303dc04dc75f013505e60a28015026e06249b58178831302ac45f8f431622053c1244179974230340a78c2317b630820a2c145166905060a08bf8828b005403c8b5316da05140bc8137036e0054411839b236a49f407a92e70eb600743da8ea9028105e60bc801526d62d120bcc137002a2db497e81891621051600a8079166a2d4c5b68145026e00541f58aa102da0a8464b8c9916c207ac1848b44828b2db409b83eb196e3ec400a8145029705b41508db2828b4dac16141439046005209bd461002904d62888f18812718cc9c1404f88fa253a00cc34911190056670804f002a4f0c00c40518b22052c04980de802b2cd4588804f003200540a181450892209c40e87d51fba1d2c21881371f460144404817916c22d14591817b026905e61a48252828b006411f8019002a013c224882708623f7409b881d0eca20249738748828708fc0404015809e10c41b0801907a6209c95b8077016a080419b93ad120635e400a800927b5048e319817107aa080c0bc9400803300645b6404f80324a6c5b64019971a2cd400c86330286048c0278145033f043c13e4145836e115408b401980322dfa0a1cdd7024502fe31981df0a2618941b08431089a043c0f981a70b2215b4826819f126602fc7fb81c3204a051486483528247048c00c8142828f082c5c8414383b22dfa091c04f0032048c0a18b7f002e08720a1cb7f0c664bbc0db84571f621c9c288859107d611640a18cb71ac622fc2a582351bfa0aec45a8147174e0d7c5d74147a5de1c9c0db8459117e3d0c7d8928504da115c1f581cb186d048e02780190246051c00b8b7e828f1c9c58893231711048e00c804f16fe06dc22b814302460d4c88441438a2218cc0a3810b83c209f408580de82471644319844f270644740a1872f0406048c0d292d5100633b47e4414783822c420a1c591216e415c319844f2706050c0a3911d040608bc14782792371071e11a91c90aa1068e31983d706c205e4a00920d040605c20bcc43108a61f44126411783be144408781f30b221894368904c809f068c22b801303b2013a083c1070e5e1d040e382070f9e0ea2083c633280248dc13987d10eda08c2027c11708ae004c393817904d9005e21886330a22164413e81e1020e042c06f801721e2152c88e804d0e5e013c1928207103220843fd939a85872b8456981eb15b50a3607b827d8c6614442c890b720ae07848b584bf01be153c88e822d040e16d4676862484db10ec3198b4516c20a94288859103c2116445f88c505f6211c07b90b7213a415c3a58b77097e1b8c06f938b0efd05e608b843b08ae004c319928d117e227c3e5874b0fce2a845a2819d054a414c06080f706d20d9c2c8817920ae12fc06f424d8f9e09340b98fc7221e095405d41178e4e045c21d8459117e3d0c124411788ae004c0ec8116849b18cc13e910f01e5076608881d8822f115c0098aa108761c9c22c88bf113e3d0c22781e508ae2e245a2863925820a9408b80f70b2205d485b874b05fa08dc126840d07a20f1c3ea83dd05a10936288844f0c66274c13e80c108360da49d14249a2a22d82101c72f0e8203ca0bcc591223a05e20f8c74104e507663b886c082cf15dc2954007800e059a0e0c43b16a607045c440198032068e6708b1081b3069c5884019971a115c28d8013003210ec06c90db0ee21f540d18bf703b2300c1698bfb0dc61c9c6c341d9a6460fd42ef41a381b21dc400c843b03ca1c6c94688c5108e0874169833c81b32cd400c843b08ae146c009871b251a23144238b6105de3adc04780c916ee03dc2cb8203028d00665c6843b08ae146c009801921b606f495887d508c222fc7a1928518060b0c5f4401981b2115c28d801308ae0bbc393839708762cd400c8b4516a64a349918b89054a) (ReplayFast.packedGroup 6 0x22fc7df8b308143007c0508193148a38c42c0869681430414583864513ce244c0508b9a828729e453a85810c5229c41339220827718dc9a085871e8622fc483813b1f7e467c600413ba33e3182082ca3d017228d200ec4e7003e0d5c0828143088205e400e8b870276161c9ef417982f2050a09dc63b0275050e082863b09ce007c1ab8e31028638bc50d81938b0e2c4a0bcc4410c76139c00f810506ae18a409dce312442099c2ff401d820a18ec00e8e2e80f32ce4013c0792786009c00881791602021409d8b4282f3053c013c02702f22cf20bfc10d220d05e65a18b4102d34fec964413b96822f6c59d4117830e0532013c011160201e4013863727ce190448988c908c22cf205fc4a90dc63adc3c187130e9603749df90ef0fc607ea013cb47002e0b0431b801f017e296c52684bb004e297a05fc9e7167901e659c80790e0a004403c8193154e18dc56a811700162b3c05f8ad0822f08fc03c40bfa522241c7a18c3312b22b2a03cc011017e045c59e8079001605bc5688aa7159e10ec31582cf030e0214565411780f2002c08b816f15a22b5456780d38c6a4c7a03cc63300f22cf40698a9082631094089c62920b1034e5808b27084a4c8c00b8b42817f004405f80d3003e09fa069c0d310461d7c83085cb02623a22069c11702de2a9c5088abd05322b3a05fc11306b2004405f81d7003e18eca2f813b022e05bc0698a108277086c13082b90a361d1c2fc8e811c0a1a4c109888312521c94380870304e6093c74186cf035e204409cc8291cc9044e05f863b003e120a05fc011017e18ec1ab85c3090502fe273800b06ae32bc31980bf1c5e044c60b8ba30c6e09042888e3101ee47e2089c00b0b0e160452d8a3714ba18dc1c040bf801618ec00ec1431c610046089801d00222ce49e18b3c806318a45a04011803a044c8d280110062440460240318062440408b4031a202067c05f4011822600445648031001e301a018c23f0061045e566800f1825044e670813b0272045c00e81d7234a2d2c15f8f59129e03dc089413b8272045c00e804f1695044e5aa8b4902262c6209cc117152605bc08b801d047e2d2a08bc45524fe05a49e1817f003a05a48d291b508aa077c0d4811714f204e40d8813a8273139c31a81df0c7a15ec09c868b14e504ee8da84e7022e29ac3ed931714ea16c431a8455120e242c47a8845129e173407b81db02ea04ec1f1819b148d04ee09d835902f1045e8da84e70c6a11540ef8b6f16d2161c7f08907121621144a780f703b6045c0d8c6850dc1045e47a8455262e2d5c3ed811724ca2c740ba83e30277086423c813b0f8602748f88f48833708e421e8907113e22a499841178fb6045a0bfc169009e05fa089c6e5022505fe0b4801d234a46d42738a2716de2da40bf8f5916ad05fe31a85871fc2241c47a87db06de3da20b4cce1002300c4008817e82271f6c08b8940802306c44a7811308aa423400f842903be349c391801123b2209c2e2816903920e4a0c9c23f02dd05fe0bf80308287162c2ff4031803a00c400f814302de2a5a018d1a50061063e31d848282f329ac57c8a46822f22a444f89e312f209aa00ecce10039043e9be8b50817f18cc218845503be043c2c890b7022e05a475a8f7f017d056e13d878082a318cc0a8823c803b0074510801d234a034e4f38b46803b034c00e8a2281a700744f391a516a9007600e80d302b605ae22b801f09ce057631a93df1009056e22b8439026e18d48da84e68297077c85583c2826f4f7c7f28425143d034e00e80d3026e007c0a1816f141904de22b80318c76077c1ab84550c0a120c00586330a2214e200ec031003e0a5c09b81df0c661d1c7bf8511081203743e787d102d224cc064801d259e07d40d680f725e615cc43241478b0e15f4579414383be18cc09ecf7f0a2224cc84640318062469409bc28927f900c69db80310c522e1c59886df015500c69db843113ce2cdc22a843908ae077c21282a501563f9445f88c70c1a183c31a88e7116a139c322835d129e15cc2c1841f00622de205cc0b90c89049647392c880c3077c22a80f524fa253c030908c82070d7c21e812481cf4f847ed87b88177416c0e34095881a040a031c00d001206d2030c3191e710106a048d48802b2e640a38ba6802700540498ce1002608cc00a401380c2018c0208013036e005419682ad0866114c13781af156a02ec64f83ef25a64bac3564041802606dc031804107de394404a8b10817706bc34a4095802606dc031804107de38a403080150866025472480bb16fe039c16e813d0722390c3fe852320d638fa073cd63055614a49b140bb836e12bc6f0817b16c102560318061002606dc00a87310ff60b7c04a80e70721010600a8061026e01049e9833f043610cc406880924ee4a1c30e87cf26a2207c40e86cd0039010600a806100c604dc3988041017600d40b541379622018c00a833f00c2086c21981430ff634bc3e787d1250e0ba420e904f0296119c09b414b84a224620a1c013036e018c00a833f00c2086c0209185095e4e045b04137802a0cfc030821b002606dc14d80a72451010600a833f00c2086c0318013036e10cc3988743012a01040d784af040e0ea41c986a108260d8c10a846727760a6a020c013036e4bdc00a8731002606dc02040e7895e378204ac175002a))))) (q (q (q (ReplayFast.packedGroup 6 0x9c2208635059e48843208175030e03dc48389091226227c47a88e5119205c415280ab16ae2da41eb85b1010a113c9d68b6f220e08dc3ea82fd0b921d2c25493bd0ade15c45b385970a1a1c6c0b38b6482e30db4003800f003a18d4320890711ea227c0138441244203dc167818702ea04940ee8b2b16622cb41eb85b1089e4eb4883823720b21f541fb83fb0b920bf447584a90e960962083c12506da001c0078635004e041c0b886290352257c5164171820e05363148b30820f0db40038027001e049431a864127d6244c4648a1f0156289a04fc6e515f900ee5ab807b16d5001e01d8fa5000e2bfa01dc637000e2cc48cf8913119200ec2308b2c800f4dac7d28007027600ec5838fa51626027c7698b0e813f041c0824007a6d618dc00e8007087604c45c3928d118e239c9488b7b020e068c5c1807b16b9001e01d800716d100ee00e88271f16053401d40078c6e00743148007023e00ec1f18f4116de1904483890d11ea211c0b88b6b17b6027c5ab4171823e041c5b380f101aa1c6c75b8d6b0be62d92003c6290c6e00743208907121a23d442381711f162dbc0038b6b17b62d5c0d183d7013e2d9c16b8b1c800f00747c5897d0c6e18a4320890911ca0bcc160810716ae2d9c21f9221059e03dc0ba8181000e0c745b240078e36001a0b8c03b1e82289a04fc36102e2027c8254125a786007201dc12500764a0400e8193039e063c71841939c52063e0a7835a831b1914320858700cd049600e803b086206347d29281024a139a0c6c36107ae05949b0406384c64e1c5cb403b803a018c1f08199144e007403183e1031e06640d4819307ae2d5c21f922101ee00ec08380f0807700ec0f3818d1a1906660c9843b0c6e04dc31b89e7100a4f8c9db8066832700740c7806307c23e941c38fa5118e239c322814f020e15cc1ad80f125da286a0c7c0631f4a00741f084e707ae049201bc0371449049631a819f024a06a432089071e8630cc5ab412583321184463812516b906363d3835a82cb0d848dd818902c9018e00e8fa5031e4dac8ec835b08a610c43b890db00c60734190832321821b5420c82b5277e0dfa031c45303a206347da806325ce06c43b7418fa6d600741b091bb086206240b282710f9e47641b0801d237606240b292b508960d6c65782ed1ab209543f2910a8313078c15941418c524b242d890ea81a71e9c3cf8808803b0074069836d235e005a069c36d002e007415680d31eca1874311877121b6050438887e503f5045e0008de50b8e398a069c0a1003a075c08b80d3016e3bbc4838f431516048e6198a9481a7007431d836d002e114c99f801f0bf218cc660853a814300741b6801702de10bc156863b13761d1c08384170bf20484660832903fe391200ec01d06da4dac00b409f82ea27a200ec0a1024606ec0da816f0016007408b836d002e18ec2fc8cc11516034c1ea809e81a70d84218830b05da0c0c9d68ee10fa206ca050c1230016063a04fc63502de027c5618ac701a62b1204fc09f08c21094463905911ce18a40c9409f82de2b8c55c8ae9252215ec38d8488803b06ec091811702de00740c4809f014106265588aad01a62ada050c189087610fc56e401d82de002c050801d27822bd20ddc82706da3e8c00b412386da005c0ec8122835b19a433581f082470db400b8fa30c76071c1b6801708a614443b890db037610c431981070246443c2fc89b725ce330420f81ad060e4ef20ddc36d002e436c3b8863b038e114c1ad842908de072428881bb0b1617e42b6856919820c1c3698494839318ec41a41c786da005c3b8863b090638c40e0c38f0bfd06ee84e8313071d06d60b7800b153d06ce21889fa828f08840a38a16836310641b28173063d0536214828a828b0cb4156842f2455045e1b68fa5002d027e301862b022e2b7a03dcc33030e3d0c4838eef0c06053200bc00f0b86027c00780170b8609fa00bc011001e005c0d88a8b0c7610bc2e185f9036a120c6608361089e0b8416d807b0d0a35ac16a92a71d0210240a28a9a8363003c03c8011036211040639285269a06a200bc011001e06cc0da801706a6170c31d85f907aa39120dac5c3035e18ec2fc8de702fa0ada0d9c011001e06c631a819f82760e2c320419382de2bdc9488aee831318d432082cf1226061c4648add1f7e2b0200bc5c3031d003e00b817903124f0c28d800e8313005c9e1801702f208fc0cd4179802e4f0c00b823f0015005e0c984e7002e00440bc8189161e18ac04d80f723fd003e0078a9e8313064c03c801700222ed4220863709ce16ac4838f43031207ba0bcc19302f22df20cdc16f15e1064e0a7801682f34edc00b414385e23f9209dc629161902fe0b78afa814305bc5594065886211ec03240178142005c5b593c1170500760b78ae4802f028400e8017017d019e3148b86802f005c9f18066817f2dbc050801d002e01e400581a9088218dc5b38b690af64a440fe8ef1121a03dc0ba88e3108e0c745b286e31d6e123c38d84d9017e2cb2050c011161e004400e80a11626005c082c461118e239c322857b161502860088b06803b004403c801d09ce007c1ab80a10276041453d85f31c6104169f18637020a05e209dc4410c6e007c0c9813b026e050a0c9c637003e04149ef81798dd6289a082c6372682167c7a186290352) (ReplayFast.packedGroup 6 0x2dbc2c3806316ce0354900929080c7009c00d8b070c6e013c5138b6f0b0e001c31985110136018c59e92052681018e31990db0ee21f54031858b071e32f401d90d51eba473a031cb650dc6191448588450fe5013e00d8027160e18dc02a80f702222cf422081ef1e86241c8cf8b68807f07740c3804e804f015407b801b00e2009c01f8637087607bc7a188bf1f7e287c597862b0ee900fe07880631435009e02a80f7004e18dc21d81ef1e8622fc088807e804f01c402a801b15fe017406081111602009c7778823007e2c3a038c05501ee001c0388637087607bc7a188bf011101c600d807100aa02549b58f4b26f1025600d8071012a286a038c0ab00e101fe974800700fe2ca2055c63700aa03dc21d81ef1e8622fc0038089a5d20d42038c0550036001c57f8b03018201c4306860f0c6a2c3c9b88111160a07ac580407180362bfc0388b010156231c473808880e3169419d876100e1030600d800716062bfc02a80c10c1a183c31a8b0f02222c0408381eb160a06741a040c1803602369fd8089a33e2c32038c73b10461eb202ac071003618ec02a81b7000e289c5a58b2d160e18dc04480f116ce18ac2be807301aa35a43218b3d1aaa35dc484890d01f222544728863108e02343d3879b0f22165419081e704ea110a046ca2716ce03546bb8d69084e25f45b785ad0e360b3410784c3025e03946b787850f020b2c29682a7005a02343fd86b31a62213c6b987c90a6d0226044801b00e22c1c0038b4b00aa289c5b781a90b0e18dc3ec8643167a242c3b890db108a42dc3ea858b16ca1b8c3f680bb8f9a2da204dcb2d16960d6c58e80bb1eed01c600d8055000e026c078807100c6033c0608637084a4dec988936b167d033e14480cf084a4f8c7f340cf800e03065949369165d018e5858aff00c615f46bb8d611ad2182c3d38b128137001c038809b0112030431b84251f7e4dec46388e7011219144ec8573168e1dc485b40c1966e2ca42c38423029a3f9a04dc0710036022404ac9e7162501c600d8055143618dc21d813680bb18ac5854055813601c45b480c1012a01c40d4805d003606dc0038b0703ba18dc3208909112a2d2c5968b6f16ce2cf4213871b0af604cc152844105923bc40fe80cf02060824105817516ca097c052859716d635240c1805481830254038801b03522c1c5b486370c822424478890711ea227c0038b4b165a2cf41528441059e05d42c8851104fa15ac5b5803b216e12a42d887cd0b7a4b7424687d5026a03043a08369045d02560388b6900e206a400d8b070c6e19044858845000e2d2c86d87d5232501c604d807080ff02ac03c407180fe02549f180f5000e2d545a780711651025603f801b025a03ca03fc09b00fe006c0828b1280ff022400d8b0d16264fec0a492c916124274587405d813602549f1801b01be2c1c31b8641121a211c4848895120e07740038b6716962cb44be8b6916de109c38d857b02562cf4152844102660a7c03f82c9059e4884067874b0e9e01740818b650be6165c5b5856d0b62060c28688eb0fee0832081c71b11e22394081412b81be001c04a93e30c6e2d9c5968085163a19040de81310be600ea081c167091e184430a81770b79037e04d809527c6041c31b843b0c82244c46492e90205025609581a900362c1c31b8641120e23d444f863b165a2da431981d9167a0a9422082cf0b2242dc82b827d02ea1d2c2548b6b0bee00ec17e85b109be12e422782370b923fdc06f87d5012a274a098cb4b16d21f34485884525ae2d92095c103025604b621d81dd01ea181c301862916624a3445f88c1118e3d0c44f88f511ce3cf432281750ae6076485b905704fa00c43a584a917060a940f58d0105fa4b745ae835d046e1f5422783d082570224083c01b161a2c4c9fd92c902922c3c2f98b088207006c07940f588464162079c00716a22ca40988b02819711d430b8476809f10f41af86350fb6040c1d186131f3100de87492ba8037006c01b804f16d100de7d2801b19c2253c07b8a2d16624fec5a084a50e9603d441189d9170d006e00d819719c24a5401b8fa5000e2d2c3e68a27165a253c07b862903be46945b783570b0e1914901878b1212032406a88f116ce18cc28890d5029616bc2da85bd02ae12342c5855f0aa22d9496794451dd900de670894f01ee3e9406593fb006e46944ec8b36806f3e940088ce10036253c07b80cb27f6065c8d28037068217cc32289d90b062de201bc4611182467c4ec80370c1a183c5a3835f086e3402065c007143e288421c80ab117e227c829874b259e062c385401b820e006c0278b2c8037013c7d28011084e041c079862919c2139c4be8b3d25920a94484890d121622544788863108e21143e692bb024a05040af816316ae12340ca81f501ee46945b783570b0e0b34993812d02562d9c6cc80c9019618cc28885251fee154446c855d00361fec90d8ef2824b1f343dc410799c2115c0b484e681e73384079804f144d03ce6708169145d02e60a785f6810b1c6c2bd84890c79009e48988c901562c1a003c36d000e003c31a8011004e0214092813b160e10e40a1408586da001c0078635004e00742208125010a18a40d493e3166202e40d6807b015615cc5ae88bf07ae3d0c0f781ed01ee05d48b5844f01e6441a042c36d000e003c00e8107024a)) (q (ReplayFast.packedGroup 6 0x642e588231545027e21193df02ba075c00c9059141d026e011809b0016139c04f8c59160e3bbc4858845017e4dac5b4803b16de1f348ed87711f1a2c72005c00b003e006204fc09b0046316404f409b8046032c05a80230136139c0d48b071dde241c4858f43108a02fc9b580d11efe1f0c54b803b16de476c58e832907ba0302065c01f017f006454b40b5804606a404fcb07144e4fac59e4023a502008a032c00716a901867bd80008047038c030802300f20044382823f00ca005c07980e51552167c50940658046004403c823f00aa007c11d8627007e209c224881d1fba1dac065842d07c2019424a82d5016901560038019157e2b645548ccb1425008e4138449019610b41b6802300c2038c382805503ae006411f80e70c5602fa02ac23f013e015454d8a8b152228346658a8e813f006402ac635104e1c14224903701ea08ec7ee8627103a1d2c3ea8641121a242c423884500aa0a2407e859f013e1e0a07ec0fd0fe501565168055143903f63728b1681eb2e045198b470ce22c4a030c23f0189008e2e2823f24fa01dc36691d9004642344a7806107722f1400f888702521c34a0c40e3847e01da05fc00b017e038c51787d915a1025604a8246816350848068345082a02c2071c00b15650366a2c873d0f6a14043f440d7865e24d205dc63326f2144408540b782c22da2049c1d900ed021e31a919f0c521f348748d9e80f7003c13f4077801e002c0628a9f00ee003c072807b018a3bbc4838f43024501de007800b018a2a7c00780c51536024c062800f010e0394777890d108e209c2168077016e15ec2008a8c816f03145514087818a021c051c00f152d021e007800b018a021c54f4093801e002c13f4087801e00740628a9300f610ec062800f0846117c46380b70cdd01ee670800f018a2a2a02ec01700222aa2022c44f07ae05fa01bc43925fd009e40885e8803718dc7a3400f8032085c00c82330036003c6708b070c6e2dbc00c91af167a11040498b670c5615ec94881fd120e242c07b8f43108a07b40ba802716d60c745b286e301761fd2013c4410c6e00640498b672522241c7a181ed1216211448488f10c5615ec0fe80ff01fa25f40db811f0306038c5b48b1d006e02ac19f80a302c62d9404385971a71006e0078ce1160e2dbc31b802716ce4a444838f431696006406b807901b200ec22083d7089e07b40ba8106801f006c6708b13001e006407a862b01262e0200dc00f003603d401393e28037006c00c8ce10126017200dc00f0206006c2bd8ce11602503401c401b8206006400d80931615006e0078423236a3d640138b7d008a4bfa007c01b087604345aa801901262e043158105001e01ec1678b6302ea0f5c2278107820e441a086c01b0c6e4c7c00c8093169e0414007807b16b60d841eb844f27c626240ba83cb020f06ac06e810c8037006400d8b131606040c00786350032024c98f8b0a820b035c00c40e38176476a06bc32d08a6038c99f812101ae1d0c0c89320820746bc00c40f987ae059205fc00b017d03ce0a3808081cf002c0cd402b8b2600aa071c0e3028902de05b808081cb031405b40d98b8605e2065c41101b102860db80a0802f0db400b400f86da003a062c1b702dd03062298480805300a437440b18866148204ac4190cf101ce277830e804f024c00c401b8162004200cc01b00322cc200dc0730036006404a80c1166e009c21686370c5219044858845143e209c3e687d923b62c9c9eb8b148183006400d80950c52001c5f98a4f0fb201e49408026812b006459b801900360254013844923b2008c41383db07ca0cdc5959393162a2c9c06082390dca2ccc76d80e51db902560138007085a11248ec8023104e0f6c1f283371d124e4c7bc8bc7039e235200dc01b15fe00660398027003210b49408449104e032a042c8271fad00de3148635006d01ce3828026807f288c5818073169d0066013842d1e3e009c2168019000e00fc31b844923b24adc4138023047608fc2e283e522fe3de49c986270e96021404a80e7164a2d8c0628b4681cf1c6c2bd815a812b039c04a8b8081cf31245f180e7183902563e68b5b012a2c7a042c63701e62c640428b5481e701e46138bd101cf08e41db40e58be61bf204ac095114e476a01fc019004e006c003844923b24adc413823f103a0f948bf87d5160600fc58687cd0fe2251c4238b1305ae2bf201fcbad171e2efc5de872117390066013842d1e3e009c01f862b000e006431b80e501ce2e2c04286771641039e0738b8701824b145b140e78c6e18ac2bd80850c7a241c45493e123b20f6c1f28b1a81cb2d5431b862b010a19dc58c4019804e10b401f801b000e2c0c587801b161a009c00d8b130c6a18ac2bd80850c7a242c422812515fa006458240df84161b947638fed1e0100fe07280df004e4b140738b5d170600fc1428b4081cf11248ec882700460f948bf939301ce03042d3909681cf08fc5ad40e5804e006c11f8b0a81bf009c003823f169d033e3e685b302be4a62060c7cd01cd00de01b8fe081571f34755409b8c6a18dc5da4095884e082c8ae408986e60ff4946407f8c564162031c28724a501563e691da809f279c5d44027804e015400d8b07009e018c513807126d62d9c3388b3c80e3163c8184063804e013c513801b160e18dc596805501ee) (ReplayFast.packedGroup 6 0x102c593880d101601c438486a3143e41843a4828d011d001603c8339007603fc03c8339010a0014236801a800b015c002802f066e0cac05c807f010a02f41058ec5088a11d405c807f04161fec76387cd00510216002810080af0cdc19583390e26038c2168084800b0cdc19c846f000a024a017c339066e0cac222802f08de11ac917800500fe021c63e941923921a9c96882b500ad021e3898102805f0ce41958101020a001423680f900ee47248b880871fda00bc060918b016900be8e49171010e1c6c01780bf01961f3406f4087810e02c438d802f01110416195810122e2472419c833701f2040e071842d005d03e6080832b239203e47824101885211148eb40ff869600941a48331007603ba07ec58d0c5e14c493940e7a6ea0c32071d1d101c602e438d80e681f339242378e34800f001c1504081800e0202002c007000903d600392ee81e7001c53640ef800e2982073c007151103960038a7681c7001c54040dd800e2d82067c007185103360038c4a8197001c63640c9800e2e22063c007162103160038a428183001c5f840bf800e30d205ec00714cd02ee0038aa08173001c52a40b7800e2ff205ac00717fd02c60038bc88157001c59a40a7800e2db2051c00716ed0286003899a813f001c5bf409b800e2d4a04ac0071709024e0038a30811b001c5914089800e2f92043c00717d501fe0038a4a80f7001c60f4079800e2d1203bc007171901c60bd843b01f6096a035c269094101860308e8480cf02547e840659a5606e46e3405f88a6207202ec06f098101560b6822a8027001c0094051a11a013e3ed8f6a8097001c1728012808301040258f2509a63c42025c4d727e100560038014808b108c031403f86b638e201dc00727d900ce10580888063001c0354029800e2a12011c00700d6290c5ed8a6c803b001c00e401f8c724dea00ec0ef17ed006e00387d68033155c40c4017906202c41f084ec802302ec007c1df027e01c40fc815080170d5c6d840078016001c00b863b10463a2410f80b88017005c005800f06120042007c019001e005c01180bd00f5006600c936b002d00660058079002e208c00c8e0d018a015200cc0170016208c1e480d126d6189c01f8078802f005c00c800725160064003801d0052005c229933f0036008c00781d7003e0ab45b180330076114c99f90db0ee20454018403b800e075c01d81011ddd00ce48988c9120e3d0c6198461177100a600c8007003a00cc007802880771d1c20b40338032005c003928b0032005c0038453267e007400d8023003a003c003801f00762c1a018c2ad085e0c9c7d786d51d46188c24a401b885e0f5c0c480f906c235ec8dd82248033005c0498019001600c400d80648063002c5aa80190053279c0b5401b8016279c51140198016008c5a5401780160064007801700222c0c00d8019001e005c31b800b021d006600d800b002200640508029009e28e2014c6370036002c03c92590032006c31b800b014220143148a648033002c014805d0032075c31a801b00220232014c00b00f2006c0198029006100ce31b800700322afc4af8a128053002c03c80330c6e4f7c014818c80671d1c00f800b00f2006c21c80330096005c9f582cf02ea2a1c06e804480974fac53440339efe1d1c0eb800b0fb2288c0d687cf1312061c51280dd034900c60058031020201e423f8a7e8063002c008807900aa075c769801b801601e400880230036003c03b8017174a2b5c2208031018e48841468c2c8063002c0118629185500a643a89d08037002c03c801100462dbc5838a2703521f62005c00b19c2006c0db800b06da008c31d816d005202dc0b0883313ce46945c340299b6636ec98283ea8037002c670800b06da008c014801b09ce075c00c816d034e0fac7288db3104620cc2c38aa28037002c8d2863500364b240c68a2c80374fec00d4029a7fa006e005801b0046289c2c391a516dd006e011801b03ae02fa00dc00b234a008c3228a27017e2434431800b00363dfc31985c303be14442048933019245ba00dc0230c8a2424513890b108a243443188f103522da45b7897d16ce1f3405580cf23b6253c07b92710f160334014400b8062002c019801b0276118440286c31619006e21180c50c6e349421d801b1fca03dc314827d170500ce0058023016e06dc31d836d02da03140188dbb0bfe16842fc8db307d61f2c02f83f1014e32543198b690f9a144484080510eca1dac6e18ff3024e07da018c00b0096008c018803309ce075c31d8023036e03141b6807f0e2e019a03fd2b10ee207043fc406786da06dc0b68357021236c2019c087161900c621180230c6e3494403843b0066139c45f88c71fca3d0c473862927be27445ae818d073200c2025c63b0046002c0db836d016e05b46e38dbb104617fc0628a2716de161c2c58db88017002c007804b00ce2a2c2118637100e006c46380f711ce467c03b800f04fa2bd2033c00b001e012c2118a8b08764bfc3148a9c8097008c051800a806f3f2402581731f19002e011809b0846019c00584e7013e01fc9f1803725fe4dac21d8b0080ff279c2118b1300fe2e0204fc02300ce002c273809b08464f7c97f843b1435019e04d842300ce007c00c8a8b02262a72033c09b013e18cc211802309ce279c05a83c900ce4bfc21d8b12816b))) (q (q (ReplayFast.packedGroup 6 0x16f2028c03b014e024c018809b0eb2002c02880c880ab0154009803b014e02d44a780f708c222fc461889f108a037c03c843920a61d2c06a92ce81bf3e9405ac0930076029c0638fbf117e230c44f8845016a01e406dd0db01ab1f548c98094816b00ec053843b016a0374212801f01f6035482940b5816a026c05f803b01b6029c05a809b27aa1d6206dc397000a1dcc01d80130126029c05a809b0eb222fc454835f086e109415c807906ae0a9406c80c701be45e467783eb06de46a406d8ca081bf00ec053809b0eb222fc454839719e60fac1b7803b014e46a465180db832e032206cc1dd26f6183445a403b80261c1401d809281ab1d2c3e580c88187398c72a80ab1ce502c6372865a8033209400c40a581020dec03b40999ce6034c72a408ba5ce1bfa042c6b7140e022a03dc42305c5019e2c9888a806700cc73f403f9cae032c73840339cca02ac72b40038006073c8d3400381aa3d6406a83d7013603541ed80a700f6029404981cf01aa0f5c1ed801d018e10ec97488bf1e860214273801f258201e407b80d507ae0f6c03d80a50ee2073c04280930006027c019802f08663304033882a800718cc06a83d707b601ec052808d013202543e6800307623dfc01f40038c66144490580031fea1aa406d9186800718cc0018ff30161021625a80c280f7023406a81cf010a39fc71886fd0f1e01ea06ac0d5016a0fa206ac013012600143b9803a8117130c045400f89b6003a069c4d5001d03462bc800e819f161400740cd89a6003a065c4d1001d0316267800e817b133400740b98996003a05bc4c9001d02ae263800e81471314007409189ae003a042c6e7001d020e371800e80f7208c4de403589fa00d2038c071016901b60d080b480c7012c2734059804a139a02bc04b06b1011e041800e802b074c00a40418082142c00740398aee003a01ac29522b500b6007806d1cc100a635290108047123c00740218a2216343b890db048615b408c92888037163407e90f101ce4a3a00cc9dd0101005e7998f310fd63cd200ac0850101003e05188250146003c0128b64801f028c00a8b091ca2003c82f844f05021f540d08421169a33ec461884523262dca007c0a323da469c1628015161218c45ac800f153205ec6f685fb07060064843401581462094051863108e2028c318865719c200bc00a80f1003635da00ac58d0145003e2f88b7317b62dd2003c0dd047201e2002c0070176003c03b8029005a001400b8014803b026c21180a6802b003c018809b00ee003c014802d000a023400a832f00f2029c06e80390faa0e1200ac02900ee003c0168031023e001439e801d05d6081400a89fd22b20fa47728edf0a5201ea00ec73d08664fe400e811d05d2095c157837d07d232fa00ec433008e208c0aa401587d23622002c005023e00d2002c08d006200141f48020800b00c4011811f01e220c42168339000a3de46ae8015003a357a00ac46923be024400a401d84720074067402d805a01da014c077005200b6007811f1046034438b402980ee208c8d8840b001e047c3af8261000e00c401680f10042008c6b8803505220a0c14782771ada35746858d5f0d66016401484d709aa35a46b58d652472034a016c8232362102c83080eb01b100a601690752879008e08f80288043047c07880291ac5003e0098092800f01dc0108013000e469406240078046008403b8031000e026c06e8077014e004c01780c7001e06dc01880f1006a018c6b18c8b190e0f9c19a8056800f029c018809b006202ac19780f525d22304451882328b21f0c06e8007053902ae0db8f7480af07ac03c403581e23584014c0b9015602da011c70500ed008603b87050026032c066807702f606dc9b5802100460392010c39b03ca00c407681af178241848d8875f006a178c20593bf0041008e0f280ef0046015c05e4023829e00a401184e6819b032c0db80f3006231ea065c82300ed014645f88a900a1030637287ee8067026c05f80a7011a109c0608897112a229446080328183029c046820b084e035416383ff25d223044519199017f1f3404a40ab8126018e06a809e80370ae45b880b91451004624f92471e99002e05a91b50156026c05d809f002205b4003801b034e029c06e842300c60ddc005401b815608fc04f400b8036047c7d2800a8173035401740aba34a01540d3894f017246d400d811b01ba02d41f58cb7014e4c5c03b80790afe02ac2af8e42817300ec00d4055816a026a00dc055104e006a02ac0b5002646d40d383eb00a9006e05a9279003502d60098031012501ee03d8af9019902c63a082648157108c3ac8cb31c2a392c45f82f722f100e624b92170071023e6fb8d530372376a044c6190ca5021e89f8674810b36ec69081b91bcd01fe30d865280e318c4911405f880a0fd46358300805f02ac01280ab104a2cb4230802f15fe49f43ea88c3108a115405581a11652464c598402f815620940178a8f0156017c2f8923a80bf2ccc02f8a1f231e02aa02fc63900e2017c92c8b2c80e33e8c593402f805e2cb402fc025015500be02f802f1665017e21d80ab27124c8c43c83f5084222b48bd8281165500be0558825005d015e0bd875921ca22fc3069348805f3fac595817b005e1f54055863112861ac43e19223165100be7f58b2b015618c440c881d00be) (ReplayFast.packedGroup 6 0x12c846800301ea017403790e7001602748588021007200b2010c0d9017602fc0758ff7020a0084821402d8006073c02b400b80de03640258003039e03d4057803d01be00e402b40039f46012c01680a7211a009407a800b0222139c02880c70006156c09c803300ce00fa001c111001642340168051018e000c0ea80d123ce4ea403793be80a3029c07a80d9016a01f4051402d81ea002c08880c301c601e49d38051103226f487e92e7005901462ad8096806713f436380510df100b680880d90059002e088803300160f7472240338016009427380a901ea030c0538ea70156022c1e780328157031c40c855b0271002e054800b0156156c1e78818815702a40058049012f02ac016404981ea02f2005c0a901ea025c024800b017b024c0308818812f025c054893d0195028e02a86fd2752002c02e86cf0145026604c86c9008902ae064807c80af02fc721405580aa01cc01d403f9d4e00ca006c00d007d015602a80568137037427381c5022d021e0348511014e153c00d80e106e2410a024c0f100f9003604d80bd0122399a004c0a70092150c8d580ab001a0024043403f9cc600fc73940e99a82024478b40cb9cfa3a4406580911cc2070c695404d99be013203ac51100ea03e205bc0a700f102ae29a92468147441403c409b9a4602e468e4077814601dc04d80bd1aa5028e7968f1d018a353204dc0b900ed015602a80a3019a3472026c0b51fa60134299914b0c4a19b404d815301ba16e204fc0c90101026e02693f6811f03241e04015819225347e980148113174c0824049813e041402490bf0cda19a436e85b880ff02fc078407d89ea3a9a03bcf230122351a039c6c90131018636280988083354479880d31e2900d67378035015603146a040359aa602dc78b4027816201ca00ec07d01d202440474013802602fc0734013a48e00740098099006a1b240844013a48e01dc013855d0025009e00e87fb00ee012c01c924700c2022403f8041021a0f3c2f180270ad90186923809b00c239fc0698d2080c301dc2aa8cc1020e1fec037928900c101de9238032803b491c3cb801d020500d604c86c9245a02fc089803500ed044e05f8e44821b043479487eb1e49044606e80e4821f1b240028098821b3c9c79780cb1e25042e04c80930621042672b8e65014639c2003c2d9000d01de03b8006820f5144003404f809e001a00ec01d000d019e033800680430084003401b8036001a02cc059000d041686b800681130224003407f80fe001a015c02b000d040e8d08006820313ac00340ff89ee001a07ec281000d03e6121800681ef092c00340f5905e001a079d255000d03c64ee800681df45d400340eda82a001a075d28f000d039e8f6800681cb469c00340e3a0aa001a012c025000d037e7d5800681bb17c400340db8bde001a06cc5f5000d035e412800681ab20b400340d18b26001a064c58d000d031e32c80068187195400340c18ca2001a05fc64f000d02ee3258006816b192400340b18c62001a053c62f000d02866a7800680330064003409fa4e6001a03cc657000d00e603c80391455026e27480068133014437a4039807201e4519409587ba000a049c0510dfd01b622a806c800b1664002400f8b76003a002c77328c20012046c0510f1901e606780d117010146028800680af015c72a40779a4213ac05b8e6480bf45042fd40579a3e02dc73140559a3602f472940518d361a744128eb0809f002c3278032807700ec0278d1b0196348a027c0911cb2033404c40459a56398405b8e6e807f031468f403b8132347a01bcf3101223caa018cf151e5603346a8402f9cfa0334695401f9cc23a440658e7c803b3a243268013807e39fa005c0c3001639640518e668017032c05c8e52800f004c01d80930062007404d8055005e029c00380dd089e002c063843b006e01e407d8433003e116406488bf11821f9c3e58feb1e86227c45188f10e96208c0f781e900be0bfc180876b0c0218240ba82370546025420383d1079a1f3405d836906e60f743508209011a015c10880031a5900de00580c7012600c404d803b014e201c461884501b5002e00380dd089e015401781df008a10cc0058079055a00da005c00b013e024c02a80310076001c4a78045234a01dc2bf826101ee007404d80a7014210e422d88bf1182231444f88a310c6211c14f927110924c9c33f8d99009e4b3c3a582ff00be484412283731122151a027c093007600c400e80a708b6230c42280d50135002e0ef8055005e18cc005813c808b024c02a802f008a01dc058804f00a215cc0678745093214449ee40b1808a01dc01d80a7012600c404d808d08c2230c42288c5108e027c2bf80bf01610146049803103be015401785111efe18cc8c3404f808a01dc01d80a7011a11844618845118a211c02a802f06ee02c2022c823000e46cc06e4007800e01e4229803b014e024c018809b0eb2230c4228055005e436c3b887d50eaa08dc06b893500ee0ca404680950f9a0302003c03b012600c41cb82f3009e0114046800707d24cd2027c03b014e024c018809b0eb222fc45480f701f6031c00581f5009e0322022c2610076029c049803101361d6446088f1117e3d0c1af8437003a01540508051018e496406c81e90c0218241548185030202543e680450a82058c29f887f1ffa)) (q (ReplayFast.packedGroup 5 0x4a0406a80f3256e00ac0108001006217740198daa80370044014817d250203cc01087d50882233c0164011804600440ac80628023008c21d802b007600b403d80270862039c2b980c90022006a022c083007a39ca021c0491d21005605f8dba800b001400a404181ea018201fc0f5014900f606780148077011c00a40398096016201bcd11002900d607a80928067012c5e0403181f60052017c57f002900b607a8b86805303d45c5402781ea2d52011c0f516dd008607a8b46803f03d4589401b81ea2e02008c0110035007606880e68037008c00d4015802a012c516401b8202395200ac0f50096004c5158a3301ce035c07280270202008c24884fb09f213946958e911cde1b9402d808480270324073401181620042007c38900e1001623088c51186238c4388845008e033c04181bf001e1fd2001d0db167900060008003000a06dc72886d71c79000600180050002027a001c04b000a000c063801f072a3942001c005000603bc7534003800a000c0028013016602b400a828f052a3bd477d80b91ded005600280ad0026097477e8f0301723bfa009c0050086032425040058026002400a801b002a001400e80991d2100760098015016a002436d801d006a321402f401d81a6040200dc04d002e01fc040401780ca37b200ac013002a1b6c03b8d2b00121b6c06980911e1e33fc00d8009002d006e04485fa802b00546a980b71f8200bc6a040159cfa005400d80cd1cc1006e05b8fc0802b0334009800901d2005400bc0811fa6007200ac013001217ec683808900ed004e0098031002a00dc6a840158182029c7e040138026010479880171aa2031400a8f20802f023c00b401380360014025802100b2004c0498f3480430014085401b821e3c82009c5c71be9003600480e480170584545400981b2002407a806100e603e47e0800b00aa02fc02240098012003406e855b017e004a006c009017e002c06c801b1a55002601080d900160374006803b05ea002465e809118f1008606c80f500160374739804b0072331400680090075002e0e2800a802726f405f80b50aaa156c009401b9d22031473740139032014c34140018002002c05880ec8003006c0888945079e008407a804b0016028401c8003002601bc873893d0002436c7388de7274238742ae839d0446303a010c0950799006e07a801b0126012c00580250bd604e4273401b8006002c050806b009d002e0258003017602fc06c80dd211a0084005807d0086070c014914501ee03fc00d80f9269e021c034904306520c6c8164021817e036406e802501ea023488c809300ea00e404d400b81b2000c02780d901ba) (q (ReplayFast.packedGroup 2 0x1e728800f002d000e0008013036e001c5868b0b02da007c581802f001636e400a8dc6800300040068019003a00e40088035008200ec01e863902b200dc2e28002803300ac00c80008023020c0088e908033020c06b80428023020c73f80bf00890036006801880030004006803e8003006c00881b703ca) (ReplayFast.packedGroup 1 0x3940048013010200940008003000a01b45834005800601b40008003086202c40db8b0d003e001406b80e501fa038c00380db035d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31150 : (runProg 6 (evenMask 217) (s31150,get4 s31150 0) p31150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h44 h60 h64 h78 h80 h103 h106 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3198 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1475 29),(R Z5490 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z158,Z3489,Z158,Z158⟩,⟨Z1025,Z4871,Z1025,Z1025⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6002 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3735,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1172 u24 24),(R (R Z5059 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1865,(R Z6630 u44 44),Z1865,Z1865⟩,⟨Z2681,(R Z7720 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z524,(R (R Z4147 u14 14) u78 78),Z524,Z524⟩,⟨Z1344,(R (R Z5161 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2047,Z6953,Z2047,Z2047⟩,(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z923,(R (R Z4754 u14 14) u78 78),Z923,Z923⟩,⟨Z1500,(R Z5567 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z183,Z3540,Z183,Z183⟩,⟨Z1041,(R (R Z4916 u14 14) u78 78),Z1041,Z1041⟩,⟨(R Z1760 u106 106),(R Z6245 u24 24),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2552 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z3799,Z354,Z354⟩,⟨Z1197,(R (R Z5082 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1934,(R (R (R Z6786 u16 16) u44 44) u80 80),Z1934,Z1934⟩,⟨Z2757,(R (R Z7781 u44 44) u64 64),Z2757,Z2757⟩⟩,⟨⟨Z551,(R (R Z4172 u14 14) u78 78),Z551,Z551⟩,⟨(R Z1382 u28 28),Z5230,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2069,(R (R Z7077 u16 16) u80 80),Z2069,Z2069⟩,Z2883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R Z4777 u106 106),Z958,Z958⟩,⟨(R u29 Z1567 29),Z5658,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z7435 u16 16) u28 28) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,Z4954,Z1112,Z1112⟩,⟨Z1815,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R (R Z7511 u24 24) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3858,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1240,(R (R (R Z5108 u14 14) u78 78) u106 106),Z1240,Z1240⟩,⟨Z1966,(R Z6847 u64 64),Z1966,Z1966⟩,(R u126 Z2777 126)⟩,⟨⟨Z594,Z4258,Z594,Z594⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨(R Z2159 u44 44),(R (R Z7198 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3393,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,Z4821,Z989,Z989⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5734 u106 106),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2495 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z283,Z3651,Z283,Z283⟩,⟨Z1135,Z4997,Z1135,Z1135⟩,⟨Z1847,Z6351,Z1847,Z1847⟩,⟨(R u60 Z2639 60),(R (R (R Z7636 u24 24) u28 28) u44 44),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z475,(R (R Z4051 u14 14) u78 78),Z475,Z475⟩,⟨(R u93 Z1281 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2015 103),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u127 Z2822 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4352,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1451,Z5378,Z1451,Z1451⟩,⟨Z2230,(R (R (R Z7296 u16 16) u28 28) u80 80),Z2230,Z2230⟩,(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R Z3206 u125 125) 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R Z4596 u106 106),Z883,Z883⟩,⟨(R u29 Z1483 29),Z5521,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z163,Z3498,Z163,Z163⟩,⟨Z1029,Z4894,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6042 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z332,Z3759,Z332,Z332⟩,⟨Z1178,(R (R Z5063 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1869,(R Z6699 u64 64),Z1869,Z1869⟩,⟨(R u113 Z2708 113),(R Z7734 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z534,(R (R Z4152 u14 14) u78 78),Z534,Z534⟩,⟨Z1349,(R (R Z5178 u14 14) u78 78),Z1349,Z1349⟩,⟨(R Z2053 u39 39),(R (R Z6971 u24 24) u28 28),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3298 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z928,(R (R Z4758 u14 14) u78 78),Z928,Z928⟩,⟨(R u93 Z1527 93),Z5593,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z187,Z3572,Z187,Z187⟩,⟨(R u29 Z1056 29),Z4924,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1765,(R (R Z6294 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R Z7494 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3813,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1228,(R (R Z5089 u14 14) u78 78),Z1228,Z1228⟩,⟨Z1943,(R (R Z6791 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u126 Z2762 126),(R Z7801 u44 44),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z558,Z4190,Z558,Z558⟩,⟨Z1388,Z5243,Z1388,Z1388⟩,⟨Z2075,(R Z7083 u24 24),Z2075,Z2075⟩,Z2887⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,Z4789,Z967,Z967⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5673 u106 106),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2472,(R (R (R Z7439 u16 16) u28 28) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z247,Z3619,Z247,Z247⟩,⟨(R Z1117 u24 24),Z4966,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1822,(R (R Z6330 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z7522,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3864,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1244,(R (R Z5115 u14 14) u78 78),Z1244,Z1244⟩,⟨Z1971,(R Z6856 u44 44),Z1971,Z1971⟩,Z2783⟩,⟨⟨Z605,Z4275,Z605,Z605⟩,⟨Z1408,Z5322,Z1408,Z1408⟩,⟨(R Z2210 u44 44),(R Z7203 u24 24),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2956⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3422,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z4834,Z1005,Z1005⟩,⟨Z1641,Z5757,Z1641,Z1641⟩,⟨(R u113 Z2506 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z292,Z3679,Z292,Z292⟩,⟨Z1143,Z5008,Z1143,Z1143⟩,⟨Z1852,(R Z6406 u28 28),Z1852,Z1852⟩,⟨Z2651,(R (R Z7640 u24 24) u28 28),Z2651,Z2651⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4124 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1293 93),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z6938 u16 16) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z745 u16 16),Z4384,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1461 u124 124),Z5403,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2238 u111 111),(R (R Z7303 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3242 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z904,Z4737,Z904,Z904⟩,⟨(R u93 Z1487 93),Z5532,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z167,Z3506,Z167,Z167⟩,⟨Z1033,(R (R Z4907 u14 14) u78 78),Z1033,Z1033⟩,⟨Z1730,Z6070,Z1730,Z1730⟩,⟨(R u49 Z2528 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3763,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1182,(R (R Z5068 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6770,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2731 u125 125),(R Z7748 u44 44),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z542,(R (R (R Z4162 u14 14) u78 78) u106 106),Z542,Z542⟩,⟨Z1357,Z5203,Z1357,Z1357⟩,⟨(R u103 Z2060 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z2874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 Z3305 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R (R Z4763 u14 14) u78 78),Z932,Z932⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5613,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R (R Z7427 u16 16) u24 24) u44 44) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z191,Z3578,Z191,Z191⟩,⟨(R u93 Z1077 93),Z4928,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R (R (R Z6303 u16 16) u24 24) u80 80),Z1789,Z1789⟩,⟨Z2575,(R Z7502 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z380,Z3821,Z380,Z380⟩,⟨Z1232,(R (R (R Z5095 u14 14) u78 78) u106 106),Z1232,Z1232⟩,⟨Z1950,Z6809,Z1950,Z1950⟩,⟨(R u126 Z2769 126),(R (R Z7822 u44 44) u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z562,Z4198,Z562,Z562⟩,⟨Z1392,Z5258,Z1392,Z1392⟩,⟨(R u45 Z2084 45),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2893⟩⟩,⟨⟨⟨Z87,Z3353,Z87,Z87⟩,⟨Z972,Z4801,Z972,Z972⟩,⟨(R u93 Z1593 93),Z5698,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2482 u111 111),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z259,Z3635,Z259,Z259⟩,⟨Z1122,Z4973,Z1122,Z1122⟩,⟨Z1830,(R (R Z6338 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z7546 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1248,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1248,Z1248⟩,⟨Z1975,(R (R Z6868 u44 44) u64 64),Z1975,Z1975⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨(R Z612 u80 80),Z4300,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1412,Z5343,Z1412,Z1412⟩,⟨Z2215,(R (R Z7231 u24 24) u44 44),Z2215,Z2215⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1016,Z4849,Z1016,Z1016⟩,⟨(R Z1653 u80 80),Z5802,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3708,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1147,Z5023,Z1147,Z1147⟩,⟨Z1857,(R (R Z6450 u24 24) u28 28),Z1857,Z1857⟩,⟨Z2670,(R Z7654 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4134 u14 14) u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1327,(R (R Z5148 u14 14) u78 78),Z1327,Z1327⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6942 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z750,Z4406,Z750,Z750⟩,⟨(R Z1465 u124 124),Z5438,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2275,Z7323,Z2275,Z2275⟩,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,Z4747,Z908,Z908⟩,⟨(R u93 Z1493 93),Z5542,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z176,Z3531,Z176,Z176⟩,⟨Z1037,(R (R Z4911 u14 14) u78 78),Z1037,Z1037⟩,⟨Z1750,(R Z6191 u28 28),Z1750,Z1750⟩,⟨(R u49 Z2532 49),(R (R Z7483 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3773,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1190,(R (R Z5075 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2747,(R Z7769 u44 44),Z2747,Z2747⟩⟩,⟨⟨Z546,(R (R Z4167 u14 14) u78 78),Z546,Z546⟩,⟨Z1374,Z5217,Z1374,Z1374⟩,⟨(R u103 Z2064 103),(R (R Z7073 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,Z4771,Z941,Z941⟩,⟨(R u29 Z1555 29),Z5653,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3593,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,Z4941,Z1095,Z1095⟩,⟨(R u103 Z1798 103),(R (R Z6310 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),(R Z7507 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z391,Z3850,Z391,Z391⟩,⟨Z1236,(R (R Z5102 u14 14) u78 78),Z1236,Z1236⟩,⟨Z1960,(R Z6821 u24 24),Z1960,Z1960⟩,Z2773⟩,⟨⟨Z567,Z4220,Z567,Z567⟩,⟨Z1396,Z5264,Z1396,Z1396⟩,⟨(R Z2133 u106 106),(R (R Z7194 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z984,Z4814,Z984,Z984⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5718 u106 106),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7447 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R Z269 u14 14),Z3644,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1131,Z4982,Z1131,Z1131⟩,⟨(R Z1839 u44 44),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2626,Z7591,Z2626,Z2626⟩⟩,⟨⟨Z455,Z4016,Z455,Z455⟩,⟨Z1252,(R (R Z5128 u14 14) u78 78),Z1252,Z1252⟩,⟨(R u103 Z2007 103),Z6903,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u103 Z2816 103)⟩,⟨⟨(R Z617 u80 80),Z4328,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1444,Z5367,Z1444,Z1444⟩,⟨Z2223,(R (R Z7277 u44 44) u64 64),Z2223,Z2223⟩,(R u60 Z3003 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1021,Z4855,Z1021,Z1021⟩,⟨(R Z1657 u80 80),(R (R Z5970 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2514 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z305,Z3719,Z305,Z305⟩,⟨Z1167,Z5042,Z1167,Z1167⟩,⟨Z1861,(R Z6510 u28 28),Z1861,Z1861⟩,⟨Z2677,(R (R (R Z7672 u24 24) u44 44) u64 64),Z2677,Z2677⟩⟩,⟨⟨Z515,(R (R Z4142 u14 14) u78 78),Z515,Z515⟩,⟨Z1336,(R (R Z5153 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2043,Z6946,Z2043,Z2043⟩,Z2846⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4520,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1471 29),Z5459,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7398 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3199 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1476 29),Z5494,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z159,Z3491,Z159,Z159⟩,⟨Z1026,Z4872,Z1026,Z1026⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6006,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3737,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1173 u24 24),(R (R Z5060 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1866,(R Z6638 u44 44),Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R (R Z7722 u28 28) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z525,(R (R Z4148 u14 14) u78 78),Z525,Z525⟩,⟨Z1345,(R (R (R Z5172 u14 14) u78 78) u106 106),Z1345,Z1345⟩,⟨Z2048,Z6954,Z2048,Z2048⟩,(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 (R u126 Z3292 126) 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,(R (R Z4755 u14 14) u78 78),Z924,Z924⟩,⟨(R u29 Z1501 29),Z5572,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z184,Z3564,Z184,Z184⟩,⟨Z1042,(R (R Z4917 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1761,(R Z6247 u24 24),Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R Z7489 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z357,Z3800,Z357,Z357⟩,⟨Z1198,(R (R Z5083 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1936,(R (R Z6787 u16 16) u80 80),Z1936,Z1936⟩,⟨(R Z2758 u62 62),(R Z7786 u64 64),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z554,(R (R Z4174 u14 14) u78 78),Z554,Z554⟩,⟨(R Z1383 u28 28),Z5231,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2071,(R (R Z7078 u16 16) u80 80),Z2071,Z2071⟩,Z2884⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z959,Z4779,Z959,Z959⟩,⟨(R u93 Z1580 93),Z5659,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7436 u16 16) u28 28) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1113,Z4955,Z1113,Z1113⟩,⟨Z1818,(R (R (R Z6323 u16 16) u44 44) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R (R Z7515 u28 28) u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3860,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1241,(R (R Z5109 u14 14) u78 78),Z1241,Z1241⟩,⟨Z1967,Z6848,Z1967,Z1967⟩,(R u126 Z2778 126)⟩,⟨⟨Z599,Z4260,Z599,Z599⟩,⟨Z1404,Z5299,Z1404,Z1404⟩,⟨Z2189,(R (R Z7199 u16 16) u80 80),Z2189,Z2189⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3395,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,Z4826,Z992,Z992⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5738,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2498 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z285,Z3656,Z285,Z285⟩,⟨Z1137,Z5003,Z1137,Z1137⟩,⟨Z1848,(R Z6358 u28 28),Z1848,Z1848⟩,⟨(R u60 Z2645 60),(R (R Z7637 u24 24) u28 28),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z479,Z4062,Z479,Z479⟩,⟨(R u93 Z1286 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2016 103),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4374,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1453,(R Z5383 u106 106),Z1453,Z1453⟩,⟨Z2235,(R (R Z7298 u16 16) u80 80),Z2235,Z2235⟩,(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R Z3207 u125 125) 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z894,Z4608,Z894,Z894⟩,⟨(R u93 Z1484 93),Z5523,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z164,Z3500,Z164,Z164⟩,⟨Z1030,(R (R Z4904 u14 14) u78 78),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6043 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3760,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1179,(R (R Z5064 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1870,(R (R Z6716 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2713 113),(R Z7741 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z536,(R (R Z4154 u14 14) u78 78),Z536,Z536⟩,⟨Z1354,(R (R Z5179 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u103 Z2057 103),(R (R Z6981 u24 24) u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2870⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3299 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,(R (R Z4759 u14 14) u78 78),Z929,Z929⟩,⟨(R u93 Z1528 93),(R Z5601 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z188,Z3574,Z188,Z188⟩,⟨(R u29 Z1057 29),Z4925,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1786 u39 39),(R (R Z6298 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),Z7495,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3816,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1229,(R (R Z5090 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1945,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1945,Z1945⟩,⟨Z2763,(R (R Z7802 u44 44) u64 64),Z2763,Z2763⟩⟩,⟨⟨Z559,Z4192,Z559,Z559⟩,⟨Z1389,Z5247,Z1389,Z1389⟩,⟨Z2076,(R (R Z7157 u44 44) u64 64),Z2076,Z2076⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,Z4794,Z969,Z969⟩,⟨(R u93 Z1590 93),Z5675,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2473,(R (R (R Z7440 u16 16) u28 28) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z250,Z3620,Z250,Z250⟩,⟨(R Z1118 u24 24),Z4967,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1824,(R (R Z6333 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z7524 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3866,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1245,(R (R Z5116 u14 14) u78 78),Z1245,Z1245⟩,⟨Z1972,Z6857,Z1972,Z1972⟩,Z2787⟩,⟨⟨Z606,Z4278,Z606,Z606⟩,⟨Z1409,Z5329,Z1409,Z1409⟩,⟨(R Z2211 u44 44),Z7205,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u60 Z2961 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3424,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1011 u24 24) u28 28),Z4838,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1643,Z5779,Z1643,Z1643⟩,⟨(R u113 Z2507 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3689,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1144,Z5012,Z1144,Z1144⟩,⟨Z1853,(R Z6422 u44 44),Z1853,Z1853⟩,⟨Z2660,(R (R (R Z7642 u24 24) u28 28) u64 64),Z2660,Z2660⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z4126 u14 14) u78 78),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1304,(R (R Z5142 u14 14) u78 78),Z1304,Z1304⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R (R Z6939 u16 16) u44 44) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨(R Z746 u16 16),Z4388,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1462 u124 124),Z5408,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2240 u111 111),(R (R Z7305 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3244 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z905,Z4738,Z905,Z905⟩,⟨(R u93 Z1489 93),Z5533,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2307 45),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z173,Z3512,Z173,Z173⟩,⟨Z1034,(R (R Z4908 u14 14) u78 78),Z1034,Z1034⟩,⟨Z1735,(R (R Z6110 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3764,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1184,(R (R Z5069 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u109 Z1905 109),(R (R Z6779 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z7751 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z543,(R (R (R Z4163 u14 14) u78 78) u106 106),Z543,Z543⟩,⟨Z1358,Z5204,Z1358,Z1358⟩,⟨(R u103 Z2061 103),(R (R Z7069 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z3306 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,(R (R Z4764 u14 14) u78 78),Z933,Z933⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5618 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z192,Z3579,Z192,Z192⟩,⟨(R u93 Z1082 93),Z4931,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1791 u39 39),(R (R (R Z6305 u16 16) u28 28) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),(R Z7503 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z382,Z3823,Z382,Z382⟩,⟨Z1233,(R (R Z5096 u14 14) u78 78),Z1233,Z1233⟩,⟨Z1951,(R (R Z6818 u24 24) u28 28),Z1951,Z1951⟩,⟨Z2770,(R (R Z7831 u44 44) u64 64),Z2770,Z2770⟩⟩,⟨⟨Z563,Z4200,Z563,Z563⟩,⟨Z1393,Z5259,Z1393,Z1393⟩,⟨(R u45 Z2090 45),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨Z88,Z3357,Z88,Z88⟩,⟨Z979,Z4802,Z979,Z979⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5708,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7444 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z260,Z3639,Z260,Z260⟩,⟨Z1124,Z4974,Z1124,Z1124⟩,⟨Z1831,(R (R Z6341 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R (R Z7567 u24 24) u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3978 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1249,(R (R Z5122 u14 14) u78 78),Z1249,Z1249⟩,⟨Z1976,(R Z6873 u64 64),Z1976,Z1976⟩,(R Z2810 u39 39)⟩,⟨⟨(R Z613 u80 80),Z4314,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1440,Z5352,Z1440,Z1440⟩,⟨Z2217,(R (R Z7241 u28 28) u44 44),Z2217,Z2217⟩,(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1017,Z4850,Z1017,Z1017⟩,⟨Z1654,Z5803,Z1654,Z1654⟩,⟨(R u113 Z2511 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3710,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1148,Z5025,Z1148,Z1148⟩,⟨Z1858,(R (R Z6451 u24 24) u28 28),Z1858,Z1858⟩,⟨Z2673,(R Z7657 u24 24),Z2673,Z2673⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z4136 u14 14) u78 78),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R Z1329 u28 28),(R (R (R Z5150 u14 14) u78 78) u106 106),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2030,(R (R Z6943 u16 16) u80 80),Z2030,Z2030⟩,Z2840⟩,⟨⟨(R Z771 u80 80),Z4408,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1468 29),Z5439,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2277,(R Z7376 u64 64),Z2277,Z2277⟩,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 (R Z3259 u125 125) 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z920,(R (R Z4751 u14 14) u78 78),Z920,Z920⟩,⟨(R u93 Z1494 93),Z5546,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z177,Z3533,Z177,Z177⟩,⟨Z1038,(R (R Z4912 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1754,(R Z6229 u64 64),Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3774,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1193,(R (R Z5076 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1924,(R (R Z6783 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2750,Z7770,Z2750,Z2750⟩⟩,⟨⟨Z547,(R (R Z4169 u14 14) u78 78),Z547,Z547⟩,⟨Z1375,Z5218,Z1375,Z1375⟩,⟨(R u103 Z2065 103),(R (R Z7074 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3320,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z953,Z4772,Z953,Z953⟩,⟨(R u29 Z1556 29),Z5654,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z200 1),Z3594,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1101,Z4942,Z1101,Z1101⟩,⟨Z1799,(R (R Z6314 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u49 Z2587 49),(R Z7508 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z392,Z3854,Z392,Z392⟩,⟨Z1237,(R (R Z5103 u14 14) u78 78),Z1237,Z1237⟩,⟨Z1961,(R Z6823 u24 24),Z1961,Z1961⟩,(R u126 Z2774 126)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4232,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1400,Z5272,Z1400,Z1400⟩,⟨Z2156,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2156,Z2156⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,Z4815,Z985,Z985⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5721,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z270,Z3645,Z270,Z270⟩,⟨Z1132,Z4986,Z1132,Z1132⟩,⟨(R Z1844 u44 44),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2628,(R (R Z7617 u44 44) u64 64),Z2628,Z2628⟩⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,⟨Z1253,(R (R Z5129 u14 14) u78 78),Z1253,Z1253⟩,⟨(R u103 Z2009 103),(R Z6916 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u127 Z2818 127)⟩,⟨⟨Z618,Z4334,Z618,Z618⟩,⟨Z1445,Z5368,Z1445,Z1445⟩,⟨Z2224,(R Z7282 u64 64),Z2224,Z2224⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1022,Z4859,Z1022,Z1022⟩,⟨(R Z1658 u80 80),Z5974,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2515 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z308,Z3722,Z308,Z308⟩,⟨(R Z1169 u24 24),Z5043,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1862,Z6538,Z1862,Z1862⟩,⟨(R Z2678 u124 124),(R (R Z7677 u24 24) u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z518,(R (R Z4143 u14 14) u78 78),Z518,Z518⟩,⟨Z1337,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1337,Z1337⟩,⟨Z2044,Z6949,Z2044,Z2044⟩,Z2852⟩,⟨⟨(R Z776 u111 111),Z4534,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1472 29),Z5468,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z7399 u16 16) u24 24) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3202 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4573,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1477 29),Z5510,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z160,Z3495,Z160,Z160⟩,⟨Z1027,(R Z4884 u106 106),Z1027,Z1027⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z329,Z3756,Z329,Z329⟩,⟨Z1175,(R (R Z5061 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1867,(R (R Z6651 u44 44) u64 64),Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R (R Z7726 u28 28) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z529,(R (R Z4150 u14 14) u78 78),Z529,Z529⟩,⟨Z1347,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1347,Z1347⟩,⟨Z2049,Z6956,Z2049,Z2049⟩,(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 (R u126 Z3293 126) 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R Z4756 u14 14) u78 78),Z926,Z926⟩,⟨(R u29 Z1502 29),Z5577,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7421 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z185,Z3566,Z185,Z185⟩,⟨(R u29 Z1044 29),Z4922,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1762 u106 106),(R Z6251 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2554 113),Z7491,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z3801,Z360,Z360⟩,⟨Z1199,(R (R Z5084 u14 14) u78 78),Z1199,Z1199⟩,⟨Z1937,(R (R Z6788 u16 16) u80 80),Z1937,Z1937⟩,⟨(R Z2759 u62 62),(R Z7797 u44 44),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z556,(R (R Z4175 u14 14) u78 78),Z556,Z556⟩,⟨(R Z1384 u28 28),Z5236,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2072,(R (R Z7080 u16 16) u80 80),Z2072,Z2072⟩,Z2885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,Z4780,Z960,Z960⟩,⟨(R u93 Z1581 93),Z5663,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R (R Z7437 u16 16) u28 28) u44 44) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,Z4957,Z1114,Z1114⟩,⟨Z1819,(R (R Z6326 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z7517 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,⟨Z1242,(R (R Z5110 u14 14) u78 78),Z1242,Z1242⟩,⟨Z1968,(R Z6849 u44 44),Z1968,Z1968⟩,Z2779⟩,⟨⟨Z600,Z4270,Z600,Z600⟩,⟨Z1406,Z5303,Z1406,Z1406⟩,⟨Z2203,(R (R Z7200 u16 16) u80 80),Z2203,Z2203⟩,(R u60 Z2949 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3397,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z993,(R Z4831 u106 106),Z993,Z993⟩,⟨Z1637,Z5739,Z1637,Z1637⟩,⟨(R u49 Z2499 49),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z286,Z3672,Z286,Z286⟩,⟨Z1140,Z5006,Z1140,Z1140⟩,⟨Z1849,(R Z6374 u44 44),Z1849,Z1849⟩,⟨(R u60 Z2646 60),(R (R Z7638 u24 24) u28 28),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z488,(R (R Z4122 u14 14) u78 78),Z488,Z488⟩,⟨(R u93 Z1287 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2019 103),(R (R Z6936 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z724,Z4378,Z724,Z724⟩,⟨Z1456,Z5385,Z1456,Z1456⟩,⟨(R Z2236 u111 111),(R (R Z7299 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R Z3208 u125 125) 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,(R (R Z4733 u14 14) u78 78),Z900,Z900⟩,⟨(R u93 Z1485 93),Z5527,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2304 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z165,Z3501,Z165,Z165⟩,⟨Z1031,(R (R Z4905 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z334,Z3761,Z334,Z334⟩,⟨Z1180,(R (R (R Z5066 u14 14) u78 78) u106 106),Z1180,Z1180⟩,⟨Z1871,(R (R Z6733 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z7742,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z539,(R (R Z4155 u14 14) u78 78),Z539,Z539⟩,⟨Z1355,(R (R Z5183 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u103 Z2058 103),(R (R Z7021 u44 44) u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2871⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3300 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,(R (R (R Z4761 u14 14) u78 78) u106 106),Z930,Z930⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5602,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2334 45),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z189,Z3575,Z189,Z189⟩,⟨(R u93 Z1070 93),Z4926,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1787 u39 39),(R (R (R Z6301 u16 16) u24 24) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),(R Z7500 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3818,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1230,(R (R Z5091 u14 14) u78 78),Z1230,Z1230⟩,⟨Z1947,(R Z6794 u24 24),Z1947,Z1947⟩,⟨Z2764,(R Z7807 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z560,Z4194,Z560,Z560⟩,⟨Z1390,Z5249,Z1390,Z1390⟩,⟨Z2082,(R (R Z7188 u16 16) u80 80),Z2082,Z2082⟩,Z2890⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,Z4799,Z970,Z970⟩,⟨(R u93 Z1591 93),Z5676,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2475,(R (R (R Z7441 u16 16) u28 28) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z251,Z3632,Z251,Z251⟩,⟨(R Z1119 u24 24),Z4968,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1825,(R (R Z6334 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z7532 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨Z1246,(R (R Z5117 u14 14) u78 78),Z1246,Z1246⟩,⟨Z1973,(R Z6862 u64 64),Z1973,Z1973⟩,Z2791⟩,⟨⟨Z607,Z4294,Z607,Z607⟩,⟨Z1410,Z5341,Z1410,Z1410⟩,⟨(R Z2212 u44 44),(R Z7208 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3427,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1014 u24 24) u28 28),Z4844,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1647,(R Z5797 u106 106),Z1647,Z1647⟩,⟨(R u113 Z2508 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3690,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1145,Z5017,Z1145,Z1145⟩,⟨Z1854,Z6426,Z1854,Z1854⟩,⟨Z2664,(R Z7643 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R Z4130 u14 14) u78 78),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1307,(R (R Z5143 u14 14) u78 78),Z1307,Z1307⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z6940 u16 16) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u127 Z2831 127)⟩,⟨⟨(R Z747 u16 16),Z4400,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1463 u124 124),Z5420,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2241 u111 111),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3246 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,Z4740,Z906,Z906⟩,⟨(R u93 Z1490 93),Z5537,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2309 45),(R (R (R Z7412 u16 16) u28 28) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z174,Z3528,Z174,Z174⟩,⟨Z1035,(R (R Z4909 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1736,(R (R Z6174 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3765,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1186,(R (R Z5073 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u109 Z1906 109),(R (R Z6780 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2737,(R (R Z7753 u44 44) u64 64),Z2737,Z2737⟩⟩,⟨⟨Z544,(R (R Z4165 u14 14) u78 78),Z544,Z544⟩,⟨Z1359,Z5211,Z1359,Z1359⟩,⟨(R u103 Z2062 103),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2876⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,Z4769,Z934,Z934⟩,⟨Z1553,Z5620,Z1553,Z1553⟩,⟨(R u45 Z2383 45),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z193,Z3589,Z193,Z193⟩,⟨(R u93 Z1083 93),Z4932,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),(R (R (R Z6306 u16 16) u28 28) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),(R (R Z7505 u24 24) u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z385,Z3829,Z385,Z385⟩,⟨Z1234,(R (R Z5097 u14 14) u78 78),Z1234,Z1234⟩,⟨Z1956,(R Z6819 u24 24),Z1956,Z1956⟩,⟨(R u126 Z2771 126),(R (R Z7832 u44 44) u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z564,Z4202,Z564,Z564⟩,⟨Z1394,Z5262,Z1394,Z1394⟩,⟨(R u109 Z2121 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,Z4808,Z980,Z980⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5711,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7445 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z263,Z3641,Z263,Z263⟩,⟨Z1125,Z4975,Z1125,Z1125⟩,⟨Z1834,(R (R Z6342 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R Z7572 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3979 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1250,(R (R Z5123 u14 14) u78 78),Z1250,Z1250⟩,⟨(R u103 Z2004 103),(R (R Z6886 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨(R Z614 u80 80),Z4318,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1441,Z5358,Z1441,Z1441⟩,⟨Z2218,(R Z7271 u64 64),Z2218,Z2218⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,(R Z4852 u106 106),Z1018,Z1018⟩,⟨(R Z1655 u80 80),Z5853,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3716,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1160,(R Z5036 u106 106),Z1160,Z1160⟩,⟨Z1859,(R (R Z6466 u24 24) u44 44),Z1859,Z1859⟩,⟨(R Z2675 u124 124),(R (R Z7659 u24 24) u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4138 u14 14) u78 78),Z512,Z512⟩,⟨(R Z1330 u28 28),(R (R Z5151 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2041,(R (R Z6944 u16 16) u80 80),Z2041,Z2041⟩,Z2841⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4494,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1469 29),Z5443,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2286,(R (R Z7382 u44 44) u64 64),Z2286,Z2286⟩,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z921,(R (R Z4752 u14 14) u78 78),Z921,Z921⟩,⟨(R u93 Z1496 93),(R Z5552 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z181,Z3534,Z181,Z181⟩,⟨Z1039,(R (R (R Z4914 u14 14) u78 78) u106 106),Z1039,Z1039⟩,⟨Z1757,(R Z6231 u64 64),Z1757,Z1757⟩,⟨(R u113 Z2550 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z347,Z3793,Z347,Z347⟩,⟨Z1195,(R (R Z5077 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1930,(R (R Z6784 u16 16) u80 80),Z1930,Z1930⟩,⟨(R Z2755 u62 62),(R Z7775 u64 64),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z548,(R (R Z4170 u14 14) u78 78),Z548,Z548⟩,⟨Z1380,Z5226,Z1380,Z1380⟩,⟨(R u103 Z2066 103),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3321,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,Z4773,Z954,Z954⟩,⟨(R u29 Z1564 29),(R Z5656 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,Z4952,Z1102,Z1102⟩,⟨(R u103 Z1808 103),(R (R Z6318 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),(R Z7509 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z395,Z3855,Z395,Z395⟩,⟨Z1238,(R (R Z5104 u14 14) u78 78),Z1238,Z1238⟩,⟨Z1962,Z6840,Z1962,Z1962⟩,(R u126 Z2775 126)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4240,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1401,(R Z5278 u106 106),Z1401,Z1401⟩,⟨(R Z2157 u44 44),(R (R Z7196 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z986,Z4816,Z986,Z986⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5732 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z276,Z3647,Z276,Z276⟩,⟨Z1133,Z4991,Z1133,Z1133⟩,⟨Z1845,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1845,Z1845⟩,⟨(R u60 Z2633 60),(R Z7622 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z462,Z4036,Z462,Z462⟩,⟨Z1254,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1254,Z1254⟩,⟨(R u103 Z2010 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4346,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1447,(R Z5375 u106 106),Z1447,Z1447⟩,⟨Z2225,(R (R Z7293 u16 16) u80 80),Z2225,Z2225⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨Z141,Z3467,Z141,Z141⟩,⟨Z1023,Z4864,Z1023,Z1023⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5978,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z314,Z3724,Z314,Z314⟩,⟨(R Z1170 u24 24),(R (R Z5057 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1863,(R Z6599 u64 64),Z1863,Z1863⟩,⟨(R Z2679 u124 124),(R (R Z7704 u28 28) u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z519,(R (R Z4145 u14 14) u78 78),Z519,Z519⟩,⟨Z1341,(R (R Z5159 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2045,Z6950,Z2045,Z2045⟩,(R Z2861 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4536,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1473 29),Z5476,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2293 u124 124),(R (R (R Z7400 u16 16) u28 28) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u126 Z3196 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R Z3205 u125 125) 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4576,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1478 29),Z5512,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2300 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z162,Z3496,Z162,Z162⟩,⟨Z1028,Z4890,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6041 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R (R (R Z7472 u16 16) u44 44) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u103 Z330 103),Z3758,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1177,(R (R Z5062 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1868,(R Z6670 u64 64),Z1868,Z1868⟩,⟨Z2705,Z7733,Z2705,Z2705⟩⟩,⟨⟨Z531,(R (R Z4151 u14 14) u78 78),Z531,Z531⟩,⟨Z1348,(R (R (R Z5174 u14 14) u78 78) u106 106),Z1348,Z1348⟩,⟨Z2050,(R Z6958 u64 64),Z2050,Z2050⟩,Z2867⟩⟩,⟨⟨⟨Z35,(R u127 (R u126 Z3294 126) 127),Z35,Z35⟩,⟨Z927,(R (R Z4757 u14 14) u78 78),Z927,Z927⟩,⟨(R u29 Z1505 29),Z5589,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z186,Z3570,Z186,Z186⟩,⟨(R u29 Z1051 29),Z4923,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1763 u106 106),(R Z6291 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2555 113),Z7492,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z3811,Z366,Z366⟩,⟨Z1200,(R (R Z5088 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1940,(R (R Z6789 u16 16) u80 80),Z1940,Z1940⟩,⟨(R Z2760 u62 62),(R Z7800 u44 44),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z557,(R (R Z4176 u14 14) u78 78),Z557,Z557⟩,⟨(R Z1385 u28 28),Z5242,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2074,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2074,Z2074⟩,Z2886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z962,Z4788,Z962,Z962⟩,⟨(R u93 Z1582 93),Z5667,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z7438 u16 16) u28 28) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z244,Z3618,Z244,Z244⟩,⟨(R Z1116 u24 24),Z4962,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1821,(R (R Z6327 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z7519 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3862,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1243,(R (R Z5111 u14 14) u78 78),Z1243,Z1243⟩,⟨Z1969,(R Z6855 u64 64),Z1969,Z1969⟩,(R u126 Z2780 126)⟩,⟨⟨Z601,Z4274,Z601,Z601⟩,⟨Z1407,Z5314,Z1407,Z1407⟩,⟨Z2209,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2209,Z2209⟩,(R u60 Z2950 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3399,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z4833,Z999,Z999⟩,⟨Z1639,Z5743,Z1639,Z1639⟩,⟨(R u49 Z2505 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z289,Z3677,Z289,Z289⟩,⟨Z1142,Z5007,Z1142,Z1142⟩,⟨Z1851,Z6378,Z1851,Z1851⟩,⟨(R u60 Z2648 60),(R (R Z7639 u24 24) u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z499,(R (R Z4123 u14 14) u78 78),Z499,Z499⟩,⟨(R u93 Z1292 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),(R (R Z6937 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u127 Z2828 127)⟩,⟨⟨Z742,Z4380,Z742,Z742⟩,⟨Z1460,Z5386,Z1460,Z1460⟩,⟨(R Z2237 u111 111),(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 (R Z3209 u125 125) 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,Z4734,Z901,Z901⟩,⟨(R u93 Z1486 93),Z5528,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z166,Z3505,Z166,Z166⟩,⟨Z1032,(R (R Z4906 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1723,Z6062,Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3762,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1181,(R (R Z5067 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u45 Z1879 45),Z6766,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2720 113),(R Z7747 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z541,(R (R Z4156 u14 14) u78 78),Z541,Z541⟩,⟨Z1356,Z5199,Z1356,Z1356⟩,⟨(R u103 Z2059 103),(R (R Z7053 u16 16) u80 80),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2873⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z3304 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z931,(R (R Z4762 u14 14) u78 78),Z931,Z931⟩,⟨(R u93 Z1531 93),Z5604,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z190,Z3577,Z190,Z190⟩,⟨(R u93 Z1076 93),Z4927,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,(R (R Z7501 u24 24) u28 28),Z2574,Z2574⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3820,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1231,(R (R Z5093 u14 14) u78 78),Z1231,Z1231⟩,⟨Z1948,(R Z6806 u24 24),Z1948,Z1948⟩,⟨(R u126 Z2768 126),(R Z7820 u44 44),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z561,Z4196,Z561,Z561⟩,⟨Z1391,Z5253,Z1391,Z1391⟩,⟨Z2083,(R (R Z7189 u16 16) u80 80),Z2083,Z2083⟩,Z2891⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,Z4800,Z971,Z971⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5693,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2478,(R (R (R Z7442 u16 16) u28 28) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z257,Z3633,Z257,Z257⟩,⟨(R Z1121 u24 24),Z4970,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1828,(R (R Z6335 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z7533,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1247,(R (R Z5118 u14 14) u78 78),Z1247,Z1247⟩,⟨Z1974,(R Z6863 u44 44),Z1974,Z1974⟩,Z2794⟩,⟨⟨Z611,Z4298,Z611,Z611⟩,⟨Z1411,Z5342,Z1411,Z1411⟩,⟨(R Z2214 u44 44),Z7209,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u126 Z2979 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3428,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1015 u24 24) u28 28),Z4845,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1650,(R Z5798 u106 106),Z1650,Z1650⟩,⟨(R u113 Z2509 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z296,Z3691,Z296,Z296⟩,⟨Z1146,(R Z5022 u106 106),Z1146,Z1146⟩,⟨Z1855,(R (R Z6449 u24 24) u28 28),Z1855,Z1855⟩,⟨Z2667,(R Z7646 u24 24),Z2667,Z2667⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4132 u14 14) u78 78),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1316,(R (R Z5144 u14 14) u78 78),Z1316,Z1316⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6941 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z748 u16 16),Z4402,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1464 u124 124),Z5426,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2273,(R Z7308 u24 24),Z2273,Z2273⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3255 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z4742,Z907,Z907⟩,⟨(R u93 Z1491 93),Z5538,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z175,Z3530,Z175,Z175⟩,⟨Z1036,(R (R Z4910 u14 14) u78 78),Z1036,Z1036⟩,⟨Z1737,(R Z6189 u28 28),Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3767,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1187,(R (R Z5074 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2746,(R Z7758 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z545,(R (R Z4166 u14 14) u78 78),Z545,Z545⟩,⟨Z1360,Z5213,Z1360,Z1360⟩,⟨(R u103 Z2063 103),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z2877⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,Z4770,Z936,Z936⟩,⟨(R u29 Z1554 29),Z5638,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z194,Z3591,Z194,Z194⟩,⟨Z1091,Z4933,Z1091,Z1091⟩,⟨(R u103 Z1797 103),(R (R (R Z6307 u16 16) u28 28) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),(R Z7506 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z389,Z3830,Z389,Z389⟩,⟨Z1235,(R (R Z5098 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1957,(R Z6820 u24 24),Z1957,Z1957⟩,Z2772⟩,⟨⟨Z565,Z4206,Z565,Z565⟩,⟨Z1395,Z5263,Z1395,Z1395⟩,⟨(R u109 Z2122 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3375,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z983,Z4809,Z983,Z983⟩,⟨Z1606,Z5713,Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R (R Z7446 u16 16) u44 44) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z266,Z3642,Z266,Z266⟩,⟨Z1128,Z4980,Z1128,Z1128⟩,⟨Z1837,(R (R Z6343 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z7582 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3980 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1251,(R (R Z5127 u14 14) u78 78),Z1251,Z1251⟩,⟨(R u103 Z2006 103),(R (R Z6902 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u127 Z2815 127)⟩,⟨⟨(R Z616 u80 80),Z4326,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1442,(R Z5366 u106 106),Z1442,Z1442⟩,⟨Z2219,(R Z7272 u44 44),Z2219,Z2219⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1020,Z4854,Z1020,Z1020⟩,⟨(R Z1656 u80 80),(R (R Z5895 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2513 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3718,Z300,Z300⟩,⟨Z1161,(R Z5038 u106 106),Z1161,Z1161⟩,⟨Z1860,(R (R Z6506 u28 28) u44 44),Z1860,Z1860⟩,⟨(R Z2676 u124 124),(R (R Z7666 u24 24) u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z513,(R (R Z4139 u14 14) u78 78),Z513,Z513⟩,⟨Z1335,(R (R Z5152 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2042,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2042,Z2042⟩,Z2843⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4516,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1470 29),Z5449,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7387 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R (R Z4753 u14 14) u78 78),Z922,Z922⟩,⟨(R (R u93 Z1499 93) u125 125),Z5554,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2322 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z182,Z3536,Z182,Z182⟩,⟨Z1040,(R (R Z4915 u14 14) u78 78),Z1040,Z1040⟩,⟨(R Z1759 u106 106),(R (R Z6234 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2551 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z3794,Z353,Z353⟩,⟨Z1196,(R (R Z5079 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1931,(R (R Z6785 u16 16) u80 80),Z1931,Z1931⟩,⟨(R Z2756 u62 62),(R Z7776 u44 44),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z550,(R (R Z4171 u14 14) u78 78),Z550,Z550⟩,⟨(R Z1381 u28 28),Z5229,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2068,(R (R Z7076 u16 16) u80 80),Z2068,Z2068⟩,Z2882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z957,Z4774,Z957,Z957⟩,⟨(R u29 Z1565 29),Z5657,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R (R Z7434 u16 16) u28 28) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3614,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,Z4953,Z1105,Z1105⟩,⟨(R u103 Z1809 103),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),(R Z7510 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z398,Z3856,Z398,Z398⟩,⟨Z1239,(R (R Z5106 u14 14) u78 78),Z1239,Z1239⟩,⟨Z1963,(R Z6841 u44 44),Z1963,Z1963⟩,Z2776⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4254,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1402,Z5281,Z1402,Z1402⟩,⟨(R Z2158 u44 44),(R (R Z7197 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3392,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z988,(R Z4819 u106 106),Z988,Z988⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5733 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2492 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z277,Z3649,Z277,Z277⟩,⟨Z1134,Z4993,Z1134,Z1134⟩,⟨Z1846,Z6350,Z1846,Z1846⟩,⟨(R u60 Z2637 60),(R (R Z7633 u24 24) u28 28),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z469,(R (R Z4050 u14 14) u78 78),Z469,Z469⟩,⟨(R u29 Z1255 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2013 103),(R (R Z6933 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4350,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1450,Z5377,Z1450,Z1450⟩,⟨Z2229,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2229,Z2229⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨Z146,Z3488,Z146,Z146⟩,⟨Z1024,(R Z4869 u106 106),Z1024,Z1024⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5986 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z317,Z3733,Z317,Z317⟩,⟨(R Z1171 u24 24),(R (R Z5058 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1864,(R Z6626 u64 64),Z1864,Z1864⟩,⟨(R Z2680 u124 124),(R (R Z7711 u28 28) u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z522,(R (R Z4146 u14 14) u78 78),Z522,Z522⟩,⟨Z1342,(R (R Z5160 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2046,(R Z6952 u44 44),Z2046,Z2046⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4540,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1474 29),(R Z5489 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7401 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u126 Z3197 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31150 ok31150)
