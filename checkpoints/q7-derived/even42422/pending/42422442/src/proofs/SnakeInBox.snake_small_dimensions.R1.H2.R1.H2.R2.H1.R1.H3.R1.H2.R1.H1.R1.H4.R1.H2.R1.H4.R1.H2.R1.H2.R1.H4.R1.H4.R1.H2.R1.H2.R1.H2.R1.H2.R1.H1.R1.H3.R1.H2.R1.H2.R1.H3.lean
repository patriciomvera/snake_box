import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35096 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3227913) (lf 6493992585651732906004) (lf 90119)) (node (lf 794641) (lf 1080976073842098252) (lf 794641) (lf 794641)) (node (lf 2056381) (lf 131953073193006) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130504673351368752) (lf 2056395) (lf 2056395))) (node (node (lf 40133852274697) (lf 3260743) (lf 6789194542823244169252) (lf 40133852274697)) (node (lf 11611234443) (lf 95667175669776) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1071975468972752984) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 878285499884830736) (lf 9076843010646034153510) (lf 9346855575561)) (node (lf 26941189365777) (lf 918817892505059352) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551661581) (lf 1130494775330652172) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 6494001586253917896712) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782145171) (lf 810742501865848876) (lf 7969885260326791331908) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 123155772080156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 792718756635082774) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323383) (lf 9002803818478277361676) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335443) (lf 3359007) (lf 8560172037099036901396) (lf 1335443)) (node (lf 1466531) (lf 1144031961552699427) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 9371864822732938641460) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 140749300785200) (lf 8523604055) (lf 8523604055))) (node (node (lf 900803498022609028) (lf 3490135) (lf 9076626836764408348708) (lf 900803498022609028)) (node (lf 97318390292621) (lf 900799095949033488) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821732469624815622) (lf 123159664394326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 140754334580840) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 963877532305375248) (lf 8560172052492199690288) (lf 97316510998665)) (node (lf 7583703057) (lf 7379472334386467536924) (lf 7583703057) (lf 7583703057)) (node (lf 1663119) (lf 698139315632504846) (lf 1663119) (lf 1663119)) (node (lf 132507192107241) (lf 8560117987306438590472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677893641) (lf 810743601377476654) (lf 1153051260133146692) (lf 1677893641)) (node (lf 105015777091751) (lf 98967589650476) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 140747891458070) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852597305) (lf 9003056020057410568204) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 6789194535126662774806) (lf 13221568645)) (node (lf 127005875364007) (lf 7526956208386795044880) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341871) (lf 8265105215404137693238) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942040) (lf 140754334187576) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 95117487743115) (lf 3309923) (lf 9076843009546522525732) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 9372026932528314974224) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 1130485978969063432) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461640) (lf 5239505895649074839560) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 29139004497941) (lf 878307490654584856) (lf 9003056039848619868208) (lf 29139004497941)) (node (lf 1080969475564863632) (lf 98966515908636) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1974497) (lf 1071941932995690510) (lf 1974497) (lf 1974497)) (node (lf 141303419314353) (lf 8707836055084459556872) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 119307280490633) (lf 1008905283517022260) (lf 1153049062452035672) (lf 119307280490633)) (node (lf 35737953558581) (lf 7896125292435443646508) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385241) (lf 1062939682415673380) (lf 5973385241) (lf 5973385241)) (node (lf 115457101795695841518534718) (lf 8707655914397899292686) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 1153040261929697302) (lf 2617434119)) (node (lf 7046750217) (lf 85771570872336) (lf 7046750217) (lf 7046750217)) (node (lf 141300197728433) (lf 1008911876090396736) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990819) (lf 140754334285892) (lf 1990819) (lf 1990819))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7969822193439333613606) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 7527055291976643887128) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490495625) (lf 1130531058946473992) (lf 13490495625) (lf 13490495625)) (node (lf 132507057627309) (lf 1153002877594271752) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6641530511650192507012) (lf 864780749122306076) (lf 8560181064089500958776) (lf 6641530511650192507012)) (node (lf 93089501971846011145191444) (lf 8855337961075482624028) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 972862741596012564) (lf 14430134419) (lf 14430134419)) (node (lf 134706416615604) (lf 6789068428839538032652) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 846763051944411276) (lf 1008911880586788928) (lf 1153052362329145452) (lf 846763051944411276)) (node (lf 864792845495992472) (lf 7896026214343152943150) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761931) (lf 891803996086911014) (lf 761931) (lf 761931)) (node (lf 1157564758318907584) (lf 9002983963562884136974) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 8707601874500905631764) (lf 1106053)) (node (lf 4362313745) (lf 117653516222499) (lf 4362313745) (lf 4362313745)) (node (lf 2056383) (lf 8264961099116549947444) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1130512369932877872) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432583) (lf 3424585) (lf 8560081973902582349860) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 7379517363785671557136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926090784102505085681668) (lf 139651399532616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 1130538760896692312) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854089) (lf 774708755769425936) (lf 1153052357631524902) (lf 26939175854089)) (node (lf 7583703087) (lf 963853888913047576) (lf 7583703087) (lf 7583703087)) (node (lf 12249124504285601153036) (lf 882790748511567884) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911023) (lf 8707610875103090622472) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026202252887867526) (lf 918828887084204067) (lf 8560262135479863541828) (lf 7896026202252887867526)) (node (lf 1499191) (lf 139648446742556) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 1130511268676403222) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050111280365750) (lf 8707691942095406694412) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 872488965) (lf 3227941) (lf 9003056024455457079316) (lf 872488965)) (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 123157382692916) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 891813891691561016) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3359067) (lf 8560172045895129923620) (lf 13624254603)) (node (lf 130303739125901) (lf 9371846788543219826704) (lf 130303739125901) (lf 130303739125901)) (node (lf 15503909063) (lf 139652339056726) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 1130537662727225452) (lf 16040911047) (lf 16040911047))) (node (node (lf 792713258540826760) (lf 10939924496) (lf 7969885249331675054128) (lf 792713258540826760)) (node (lf 132503030849709) (lf 8264916049926136627228) (lf 132503030849709) (lf 132503030849709)) (node (lf 1958111) (lf 1130494775464869902) (lf 1958111) (lf 1958111)) (node (lf 16175194345) (lf 7305793433487435923464) (lf 16175194345) (lf 16175194345))) (node (node (lf 48932092846101) (lf 1008901984982138926) (lf 9002983994349209714758) (lf 48932092846101)) (node (lf 135802102669479) (lf 100067101294636) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 792723704772952100) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862825528) (lf 6125057700878335901710) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 9002803823975835500566) (lf 11074183301)) (node (lf 1035923583015338118) (lf 83572547584016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 17114341567) (lf 123157516910646) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 1130522266879852612) (lf 1925349) (lf 1925349))) (node (node (lf 86321394720901) (lf 3309933) (lf 1153051257985663012) (lf 86321394720901)) (node (lf 26941189316623) (lf 7084252369413516525592) (lf 26941189316623) (lf 26941189316623)) (node (lf 12101532535098123517960) (lf 1130494775062216712) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449976939) (lf 9002641686692668473352) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 1008895936929988632) (lf 9076861030542101807152) (lf 46732801187861)) (node (lf 12148170899) (lf 7896026204447548293148) (lf 12148170899) (lf 12148170899)) (node (lf 16174915785) (lf 140747891392526) (lf 16174915785) (lf 16174915785)) (node (lf 7986913395) (lf 9003056017858387312648) (lf 7986913395) (lf 7986913395))) (node (node (lf 972861642219094152) (lf 13087703092) (lf 9076870059731589120088) (lf 972861642219094152)) (node (lf 466999) (lf 963864884029325356) (lf 466999) (lf 466999)) (node (lf 5973286937) (lf 1098968479434702884) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099734106334) (lf 8560117990604973473806) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 1153049058022850582) (lf 10134560903)) (node (lf 3825508361) (lf 7527046280379342618640) (lf 3825508361) (lf 3825508361)) (node (lf 1153027620231151800) (lf 123158187999296) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 3539321) (lf 1153022670817132582) (lf 1171471)) (node (lf 131403384971431) (lf 98966247473176) (lf 131403384971431) (lf 131403384971431)) (node (lf 15638143177) (lf 1130534357481406472) (lf 15638143177) (lf 15638143177)) (node (lf 8855504637150434525356) (lf 8559964864919107715080) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810733704834072708) (lf 963856087935901724) (lf 8560262128882793775160) (lf 810733704834072708)) (node (lf 101716973740197) (lf 8265060165114212745244) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 1062934734143586324) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443539636) (lf 6789140486433576091660) (lf 16443539636) (lf 16443539636))) (node (node (lf 8117414155484147122316) (lf 12885450816) (lf 1153055660998295662) (lf 8117414155484147122316)) (node (lf 105565532897432) (lf 8265006131814288850990) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827037) (lf 1044926383417786406) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 9003056021156922195982) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1153018271562596372) (lf 1597573)) (node (lf 6510092305) (lf 1335380) (lf 6510092305) (lf 6510092305)) (node (lf 1400987) (lf 900818887158333492) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 1130531061630828592) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499205) (lf 3440973) (lf 9076590807967389319204) (lf 110510650499205)) (node (lf 59926672416781) (lf 8264961079325340647440) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026932878649893058) (lf 131955086458956) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274567) (lf 1130533264412213352) (lf 7047274567) (lf 7047274567))) (node (node (lf 3288473613) (lf 810737552788455440) (lf 7969822198936891752496) (lf 3288473613)) (node (lf 4362477613) (lf 117657945423896) (lf 4362477613) (lf 4362477613)) (node (lf 15906480325) (lf 1044920335097200652) (lf 15906480325) (lf 15906480325)) (node (lf 62129856946281) (lf 7231916385199915925512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910037) (lf 1008900885470511148) (lf 1153040265016705092) (lf 1677910037)) (node (lf 65424633159703) (lf 8264925065921484406828) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 1130522263792844822) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372058511608756486326) (lf 7969876222341210996748) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 6493992586751244533782) (lf 1409392645)) (node (lf 1026919682631049378) (lf 17046986878) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 1044936279022436408) (lf 2089183) (lf 2089183))) (node (node (lf 24740957921293) (lf 3375457) (lf 8707755005684329529380) (lf 24740957921293)) (node (lf 103915728511117) (lf 963849490866536464) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 139654083887216) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1099009161364930670) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 878287699444989976) (lf 9076689893756261417008) (lf 12013707411)) (node (lf 106114751766673) (lf 7379481341585722294300) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071978770662473870) (lf 882790748645785614) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194289) (lf 9002893888271801679880) (lf 16175194289) (lf 16175194289))) (node (node (lf 48932092846089) (lf 1144009973803499566) (lf 9076843028238220197958) (lf 48932092846089)) (node (lf 135801968320663) (lf 8855301941074556616748) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 882795697320525860) (lf 6510288983) (lf 6510288983)) (node (lf 1040507) (lf 6789149494732342476814) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3473719) (lf 8560117995003019984918) (lf 1105927)) (node (lf 3825524773) (lf 6641530507245635469328) (lf 3825524773) (lf 3825524773)) (node (lf 1581121) (lf 139650191573046) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1130533261996294212) (lf 1925351) (lf 1925351))) (node (node (lf 112710479126669) (lf 3285391) (lf 6789194543922755797030) (lf 112710479126669)) (node (lf 91276186993368266130636814) (lf 7895909108658213191704) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14564270279) (lf 1130504670667014152) (lf 14564270279) (lf 14564270279)) (node (lf 16040943787) (lf 7969633025762309292040) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371656237060) (lf 10201096216) (lf 1153056756349190192) (lf 83418980840616371656237060)) (node (lf 16308920467) (lf 7379562406379015110684) (lf 16308920467) (lf 16308920467)) (node (lf 16174915729) (lf 747682760227078164) (lf 16174915729) (lf 16174915729)) (node (lf 16577880243) (lf 9076861008551869251592) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 900819991971561526) (lf 9003074085033454960744) (lf 1286299)) (node (lf 466997) (lf 8855446056262632734764) (lf 466997) (lf 466997)) (node (lf 119311441666201) (lf 140748495478820) (lf 119311441666201) (lf 119311441666201)) (node (lf 9408965512754617893054) (lf 1153022669206519822) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 6789149506826970382372) (lf 11208351879)) (node (lf 7046897713) (lf 8855211853688846254096) (lf 7046897713) (lf 7046897713)) (node (lf 1597507) (lf 112163608428616) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1130537660177088582) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731956875) (lf 3359103) (lf 7969885243834116915238) (lf 9731956875)) (node (lf 8781505959783715651750) (lf 7379562404179991855128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262138234951729288) (lf 1130538755527983112) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999))) (node (node (lf 5838675991) (lf 1080971123422527516) (lf 9003056044246666379320) (lf 5838675991)) (node (lf 103916265447573) (lf 1008892084881096732) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762089264516544363790356) (lf 1130537656821645332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800663) (lf 9002749775282748817420) (lf 8523800663) (lf 8523800663))) (node (node (lf 237593) (lf 963880282359513160) (lf 237593) (lf 237593)) (node (lf 516147) (lf 8855337970971087274030) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 1071947981182058534) (lf 1810587) (lf 1810587)) (node (lf 3326211) (lf 9076861011850404134926) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 8560117993903508357140) (lf 1597575)) (node (lf 417827) (lf 1008923977362178134) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 918833285667848244) (lf 4362575925) (lf 4362575925)) (node (lf 123160135041180) (lf 1098975076504469552) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 7379382255801213173892) (lf 3424597) (lf 7969822192339821985828) (lf 7379382255801213173892)) (node (lf 90673421184014633310388236) (lf 864770298930003984) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1026932878448541828) (lf 1080987063388209236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 1130537662458789992) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956877) (lf 900827137522073616) (lf 9076626843361478115376) (lf 9731956877)) (node (lf 62126769446957) (lf 139648178307096) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886822541) (lf 1098963530625744908) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992432) (lf 8707655911099364409352) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410071) (lf 11544059948) (lf 9076843027138708570180) (lf 3825410071)) (node (lf 93696104703966975552176150) (lf 7527082324569524437036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 1071941933532561430) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815065) (lf 8560262104693537964044) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 6494001593950499291158) (lf 4630814725)) (node (lf 1368103) (lf 6346364587667236257808) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 109963377180726) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 1071957876786708536) (lf 17248821471) (lf 17248821471))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 9002983975657512042532) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 117657408552976) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745223) (lf 1130481580922486792) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161865) (lf 1130538762775740532) (lf 7584161865) (lf 7584161865))) (node (node (lf 7748434236364146507923) (lf 810737553325326360) (lf 9002983982254581809200) (lf 7748434236364146507923)) (node (lf 1080969475564880044) (lf 7379508363183486566428) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1679505) (lf 972862741193359374) (lf 1679505) (lf 1679505)) (node (lf 17248952557) (lf 8707754990291166740488) (lf 17248952557) (lf 17248952557))) (node (node (lf 101715094462601) (lf 98966985932852) (lf 9076897071433748742214) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 8855337969871575646252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 972867689868099620) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089087) (lf 1153012773601722382) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 8560181045397803286550) (lf 4764803079)) (node (lf 3288653833) (lf 7526974222785304559632) (lf 3288653833) (lf 3288653833)) (node (lf 141300197744825) (lf 109964048269376) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 1130537660042870852) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 3482023) (lf 9002803832771928522790) (lf 112711552835717)) (node (lf 91277957943850287122137102) (lf 9371648634557661675544) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119310502125705) (lf 1130512367248523272) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 5534689829625983565832) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321931657349) (lf 783715955829489692) (lf 9002893914660080746552) (lf 86321931657349)) (node (lf 31339638464533) (lf 8855301932278463594524) (lf 31339638464533) (lf 31339638464533)) (node (lf 16175079569) (lf 1130504671472320532) (lf 16175079569) (lf 16175079569)) (node (lf 7852679253) (lf 1153056753664835592) (lf 7852679253) (lf 7852679253))) (node (node (lf 1946329101) (lf 12215148598) (lf 9076897090125446414440) (lf 1946329101)) (node (lf 106115288719541) (lf 139649520484396) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311374549144) (lf 828753601303609382) (lf 119311374549144) (lf 119311374549144)) (node (lf 141303419248833) (lf 8707745986390446866446) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 8707610890496253411364) (lf 13356032135)) (node (lf 10920940896786848186376) (lf 7379481334988652527632) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 680003) (lf 1080973869248577608) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1044953871208480856) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222795) (lf 3473791) (lf 9076770953051996094502) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 7896107267041817853976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925323) (lf 698139315498287116) (lf 1925323) (lf 1925323)) (node (lf 132507192090799) (lf 8707601867903835865096) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118207768879251) (lf 1144000075715338268) (lf 9076861034940148318264) (lf 118207768879251)) (node (lf 103915996881045) (lf 8265105201110486532124) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 140754333892628) (lf 1761367) (lf 1761367)) (node (lf 113039213249465437307715638) (lf 6789194529629104635916) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 204817) (lf 13423370312) (lf 204817) (lf 204817)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1130538757541249062) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 7969669061156398088212) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3326217) (lf 7231862348601457147924) (lf 155659)) (node (lf 794689) (lf 13690830915) (lf 794689) (lf 794689)) (node (lf 1564851) (lf 139649654702126) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 882802294390292528) (lf 1663131) (lf 1663131))) (node (node (lf 4899086345) (lf 3293511) (lf 7231916400593078714404) (lf 4899086345)) (node (lf 15772000427) (lf 810727103401459728) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 9371954905720602493000) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1130534362850115672) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140973581) (lf 734172510832263184) (lf 1153049059096592422) (lf 1140973581)) (node (lf 62125695688749) (lf 8855355973274968883224) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124504285601153092) (lf 792718755963994124) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114718443) (lf 6789149491433807593480) (lf 17114718443) (lf 17114718443))) (node (node (lf 819738705199775878) (lf 819749701120606252) (lf 8560181070686570725444) (lf 819738705199775878)) (node (lf 9002839869819446395028) (lf 9371954881531346681884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 1130500273559961622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310192311) (lf 9076590794773249785868) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3440927) (lf 8560181044298291658772) (lf 1597587)) (node (lf 1351717) (lf 1144031961552699459) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 12080283700) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 140754334122032) (lf 778327) (lf 778327))) (node (node (lf 1006739467) (lf 3178841) (lf 1153022670682914852) (lf 1006739467)) (node (lf 130304007577771) (lf 8265042144118633463824) (lf 130304007577771) (lf 130304007577771)) (node (lf 12027736550504384708614) (lf 9371954913417183887446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 1071986464089030764) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940489) (lf 1008913528579162128) (lf 8707746005082144538672) (lf 9731940489)) (node (lf 62126769446929) (lf 7527046286976412385308) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827015) (lf 698140415144149006) (lf 1827015) (lf 1827015)) (node (lf 141303419363565) (lf 8707691939896383438856) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825410069) (lf 819750800632234030) (lf 1153055658179723332) (lf 3825410069)) (node (lf 105015777091735) (lf 9371756731943835041836) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 140754333909014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852466233) (lf 8781713105571002810380) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 7305703369191469744150) (lf 10000375941)) (node (lf 127005338427527) (lf 684626313834856464) (lf 127005338427527) (lf 127005338427527)) (node (lf 1040447) (lf 8855401025763917086774) (lf 1040447) (lf 1040447)) (node (lf 843811) (lf 891820488761327684) (lf 843811) (lf 843811))) (node (node (lf 112709673787531) (lf 3342691) (lf 1153049058962374692) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 139647641436176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 738675560167014408) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 5460866824533992112136) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 9076843016143592292400) (lf 46731190542357)) (node (lf 1466419) (lf 7379517370382741323804) (lf 1466419) (lf 1466419)) (node (lf 1843345) (lf 1130534357884059662) (lf 1843345) (lf 1843345)) (node (lf 16175145137) (lf 9002983960264349253640) (lf 16175145137) (lf 16175145137))) (node (node (lf 119309428007061) (lf 1080962877555081268) (lf 9003074076237361938520) (lf 119309428007061)) (node (lf 3825655861) (lf 8265060173910305767468) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 1130533259848810532) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953199) (lf 9002803819577788989454) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 8707908120375079010326) (lf 4764917767)) (node (lf 3825606693) (lf 6420241635954756255760) (lf 3825606693) (lf 3825606693)) (node (lf 141300197695665) (lf 12885590080) (lf 141300197695665) (lf 141300197695665)) (node (lf 8929278100447367282850) (lf 972886381565771846) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046286980976582794) (lf 3408249) (lf 8560118003799113007142) (lf 7527046286980976582794)) (node (lf 131403519221927) (lf 783709903683698712) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906181) (lf 1062934733338279944) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307497500845) (lf 6493929528659879837704) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 702645114753925252) (lf 878307490923020316) (lf 8707755016679445807160) (lf 702645114753925252)) (node (lf 93091568025198314593337380) (lf 109961632350236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309182611) (lf 1130522263658627092) (lf 16309182611) (lf 16309182611)) (node (lf 16443654324) (lf 8559955859918876213260) (lf 16443654324) (lf 16443654324))) (node (node (lf 990878240020267148) (lf 1008913531800387648) (lf 9076897092324469669996) (lf 990878240020267148)) (node (lf 105565532897460) (lf 8264961095818015064110) (lf 105565532897460) (lf 105565532897460)) (node (lf 778315) (lf 1130512369261789222) (lf 778315) (lf 778315)) (node (lf 1157564758318907584) (lf 9076770939857856561166) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 8560081965106489327636) (lf 1138821)) (node (lf 6509797393) (lf 117660831105108) (lf 6509797393) (lf 6509797393)) (node (lf 1466539) (lf 100067638165556) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 972874286937866288) (lf 6510321741) (lf 6510321741))) (node (node (lf 110510650499207) (lf 3457353) (lf 8707655926492527198244) (lf 110510650499207)) (node (lf 1417261) (lf 7527091316375616405520) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 13690896460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 140751985139800) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3288473615) (lf 878296495001272336) (lf 9076897053841562697766) (lf 3288473615)) (node (lf 35737416622097) (lf 1008889885857841176) (lf 35737416622097) (lf 35737416622097)) (node (lf 12249124504285601103884) (lf 891797947766325260) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17114718383) (lf 9002758780282980319240) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870386017198214) (lf 918828892922937388) (lf 8707836088069808390212) (lf 963870386017198214)) (node (lf 31339772698647) (lf 6641611587432091074604) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 891797948437413910) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050111280234678) (lf 9002839847275296391180) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 9003074038853966594068) (lf 1409359877)) (node (lf 125906229502117) (lf 16107462768) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 9371954894725486215220) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 1130512370469748792) (lf 17114603743) (lf 17114603743))) (node (node (lf 11476787339) (lf 3391835) (lf 8707745998485074772004) (lf 11476787339)) (node (lf 103915728511141) (lf 918813494458548240) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430036103) (lf 131956428636256) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 1108015261108060268) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 9664225296) (lf 8560181059691454447664) (lf 1204243)) (node (lf 106114751783057) (lf 8855211860285916020764) (lf 106114751783057) (lf 106114751783057)) (node (lf 1826959) (lf 792718756098211854) (lf 1826959) (lf 1826959)) (node (lf 132507192074417) (lf 7969876220142187741192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410057) (lf 1080959579020197934) (lf 1153040265150922822) (lf 3825410057)) (node (lf 135802102669463) (lf 7527136367765052981292) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 1130500274499485732) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693418338862694456) (lf 6493992582353198022670) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 9076590800270807924758) (lf 13221666949)) (node (lf 1035927981061849222) (lf 9371630615761105649680) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819292335) (lf 9371954895824997842998) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1044942876092203076) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743109) (lf 3342701) (lf 9076897052742051069988) (lf 95117487743109)) (node (lf 61026184060967) (lf 7379400274593406222360) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512069) (lf 792718755695558664) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 6051171642093026263048) (lf 16040960235) (lf 16040960235))) (node (node (lf 83417800140907063963435012) (lf 1008913529116033048) (lf 1153051258790969392) (lf 83417800140907063963435012)) (node (lf 16308936883) (lf 8264961085922410414108) (lf 16308936883) (lf 16308936883)) (node (lf 13758963857) (lf 140754333843470) (lf 13758963857) (lf 13758963857)) (node (lf 16577896691) (lf 9076842994153359736840) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878684850667668) (lf 1144013272338382900) (lf 9076897081329353392216) (lf 972878684850667668)) (node (lf 4362543157) (lf 1008900880974118956) (lf 4362543157) (lf 4362543157)) (node (lf 103971162662587912732344344) (lf 1130537657895387172) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445881521099734106302) (lf 8707691943194918322190) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 9076861016248450646038) (lf 11208302727)) (node (lf 7046897701) (lf 774698306382430224) (lf 7046897701) (lf 7046897701)) (node (lf 1153027620231151792) (lf 131954281152576) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258181) (lf 1062958374113345606) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154255887) (lf 3187075) (lf 7305793449980110340134) (lf 3154255887)) (node (lf 131404458746023) (lf 9371756720948718764056) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564270217) (lf 1098963530357309448) (lf 14564270217) (lf 14564270217)) (node (lf 1080994218401956012) (lf 8707538817509052563464) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 810733705035423876) (lf 963856087936163868) (lf 9002983986652628320312) (lf 810733705035423876)) (node (lf 101716973740181) (lf 8855355975473992138780) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 1071941933398343700) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 7231862344203410636812) (lf 2023543) (lf 2023543))) (node (node (lf 188431) (lf 13087801408) (lf 1153056760912593012) (lf 188431)) (node (lf 105565532881048) (lf 8855301942174068244526) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810643) (lf 1130531060959739942) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 9076842997451894620174) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 7231952420594004721684) (lf 1138823)) (node (lf 303139) (lf 688195) (lf 303139) (lf 303139)) (node (lf 2056363) (lf 8265042163909842763828) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1062946279485440048) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187370117) (lf 3490125) (lf 1153018272636338212) (lf 110511187370117)) (node (lf 59926403915789) (lf 100065222246416) (lf 59926403915789) (lf 59926403915789)) (node (lf 918844288368394372) (lf 139651667968076) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274535) (lf 1071984265065775208) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288473609) (lf 864780748316999696) (lf 8560118009296671146032) (lf 3288473609)) (node (lf 3288702993) (lf 8855446045267516456984) (lf 3288702993) (lf 3288702993)) (node (lf 13758931085) (lf 1130531059214909452) (lf 13758931085) (lf 13758931085)) (node (lf 62129856946225) (lf 7305703361494888349704) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13745439023113) (lf 1008913530458210348) (lf 8707908145663846449220) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 8855220876281263800364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415255) (lf 1044920335768289302) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913385) (lf 8560172032700990390284) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 8560027923010472411158) (lf 2483134469)) (node (lf 1026915284114751620) (lf 17046683715) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592303) (lf 105565330604086) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130531062167699512) (lf 1843297) (lf 1843297))) (node (node (lf 42333143965709) (lf 3408225) (lf 9002902910864219226148) (lf 42333143965709)) (node (lf 130304007577741) (lf 1080943082922999824) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166964805) (lf 698134917183275016) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 1130537662861443182) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 774708756306296856) (lf 1153030368069730352) (lf 14161191059)) (node (lf 132504104607917) (lf 783712102706954268) (lf 132504104607917) (lf 132504104607917)) (node (lf 1679561) (lf 1130511268139532302) (lf 1679561) (lf 1679561)) (node (lf 141303419347177) (lf 1153029265873731592) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84122774184073) (lf 819754099167117364) (lf 1153049061244076102) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1130511269615927332) (lf 5973401673) (lf 5973401673)) (node (lf 2089211) (lf 8560036925811680657422) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 8707691947592964833302) (lf 1006706695)) (node (lf 2617548809) (lf 6715317483540607893520) (lf 2617548809) (lf 2617548809)) (node (lf 4362543153) (lf 900825484228100160) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1071964473856475204) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3375473) (lf 7969786164642314584102) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 8264843990133075312664) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012103) (lf 882790748243132424) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023324234301610) (lf 8559928836122088685576) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321931657363) (lf 13087473688) (lf 7305793459875714990136) (lf 86321931657363)) (node (lf 8929043885775664726162) (lf 7527136358968959959068) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16175079625) (lf 1130494775867523092) (lf 16175079625) (lf 16175079625)) (node (lf 16309182643) (lf 1153051256106614792) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269907) (lf 100066497560630) (lf 9076861061328427384936) (lf 1269907)) (node (lf 4362543129) (lf 123156845821996) (lf 4362543129) (lf 4362543129)) (node (lf 123709622395033) (lf 140754334023716) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304358904033) (lf 7305793436785970806798) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 7305658340891777351716) (lf 13355835527)) (node (lf 7046832137) (lf 94567664025616) (lf 7046832137) (lf 7046832137)) (node (lf 565315) (lf 9371864833728054919240) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1130538759688732742) (lf 7852564549) (lf 7852564549))) (node (node (lf 96216999387271) (lf 3383707) (lf 8560181054193896308774) (lf 96216999387271)) (node (lf 8781442908838841073806) (lf 8265006119719660945432) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679563) (lf 140747891343368) (lf 1679563) (lf 1679563)) (node (lf 69826572574827) (lf 6789140484234552836104) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5838921751) (lf 10940022812) (lf 9076843020541638803512) (lf 5838921751)) (node (lf 101716973625493) (lf 1080949679992766492) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 1107970730417373204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 6494001588452941152268) (lf 8523800631) (lf 8523800631))) (node (node (lf 237585) (lf 963880277192015939) (lf 237585) (lf 237585)) (node (lf 516139) (lf 109962840309806) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 1130534359494672422) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 1153051256509267982) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3162391) (lf 8707691946493453205524) (lf 1204363)) (node (lf 1351843) (lf 1080981565829988419) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 7896125296833490157620) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1130537658700693552) (lf 6510338135) (lf 6510338135))) (node (node (lf 900799099506311300) (lf 3359063) (lf 8560118002699601379364) (lf 900799099506311300)) (node (lf 90673421238059478307651596) (lf 8265006115321614434320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 15033172052) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1108013062084804712) (lf 7986798663) (lf 7986798663))) (node (node (lf 97316511015049) (lf 918841536031588368) (lf 1153022671488221232) (lf 97316511015049)) (node (lf 62125695672337) (lf 6420241642551826022428) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854107422429315212) (lf 1107970729880502284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171696) (lf 9002803816279254106120) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5972893719) (lf 11543273516) (lf 1153049061109858372) (lf 5972893719)) (node (lf 93696104730989123407757334) (lf 810742496564248620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 1130537656955863062) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986815033) (lf 8707836057283482812428) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 7969741119849947774998) (lf 9463472261)) (node (lf 3691372583) (lf 6641512492847125954576) (lf 3691372583) (lf 3691372583)) (node (lf 516151) (lf 112162400469046) (lf 516151) (lf 516151)) (node (lf 15101305049) (lf 1130534360702631992) (lf 15101305049) (lf 15101305049))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 1153040262869221412) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 8855446040869469945872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964745) (lf 698139315229851656) (lf 48933166964745) (lf 48933166964745)) (node (lf 860233) (lf 140753864188020) (lf 860233) (lf 860233))) (node (node (lf 1220629) (lf 819744752580083736) (lf 9076770958549554233392) (lf 1220629)) (node (lf 1080961229026328720) (lf 7527082315773431414812) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1843401) (lf 1044920335231418382) (lf 1843401) (lf 1843401)) (node (lf 141303419347121) (lf 9002902895471056437256) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119307280507017) (lf 107214463991860) (lf 8707908156658962727000) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 109962706092076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 1130522264732368932) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902529086) (lf 6789194530728616263694) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1543626759) (lf 3440955) (lf 1153030366324899862) (lf 1543626759)) (node (lf 7046832167) (lf 702640712344371216) (lf 7046832167) (lf 7046832167)) (node (lf 141300197744817) (lf 918839882737614912) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925315) (lf 1107993270875504708) (lf 1925315) (lf 1925315))) (node (node (lf 112711552966797) (lf 3506545) (lf 9076590809066900946982) (lf 112711552966797)) (node (lf 97318524510375) (lf 7895981166252251250712) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147913) (lf 972862740790706184) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 6789068426640514777096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339658901) (lf 878297595318222876) (lf 9076680890955053170744) (lf 99516339658901)) (node (lf 64325255864357) (lf 105563585773596) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069563076752) (lf 882790749048438804) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 7852564565) (lf 6051171644292049518604) (lf 7852564565) (lf 7852564565))) (node (node (lf 10478164998020038557708) (lf 1144014371850010678) (lf 1153055660595642472) (lf 10478164998020038557708)) (node (lf 101717107974297) (lf 8264952088618760306734) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905540248) (lf 1130504672680280102) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304291786976) (lf 7969885230639977381902) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 9002758795676143108132) (lf 7305658333200028598407)) (node (lf 1400875) (lf 783705505637187600) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 13422461000) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1130531064315183192) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3506559) (lf 1153040263003439142) (lf 11745222791)) (node (lf 1450033) (lf 8265042148516679974936) (lf 1450033) (lf 1450033)) (node (lf 1663115) (lf 698140415009931276) (lf 1663115) (lf 1663115)) (node (lf 132507192058031) (lf 9002749773083725561864) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615582834823) (lf 1144021518205829148) (lf 1153051259327840312) (lf 100615582834823)) (node (lf 134702322458773) (lf 117658213859356) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 738675561106538518) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421719) (lf 7969786150348663422988) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 532505) (lf 1144024264971190339) (lf 532505) (lf 532505)) (node (lf 1548467) (lf 8855446057362144362542) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 140748629696550) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 8707538824106122330132) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286739) (lf 3178765) (lf 7969732111551181389844) (lf 286739)) (node (lf 1946361873) (lf 13691805772) (lf 1946361873) (lf 1946361873)) (node (lf 1564843) (lf 7527091336166825705524) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1130511270421233712) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 4899151881) (lf 3342663) (lf 7305703376888051138596) (lf 4899151881)) (node (lf 11745452171) (lf 8264952072126085890064) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 131954818023496) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1098997066737025112) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854093) (lf 702640711203520528) (lf 9076861025044543668262) (lf 26939175854093)) (node (lf 4362477615) (lf 112160387203096) (lf 4362477615) (lf 4362477615)) (node (lf 12249052438445024641036) (lf 828747552983023628) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943791) (lf 7969741112153366380552) (lf 16040943791) (lf 16040943791))) (node (node (lf 963853893275631750) (lf 864785697394393132) (lf 8707755023276515573828) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 131951865233436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 828747553654112278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805189939383) (lf 7969822179145682452492) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 8560262109091584475156) (lf 7158066364012550996100)) (node (lf 3557138469) (lf 15033720928) (lf 3557138469) (lf 3557138469)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 882806692436803640) (lf 1040479) (lf 1040479))) (node (node (lf 9597722763) (lf 3211609) (lf 7305793448880598712356) (lf 9597722763)) (node (lf 95119232770189) (lf 8855337954478412857360) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430052551) (lf 131955757547606) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 1130534364192292972) (lf 15638257831) (lf 15638257831))) (node (node (lf 11879456909) (lf 1080953530431176720) (lf 9002893910262034235440) (lf 11879456909)) (node (lf 106114751783085) (lf 774704903452196892) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958087) (lf 738675560569667598) (lf 1958087) (lf 1958087)) (node (lf 16175194349) (lf 9002839845076273135624) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972893717) (lf 864786796906020910) (lf 8560262136579375169606) (lf 5972893717)) (node (lf 135802505339063) (lf 7527091331768779194412) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 747687708499165220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7047159865) (lf 9003074034455920082956) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 7969786155846221561878) (lf 11074117765)) (node (lf 819750800901554310) (lf 8264825971336519286800) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575607) (lf 117659958689846) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1130512371275055172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 3178861) (lf 9003074047650059616292) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 6346382606463792283672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745161) (lf 1130493675550572552) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957033582792) (lf 8559919828922833928200) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 46732801155093) (lf 107212584943640) (lf 1153049059767681072) (lf 46732801155093)) (node (lf 3691421747) (lf 7527091322972686172188) (lf 3691421747) (lf 3691421747)) (node (lf 1974417) (lf 1098963530759962638) (lf 1974417) (lf 1974417)) (node (lf 17248952497) (lf 1153040260990173192) (lf 17248952497) (lf 17248952497))) (node (node (lf 119309428007049) (lf 12080930868) (lf 9076861052532334362712) (lf 119309428007049)) (node (lf 3825655861) (lf 8855355984270085161004) (lf 3825655861) (lf 3825655861)) (node (lf 53332287234073) (lf 1071946881670430756) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358953151) (lf 1153018271159943182) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 9003056025554968707094) (lf 4765048839)) (node (lf 3288637449) (lf 7084324422609508073488) (lf 3288637449) (lf 3288637449)) (node (lf 869299194305118384) (lf 117660629778496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1130522267014070342) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 8707691956389057855526) (lf 7527046286980775231620)) (node (lf 105015240155279) (lf 95667712540696) (lf 105015240155279) (lf 105015240155279)) (node (lf 119310502109321) (lf 1130533257969762312) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994218402152652) (lf 6789077433839769534472) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 810733705035423890) (lf 900805692213452828) (lf 9002902921859335503928) (lf 810733705035423890)) (node (lf 93091568025198314593337364) (lf 918820091528314908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089988771729391762) (lf 1044920335634071572) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 134706416615604) (lf 6125057699778824273932) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 990895282651873428) (lf 1080969474624847936) (lf 1153055660864077932) (lf 990895282651873428)) (node (lf 864792845495992472) (lf 8855256906177794457646) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 972868789379727398) (lf 680011) (lf 680011)) (node (lf 141303352131776) (lf 1153040261392826382) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 8707655917696434176020) (lf 1204357)) (node (lf 6509764625) (lf 123158389325908) (lf 6509764625) (lf 6509764625)) (node (lf 1466523) (lf 8265006135112823734324) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 1130522265537675312) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370119) (lf 3375437) (lf 8781442902787499622436) (lf 110511187370119)) (node (lf 26941055082509) (lf 819734302656217104) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115941660810297348) (lf 117661435084876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 140754334449752) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 783715955024183312) (lf 1153055656166457382) (lf 1140957193)) (node (lf 62126769446959) (lf 10201235480) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980293) (lf 1130512367516958732) (lf 13758980293) (lf 13758980293)) (node (lf 9372026984762366017710) (lf 1153012773199069192) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870385950048390) (lf 918841537910636588) (lf 9002983993249698086980) (lf 963870385950048390)) (node (lf 65424767508519) (lf 7084333445201925619756) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 1130512368188047382) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 1153022669072302092) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 9076861015148939018260) (lf 2483101701)) (node (lf 125906229436549) (lf 16107044931) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058205) (lf 131953475846196) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 972878684984377400) (lf 1827031) (lf 1827031))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 7969885242734605287460) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 8265060158517142978576) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503777927) (lf 9372026976508780085344) (lf 15503777927) (lf 15503777927)) (node (lf 16577781959) (lf 1130538762238869612) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 13087408144) (lf 8707755012281399296048) (lf 1543675923)) (node (lf 132504104607919) (lf 94568469331996) (lf 132504104607919) (lf 132504104607919)) (node (lf 1958031) (lf 1130500273023090702) (lf 1958031) (lf 1958031)) (node (lf 17248952559) (lf 8560172030501967134728) (lf 17248952559) (lf 17248952559))) (node (node (lf 5972893705) (lf 1080971124630487086) (lf 8707908146763358076998) (lf 5972893705)) (node (lf 135801968418983) (lf 864785692092792876) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 828752501791981604) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338057388088) (lf 1153011674090078222) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 1153018271696814102) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 6346382602065745772560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 131953610063926) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 1130531062973005892) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787525) (lf 3162479) (lf 1153055656032239652) (lf 112709673787525)) (node (lf 61026184060943) (lf 7526974227183351070744) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 1130500272620437512) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 6124958618387998687240) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980732527781374738436) (lf 10200834072) (lf 1153052358302613552) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 100066027552796) (lf 12282388627) (lf 12282388627)) (node (lf 16175079629) (lf 698140415546802196) (lf 16175079629) (lf 16175079629)) (node (lf 16443662515) (lf 1153049057083326472) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667656) (lf 1144021519816441908) (lf 1153055659521900632) (lf 972878684850667656)) (node (lf 4362543157) (lf 11543412780) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509769) (lf 1107975678689460260) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445881521099733975230) (lf 9002839848374808018958) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 1153051257046138902) (lf 13355786375)) (node (lf 7046733833) (lf 7895981161854204739600) (lf 7046733833) (lf 7046733833)) (node (lf 1153027620231119024) (lf 139650862661696) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852630117) (lf 1130533262130511942) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 7969876236634862157862) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 8264961083723387158552) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638012041) (lf 1130537656016338952) (lf 15638012041) (lf 15638012041)) (node (lf 1067481769849749676) (lf 1153003977105915912) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 9076770962947600744504) (lf 1237015)) (node (lf 99517816152213) (lf 112160655638556) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 1130534358286712852) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800691) (lf 7969732107153134878732) (lf 8523800691) (lf 8523800691))) (node (node (lf 4228046863) (lf 1144019869408149568) (lf 4228046863) (lf 4228046863)) (node (lf 499763) (lf 105564793733166) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 1062940781927301158) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 1153049057485979662) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 7305739396888977145876) (lf 1204359)) (node (lf 319523) (lf 1597524) (lf 319523) (lf 319523)) (node (lf 2056347) (lf 8855337974269622157364) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 1130533260654116912) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187435657) (lf 3375445) (lf 7231952429390097743908) (lf 110511187435657)) (node (lf 90671650296583557193433100) (lf 9371765723749927010320) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412634141899923931268) (lf 1008923970718318676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 1130534363923857512) (lf 7986864231) (lf 7986864231))) (node (node (lf 10035244958226898321416) (lf 864770297789153296) (lf 8707691961886615994416) (lf 10035244958226898321416)) (node (lf 7583703085) (lf 123155503644696) (lf 7583703085) (lf 7583703085)) (node (lf 14832738445) (lf 1062934733606715404) (lf 14832738445) (lf 14832738445)) (node (lf 62129856913457) (lf 7969786148149640167432) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48929945346069) (lf 1080958479508570156) (lf 8781695121958818873412) (lf 48929945346069)) (node (lf 93696104730989123407855654) (lf 95669054717996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1130531059885998102) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913369) (lf 7969885229540465754124) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630618117) (lf 3375401) (lf 8707601875600417259542) (lf 4630618117)) (node (lf 1026919682161262724) (lf 17047249022) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 532543) (lf 8265042165009354391606) (lf 532543) (lf 532543)) (node (lf 1585320401457348696) (lf 1062950677531951160) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217707533) (lf 3440993) (lf 8560262117887677497380) (lf 42334217707533)) (node (lf 103915460010125) (lf 9664364560) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 1130480481410842632) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 1108016360619688046) (lf 7584161865) (lf 7584161865))) (node (node (lf 12013723795) (lf 783715955561054232) (lf 8560262124484747264048) (lf 12013723795)) (node (lf 132503030833297) (lf 8264925057125391384604) (lf 132503030833297) (lf 132503030833297)) (node (lf 1843405) (lf 891797947900542990) (lf 1843405) (lf 1843405)) (node (lf 16175177961) (lf 7969885227341442498568) (lf 16175177961) (lf 16175177961))) (node (node (lf 101715094462613) (lf 864790095440904244) (lf 9076861042636729712710) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 7527172396562072010796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 891802896575283236) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056435) (lf 8707610878401625505806) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3522871) (lf 9076626829067826954262) (lf 1543577607)) (node (lf 7046750245) (lf 7084252365015470014480) (lf 7046750245) (lf 7046750245)) (node (lf 11806208975238779568176) (lf 7896107289032050409536) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 1130534361507938372) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049477) (lf 3408241) (lf 8560081975002093977638) (lf 95118293049477)) (node (lf 91277957880799342247591950) (lf 8855139800492854706200) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13490512009) (lf 1130511267736879112) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 8707502788712033533960) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190675) (lf 1144003925751349272) (lf 7969876246530466807864) (lf 99516071190675)) (node (lf 1482805) (lf 864776895999770652) (lf 1482805) (lf 1482805)) (node (lf 15101141137) (lf 792718756500865044) (lf 15101141137) (lf 15101141137)) (node (lf 9224480056519836713138) (lf 9076897037348888281096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 963870386754863158) (lf 1153051262549065832) (lf 1269899)) (node (lf 532537) (lf 9371954890327439704108) (lf 532537) (lf 532537)) (node (lf 123159866687688) (lf 792724804284579878) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304358904001) (lf 7969876223440722624526) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 7969741127546529169444) (lf 11208417415)) (node (lf 7046897673) (lf 9371720687753653223440) (lf 7046897673) (lf 7046897673)) (node (lf 581699) (lf 963880277192114248) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 140750777180230) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956871) (lf 3408255) (lf 8560262118987189125158) (lf 9731956871)) (node (lf 8781505959783715651726) (lf 105563317338136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 140754333794312) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 7969732104954111623176) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517546404981246148614) (lf 10469531676) (lf 1153049060304551992) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 10469670940) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974708232082422267924) (lf 1130538756333289492) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986667575) (lf 8560036924712169029644) (lf 7986667575) (lf 7986667575))) (node (node (lf 532509) (lf 1080973872671359048) (lf 532509) (lf 532509)) (node (lf 417835) (lf 112161863598126) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1098969578946330662) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 1153052356020912142) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 3277079) (lf 1153022669609173012) (lf 1335435)) (node (lf 1368227) (lf 14362001475) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 8265060178308352278580) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1107982275759226928) (lf 8523620447) (lf 8523620447))) (node (node (lf 900803497552822404) (lf 3408215) (lf 8707691955289546227748) (lf 900803497552822404)) (node (lf 90673421238059478307602444) (lf 8855301925681393827856) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027664485213765386246) (lf 16107044948) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6912794663) (lf 1130538761970434152) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956873) (lf 79170474893328) (lf 7305793455477668479024) (lf 9731956873)) (node (lf 4362477585) (lf 6641602571436743295004) (lf 4362477585) (lf 4362477585)) (node (lf 1663175) (lf 140747891376140) (lf 1663175) (lf 1663175)) (node (lf 1657386792662138928) (lf 1153018270757289992) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 31337759301641) (lf 13087637548) (lf 9003074065242245660740) (lf 31337759301641)) (node (lf 101717107957927) (lf 7896017206044386557996) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1107970730551590934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986683961) (lf 9002983962463372509196) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 10000343173) (lf 3506477) (lf 8560036930209727168534) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 7084234350616960499728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 9371864823832450269238) (lf 8523341879) (lf 8523341879)) (node (lf 17248821469) (lf 1130537659237564472) (lf 17248821469) (lf 17248821469))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 8707908128071660404772) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 123154966773776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 1130484879457419272) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 140754334679156) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 29138736029715) (lf 864780748853870616) (lf 1153040263674527792) (lf 29138736029715)) (node (lf 8855301943827497320592) (lf 810733700471226396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1974473) (lf 1130531059349127182) (lf 1974473) (lf 1974473)) (node (lf 16175177905) (lf 1153030365385375752) (lf 16175177905) (lf 16175177905))) (node (node (lf 119309428007063) (lf 963869282075697204) (lf 9003056061838852423768) (lf 119309428007063)) (node (lf 9076653868811560468630) (lf 9371846803936382615596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 1044925283906158628) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902398014) (lf 7969786151448175050766) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617368583) (lf 3473723) (lf 8560262110191096102934) (lf 2617368583)) (node (lf 3825524745) (lf 8264843985735028801552) (lf 3825524745) (lf 3825524745)) (node (lf 106115557171377) (lf 8265060184905422045248) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925283) (lf 1130538759554515012) (lf 1925283) (lf 1925283))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 1153018272770555942) (lf 6346382602072256233604)) (node (lf 131403519221931) (lf 8264916047727113371672) (lf 131403519221931) (lf 131403519221931)) (node (lf 14564270277) (lf 1130522262853320712) (lf 14564270277) (lf 14564270277)) (node (lf 130307900154029) (lf 7969660047360073564168) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190661) (lf 810737553593761820) (lf 1153029269094957112) (lf 99516071190661)) (node (lf 64325255864341) (lf 7896107269240841109532) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 891797948303196180) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 8559928838321111941132) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914386137229) (lf 900827140743299136) (lf 1153056760107286632) (lf 103914386137229)) (node (lf 106115288719513) (lf 98967723868206) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866572952) (lf 882796796832153638) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304291786944) (lf 8560181040999756775438) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 1122313) (lf 3211591) (lf 9076545771971115532324) (lf 1122313)) (node (lf 3154485291) (lf 8264925050528321617936) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 117661166649416) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1062968269717995608) (lf 15638241445) (lf 15638241445))) (node (node (lf 783705509597364358) (lf 3539327) (lf 8707908129171172032550) (lf 783705509597364358)) (node (lf 3288719405) (lf 8855337958876459368472) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 738675560435449868) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 9076536749378697986056) (lf 17114734831) (lf 17114734831))) (node (node (lf 118207768879239) (lf 783720904101576748) (lf 9076897063737167347768) (lf 118207768879239)) (node (lf 6936804533563976614036) (lf 9371909845535072895004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 747682760361295894) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310421687) (lf 8560081960708442816524) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 794649) (lf 112155823800355) (lf 794649) (lf 794649)) (node (lf 1548459) (lf 123156980039726) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 140754334040102) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 1153003977911222292) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 8560027921910960783380) (lf 77978150488493595035746308)) (node (lf 6509797401) (lf 1144026463994478659) (lf 6509797401) (lf 6509797401)) (node (lf 1564827) (lf 7896026217641687826484) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 891809493645049904) (lf 1810525) (lf 1810525))) (node (node (lf 79791760533807327459983364) (lf 3408201) (lf 7969786163542802956324) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 98965710602256) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943860034904130) (lf 9372026963314640552008) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 1130537661385048152) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973577) (lf 878287698908119056) (lf 1153051258119880742) (lf 1140973577)) (node (lf 3288719377) (lf 9371864807339775852568) (lf 3288719377) (lf 3288719377)) (node (lf 12249124496039062568972) (lf 1130504670935449612) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718439) (lf 8560036922513145774088) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870386017198226) (lf 900827139401121836) (lf 1153030369411907652) (lf 963870386017198226)) (node (lf 9002857885867424645268) (lf 9372026939125384740892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 882790749182656534) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050111280365782) (lf 8560117989505461846028) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1089541) (lf 3178789) (lf 8707836061681529323540) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 15033172035) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 8855446060660679245876) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1130511270958104632) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476770955) (lf 3277145) (lf 7969876235535350530084) (lf 11476770955)) (node (lf 130303739125925) (lf 109960827043856) (lf 130303739125925) (lf 130303739125925)) (node (lf 118210990497927) (lf 9372026971011221946454) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 1099008061853302892) (lf 16577847527) (lf 16577847527))) (node (node (lf 11879456905) (lf 1080971122617221136) (lf 1153029268558086192) (lf 11879456905)) (node (lf 97318524526737) (lf 7895981168451274506268) (lf 97318524526737) (lf 97318524526737)) (node (lf 1630351) (lf 747682759824424974) (lf 1630351) (lf 1630351)) (node (lf 141303419363561) (lf 1153022668803866632) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 48929945329673) (lf 107214061338670) (lf 8707836089169320017990) (lf 48929945329673)) (node (lf 101717107859607) (lf 8264961094718503436332) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1130494776941264932) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825560) (lf 9076861010750892507148) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 8560081966206000955414) (lf 13221601413)) (node (lf 1035927981531652258) (lf 8855121781696298680336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575599) (lf 8855446061760190873654) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 972885282054144068) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093899) (lf 3244397) (lf 9076861023945032040484) (lf 112710479093899)) (node (lf 1433647) (lf 6420169582758764707864) (lf 1433647) (lf 1433647)) (node (lf 12101532535098123534404) (lf 747682759421771784) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131957033566408) (lf 8707493781512778776584) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 29139004465157) (lf 963853888912908312) (lf 9003074054247129382960) (lf 29139004465157)) (node (lf 12282405043) (lf 819740899725983772) (lf 12282405043) (lf 12282405043)) (node (lf 15101173961) (lf 1130538755930636302) (lf 15101173961) (lf 15101173961)) (node (lf 1990771) (lf 8707908112678497615880) (lf 1990771) (lf 1990771))) (node (node (lf 828746454143238280) (lf 12080144436) (lf 1153051261475323992) (lf 828746454143238280)) (node (lf 4362543159) (lf 112161729380396) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 1130534359360454692) (lf 6510288921) (lf 6510288921)) (node (lf 141304358887647) (lf 7969822180245194080270) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 9076843001849941131286) (lf 9597689991)) (node (lf 7046832165) (lf 7379472327789397770256) (lf 7046832165) (lf 7046832165)) (node (lf 9445602264933595545776) (lf 8855446067257749012544) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980976582788) (lf 3449251) (lf 9076626837863919976486) (lf 7527046286980976582788)) (node (lf 96218744414351) (lf 8264952076524132401176) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595131529) (lf 1071941932593037320) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152620) (lf 7969669054559328321544) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 810731505810817156) (lf 107212853379100) (lf 1153030368606601272) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 7896125283639350624284) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610181) (lf 1130531059751780372) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706416615604) (lf 6493992581253686394892) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 990895282651873420) (lf 12886237248) (lf 1153056760375722092) (lf 990895282651873420)) (node (lf 101717040857240) (lf 100067235512366) (lf 101717040857240) (lf 101717040857240)) (node (lf 12765696389844770111562) (lf 1130522264866586662) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3162371) (lf 8707908115977032499214) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 9002803822876323872788) (lf 1335429)) (node (lf 6510092313) (lf 131952334995540) (lf 6510092313) (lf 6510092313)) (node (lf 2056371) (lf 105565196386356) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 1044931880975925296) (lf 6241820749) (lf 6241820749))) (node (node (lf 84122371432581) (lf 3391821) (lf 9002803831672416895012) (lf 84122371432581)) (node (lf 59926672416805) (lf 7896026197850478526480) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115943859833552900) (lf 123158993305676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1062977065811017832) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175837705) (lf 878297594512916496) (lf 1153056755678101542) (lf 26939175837705)) (node (lf 62125695688721) (lf 8265105198911463276568) (lf 62125695688721) (lf 62125695688721)) (node (lf 13758980237) (lf 972862741059141644) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 6789194527430081380360) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 963864884028997667) (lf 9076770969544670511172) (lf 1253401)) (node (lf 65424767508503) (lf 7527055302971760164908) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 972862741730230294) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050110474928310) (lf 7305793435686459179020) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 1153051256911921172) (lf 4630585349)) (node (lf 810742502000967812) (lf 16107724912) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12684992669) (lf 139650057355316) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 1130522266074546232) (lf 17114587351) (lf 17114587351))) (node (node (lf 1155085) (lf 3318163) (lf 8560181053094384680996) (lf 1155085)) (node (lf 130304007577765) (lf 112159850332176) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 139653010145376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 140754334613612) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 1144021517400522768) (lf 9002902917461288992816) (lf 10134659219)) (node (lf 132503030849681) (lf 9371720694350722990108) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040648847) (lf 828747553117241358) (lf 16040648847) (lf 16040648847)) (node (lf 141303419363505) (lf 8707745983091911983112) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5973155865) (lf 11678277678) (lf 9003056051943247773766) (lf 5973155865)) (node (lf 135802505322663) (lf 8265006130714777223212) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 1130504672546062372) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693417238545760312) (lf 6494001589552452780046) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 7969822184643240591382) (lf 7231862348606289805445)) (node (lf 3288653861) (lf 6420169578360718196752) (lf 3288653861) (lf 3288653861)) (node (lf 17114325167) (lf 9372026953419035902006) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 1062957274601717828) (lf 1876131) (lf 1876131))) (node (node (lf 95118293082253) (lf 3211631) (lf 1153056755543883812) (lf 95118293082253)) (node (lf 61026049777679) (lf 702645110390882328) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 828747552714588168) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 6493893499862860808200) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840614172431630340) (lf 10939990040) (lf 1153055656837546032) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 9371765730346996776988) (lf 16308953267) (lf 16308953267)) (node (lf 15101173905) (lf 738675560972320788) (lf 15101173905) (lf 15101173905)) (node (lf 16577880275) (lf 9003074032256896827400) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684850651272) (lf 864791194952532022) (lf 1153056759033544792) (lf 972878684850651272)) (node (lf 3825639449) (lf 117659287601196) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509721) (lf 1130538757407031332) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445881521099197104318) (lf 9076626824669780443150) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 6494001601647080685604) (lf 10134610055)) (node (lf 3825606665) (lf 8264916043329066860560) (lf 3825606665) (lf 3825606665)) (node (lf 1153027620096901296) (lf 8265060189303468556360) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693637) (lf 1130534361642156102) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387275) (lf 3416479) (lf 8560172046994641551398) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 100065759117336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906121) (lf 1107970729612066824) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080994217999302828) (lf 6125057697579801018376) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3691192343) (lf 1008913529384468508) (lf 8707908139066776682552) (lf 3691192343)) (node (lf 103916265447589) (lf 9371864809538799108124) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632900) (lf 1098963531162615828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800679) (lf 8560027917512914272268) (lf 8523800679) (lf 8523800679))) (node (node (lf 1288081174635397134) (lf 1144021520621748288) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 499755) (lf 8265042160611307880494) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 1130533259983028262) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 9003074035555431710734) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 7969822183543728963604) (lf 1335431)) (node (lf 352291) (lf 139651063988308) (lf 352291) (lf 352291)) (node (lf 9224227824150015983770) (lf 109963242962996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1071953478740197424) (lf 14832738461) (lf 14832738461))) (node (node (lf 684626317392527492) (lf 3391829) (lf 7305739405685070168100) (lf 684626317392527492)) (node (lf 90673421238059478307651620) (lf 7527136352371890192400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026930679425286276) (lf 14362001492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 1099005862830047336) (lf 7449927751) (lf 7449927751))) (node (node (lf 79724190736521) (lf 878307490117713936) (lf 9002839867066505691184) (lf 79724190736521)) (node (lf 35737416605713) (lf 131951596797976) (lf 35737416605713) (lf 35737416605713)) (node (lf 15906480269) (lf 1071941932861472780) (lf 15906480269) (lf 15906480269)) (node (lf 62129722695729) (lf 8560081958509419560968) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1677910025) (lf 1080971124496269356) (lf 9003056050843736145988) (lf 1677910025)) (node (lf 93696104730989123407855638) (lf 6715425585324827770924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1062934734277804054) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913337) (lf 8560181039900245147660) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 9076536757075279380502) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 5756068777307456864272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 8855337975369133785142) (lf 8523358271) (lf 8523358271)) (node (lf 15101321433) (lf 1130533261190987832) (lf 15101321433) (lf 15101321433))) (node (node (lf 42334217805837) (lf 3473761) (lf 8707836070477622345764) (lf 42334217805837)) (node (lf 130304812884133) (lf 1143993478645710864) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 698136016694919176) (lf 40136939708425) (lf 40136939708425)) (node (lf 925801) (lf 1130538762373087342) (lf 925801) (lf 925801))) (node (node (lf 14161207443) (lf 878297595049787416) (lf 8707836077074692112432) (lf 14161207443)) (node (lf 132504104607889) (lf 95667980976156) (lf 132504104607889) (lf 132504104607889)) (node (lf 1974477) (lf 1130512367651176462) (lf 1974477) (lf 1974477)) (node (lf 132507057856689) (lf 8560181037701221892104) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119307280507029) (lf 900818892459933748) (lf 1153051260267364422) (lf 119307280507029)) (node (lf 9076653869361651925142) (lf 8265042159511796252716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401625) (lf 1130512369127571492) (lf 5973401625) (lf 5973401625)) (node (lf 2056427) (lf 9002758783581515202574) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 1153029266813255702) (lf 2617319431)) (node (lf 3825606695) (lf 7379400270195359711248) (lf 3825606695) (lf 3825606695)) (node (lf 106115691389105) (lf 8265042170506912530496) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 1098986071620747332) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093893) (lf 3457393) (lf 8707655927592038826022) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 85772107743256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906183) (lf 891797947497889800) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722466349) (lf 9002650693891923230728) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626131) (lf 878296495806578716) (lf 8560172056890246201400) (lf 99516339626131)) (node (lf 31339638579237) (lf 8265006121918684200988) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174882961) (lf 828747553519894548) (lf 16174882961) (lf 16174882961)) (node (lf 2007157) (lf 1153055654153191432) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 1008906383028650038) (lf 1153052362060709992) (lf 1286173)) (node (lf 466969) (lf 131952938975276) (lf 466969) (lf 466969)) (node (lf 123159866687640) (lf 1130500274633703462) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304358772929) (lf 8560172033800502018062) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 8560036937906308562980) (lf 13355901063)) (node (lf 10920940896786848202760) (lf 7084333429808762830864) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 614467) (lf 1008916274136907848) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 140754334302278) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745239183) (lf 3441023) (lf 9002983976757023670310) (lf 11745239183)) (node (lf 8781505959783715618958) (lf 900803493995544600) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 698136016963354636) (lf 13758980235) (lf 13758980235)) (node (lf 13503521126143666995246) (lf 8560027915313891016712) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615582834835) (lf 13087506460) (lf 9003074058645175894072) (lf 100615582834835)) (node (lf 134702591025301) (lf 1144000075715477532) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 140747891441684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975031351) (lf 8707610877302113878028) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 794653) (lf 13422362691) (lf 794653) (lf 794653)) (node (lf 11585104751533025017898) (lf 11677630510) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056415) (lf 1130537658029604902) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 6789077440436839301140) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3490077) (lf 7969876226739257507860) (lf 1597579)) (node (lf 1400995) (lf 14362894422) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 112162266251316) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 1130538758212337712) (lf 794719) (lf 794719))) (node (node (lf 900803498022609030) (lf 3424599) (lf 9002839860469435924516) (lf 900803498022609030)) (node (lf 97318390292645) (lf 105562780467216) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736542807803314182) (lf 17046683732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 140753058881640) (lf 16040927463) (lf 16040927463))) (node (node (lf 11879456911) (lf 107212048072720) (lf 7969876242132420296752) (lf 11879456911)) (node (lf 7583834161) (lf 6715389547731715719196) (lf 7583834161) (lf 7583834161)) (node (lf 1958091) (lf 140754333827084) (lf 1958091) (lf 1958091)) (node (lf 1657386792527921200) (lf 7969822176946659196936) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 48929945346057) (lf 1144008874291871788) (lf 9076861041537218084932) (lf 48929945346057)) (node (lf 135802102669491) (lf 8264952087519248678956) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 1130538756467507222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597337) (lf 8781695091172493295628) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 9076545764274534137878) (lf 11074084997)) (node (lf 100617059360903) (lf 7379382255796850196496) (lf 100617059360903) (lf 100617059360903)) (node (lf 516143) (lf 12214501430) (lf 516143) (lf 516143)) (node (lf 17248821465) (lf 1130538758749208632) (lf 17248821465) (lf 17248821465))) (node (node (lf 86321394720907) (lf 3195235) (lf 9003056033251550101540) (lf 86321394720907)) (node (lf 8707655931444491223180) (lf 131951059927056) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 698140414741495816) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582820) (lf 140754334695542) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 29139004465171) (lf 864774695835664408) (lf 8707908134668730171440) (lf 29139004465171)) (node (lf 1080969475564880016) (lf 8264952078723155656732) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1646737) (lf 1062934733740933134) (lf 1646737) (lf 1646737)) (node (lf 17248952553) (lf 8560262102494514708488) (lf 17248952553) (lf 17248952553))) (node (node (lf 101715094446217) (lf 963877534721294388) (lf 9076843038133824847960) (lf 101715094446217)) (node (lf 1515577) (lf 918828887621337132) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 1130531060825522212) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544365527102) (lf 8560081961807954444302) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 9076770944255903072278) (lf 4764852231)) (node (lf 7046897703) (lf 8855139796094808195088) (lf 7046897703) (lf 7046897703)) (node (lf 141300197728441) (lf 112163071557696) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 140750642962500) (lf 1990851) (lf 1990851))) (node (node (lf 7526974222789667537028) (lf 3309943) (lf 7305739406784581795878) (lf 7526974222789667537028)) (node (lf 105015240155303) (lf 94568200896536) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012101) (lf 1044920334828765192) (lf 15638012101) (lf 15638012101)) (node (lf 132507057823917) (lf 8707529810309797806088) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626117) (lf 819744752848519196) (lf 7969885253729721565240) (lf 99516339626117)) (node (lf 64324987297813) (lf 8265042150715703230492) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1130512368053829652) (lf 16309215443) (lf 16309215443)) (node (lf 16443654372) (lf 8707502790911056789516) (lf 16443654372) (lf 16443654372))) (node (node (lf 121506572181645) (lf 107215269298240) (lf 9076870070726705397868) (lf 121506572181645)) (node (lf 106115288703129) (lf 7379517380278345973806) (lf 106115288703129) (lf 106115288703129)) (node (lf 761939) (lf 1130511269750145062) (lf 761939) (lf 761939)) (node (lf 141304291655872) (lf 8560262105793049591822) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1677860873) (lf 3227975) (lf 1153012775078117412) (lf 1677860873)) (node (lf 11745468587) (lf 8855220860888101011472) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 8855446071655795523656) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1130533263338471512) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187857) (lf 734170311808974864) (lf 9003056034351061729318) (lf 1187857)) (node (lf 35737416622125) (lf 109961363914776) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551710733) (lf 747682759690207244) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735727) (lf 1153011673687425032) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782161559) (lf 878297596391964716) (lf 1153055657374416952) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 8855446047466539712540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 1130494776001740822) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323415) (lf 8707655913298387664908) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 532497) (lf 112163272949836) (lf 532497) (lf 532497)) (node (lf 1548443) (lf 9371954891426951331886) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 828759098861748272) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 6125057704176870785044) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p35096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45f2989c6770d7d4c4636586e8a61f0ea412552ff88f64bfa986c7330d7d4bbe97786e4a61719ec36148f191e221c2984c1dd02d14c1e017929a8f1f19e43c747658cf21d9297fc04b25fd4c1635287410d7d4c0e352926ea603087412552ff89c6125a97ec4750d3615ec25052fb838a027a45ec009003222f297cc2b10542105a97bd24110f94bd63c5878d0d4e1782979c6590e194bc637392ef8cb21d7a94dc4730ce6159c24645a388fa133c94d45a18b4217cc2d152ed8ad21232974c47300c612d42c092e725d205d294ec68525394bae23d88bca5d3207444052e78d36160425052e5837601a404e43bb8d5a01b425743b98772100c1dd52e38076045c96348dd8cf21b0a408c8dd10214b8632f865325bf164425748d1801a00240c1481d91a220721c3c4ef013d0e0e1c383fb07054b7631684a50b3548fe03c923ea497113c92552db89be19ec35e418b8bde17a422687cc830f062c00a8186a5b3086c022822e8ed304bc0b047638ed2192c3b146ef8036031c90346eb8dde192437552d789d6190296ac75d18c54b4e3448236a5a31b2c38652cd83f207fc49e4fe188960eca7e6c66100493e2e7f08fcc9f0b4b347c28f8b1f0d4b3e32386490e193f367e38fc90f3e3f327f0d2cf0f4a1e847f052cf9fbe1e8c7f4520385ae1ec490152cda59a3e743d08f98a59b1e943d18fa09f171e7c7c552cb825e059a964c0a501f94b1e05280e0a58b1ecc3ef478f8e961d923c5c78b0ca61e3a95fc1f904022c4a126c21d0d5e09320b5c16b040a07cc56a450b888e142a47ec201257d217e47e83f710da217a1cbc39711ee213e473884ea5871a9c3e18788a58311ec3428498a57f07e40f98ad2a57b08040fc81ff15e54aee3c487870762167295cc3ab0b39079e0e881e6a56f07fc0fc81f315914ad605280dea4f307540e880dea4ef49dc93c52b3843e0a0401252b1946e07dc52252af99d61e5466d52ad888e11925bcc1d916f1472e00b8662a2fb1a7424fc475093d124623d8490a2db45f43d0879f22d945f68be87a523954aae23a806509414aa61a38416a54f1e5c3ca9168a54b087435586628b1704dc2c58564a5472a1c3ae8ab491e323b43ff487b90f623ac3fe489591e223cc44a52a184fe0bba44cc8e711314a7e5b981f315654a7623d84e52537010424b52998cc61ed43a78604a52f2dfc0f98abaa52b1a7c35f474d8e9a1d7a472c43308a91fd63fa88e4a5270c2411d90d4891711cc245529191d621ea947cb5103f62b2a7fbc1a1032e06ac7fb528d83ea28f2945cdbd049e37a2944cd4d197e064465d4d4d8342065c6a652878d3e1af2853c267214d4a160ec8ace81cf06942b48b0a815709fc05580fc81c7038c00580e6a4771ecc31787830f991786315923a8a1709fc19282f48a0f141c2f0850aa50718242dc8634a4771ecc3eb882388921f3a237d23b104505ae0fc8ad482cb0594006816a88db086c01f868706ea08d2050c46f07f211b204fc0a10012027a940c069013d49fe02584928fdb1584293859c8fd7001c3f687ea8a1f02a428780e0a4fb47e4458527b864a489293cd13522261e748a15277a4ee44443cd913aa4ef1e943cc9118a4eb113c3e852738cf61242938c67d0d8149be10e926e905b11f4416526f874e092a936c74309a61b12935c21d0d4a0922934c0ab05ce03f2933c6790d7d49961d5878ca4c70d3c20b50f988fa134c35184ae9fd73fac87a879d22013fae3d2879b21f13f8e1a383b49f9f498c7f58fe30f4a3f3a931d2631fbe1e6c7e352638f3a1e647e447d18f661f42466c47b1199498623d821b009a0092466c4990a66125a40bc8ed102d165647588cc8a47147429185950c0935066a18d410c09497e344804d092921de4578876a4bb1d0c19f525b8e961e32416c59109a212ba3f9c131082d0b7e3f9882c815b075405642db85be0b6c20b48a791a2229a92cc5270a4a0bd292bc5ef082d49563d9824d0d561abc3e852538d5e092a928c21d049904d609a8182a49f04bc0c1481f8c2a207a926c27f05e948de0e89236a4971ecc318870b0f9d492610e86b10499491e214846aa48b21cc404c8dd101148d60e89234a48721d440cc8d1103121263a5875e8ff71fec424524191da21c291fc6b10495231e46388dd10e548f6458889b91e6226a41dc8ef1075228645d88a0a4771fd444f5239914222ec42952378c2e48d621481e6a467109c90d48a590e223b445251ef8c2e47ba3e5c7b30f9548c611d82d8a45f1adc1129088a45b235c38d522b86ca23c44798842a45309fc17846c78c8e1e22362c6c50c8e1b1a913c71d11af23c447988d28fef1fdc46b5225884e1192911c3df23e9488620582f8a43f035c0f3521d843e088420b521b84fe0b0290cc6b70e39485e0e4836b039921164778844a42b11fc2408604a42716b42ae8572a42315742c2520f868e483613f842b082d482e216920982b60792903c1e703c610b40b35205868a0e5a45ec685092d21ae47e84550ff621aa3f4c7e9117a1912901d1ff0f7d48060bd81cca3ff23e4420c8d9108147f622784470fb920fe479883ea3f704bc012482191e62082412c8bb104947e647988f0a3ef0fec1da51f5884a11928f9c42b057947c647888f310c547be0e880db103f10bc0f347f98ff2207a0f2c1d103c947b636984110c09) (ReplayFast.packedGroup 6 0x7148e293e189664f829f9c26b097e45e40e291c482a320640ec8150a7e30104273809aa7df00dc2b48489091a13f433a92e3055a431a9f6c4d501354fae0338096a7d30b8407e53df814a00ec08d806727be025c86382ad25b2038406e93e782b610b49f2c61703c94f7e033811b04aa4f7a9f1c51309254f8629391b4a7bf441417092c8a7bb471412a825f27b7431c8bc846d27b31e7c8f153d78fca1f6c22c87d0a7ab1ac407b824885db0bb43559250a7a70bb495d523f80c648fa9e3c3dd08c91b3e15486cf278d4f462228466a66b017c98e82cd26694f3e1a3837ca79b1abc12442e985d2105a9e5c1390049495692a9080a7931b449e3c0a705114f163d29080a7871e7c84752458cde028c01a8291017a491424553c18d3e19dc9dfc7210d7d4ef612d90b4a777185c9d54ab18b6216ec55853b98cf24a529dbc72b25294ed6163833aa7671a84989472f88c61cbc19f53b18ce612329d7c0410cf612529d6c6a10d854eae21481e4a75300dc94d53a78076026a9d2c06b01354c9e993909b20e2096c84053a38c2e078a97bd2f709414e8603592e6a73f078c30b8492a73b1d04362539b80da23ca9ccc67b267136de6da8db70c09001e40e8006a72f01a40c24af98b62171c57c53958d5212ba9c9c1b901394e463408494a7174d7c3625385817e00929afc7d901414cbe30a81e2a64f4c9c12f827120dd4c9e844825720ed4b9e17192bb8d560922953c25f216949563cd90908297052c90fc819000d2b4e57981f515a5481e33b86bca3db1ac425748f38d4612ba477c195265d23b635792ba91d70744903414d834a05323bcc0630ef1239e10e925491b31edc8f648c388f64e42460c03b271522ee34f935e91731c4c99343af8cee0eba457c47525cd22ae3c992a69153185c90f42278426089a243c473090d12262398488891f11cc247423d842a08f2250c47509411eee3d887ba8f831ec43e047bd8f621ef2251c47509451efe3d887be90db12fc9c2485590da2152449c8bb1171218645d88928fe321843f8480390c2200a441c8af1105202e457880a91172364445481391b2204a444c8e71111211e4738846906f239c41b485b91de216a3f7c8ef0fdd223e477888e8bcf23cc2f3484b91e6212a403c8ed100d1f9e47587e68c8b230c322485d918219122f3c8a90bcd216e45585e687ef216c1fb485990ba0fda3f7c85907ed001e3f780068fcf1f9c00347f18fe2001a978c67f25e14c7602f931ca5c301dc9704387838a0e1a1ddc47d0775237e25d88dea5a7086c969458b8902162a8bec06522f949fe23d927ea4f7111c93d48238f66208a939c47b24e549be03a926e905b01dc41652718d4a49c2934c07124d1207e0e8881e8273074c09c47558f6a1d52144c21f05111f263d987c88f9b1ecc3e647cf8f661f3a124c21d0491091e10e824683c307440f041e383a2078a0f4c1d103d108de10d8236846b086c11a4231843608c2119c21b0465091610e8244892711ec249449988f61262369c7b70da512be23e84ae86a708841a9456589021592117c21b045d125623d8494a4a701d492952758c6249d29b1c6ad26c54c0e03a9302a64b01c4992523b889a48ea924c0792491497e23d925ea723144c24a538f881610141da538d804a1954124538b8242025a940c1b925010b16035821d05c2092215fc2bf07fa0b129c4c6850b454bb625f92eca70f028c0765385806e4bb29c1c01b01b94e0626c847d0b1e0eea9bfc3770ec54c863409320a41f112c907537d80d64c3a419c86110654dee3e1878a8177076405d5253843a0ec492953798fd621f29bbc5fb0b494dd616380eca6e70e9c03a924ea6e308741d486af048d092e10e824b04920e7416d46ef8c2e1bba987c21d261d225e4778896a5db11cc33592eca47f11d491f525b8d5e0ea492d536f8ada1236239848ca6db19fc424536b8d22127a9b3c21d26cd4da607c8024a47f15f425048ad843a0ea491f489f8b06179c44f88e711594d9e1d3923ea61f1abc98752758e1649d29b2c12d032a05d29acc1bf26b14b7e03b92dea6c711f403b8599095d4d863a086c08007000c076535f8e561b029aec0ed101b23ac4065327852219bc2809326a65706f4995535b83824d6601e809ca5ff19ec97f449788f6011c24b535781ee027a9aac4b10d85215e479885707ed4d4e22487d508d54d4609681950ad200dc0a7534f88560e129a6c107010d4d2e99a931ca693021c4018861110a127623a849ca68f070401e8098a68b19443725343843a48fa9a0c1b301394cfe01e8096a67b109c15d533b8e4e4a520a6c035025a15a40ec814ca67311ec24b5337893e4cd6076881110fd4cce33c93158d421afa2fac5fb0bea166a37cc67910910a1e35f8663050e1be417a487190e223b40329314a66311141d983fb08c94c2e273930aa65f00dc2b4812d091a05d4437881b91d6206a996c3ab03114c8623d804726414cae2c983ab030d4ca616386f686e30dc41b58416a64f1b2436c43a5873e0e9497c52df8d4611f426b92dea64b0b8493553238caa195c01253218a32125298fc6970ded4c7634b849ea637194c3af531988c61f7298bc17f0399237e02c92fc875f1cdc35f43ad875a0ebc20b48bf91da22fc32247798d3611d4973858111061de445788de91e323c4043531590fa)) (q (ReplayFast.packedGroup 6 0x91c14483a1082d206698e82b590f6021a030c36f0569001e003906b00c24a148bc81c509d6027c08e8818800f01842758061000e4524972803f27b6431a942c00722924a1413190c6a50b4a1400391491d5a3aaca04825722094a168e9800704e245223b4c687046901867568eab238a4f84863803f00c201b43b491d327ba44149a192850d6209249079406a50b1da48e993e1218e00fc8e2928504694f763b493dd23a54f662f4859e96bb10ac90d476980c24f84863867d09b61a8c36142e782f204e2030c2e70ed246d49f090c700c247145ae84b3233e14e492f4b5d9d563ab49f090c72812441401f867d046a1da403080072292502c7f88067022e0274a028fa727b210ac3b491b527c2431c8e28373037240b40f0906b0b4207642be8b5ca8173aac75693e1218e5024882803f0ed2001c8a481eb04ae41ac8bc939380d24e4aa04c03f00d64f7aa01c67d04654f669f090c7007e4714119867d0d0e4f648e94769a36a4f84863803f00c2471425880952806047409184ed1fe23e9c8e980a30ed2501e11992858d0e4f623b4c691233e3e9c01a93e1218e00fc03080ff238a0a2c94282350d0e478c94d886f10e64a44404923f017241ac0eb81d90ed240b2942cfa7233e4f8486391c5000e10aca03846d06e6478c81681e10ada4a12a03d14904e245e2a02c25722f14a160d29284a807139c173c2e723a54f86030811d000e452440c93db20d501869f08060a7fb15a424653f780d2025a9f0c069000e45247568eab27b6431c01f93f322f209c412b93f6a7b7099c127826323a644149819178a75301a404d42b5856a08ba173d3db23890186835881927c23e9c01d906b238a001c8a480670136025c25882e7220a01849fe91b50afa1a74250887d2482095c8bc81bf205a093c9ed90c723a611b427391e32752467a9fec0072292136c12d91d285cf019c9f08fa70076026ca01806727a6477c9f08fa70076026c25880a520d647140038ead1d56018c2be8697094221f492093db23a6139c9ef86a5233e431c12486750072122c17384fd01c24ad421782bca7c347149fd8ff127fa019c05780072292026c020803f233e431c15f828d27c20444533540389aa46d29fed1c509da474c9edc007229209c413393daa7ef474c88293df8d4a19f4976d301049208d49078232a4db1a2411a48c3884e11940a5c4050581001e461910500d6001c0938817233e052c8e284bf0966474c0a6d26d2369052e0a68ff1000e12c4461910500d6049c04d803b1f4e028c01f90c70426205c8cf8473013e063c01393df205a4bec0dd917920d60d640ec805b025a052a003c14d1fe2049c00391c509d64fda003c8c3220a01ac0938817233e4f7c81693fd1f4e00c40a68ff12742477c00391b5263a21f4920856925da12348e986650d4a4ffe27687430d814ff60a68ff1118644149d091df000e46d498e887d248201ac9ef902d0076048404d84ed09d613848e991c510da467a9f6c6890465001e461910500d6001c7d3803b02424fb2003c8c3220a4d0c1c4806b27be40b40a68ff1014600c409384d523da026c04f8579008200fc0c7817f233e431c83584730426016c096800702e9230e09388c291df010424948c39186474c27688eea5030ab411948ef91de01a404d9281007e45e412890c691df23bc83548c391864f729bcc12d014600c49bc53f380d206e404b537988ea4de491f48c389d6230c9ef902d27fa04849ff9179038a4fcc8e99403032241ac972803f04aa431aa01d02d1f4e0764565825503c2431c217842d280300fc11753ffa7e6097c8e953fd829a3fc49fbc09f03764fea461c8c327ee431a461c4b1118605347f8803f25ca4fee0f5906aa7ef12c409388c325f609448bc48c3824e12c48e288c323a612e425f91b5233e01b4020809a9187471409384b1029a3fc402e821527be40b43a188c3233e12cc2b491b500da1a8c04d86c1007e00ec33c90c71f4e478c1af80a327ea41ac940838302062a0a9fac03708e604b490f935091871d0c09384b1029a3fc402e821527be40b4020867b27e2230c360806d00d23e9c34691b520d6028c0188475025a15f43f8888509454fce9ce91e6a7df01ac04b53df807a23bc83580690366049c04b48ef829a20660f58ff0829b019c08d814d233e205e02084e10135053608d806727e612c49fb917911de44149fd8097037e07140dc902d238a41ac40b887d27de21d440c814d1f4e4f7c8e984db236a1a7491f53efa7ee45e4033811b27f6025c0df902d038a471443693f523a5205e9fb917900ce046c9fd8097037241ac0e291c5037e40b49f984b12482205c9f7814d1f4d4fee477910527e612c4013803f007a431c816867504aa474c27784db238a46d42b48871091923be9fb917927e612c408d8067264a0b1417091d30d62091433591b507120e9c83588ef012e4fe600580fc91df018c23981bf038a40b48e2857d11dd4fde9f9811b00ce3ab475593f7218e00fc9fa91d304be441416282e10c8e09141198235068e0aac14f8417088a14f419f53f589da4fca0a8c15110e94fce08d8067013e026c013803f007a00ec863902d1f4e19d49f993f522f24fde135825123a64c9488253f5838a4a048e2906b0ad20534921848ca7e7019c08d809b007e431c04f93f323a64c94882825122f2) (ReplayFast.packedGroup 6 0xd1411d885910820b4aa1ac40b057950ce22487d708d550c63d5942f8fea23da8c7c4850b56463aa16c32b2857111c2355429888e0bd2a13c615275550963bb87bca84710f4a10c7730f79507e3eb84490c2a10a40f3812508d5228645088faa83b1a1c118541b9fbe07ac82e5419819e079aa0bc681282b0aeca09c2830dc9504632c86e4a3eb11141ec91f4a81f0f4460a540d809208baa05c67d0461502630a9234a80f08c41178647001209229edc61503cd4f4e22283dd08d14ec633e803f04654e6e26d939aa613010c0b351fb80de47ea92ec13106a51b46368841685db01c417651e78e521b028e9c56d276145e603893d2a20b00ac26093fc9ea31a240268232873b0114119406188b6105a003c0071ea20e74882806104c2474a863c687046501860038f51073a44140308253218d452639492da89af135c362406180c219f48bc93b7229145e60038f51073a096488243a1809243e21ced17923a60e840038f51073a452403091e704ca431a8f3c67d252945e60038f51073a09cc8a44ead80864c22175c04709250ba617582e88e5f1a2402684988e57111491143a1873a452403083a123a61c9c8f343a1800e09cc7a8439d80c21aac0038f511d5a3aac1718249048e004c004872f0e56474c13a826d22f2431c1d0839d280e105c14f86d18da20a22397c06105c61aac12380071ea24f6c324870d0c6211343e6925d23a619f4863826922f21cbca02c53f0d89497603082e30d5609240048247000e3d447568eab04ea09b48bc90c7073a118ca03925d06714f6e03082e30d5609240048247000e3d447568eab280a474c13a826d22f2431c1d0839d27b5501694a806087470b841d153fb89ba4ce29f1c04906f61da29eec37504694dbe344804d26714d7628e858d8b1a161c30251df808e4f8a8e2c4fd091546d61528416892f19ec26f8496a33f012c97550f98cfa41ae1b98234a05b19e435e4ff18cea122a7d3c4df0d8113d627a86d290f71a8c3604699868e0eda1d1c11f06750ac625886c4849719ec0ebc4e30d85053603c824a80c3477c0038f511d5a3aac0308009029a474c1d181d71f4e0114863825304ca09a4882914922f21a94125845d056204943a1834083af05348e980270012001c7a881d7229209641378265021e44148bc90c70d4a4c0c024867d260241ac816838900aa064c09680870ffa206c0ba857921f246d42be91c509d21b0a0ebc14d23a6009c00480071ea2075c8828253218e0124816919f03ae44147f891b50d32001c7a880570e86478c8e281a710f5478e27486c4a33f001c0868f509fe3001c7a8919f02023fc28cfd1e3000e3d4402b919f010d4b7e35184d70d85478e0038f510326069c83592df2389467e3fe880d233e3fc62938ff0a33f001c7a8805701460b3c07641d7800e3d44992926b1fe20b1c02980a302024d2c8da81d7010e4d743fe41d7800e3d449ee80071ea24c0c96f9179036247120a6c0270012002c0038f5104c209d4139826d220a45e48a490c7009a0124022919f205a3e9c261814d236a01640eb906b074e091416382e11fe2028c080934a83af001c7a88193250a3fc4170811f01f9053633580071ea2130c13690c704e6452413a917904c244147568eab27f64d9c3588ff120d6092c029810103260aac1b7808704621ffc343924126de478a030d1df000e3d447568eab00c23e9c0eb814d218e0e8c8e9826104ea09cc25e910522f24524a0491b487470534863867d0962001c7a883a32292096488293df8d4a1b0a1d1c4b105cb1d0c362414d800e3d44136825304ca474c88291490d4a05340038f51096e467c3a192da83af001c7a882e503ae474c1d190c704a609a4882917926064f760cb906a8747001c7a88ead1d5619f411a823308564f7483593df220a097412c917922920a7c1d153df80ea4f7a1d1d3dd20d6063c7568eab06d2105c22b83a307d14f760038f51033a064c8bc83732059075e0038f5105ca01fc0c780291d5a3aac130827504e609b488291792292431c9ee801500f201d403891b520d63fc40c980a3263a40b443e8373100e08bc0b0828b03ae02e29eed4070496191c11a823306d20a7c16d841707420912172c0071ea200a47568eab27ba46d41728ff100a6040404387fd101a50148e9826104ea09cc136910522f24524863940980f21ac4125940785560dbc1175405800e3d4408080a300a650148638253220a01e49ba926aa80b1a8c0038f511d5a3aac33e84d30d821d0c8a48259220a01e49ef42e5a7f60b948e953fb80e6001c7a8826104e644148a482e127c31ac412453dd800e3d447568eab250a3fc417291d304c209d4139826d220a45e48a490c700e20b841228249073a0e8432393db846a08cc1b7925d853e105a172c0071ea23ab475593db2292047c992910504a6097486391790cfa08d411982ab053e0da420b82e508ae49729edc0071ea23ab4755825904ca4414863807127bd4a160148101103121ee15a849e9033014c40c4061800e3d4403090c704a64414132914904da474c1349179264a3fc498193fa80c3001c7a8928522f20184882826104b221ea942c0071ea209bc13a887ba292474c156940280c3001c7a88ead1d5601848a4827323a619f435286bf0a7a1b0a030c061055a08cc96c86470c920da412582db0026))) (q (q (ReplayFast.packedGroup 6 0xc545de822f25b201247be81d9201531ce35b8315228931c6214946698df2eec6408c6f0dae31c4a324c6f98de31cc5b18c71a93231c2917c7fb0f5d31ce0fb8c8098df31bc63d8c81182e183c6398aa3116e2fcc3fb8303290d31ce30f949a98df31ec1aa876309fa1c3c375875d23ca0c548a3846307a245da1b3c41f044a0f441b344fb89f602b25dbc4470656119257fc15b03c12aa634182329547111ca49485795fe07e442b8aa686d7105c1b5813102cd216632992f290af21641d2885715fe07e40fe854315522edc551949918de1b5c3128443085231cca16945117dd31ce3dc870f0fb52ef618a922e9553529c554941f176e2a8c36b949918dd2aa65548bbd29321b5c639541fa812507ca528a66a94f10a40e88c810c2a50240f28043294e2aa43d984490fae18ac32087cd0a1e18142c494ab826652a63a78564a94f10a4a04870f29321bac0929433177a1c3c36283150d6e44fa57bc5bb15ed5146181945094af1d4492e485994ae150c42c4afd8f5650bc3de485790ae529c2a08afca94f215c0fc85430a822a9242bcc8103fa2bfa14bc85710720a5aa52c6d7154e034463854a380ea0912565d09322961a0c1184a5794ae2b2c0fb8afa94af07c40fe8b5e90b321640fc81f114ad216656581f3147d0e4e21d83f710b2213c42083928bc708ec16845098a12178c31a4363862a089414b83f506c552863fb949f862a521a41ec429027607823ddc6f50f751fe61a283c506c5076e41e87f903b55276304949b8b7618d2a4cc0d1246d525e223832d08d5508630e9420a92b1bc424d8530a9270cac9115491844a0d8aa47c55d0b5a16123fdc7fb11d103c627d80f09fc308fc7f046df8ec6473236dc6df0db6198a5a8c62116a14f1e22293c6a91b23843d6548b81ee0bbaa44d44111f5521e35b871ea753072c01d93a8a8471874a11547986664d4a1d2c3a528f23162a42c42f019e07840a98159283217b4044802525662ce408d80ac912b15742b9c5ad0ee215cc44a87bca8f7032ca3d548384fe0c9c07b870b089e0bd2a40c3cb063e1152a3fc6a50d7951f637a87bea8f703040125479874a07d4a3d8af103fe51e2078c0f1015951ee0ff946316862a9aa3cc54314ad51de30a881f03ca010c0628153004951d60e18640a8e71aac12354718c2a0792a37c8bf10f951b63b987bd285e1ea25a1c42f1685518e1018c80a8ab1c04178543984a643525a8c7710f792d0e30a941895e350e45a8820316bd0e962138af1074a0cc4a36844928664d4c9118c8103ee2d0c5b18b39819e2ce25a1c27f1686305aa24c76322812d0e3628bf30ec631ec3ae8c85061251521c9c39303d60b4259cc1e105820aec0ac8a7896630aec53cc68304690e965788b39244e109ca3193d3285651b4224862b286611a43e6833326e21b141d28b3103e65124544946f14f12cc63628b6116862cc4a37c6b70476440a1d2c42728660744a048615074a0792a36cb391911518e3eb8c88a44f32041008aa697bf056c1c04b39a8c649ec5ef870f16721ee4913946b8fb60282913c62508860bec198946b244e29e2a35c625088608045f792278d6e1bd491387bea8c72f7c3878b3928c603fc0f9820116be51a68f7855aa8c72bc4a31942b07be0f74a35542b884e0c94a154bdf96722bc42138bdf28d24f4ca24846b0142111c1ef946b877e18942218c39182e516c5f9546996722f7ca31cb390f72518c3ed5467990251960fb8b62a8c7151455354618eba1eaaa2ecc3503ee2d0aa2bc23b0729511e06781e097bf08046404b398c4a110c5788427288e515c9e98bdf246207cc5b08b4306664d7c23583bf07be111c59c8b3128b70d143b9823b072a213c47b9422a8930ccc1988aa4a463150c5534bdf884e2bc4a2b93d3288e18942218bdf03e62d0c3b987bd11f22104a2480a124f60bec59886f52461512621393d303e62d0c38783bf07be2ce436283450d6e0c84a249145064a2cc25efc42715e2515c9e986250886109c5ef88f7109e51741ef945aa8bf189c2e78640a8bb1c3c05083310d8a2a2435b83c922e9516e2138c390ee6305c5538345078a50b41ca823b17e52f7e3df87bd0dea1dcc5ef942d1511515ea23862508862bc43ec945707ba3214a2d87bf0f7a1bc437a877316862f7c0f9850b01ee2a22a2dd4470fb22bc4a2b83dd07be32141df8c1718721adc47b87f50ee61ea4a2cc75d18f5515e3ec8c8528ae49ec5f954578fb2109c5b181f3154e0cc4232844518721b1435b83090792444aa24c62508861bd4184823b0f7e23dc47c884f10820e4c0f582d8a88f2bc421394090c2a0794067815b288e51243ec87630d8a32145538c1718f61d7419094558d6e4502a29c071004948c60759230a8a31bd4916544f8b9e5136255817d0b4150463259410a8932bc4a238615084e079405081c32895511e30a842703ca056c19994492896070ca23544b8c521902a24c463288f1b1464294458ec6305c63d944387a21d7435b9170874b109c3d984490c561f5c97c87cd08d21d44098836b074a0d4a428c84110a12bc65788afea883224c31a543ba862508a578c18f03e207f4578943b190250fca0c8b62a87f18545b1543d8fea1adc3d7522da45a1efaa1dc1f9154d4a3e67681971b352bc6213842f251e07d40f88af0a87307dc0fa8c56a86f) (ReplayFast.packedGroup 6 0x320c132826704921a9466f4c1583b229324c5c97f131633f4133824f1a2249ac67f499383aa31ba4c5c5f10c06242c020851b07fe1044160897f182a30e402087131316264c6d8498b8082099c127898b0a02392c9358ddc93171c4c4c54c159b8a099c1278c14986f074461a497f92160ffc20882c10c06074c0e885f103aa4984024851b12fe394c68b8d6b0a020a4461ac1d9164530566f8926b1d2525fe2f8860303aa074c930851b121600fc1ff8411058225fc659825919fe092435282731a2125fe389829112fe264e280898b971e2f14183854514d125fe66982591bba092435282731c95255e2c783b692170ffc20882c1190e30d41ff84110582074c20381d5218e30dc61c898b12fe0bd4178821d004a4a2c4858d170e26265c60a8d110e7e3472485c1d112ae02cc280890b262215640fb8992a51730e40e889571a2a3704059890b023a35061328ce292ff30e40e981d512fe4a2c6a08ea3059637b4979c21d271935064bf898b0a024bcc30181d30bf207546a0821d004a4cee23e8530a5e7074c0ea80fd0a8a14fc98880250c9e265424a92f2a62311ec4cb92f38e26394a945c97f03a6075468a8d170e260b2c1668cff19ee087407e80250a8a265a61cd28b1872345261bd0c7186a0ffc20882c10c06074c20385f103aa146c23d8025043a0bc47d38d4112fe4a2c61b8d14a5170a341488dc09a83350416682c91be1350630185f90be217fc69382cb1a813e9e0ea8fa6a18f30d41ff84110582180c0e984070be207547098d031c2e36a494582930a3611ec012821d05e237544bf82cf1a563e9e29c80fc986b0ffc20882c10c06074c2f881d5186a384c68190c71b524a2c28d847b004a08746ea86570c9e095470787291f4d4a2e6d4829303a607544c585011c0611ec012821d0c9e375424a84e12463094c66550c787fe10441608c86986f33fc67b8cfd05920a3c4bf4c3587fe10441608c350a5a101c61b82ef186e074c0ea90c7052225fc1848c8718e248c40128729132948c63948996990f074c0ea8c86a18f33fc127825b19fa500c6884c878466086c32680249317074c0ea898b131a0092641cc83049e09946634c839b4a09646614c71a516099c12d8da4986b0ffc20882c1186e074c0ea8ded186a009410d8c70986b0ffc20882c1186e37b461a8c71849e3702637c11d01f930de0e981d5043a00943268c3718de08cc6e04c6f8c9a1aac1338e8f0e52099436084ed19c530de2f8860308f6146c61b828f131a31bc63882671a2131c62f8860308f6146c147898d18de193499d8d1c98df193423d850118de392c99d8e5e98df0a3c23d8717132e1cb472f4c378c9a11ec6378291131a14041198db0982b0ffc20882c11a2a340c60a8c3698df08cc67e4c379a06096c67f497f83a607544bf897d004930560e981d5043a009423d8d09186e305461cc28f19f930de10e81d303aa09cc659803f004a30d63268232982b11f468584b50a7a261a5f9c37504610fbe240847d0b390a7614282f485330a741f7829897e318b49bb853097bf08045ddc1f714a92ee6279851a90971c9498845898b12181213dc27b1096518c62c4b6182b60e0a552c3fd15492bfe31684ab0a610bde38582f385ee10141794aa7885a2bfa552c0f70e020cbc17a4a898d6e46ea425c27b109631622b9c62308861574307875d0ae50fde3e986ff07ed215e3c192f2909707fc918484782fa0732421c7bd285e0f34a3044318ee2523a1fbc44f0f9d0e9630a920a84f70e9442b8c6f086209ec21483f70ab250fa1fbc42908622d840f983f68f8311243eb949a87ef150c552427b874a215c637827b0a8610c213dc27b18de0fdca568b6087ef215c1d28c6f0a8210c213dc3a510ae31bc218861503ca2a2413d81c308c6512a13dc857074a31bc218861503ca2a241ee83bf02b604eca3a8541177231e46438c15186e1ec42218625083e1d741b38773068a210c42383f723f2212c13d827d0f820e545f886f10472111c1784a898c2a07940ad8159045e15045dc940f18f230543ae82250ec6427a218c431190208046428337154d10c66388bbb278e52bc54480a108d60efc1ef8431088e2f7c6418c3517de304c312945a97bf508460b4a89a78e2a241e48c3895134f1ca48844708b252d410084032842305c5f98a8928ba056c5ef81e106fa03248634bf3a78e32243b994b317e552d66418c3517de1dcc1e494b385fa08ec88c90d129631abc1235491a78e119491183bf182e3204a10cc3928b2107c21d83452922210c8fc9421191152be9a98c84a95b07cc552522782a631ee2b0813898df31bc63d9226a94f111c19d522b844a0f4435b8bbd08c6426a63dcc6f10ae31eca3a943e98f7322442b8c6f245631eaa52c1cb288b00f404d522ba45650fe55381f316c548ae1ee870f085218540f2815b0d8a511263dcc3918de31eca1f81f3154d31ee1d2885718de2eec3128443154e07cc5b1842903ca31ec09d815b182e107c1a28773078a1d7491587bca8eb185421481e508921f5c315947508d131be42b83a518dd526e21283df08d1524e0388244a90f0c0c13e86d7016e0a6aa33c6b723ad5196181827d0dea08ec1694c6f8a8631ba831d36323da0ed27f3d06303d63f9aa0fc6f50f7d4bce0bf83b68f7f110c31287bea01718ac3204f7d8d6e)) (q (ReplayFast.packedGroup 6 0x382c0d3804d1b520a4c0e885f90bfe09b413482531c1e37fc6ea930f26061a9470e859f1b024c042bf8b2715b62f240a483db1739000609e8d031c26242c01383ff08220b0430181d10be2120c33785010a36084c1498da9007e01246658d550002382c26081a7220a15a443c8b65100602c40438aab00b2015c0298e071baa4f5469540018092355401f8ccb004e074405d8287091621cc43c8809100608c43438e190ada30645b280b102820002143c4c32816383a05dc03f199608b405d84c3096e383c96f8e06817701246aa803f1996009c245887310f220244018287021a0006043800101750a1e0248d55007e068466542138be2180c241851b027a340c709850107fe10441608bc6827b242c1ff84110582180c2f882df1a2a123c28d8e4f050e338c01f8c391b821b4c09e84ed04ce3a3a09ece6b007e04f469f81d1023a084c5338b2101662ed2109cdc1096612d473e8e8f070e098c71a413d9cd600fc6e08675042600f46b48473004e0744051810500be076452680b9011e20144058ac50fce20ac09e82268da7149416f890b050e338c01f8dc1082217e420385ff049e098c1338ded1c6a3a3c352936704924df426d939b05ea167c0e29356850f0b7c1ff84110582242c0078011050e09cc747428784ca370433e86030822101c12c826f1bda38d435282490b2a198c3699179050d123e02680411a82370216fc90b07fe104416086030be20b7c462848f119220a4020851b11b202444bf8d1d09da099c725497f85221404534830706422e3c3808bc491b317c4020803d0c06146c247829111b2140461b8d61131614946ae48d9808234741338e4b0e521b12414c3ff08220b0448582df118a123c41485011a3a334c46589889053231416f890b07fe1044160848f119223642928cd719b60a44013898b1a3a334c0258cbb12fe20a440480bd0a5a32da05ec0a3020a02f24c5c6030be2120c259851b1769236648582df118a0ffc20882c1091e180c2f8898b0906140428d88d89317347466984df1313099c66f48d992160b7c46283ff08220b0424782910a5a32dc082812914d1232646283ff08220b0448582df091e0a4430185f11192120c280851b03a22c8c1ff840703ee07d45e18bab0c7e11aa464c3ff08220b0448582df118a2324247829103a2334c0258cbb0222076446c8a4c92ff19c41118291044e320c133835f0d56337c46e8cea91b314b409448c9891e0a440e88041007a232468e8d5b02220764526808f158a093c1318267032237747128e4b2606361a464c5f10c06010428d803d0522140461b85010be2180c28d84eb0a4a2ed46ae84b513123592247ccb3008200fc01e8c3919fa099c688848f0d3e13b4394902c891f33e467e8d0907fe103424748c5918a0b7c46c82731a221a7c688890b001e00441ff84110582101c12c826504de33fc67e88c9049219f44bf48d984b245e467f48c585be242c462898b11b209cc2968d3a91b309cc46c8e4b009a29b61328dbc91b3043c25b88d8931714941398e66918b099446249898e52478a465c69f22912316462807d19060a4448583ff08220b0430181d30be2075493080490cfa146c13788cb17e609646ee8d511bea14042b68bbe919709646ec48c584de0b7c34f810f1216003c00883ff08220b0420391790492232c33e88c512ff196414348d98a024912465cdad261e373439491e3277236e43ca8dc8918b45e434f801103a60754930867d254a16546978e250a024d549224595881a17fc9878a6c85bf242c007801107fe104416086030bf2101c2f8840d0bfe23644bf82f105be0994139826f119216546e28e93118a38e2464c40d0bfe33f46888d05118b19f4352930f173516562f88603121617e42ff88d90822101c4bf82f105be0994139826f0b2a146c17a8027001e00441ff82c1021e231446485011315232614880f714d123164628e4b0cde22e428084b710ef232443b848a918b1a5c23a82910d921a944658dad1c4a19f433788b90a02198c46289890e8e1fa2465c6a5081a17fc981930f119619f45cdc66314db2fcc3aa48cb8bf2126c2ff85a51b6235ec6e685010b022f022cac00f002210342ff804d1b7a232c6d642df8822101c4bf82f10be217e430185ff11b2242c0078011081a0b7c2ca84831a3a099c1318cdf199e232e352867b261e198c3aa84df11b9165616f8cb307fe1044160890b12fe30d438986c9058e334c45c88c50b2a4c7c94542df8822101c4bf82f501ee242c01f8c390be2180c020851b07fe1044160840712fe0bc461a81d10bf217fc16f8d1d1a12099c1318e4b1c4a4df498183871cb6361c723859f0afe2c9c5e080b314d90b7e208840712fe242c01f8c390be2180c020851b007a1c4c36482f1058e009c1ff82c10bf217fc16f8cfd117223142ca86f70d2e49646db42df8e260ffc206826704c60b7c2808d1119f213b435288dd091f34641c2856d06be2e6a16fc66f0d92074459186d9118a2324465859510ee0b7c37b848f044e1a3434a81492602355c1d48d72986b180c0e885f11a2e339c1488041007a146c7298d6b0a0230d2945c411080e496466b4d1d9a3a01340208cc29a3b334c01f8db098df0e9c468498b8a4e390a4bfc97f131631bc68e50c79b6212dc6da4d1d9986320c13982490d4a36f2637c98b12fe) (q (ReplayFast.packedGroup 6 0x101c0ea8683007e08d40eb802512e20c2418f895b12c60bbc8fa93009b9331c46de86ab04c607ac718926f1b25305608780bb0822074c1ff81d103aa297c4838315004a293401f82ba820b14b469d81050e4a074c1ff840703aa07646b2803d004a11f47338c15124e025c18f81bf08ca245a60ac03d1c96074c0e88163012a070413d8993896639e2491cd41021e02ec0008dc91246104420382f51325248e6a08d11021e02ec0e981d103aa047460a8025013614cc29e853b1c2e241c0fb89229c2f0c844b880b314013056087811d1a82344405d841107fe00fc01e82bb1b7a3594146811103a230524c9c10f0c0617e44c993e10a6137267498e4b0822074c20381d51bd20bc41658c7104ae1a0c01f82351c62009423683731d2e35942b689a69ad707646b24d41821e000430184110bf2101c33b873509da1b0434f86a50d460bc44c985309a33392c1338db099f300fc6434c35807a072a5cec1d303aa11ec02080249297252c0f8896e94d3086c01f80248b2b076452c42b1a75a167a087c0bb14d20ac466f810f08221654203852705ea09649f08de8821f29a41588cdf017634442ca841103a6101c0ea8e67173a0bc461a8e931cce1a5c66f810f0052392c25b8cf89a2f074c0e8804906e6070c0b04cf980b2127c13788851c62200c043818f0342065c6b293731b2530de1378e30973b29a41588cdf0b2a3a4c68880bb186e392c25b8b9d1a76212c13d4c378176074c0ea8c35a4c229b25e4c4dd09210ac615885950c0617e45e486a30a612f26158859500021cd433b8a7f09a61b025e0ce29096e3892158c0010e6a0ac420880010e6a19dc2ca840704f6212c40482f094ff180c2fc853094e329fc17f8a6506062a7217fc2ff061a29c253fca6314fe0c6453b4bbfa3a64c1c6b04aab89d2156a425c1d50a7e03f2404c6a50d7d165600087251556165433b884b0d3e20222cac001155629a405d859519bd2c8625b8bc095b714cc13d45958d960964132826f1bd236f4718821d0d561a0c64385950022198a555c00114d202ec20883ff05762b6c5908d110e4a1a0c5558bbe978b13c413d4bc18a4a399a5dfcbbf0d5609646f44bbf8a4a399c02c810f17823a6c34d82591bd245e41248d3b058e2efa5e0c25904de37a49878e30977f028c99b4921924216a448f4b218d3e000439283ff08220aec34186be95b729a400083ff08220aec66f869f0d064efa555c1d503a64984258852515564a1c66f4aab89622aac25b92871ccd2aae25892871c9529a6000841103a60ffc0ea8a6915562c8493082bb15b52c862928bab098612f45904bab99ae12d46694aab817609cc5558b23017526263408988955729a405d841103a6101c0ea92611556334c25a8cd70a4e0bd412d93e1198d2e3e05b8a6294d302ec1398a6895b71a0456d4a69971e29a46794b8f8a7a09ea534c0bb171e29a466d825b1756331a5dac53f04f52eae5d58271199d2eae31f85f9261e4f5a5cec0a3020a4cd25c7c00119e62e3c6698cb3017600d42928cd70d222e7467786910e461b2c335852d196e1e4c02f8ceb093e19fc43e86e5248247125cec7230d961a9c3e1852d0e1a32dc16380a3020a2e6e02f9336971f02ec0e981d524c22c8e1338cc2964314947214adb8a22212a555c273017529a605d80010f3e1e641398ceb26da33ba533c05909410dee1bd81689217074449881f5128120a60e981d102c502ee41480bb1c1e00043cc8e1d0f3e242a414c0bb1c1e340c705882914ce381c5348ccb0082380c25a88f294d3009c1368275097a098402c8da91bfe3754024930f1aaa3874534818f037a360408682b5856a22ba534c059004e04346378d81115e064c15a4a678176383c5338a691995299e41480bb1c1e00fc6d4825514cd29a61308a679baa262e35882490822101c92c49898a2212424bfc1d30b220612485d36d1c3121ce02c805700aa381c6ea93671b0120a60e981d510e60094326882891b309d41368dff20d636a2414ce0b0176383c00088c91c0607540e98873004a11f470384b511e6332c46c875f1c3209d41308dff1baa4c3c4144873817621cc70748f389d609ea46cc1d303aa197c7e648c98d021374462c511092921ce10d821d105736a412a8dd490531e4c70e48058e661b9205dc0bb03ae202c00044e383ea2782247c7350d81075e0e981d5264502ee00086771a0610441ff8407004e02ec70184e31996123c70584c10e6a201440586510d3e1a9435186a10dd237541788e071c3a0aec02b81d711be01244428d551006069c043480b8e6a4c4a402c7350cee2014404c5330d81201620884070d3e1a943518e171baa0bc4703805703ae3e9c69580a3059e4d2a09ec13d0d7d123e247800089c702ec00084e31c1613bc369c7350d89138e701803d1aaa15a42d386770bf217fc39a84ed0d821a8c3508e071c3a166c259857b18e9123e39a91e285bf19dc39a84e90d7902ee0008677009a01040258da9199602ec6aa42879106128a0ebc1d501fe040407e8d2a827b1ccc71040bb8bf217fc13482531bfe375498793030d4a4c0470e8d81071201540eb8e0b0b3e15fc9b2881d1102237c70384cd11e5000620883ff0582242c09e8e131a060004701804d008236a466580bb04da094c7078dd5042719ec27193de81770104665804b1aaa) (ReplayFast.packedGroup 6 0x84c4258e8f09d239f461c867d046a0dd471a879d10923aaa61cc21310963a3c2768ce309a639ac02c837b1c9e00bc2748e7d0cfa12c40e881d51d4e4c1c43788792522200c46f8eab0d4230e46b481a7010e03fc35f87430a92037c0874c39842613a473e8ea707421e8c71a484b8426212c67184eb1cfa30e4109884b19c613ac73e846d1715212e359884b1cd611f49228d4090970dec727802f00fa1acc10984b1093613c46a0827304ea384c71a8d171ad2321c75191c51d4e474c4379291263a34fc03882e11095471634393dc990f0dec72792e70d560b8c03a824726e2365c1c48007025a064c97448bda5224c7a1bdc21309be13847478ce306f63454991812504e6384a1bdc213099639ac2708ce300b2137c747869109ba39f425881d30bf217fc0ea88bd1b824984026868906f635a46a0827500e201d471a8d3f1b2e16749ee857d26f23a9c2b58a0886f722f46e0804d0426137473e84df1d1e074c0e8879f06f63a9a61cc79f1d4d2e2e3d28e34917b084c2708ce309be45e2109cc8700124714727827b042634fc03980671cd6338c25e93991d1d084e1098ded04f647147278c87001210441ff8407081a03a40f58d9700d201dc6718e6b097a12ec7478e7d092e4bfc45e8d691d4e487c6e082c3070a0d7c96f8e1305de0b2461c8b8aa43f125c20883ff27da4b7c160421384f647147278c8700f201ac7358ce3097a12ec74782131cf9471613d921f19c6130c25b84c11d1e39ac73e91c5190e006400492451bda094c6e0521f990e019c034921f1a7d4cd645d8530a43f07ac6cb4c8787fe07442068c871d1e487c68a8001266a4d2c727935526ae34fc13d84c3097e338c73e803d007e4bec6b48dc11c6a0df40ec810306b229429abc1d501fa0b846f6826104aa338c01f8dc0a6ab4cd490f8001190e3a3c0ea935501fa0b846f682610136338a9aad34b1c9e4cd490f8d15190e3a3c20881d307fe075413d84b5098639ac671847d0a4a009453482c31a7e08746f6841103a2101c75182f9059e24344ac80b112f94d2e6438e8f03aa074c9308dc108f64d2c012821d04aa37b29a5c1d503a649846e08c871d1e01041368ce2a66b487c0008c871d1e074c0ea812719c609ec2618e4f24c209b46e04bc98d0a2f2290fcc871d1e10440e983ff03a2075499a8123024a338c13d84c31c9e49840238513243d4cd66438e8f2646393c99a803b19c64cde261827aa66b321c74793351cd611f40e981d5248a00946f6821b04aa370299acc871d1e4cd413d5323808e4c8a99ac4bd096a338c727803b2647144c93c531188220ffc0e881d501be038c02282bc990f4c44643928719c5321e98893231bda09641298e131b8201141568c86a6474c4424b8e4f08220ffc203840d0d4a0924991847d24b249143a18125008a010c3608dc11ad219e4753838506be15b4608808315054c8e98884971c9e4a2c735531f896e127a988c2e500014b7e3a191e2a51712dc13d528782464e9a922c1d303aa087403c8024a43f0af407251c58cfa4b7a8bcc26d1d1d29a60e981d514d1452602581689a8337b41308e8e97bf07446a081d117bd388671082591bf543e670784bd1c0d380e39e87350e7214f413d8545017600247e68cd71c063a7a7e6c10500da027c0e288c49c07130c26282731c0623247054fa7898613147234e639bd20b3c7494e5383e224f270cc07927c137266e2826d1d2535060fa820314b934266848dd504e637a2684c25904c2383a673c26f1bb1335e05d80091a1232dc0388dc907fe104466b82c11a82332a66bcdc90176342465b807300e201bc33b8cc71996104420393c119ce0bc41658cd70d42385e39a86be9b9302ec6848cb700e235be6638ccb04b6337a66bccbf198e335c2fc8407081a17fc67783bd0b4a16041c88be0829f487c0a74d41a806320a68ccbab19bd34260748cb31996043c05d800908220744203812919ee01d466382ef0592293c641825b04ae076466f8ccf21f232ea67bc1eb197d043e05d810f1a0604340818ccb00ce34aa087c1130222042c659806719ed02ee000810f020a02ea4adc1f712b530560e8890703ea245a5efcbdf153529366848d11096a342a4c9c4bf04f5262e13d88c59316231425a84bf1cc5262e7218e4b0972391a462c9931ccd1c96326864f00490416340804109c2231205dcd4101761c9408249238a5a0bc2082c10f124600f401f81051a8202ec1338cfd1a9e262c1ff8411021e00fc15d80bb0222076413d80911499262e638898b1a31293605d800107fe07442038c15149a1ce4188846b14a9248e6a0810f0176074c0e881d5004a193449180971ade0c7470c81f312c535be04b81d1120e19340fa8e19122d248e08280bb03aa074c01282710c9a11f46a0810f000210441ff8407023a372427589230aae155404a82bb046a385c70e8d6f08ca07c44854d6f88da0dcc6b781d91a1e07dc0734d6f9ac21e7c6b74e1d9a1238940ec83731ab5372612d827103ae027413d8d19046a387425a8ddd1b92389270ecde11b9238a268cc2671a3212d46da4e1983ae0ffc2039223278e08d49808c709b930f6c98049238cb619342ab854b0dd104160878923173a0412491cd4101761c9610d821d18e104166a08d11021e02ec00089230e4a14b469d81051b92385e20881d303a2))))) (q (q (q (ReplayFast.packedGroup 6 0xdec17c8e39059e243c527890d03b2009401e8d5686f719dc1bd490b8e6e1044203833b27820be245dc19503d63612369c2b301b90dee27688ba830b06540c2837b00ce1b4c6c281eb1a5d1b4e1bd818500d6019c36981eb1a4e095c69548c19c6238a425a8e24917b1a0c15c823286f702ec01d897f03a607544608025043a22f41bd48c18176101c0ca83ff08ca1c940918c14905720ac0fa820312dd20ae4b181f713c51c960e8882a830b101c0ca83ff08ca074c0ea8069017600ec4bf88c106f608749298b9d004a11f40c2898b0e49061623e806903a617e42ff8185013a242c2cd85cd14d1262e0dd8095131529a60fe81fb13c5230603480bb117b13b4943484b8d4a0eba369cd7d04ae09446c08c391af513666de82511bd10ac6158826b04be3692158cdad04aa37620cac5f90bfe06540e281b909b20ac410e930f173a167c369884b23da262a425c21d03a607440ea80950126075c012930107ba3054415c1f303fe258a392c51724f11b4e33b86a51c2d0ac60ca81b9038a17e42ff86d30e4a19dc26d82b127351c9626c86d308fa29a40ca81c5037e1044203837b1056041445e812709aa4a1c293827b0a4a12fc17c8e931bd235946888d3b059e15a40818a7a8da713640ca81c50da6046c42588c101261c9456381d501fa06e42fc85ff0b3a06fc20881d1080e14b4299853d0a760bc406f86e918720c945ef8201252e20ac55486b71b263594688857d16f120ae4158db8917b22f46ee48c1813609ec02088c490971364369811b09da212a08dc117023602ea425c09b0076338c05d46d3909613b4369484b89b206540dc88c10126212c3ff897f0175212e4258c879af607ac692484b9096321c0f58d7c990f09545c5c1eb1b2523060ca81c504f6041446244d9832a023413d8195011a019c03684d901123f3234ac4b904f513662fc86030d29065630185f9032a13645c5806700d601b40348d7d1b02096c4604b8b89b202ec01d8123012d25fe15c8cf889b306540e98c3909b235ec034818503060eac2fc85ff024e027c26a84eb0b3513664bf873d09b125fe0ca86030bf2019c035806d00d235f412a88c19b261a569e0853089b306542fc85ff17161a5446084d9075625fc2cd84eb1a1525fe0ca8b8b0d2a230426c83ab12fe17fc96e8d0a89b317e42ff8d9304aa35f498785a50b3e136468548c183a617e42ff81831b2609546be930f2686169234ac8c103a606146c98cfb04aa35f410e93a1261e2e746cc8d9d1b0e1a5468a8d8b190e12d412282c705c22e6c6914d1589aa47b2643c21d173a361c9d08d8b096a09ec64382c50492348c1638b9b8146040c5cd4c878c0617e40ea81d70482024407e85309717074c203840d0cee4c545c581850d7e321c35283bc990f0fa42318da0987300fc3ff4b8b8d8a17e42ff84db09de166a0cac195001200ec05d803d03a217e42f88127013e321c27592d71716118c95b8c389a17049c04f4ce38e6e1b1243dc7370cee21ea643c03d01222b442758b8a98734a3451b4b8b833606446b04ad183a223f4958472583a607543924ac783a6075432d865d00492aa65548de0909734ec12a8d26905739e412a8de486f731c44158e0e832b04144258123024e02ec045806b00da0dec341823506e606521bdc6d318e209ec7078dd5117a12d455441959096048c09380bb00da01ac045811d020a0efc3418235032a177431f81eb1a910656203841105de02ec028816d03a217e42ff859d06f608540ca8d611c1634e468782c903b20644563419586aa065469a8e431aba342c05193f4832b06546ad8213896609ea0cac57d03a206541098e1d15a1212e082816d0bf217fc04f8097096213ac27684d500a2019c035859d10520dec42586830ffe08cc15c8b8b1c96359473382131cf12e2e10a869304b634ac6818e0b1c0e4de46aa484b8bfe17e40b6859d109622f455482131b72095473c4aa99cce09546da48bd9b620954725484b9aca09546a747ff855e2aa21bdc5ff0bf205b42ce8de51bc237746a882138afa15a40ca8b088003084c3ff8ce309aa39ac2768e8f0d2213ac73e84b103a600044379291247e1e646cb8eab0f4a01a471a83ab0372060a000c2130ffe338c2768e8f09d639f41bd8e4f0002370433a80390962074c0e893fd1ad200f40b181bf17151ffe0008dc104261ffc73e84e922f11ffe4258e6b00b201f41bd8e4f0002370401c82130962169c27888bd1b2e067c3ff808704a609946f68e13264a041c69f47ff842601f4425837b0b4e13c47358e4f09621ffc3fe924125224c1c46f8ea70df23aaa45ec21300fa212c1bd85a709e200046e0825304d237b49818e34909700046e0821309a645e2000c37b1c9e084c258884b0012009c022803f009200046718d69117a39ac26884d31cfa3a3c0d3886d190e21e44018261010e37b402993e105c234fa45ec84b007e338c1bd8e4f0426016461c8e7d09d23a3c3488d15117a1ff268ac213187239f42748e8f190e212c01f8ce300b201246b480270962021c6a08275031e064c71a8c6f1b2d321e425803f19c6002402280011a2a03fc08093571a7d30e6425803f19c601640248d69008a345401382130962069c61c810d010d30e64258009008a0004109803f09360dec2d384f10e8619f467187fd2522237c98a8eaa9097) (ReplayFast.packedGroup 6 0x6a60d487991ac906a60cf87991a21067e02980a327ea392c3cf8e56805b17e42ff859f004e347466d8cbb196632fc65b8cef08e64d442b4812d0146016c2bf881514121f9a001c18501720dec00180b9005632dc162819519ed00ae03883a280070b140c280b906f60654526802b000600240388aa9005a03fc08086d31a2100b6162818501720dec0ca8a4d005639e400180791cce15f425d8dbd005a067c02a934880070b140c280b906f60654526802b1b7a00b473c819f00aa17e42ff930f1d36167c0d480030ffa021c25884bb23da399a001c57f033e0154948880d1036237c7338e1926860b1c17083891552000c0ba41a9858a061405c837b032a293401581d101fe06ec55481011a220acc28b80e2832b074c2fc85ff00ea494c1d393670b360632015c2c504da36e405c837b030a06540d48d4f034e13142fc85ff02da00ac0048047261e4b9c67e859f1b9214446da84cb23d914469428d250747047c0dd402b80aa0b141368db901720dec0c281950352353c0d3802b08f6131410e860303a617e42f885ff03aa49140128db700e21a44554923f110a200c04380ff02021b4c67e41a98d02012c2888498832b09b46dc84c506f62f1403c930f0f3237320c2c0b9035206540c28a7a832b333c0ca8cde835302e439d82c504461a0c3ff82af009201140048027009a08c497383550e7a0e8c40c8d1d199e32ec6598cdf19b606a4436890b8ad2054240cc0b90e76242c4b18053131639e47188d111c9613040d880a30202021c40c87fd1cce20349ba8e189317014c7d382751aae34147128e2d034e21b408088f08e771cec66f8cc704be333a4b1ce3904ea3a4a485cd3b04ea34ba26ec4dd1986331c1288cce8da707440ea86d2919337c41298dc4918337441298dfa9053012c414437b94d2242c66f42c5858a14fc46488c1058a047c092873d12c61a0c3ff82af0092478c11881d503a649840e8827b010a0dec13082750d72130c25e8ddd1c4a3874721934307b62b521bdc27b03aa074c930841103a2101c7258d111aca34ec59084b703b2399c4c58e3117e60dec74b8e6305f215b4599496391922304162811f0172180c2fc92df030a29a453d92e710f60dec29848c9918200243ff88c9158e4b7c534807904f6258c25b84bd1c952b1e29f82c4955334ec1368d24949b364c1368d7a92c7399c1368db491830b1429f896290f71aec13d473b8e76293226ec4dd04d209746d244dd9bb2094c6d642c5858a13a426e88c110f6002403880750ffe2aa41368c8695532e2c69d487b918221ec1624a7b9c6209b46d6418584ea0612460c4dd058a13a439e8a690ffe0abc0248a7b0012230253dc4e914d21a0c11883ff081a4bc41c04a6994d237a41298dbc94d309841368da4949b38c41308dd891830abc1a0868304621ffc02481d307b20f7c0c18d4d0dd6151c56844dd858a1374274873d0172074c0e88cdf19a62304663825f04aa333c66186830ffe0abc68b8bf3008a00241188341197633ac65983d907be07642b6818325122b3a460c2c5017221ec038807519ee32da43dc4d10c0617e40dd92e70a610b1616288c110f5242e6638255198521ee13d887b0172242a460c2c510f6262c4c488c09317101c20683bf04ea09746f486b1268601e44168957095d230613d86bb04f621ec39e8411080e38c4725837b1bd2094c6de82af06762c8429382f886f74d9c70c8d9305c207ac69d42c584f602e41bd88c112c62624162826d25be25fe73384b71c9525be340849092c709ec05c92df12171aec66f48c18e7a02e434187ff055e0134024804504620d0446092df1a3123060e88083010a2f0496f83df149a28dc35d8d6a86f71cf405c860307fe17e420383bf06f61a0c3ff82af009a0cec1a08469273a1b9c365853105c2346439dc27504ba37a21bdc73d017206543628184858b431c661419584d609d4661418599be09a46de40b98c0617e40c280b900d64e840ca86b1024e06ec2984195830a065405c806b06f609ec15888c12742180c2fc82c5260214c40358407081a1cec68a48c1843a01ac5ce88c508fa4d0c68a9245007a342c26cc17f03950ac639b86a5240d02e61bd80b9030a30e40ca82b119c613621bdc0b9030a30e40ca837b056213b426c437b89aa06149d0806b024e29fc0ddc1d527d102e60c2819503760dec460827b0172135471493a11c7238c434781270e7a0cfc1a082c705c20acc6978b9b1a092306718806b043a2e747128407081a230425f93431a2a38b439dc59112ad02e626a890b0962101c1ff84690e764e8430185f91c5202e41708530817330e46d6806b043a2e747128039274238e40ea824901fa0cec0eb8d2f05160acc01e931d1a0a355c43e80a30206076440380b8921701ac1ff8bb70122075c124437b8cee1cdc35284ed0d8106ee0c28c39032a0ffc20382b11c621cdc1bd8d2f00ce046c0dd834108d213b49ce41bb80ce046c0ea80fd0e6e0744159927b121606ec4b192b683773414033811b121600f46ab81d903a206ec6c28191146e258e04986c4921713b404d41bb80ce046c9f88e25037607646ab803d117706cc04b41bb80ce046c0e88a5503f628dc29384ed037638a413d84b31c590dee0ca818518720ac47188dd90822074c0e8840703aa03a445d8069024e242c1598d050206)) (q (ReplayFast.packedGroup 6 0x3bc412a8f009a9f1aac3864d4d8c621f3c3e687030ef933be3508cef0f1135265bf86f516693516137827304b2438a6a0c15b038d34fe38582f898831dc46204d3b8e1649d43578a7e9a733c3478e825b1e9934d61a383b2828b051415d4d318856057c06a81e09a5f025c697803d03c134be01d80969a573494668827119c1349e2f485ed0a6134966668e0104ea3842691c7752231348635087d09a3b02ac96482c09a3708ec1e490d09a2f00ec04c4d158ebe0e1265bccb71e19343e11d8c469a0b3904750826b1ba5340e03393f9013533fe27686c499fb1ad438e4cfb91a24fda67cc5650c0933de2208b5099df192c35f436d86da105a675d0e91e1a09a483f485980d20622353c6a710b21e22673c44908d1338e20b806f0155190e115864297170f245c547cba8e652c43e54ccf80d64f32665c06b2601331e0418cf499873c7450490dc997f01d45f84cbba962492412280750b4132de77f82551e9932ce1a4812f06f9314e6298c48990f1e0c3e8441d883a106c59447bb8ee61eea472c42b11ca0df2641c3db09b12f7e37e8bde98bb05b40e34c5384762ff261cc06700de072261bc17d094e168260ac7b70506105a5f9c06701352f7e31887ce978303ec9b44bbf83a60d249064bab8ba207325cdc22902ba0e0a5c5cfbb292643425bcc3f505a12cce9648009258d2c8e3af837e964301d412448c78ebe0e0236cc8c70db12be60ab815f00492b56343875e95a305540124ac988fe4cea3aac34b0ea91e061a480248efb1e043be4a7f85e229fc17a4a7b83ca29ec0f34ac7808a500a554c071261d29fe038930094f7010c0704a6d83ce079402192c694d3113c9264a518696105a526c64b0c8e1e3251dc8e5070925a6215896894431d3c3314a0980d609124c7c3f505a5262e11482be92d30af44b1c369082d1df63be866289eb0a0c27a490b8de21c6a478c0452501239620582c291b310b40f248c988825142460c43d28d922f63f39484829b1ac40a646ef80161bba369c44128f90c2e30d86d2852f07e414b42ff86160bfa457c059263d215e2268856843308645d54037806e4ff2454c5c315f1200631288008fff10f43ff451780da145a442c0391fe121fe260930690e700dc8e9484b885e506240dc063115d20668b687930f361e648b5481583a222a224cc6850931203e27393ae901b01e48f6480b809a4b4a403d25f26420aea400c4430f791ffe31094248ffb18ac22687cc8fd710bca3b47e7819e2a9a3bcc7d51045053e3f2924a8063028c018814e8e6f0c344724725866211aa369c5a924211a0617882f5014a514a321c42b286a0dfa28cc61703cd0e6e2dd8c5287330e6c1f883988a2f1354943449980961262288c5110a2e09cc1308fae8a2f3efc12c8fb28a233b34767825b1da5132e766824f1d95127e7d58faf04a63b3a05ec1d303aa02f21d7c67f25dd0e8e31f87da852f07c40fe8a5c843312f42618e42842f07d462e411b80ce046a0f6c725182906ee06986e48353002401d80ba828b1b8406f413d8032472a084c1f7159103b60768a3b02862942076c149028a28da05ec21b008a0092043c681008e146424c40298f061692001c001000604f40438d090172065405d8079027a021c05c8195017634240388028817302e4707826d1b5102e61398a6c8053021c30185f9005214c2043c13d0172335c6658cdf032a2c8a014c6cb027a10342ff8d090d5606a493781bb04e609947338d3b1b2636f423a805902121a0c0ca80bb1a220064004802901464a9411a823306e60dd41458d650eaa064c0969371058e03b44078811100e1fac43f8801017a190c98f808709fa392c258925e837704f40d490f91b02381c707887304da1a446d4849f0d06065444280bb021e340c40180090052021c46c81931aa906a60d4827504e637fa0d4cc371c1d04f69e0813d032a02ec05c8cd7037606a4038807914fd06ee0dd8677027a065470193148377202c352869f027a19dc0ca80b919ae06a432881bb0e661b142fc93d70a8e1b920ddc13d0172065466b880b0d4a38820d4c1a919ce37520d4c25904ba37fa0cac045117904f605c80270d4a04f40c28cf2827b02e4013813d0d4a37440c2c677261904f6352867704ca04f2013cc831baa48c46d440038002000c013884b0352230442581a901721cdc26e86c5080e17e40ca81850de21f44231853b0fc506a633b82af0e6e0ebc32886e9033f14cc36241958e6e4eca0c2d3c11096009c33b82c51be223247408eb504ba0abc71c8bf30f2a3ac20a8c7490ef1009e39b80270cee00b698d86be804f02e416287370cee4c549578cee8007000416280b9030a000c34187ff055e01240228bf3004e01341188355005a054466f8cdb0f3e33aa0a8c195033e35946888e971c96069c2b4867302a244120cfc2611f4e33fc6a88df51bba4c1c0d3890a832b39e41308de4805b00040018683055e08c41aa818517e60b143ff804d0092009c004804504460bec05c85f9080e17fc0ca802b261e4b9c3e8859f005a06ec0cf8d3b1a7234846a28d311f4e06a498341bb9b26363c3cc8d9c833f014c0cf8e791c8e343c6b08e851f4e04040c988f1177d067e0cf857f1d36396c6b9866b220a06a69219350833f07440cf82170432263c4b48a21084607b43d88296833f06a46b9819f1a35) (q (ReplayFast.packedGroup 6 0x291422487cd0f661f240e88429248e4f4c2348331073e1b4420b93c905120784005816688433e1c0ec90188787109c392439785fa2b2a1c9c2d7072610a41cb8c2718562a14a4c8c1d285a110c5ed83c318121c6419884208e332f6c6048c2718562e7c3dd9464878750b45ed83090dea111423583310d6e2e7c3df86d70e3223e21cbccaf072610a416b8ba7072e2cd4a158a91087a0f0c53e4ba7872611141cb8a450662491a1cbc39308522914a4c91d31ad20e5a59ac0cf066207849238405057629e6160804914f10e5e72b86eb21910e4e5228d4d0726309c6158c0918960e5c59a8b9f285610845ed4b35948a0e4c6138c2b1a9a30246258397062a1dcc6398cef22a12b2e13e82d2872f0bec198832b173e2f6c37a823b04fa321a1c9ccaf19560e4c6a68397285631245fe842186121bd46b0439799560e4c1cb8a44878718941e1439795962f4a1c9ccaf148a353417d833106560e5c3d8839316962ca459a8d49083e3a9a1c9ca4506562ff45228d4d05f60cc419583930c4a0e5c2108ba707870f0ca2d44218dea10843d8827d286e31221c9ccad16fe343c5e88bfb188e1ec4210827d07860d141c94d4d98521f261e88d4d0f92381e1ee80a08f931f246a68a451c0e109c5c08eb1159708945654eb183e22b72565c3151595381e6a6844508d52b2e56585391cad353652283311a9a0f745c08d692146381ca0681d9203935a61128bd29a9b2e040f88b14948b0b5c55e49e394ba07c452247cb844a29ba3e4cb7f03e22c4a16bd2311f7e10b43e592bd241217a40ad89e31ad2074416b80ff24960cfc6a68eb11f1a4dc4a3987c89f1b314c86e4eb185ae3efc0e89231085a1f2c95e89e302b6353407f924b067e35a47dd8f8d07aa43747588c309a9b1ecc226834707b648746c98d4ca4631f2c16b8d6901fe492c19f921e9f1b1f2c6b4911a8f970b5c22487cb29363e328e9d2d9281a07826f8c225213d1f2e16b84492496474c3e5863110461d8c71c8c531be214b47db51d3a3a60f747c6521f8ec638e48a752118d6a09ea906c6870ec138e671c8c28a3db49a41d651d385ae3efc2148ce6a1f33f947f687a51fa1393e72790f90cc5472e8828d8a93c707fc4f146d180360d343684d0f9a1e2fea8bcc0d522db05640f04d818892360242ccdf510b1441600d801501f9288690a8a210c0943e609e801f01f9431e318852510453fc61a984169f9b1d441a94fbf83e62e0216bc2d7195d2e0e0f98b82931f08ec1e4898f28ad3eee1228a0900ea071a16bc2d71f6535868a6823b1ac13ece0ff8c689f5f0f4460648c183fe07cc5ab42d785ae109ca1588c1077e2ff42208f8d0c4a4f4c1ef8c4928b630a2643c2d30f77210447c87ba91830b5ca1584271956028423482fb088a2ff462986f501d61efc8ff82d485af32ac7c682d7077e0f741ef8c491852189435b8e3911810b5e7c68cab01420bec5e981f308862e0421493d308d2111c5fe86f504fa03ac16b884111f2321a7d3c1f316693e360fc8b149ddf05f403381cc9d9b0f0c220945a9d97056c553949b1d6b100c1ce4eb184762fa2756c26121b93aaea5384689d4f09f4a1b4ea3859e437274dc41906c93a5e255807a9d27011c9634e8f9e2a3c5c25c8f129d0b378468b4e818ac204e420786049cfb1ab494c4e6b8aba12142b74c4b8876110c6254e6384fa107c3f74e5b89d64d1a6f6c62d1bd9395e6478bd30dae32aa727c01d002e03f26cbc7750b5a1eaa168c3f50686365c1684e398eba326a3a9c7530ac20d4a71ac34f076938c600d800d01bd38b63ed942a9c5300ec06f4e258c8e1c32710c34d076d3606213846a990f32bc5fe8c490f7632aa5ffc44d190d2f8e35186628fe3010c9c18eac872f36045f1843d17fd0d5e1fa83570529051e21e8777072e1ffa09fc13f028e1fc216cc2bb0d060b6270ec23f05dd385e13f921b1c270af402283f38cfa08d216cc03f04690b5616c83f305a9382ea5894730fa1381e7c692d92145380e13691749bff01349364dfb9bf630241e58c309bf70f0c1e38c0c9beb003400a80968ed301143b44df181d62ff2651c04500860df2620cca31882312a651c7730eea328a6f6c531094a156a366c6cd0a61379600481629bc3004c00480e09bbb007c00880dc9bb300ec9d24dd5885a31da6e8cdb5007e0df263bc15b073a2a9a57dcafb0b92170463b4afb961616f457d402d8cf200b26e6c25f1e1923a633e867907051e3632c86510f19215642a88e89b931abc3c64dc5850a13ea6e0c21f043a0bc26dec56103051c663fb87189b7318bc3e84db7a22a42041498f789b6b0df46c982328e131a0c37347058e0a1c243314db19ab601d41774a518f6a29426d6c043008a0e0a6adcd5b05e936a62e08c949b4b1d2c363875e9b3b22842c14d998ac218126cbc23907650e766c9839d06f9364e1be86870701363e29e85dc9b1701bc0c14d73889235ca6c3c4490faa526a6c2c6b50e3d360621c8441189516163ba855d0b5a05cc2c24b8b84762e2a6bec26b21a935ee7818eef04d63c1a6b9c7d517bd348634f8d209ad74b2400492b49ad30c741908c669aa3354484494391e2d35466a8826104da41ba6b0d47321b93576033806b05dd356e384930105dd355e0bd8fe095e70f541eb8af28f7710e43dd4d559e3a437412990929aa3) (ReplayFast.packedGroup 6 0x4a96952826904ba41e2952d09d04a64392921cbf30a6146d603582489bcb00546f251118c2a07a2831c3df24463a9e05084490fb537663fb88b69b8b0c6422a4393879a0e4a6c9c44316a1217e3d8827d10be1b4a0f7c44303dd363e92184c3097a44722c2c6230b09353639c83a28ddf0744377439588760e52090c1211bb103e607c8dc49a93104400186d507fe0b02340cdc10d012256310889486c7107c1b14b39885e2ce25f8c07720c5210e21b884297b71934361493183ee07f449846438cf2190a550c59125312a3e1bf919f06f924f6101893c8f9318cc41545af84063a9a295c2291a9913ee2d785b914150b9e0aa82e680eb15143a2872d09f601d43198d8e89f729f43198aa114fa18cc3ef842508ca10245ae91f50e7e01d429586330a6e14f439c85d509f618646a48a4b1f7652c40db8bf089f7482c0ad8bdb1a4d01d627d80750f920ccc5ae91f50e7e2a3c0e694a314952a3e27d80750f920ccc39f8b5d23ea292c8888cbb0e491f2627d87c9104513ee27d8a8f07be1c62550c3df0fbd2a3e14b84fb89f601d469891ef0a7a124c39f853d154228fe940827a89f701d453e86330fbe1cfc0e883d908b24d0c8da8a8f188d0a76316859c80eb14ac14e8a3f039e07340ae815502b614dc3a2872d0e7e038c9528425278e488c5918075080a18b40be84fb1592009203ac1cd1b2601d452552a5853a28fc3e4c1cf02b61c622f9c5f30f914a6603b84aea51b004c00480dca50b1ac4331501d9bc2079a51fd01d0a7a28fa80ec7450e7e0a748884ab1a4a6166a14ec72d05392a3e1008ab0853b29f4319829d08c61f7a14ec52b14fa4a1429b853d0e7e349c80e842508b20f7c1ec829703ce29ec6f08a8f053a0912942ca7d0a7a1cfc80e83d926862a3e5508a8e947f080451f5243a24212dc8955111a48644d478a8275222128de51b8492a5033c1479acf2b1e6a3cfa922cf171e2212d478952098c8e12ba6a0c01b001a0382695c13302c5349610d92449a3b09846eb4a3d947a34925aec42525590a5e3198296947f170c2e38a3e947b34ac13782731c6514ae29b92090a560ccc29e87390e7e149c5ae8aa114792d7621583df24f6230c68e8d6b00de350251ed1f50c6617745ae927b14792d768fa842b08b228f413f8b5d057a07448da4a3da92628f2936c4810cbe19543c4859aa36b10ac1b4837311b207842f791b4a49b2be40f24b5d885603e413f8b5d057a011406f4f059e0a462425b91a4a48b087c15e51819e0a3cac79ac4b51e693c1625e84c3230136b66d692c69a8b4b1c0f04c2b8daa000a173c56105cd14ae2958a7d0e8a1cfc80e83df244647d422394931497351461548a982fe34d2295c7450a4e1cfc2958537149614f453e86330bba1f7c21291f508ca100c2238b331dea44148e594931b6a058c0f385eb0b3a22a47828c2a8707497c248927f0d0a0e0a921d24304de09c479f52439e3e09cc8b44dbd8cf219f41bf4a4b9496118c4114a4b8a7a4824525873f0a4e36f2547cf05151d36f631985dd07b236f451e8aa184022a8251ecf05147936f631680711552166c6de85a09e0b3c1412c827321e93c16782825b1e7d28f651e827a951f3c5489a826121a5292e90483d9077e14f453e853710d622a413d82011496187431a88b1116a47e43fa86bb28461eb43b88a8e82bf057c2494a3b8eea417a51bc04d14750a5e47e829703ee28da918c7731691292e0fe8a4aa41329f480ec6330fbd27fe305860913fd057e216815f008e07826a2cd45203a096c1388f02a03b351478382571e410d261a4840f069633e262ac5c318a9033606680249f7f00fc4724f8d8c9e197437642e786920b9a7c3c60b155d3bd6005800901f93a9e0fb89609b27073c0e68155031935ee306860916e935a610181f716a5358624c837e8213080c0fe810895a300f4568809c9a9b05740274d498a3a16342558d0fa62202ea392c5c70e4933be0368cad807e026a3bec77d0fa11c962d8872492c700fc5f9436f86de258a643c1c906e60732625cc4b195a321c12a826d1af532b6625827504be35ea643cef304c241c2625cc4b190e09441348d7a990f438c1298f209897426c83b825d1ded311e6238c4b04aa09b47824c4b9dea098483a4c47a16a3cfc12990f4947710ac023804b147530ae61590d121aa09d47804c2b98563c5c12f8f0e9857098412e9112984f12bc3298564983b05540ae8bc098130d240aa8138977701bc0388d348e3308041018bba87871c641e14781885a074490e8781082d2f6e0e781c70b221752558cab1094a2a862dd85c315410f0e1e18b8d062629da38cc31d0e312e9e32986470ebd2c8e10d851984422c8a068c0d10a312c8e330864f164524f60fe893c966b44dc565cf7b0526421a53ec54514f92a462e1827a94fb1f54532c20314c7080454f4a3da26a3c5425e91288737170c1cd48c78872515a435c60b0c12322a428c5450a7a0262411c633257a07f41018a3c8f9317ec29847bb87021d2c36847258b762c2238cc3050622298a368cd93118d0f0e18382fd14c90e7e00a800902d10e56311817303dd0e4e21b886b16a10b4e6148393089229141e1839324962ff46558309073e0e4c925863108921f3441186f107a21dac21f8c4917a6314c1a2827d05a621441ca439f8726492c31888230e06)))) (q (q (ReplayFast.packedGroup 6 0x4ac258809f024e00643db86010f6a17dc10d851703d2365228bc5f70f6e18043da821b0a2e07a46f54517859e102420982ef0f6e1ed42fb840f0bfa086c0f58d3d1a5a19f433186a10d3e0ef42d28d4715a6350a167cd3703d63632095c03100ce17dc00c80570f6e18043da821b02560b3c73481e98cfa07a433142cf8062015c0358de304be38ac0e282ce825700c4035812b097212d42d183bf04be10042078de71bbe070428b45a38802103c16781c50382389c28bd29d07010b3e02b84b126de4d02095c03100ce01a409588110062019c02b84b10c0217dc33e9334825700c403385f700d2015c300812b102207a634f8530827f37ac12b8e3282571024209803100ce01ac177808900321edc3da821b0cc619f41158e1124460f0a018c03f00ae12c42098401013600c423d864d0caa08cc11a9287024e0b040959341091e39ec73484b31c9904ae258809d01361954093811d08021ecc20792e5038a04fc6a688dd1d4204ac25a8e2b04e23822095c47b1a6607ac6c44031896200fc04d84130c0200c402ed287023a02b2018c03f096202740c7809b00ae104c2008409081e17f410d8025025619140939287023a1a4c1aa8ad1027206e40bb8dd11ab60b047dd81050062383471782571bcd00c60f48de31a1a34dc7228d5f042a01742398569006107a62598ddf1c0a095c713405789620b3c0f48cef024e12c402b82cf03d2168c01f806d013a33bc23e84130c02102420785fd0436145c292811d05ea02b470c80250d262b441738139077606e429c854524be2f92349c413080208bc11a868305811916972935b0271168e41785a31c9912b612c8e10859f0b3c417805726a23932167c057096213149b7823d8f6a1ecc724822d275e3972116c79b0f26389c1ba8e5883d3015c9a88cd481471e4c676405788fa1edc3da821b0146198c256821b0f6a1edc23e80a30cc61aa434685f70bde180420a8e7d250a015c25f84c30cd611cc25881e9199233c4674852719720b3c116821526ae06dc67286c90dee233c45f874919da097c1ba8cd0845b096c66641e9843611f49428413081e17f401f8cef046607a4972935b02720094a3d80f083d3049c706825b1bcd04fe9ad81c50701028e02b84bf098612c402dc6870d0619ac239852700b6014403b807900da33046648cdd19ca33b465c86930a4a33a436482cf01464ee467840a3842a1d241c88645106608f202dc6470a4e1a1c341866b08e6120c30084010bde12bc2929387007e0124022822d19ba33946768cb919d232f40f48cb50a362a842c7868f0d9215b428080a3198233c45b28c1913fa016c3a4813f0c894e1e32384af0a4e1a1c341933b19ba33b42c7879319e14cee23e84130c02100410d8cef0a2e027409380ad05820094173822e80af20bc25884130802102402b8ce119de4cec3418e910a4a047409181270a8a3a5469e8d131c22496416082910e260b345c9533b905e015c67084b100da00fc677847d04364a1411a8deb106308541aa809d031e11cc2098601081e17f408e81231a7a344c056805d004a2b4409581391ace00c497285691cf520be10d867d0e11015e26084b11cf64cec02b8527102334f40cac1eb1b29015e9dc8e9d06ea3a643a4867308e601dc416859126ce4e5434685271bd63a5469e821500ae0b3c9ef8389047a20bc41888bf10221b2474881951a2604049c353df837a061a99dc4b11c661e4441686b112af09746f547919c661ed4204840f12ae0ecc99d87b50f661ab43c84957a686255c40653dd8e5a39da4eec9dd0aae245a942c7b70f6a11f494253d588ca4b129e4c7b515a94efe3da87b30d5e1e1a9dcc7b50f664eba9d9c4b510e54ebe356858f0f0d4e9e738938d8f3e39929c1ce710f2639ca9bcc7931d6d0dd63da8374a6ef1ed473987931ce20dd61ba920ca69312c49a453758ee23afa5f1c73f19e91c263db87b508fa2f8a0dbc73d0e11062609781b703114dce23e8e7ca6db1ed43af53698f36001a384c7b70e114d5e3db870f0e223394384c2af0e114d562928ce8a6a312c49b747918b1e1e429a5c4bd098639129a4d36f26352b4e1c8858115a52f8673084b719e92d5e5ab8cdd1cca12dc7244b5796ae335425d8e4496af12cc2608cd895a70b2c5f045a38d12168a460c71911822a6c0fa8a5c8213042456981fb03e22d5a98ece410f363afa71fce3f26392f96209840905e2103c1da8e5d1bbe389c7028e55071a1c541658be4a63b4c747175341a68212d425c8e48a683399425f8e44a6773a743cb932395aa3a62990c7a51cc94c7e3cd87991c5d38fe3d287991c7d4c763cd8e889a534c7412d8d28a63b4a4412d8df3263a378a98dce691c9a12dc67046698cd619a472c530f851e3db2656c06b1959163631d858ca61b2afc36b8aaea60f10a40f052ef884e0ccc235477d88961df2974c02f0cde123296bc4eb250d1da61ba8768a55701a401e9340a2cf459c9558f3c99d733ac12e82511dfd4b4e89e91330966449a955d187098246aa8b3d1671e8a12dc8c85167896612ec799412d825a00c2563c25121b922e61568ac690ef1a7495540358a0200d443b88b8a2bb459c259915ca57b1a5c3f444a3a522128a958c039044d3c4e78884b31e252e66280829317314abe1cf9444a55b4a349d352a5a54a3be479182511e11) (ReplayFast.packedGroup 6 0x255c3578663027a1e5c1248ce116ca06dc47892e706523a4428d8d131d2a1bdc2808a0092af38cc6f5825d19c212245b248719c661d5c3db87b50802103c10d8381046a004401f866319c21abc4ab466580ae1ed4332932290371d141d1466596ae08e43da8ad51c7a09d412f827119da37dc5698e1a8473028c02b881b06ea08e474c8eb911fa37dc130825b19da27f470d42399036028c02b82391d3a122c6788ebf07461d141398e1e895b0804524448b806223ca11cc81b00ae00c453388fd047237ac3328d6711720dcc0e1940d09161a0c4388745095a3382332c6651c9908e647e8375093600c433482391bbe269c6a9887310de37f439c87450e5a37bc6eb8df3006a09cc6948d011992046427592fa934f08e447e88b906e6070ca06848b0d0621c43a28cc904e6375a47ec7b50f661abc1d48788847300c411c874504c2096c4798ccc847308e41ba8031091623f443b8579134e13ac0e285d894cf206c02b80310f6a1ecc1d1848b123e1a4455087870f1215e42c983a914ce377c6a98d7f10e6018c97b4aa190360e8c3578dfd103600c402b83a30916247c533c81b06ea0e8c032803126d623f643e924111f9247e7268d670ccb21cc43792910cca1abc8be8dea8ccb1ed43d987870f1215e41d488771bd5122e02b80310f6a1ecc45c83730386503433286470d060f9c3c383a90af221c44d38e4d19c23a446f5802f10ee096443e8e1124820ab424585011a2521c627582cf013d206e051849b00621ed42fb87b30bfa392474483751d0e206c6b188b90c8e1e1c95c87889037126c3da85fd0f6617dc4768de710e221ca116c03f06e606fc0d3cdf502cd028e02b849b1612067c0518e7b034e13c2051c19f1612015c1ba84eb045a028c670422d95422c240cf83750aa6015c116891f03861dac24d85f70bfa206c2d285d6903722e43238373281a070c9378deb07d60ccc256422d95422c240cf822d06ea154c34d805700622f8c74c8d6710e621bc948881b14ce36542bc81bd0bad2f8e1ba891f84e61e4c48f87451c352c2602b8b09263e39ea5abd3c91d0d2c265848aa100ae2d943a28b5696cb00c44798a3c96af015c7504b09845a2a8402b879b123e19ac01887390e8a1cb471b8e01147a38ec01a825b09d6341c6ed8123195908b602b822d1c992b4e275812719592a86550819e915f1e4c1d188ae95432a841d18057093639ec278931f034f11b40d342e38f6e1ecc1718d4e95a333940db8ccc9543015c48f8ea093fb13ac4f1c1c51a15269e67a82611bf9247e3b583ef06ea4c7247ecebd1cc24ecc6bc48b9809241aa457c3751d0d1e5e27581c101391bde3d987131d42384431f87e106620ab4689810d125919b61d18eae891313ac0e08d0a87df3a843c98ebc87471ecc1d141a78f263a1a02bc19f0a7e067c27480570cfa00c40d383ef26da22bc2448e491d0e19b46b183a10f2e38ba336c87310de4a4440d86f71b2112261f7879500ae0fbc0cf84e90ed619f49b6879d11be21f492080311cb238f424483a10ad235c2244c02f25d2122433684fd117d22be70687951c351bde12c826f1bce4c0c71743ef834e067c274805707de126c3da85f70f6617f47028e5d11da09646ef43ef833e13a42fe867d26da069c02b849b0f6e104c3da85f708121ecc10d86f70d421e243c388ed0cc61afc1f787290e7e0eac17888b9115e37dc12c8e1a9173383412c8de6915f159c48f89a70f460c1c88d46f78cfa015c70f86f70d7e1cfc75f46f78d4a09646fc41a7833e13a433e81b70e861afc350936d034e19b67548e7f0a2f1e5400341a7833e13a433e936d00ae06dc3a192950d7e1a8428b868d101211d436481a71cb239246ef8e5d0cda085446f874928dd069e33e874310121ecc0d38e8d1bce1f74231825d1c5d069e33e87430d7e1a8434688090dee37dc0d383a104ba38f237bc87f10de4a4445741a78bee126c2fe859b00fa1ecc75c8ebd1ae215ec3ee8569034e2c2423181ce8a2f00c472a8e831d4a3adc017866f11be21f4920929b006e3acc9f18d6c833f00c413d40578cfa015c45f8735033d015e02b867d093618042fb84ed27621aa416789630a610b3e2098401059d015e33e8be300ae33b436286bf09d21a8466e879519e1015e33e936c806312c402b80310a2e1bdc92f8b571172168c5f048bf8f6e1cd437248b9806212c437b925f00ae145c5ab88338b4639da37bc4b126de145c0188057080210245ab86450dee20cc23585a38c7e168a419c7b31cee204639f87dc8def145c018805716ae1bdc2a691e28def00c428b85a317c11aa634f91e68c8b18042f781b71172146a2d1c7b30e7e1f6a28bc5170062015c9a445178062015c258936f052f4d2c66c84b519a907a63d987da827f23f414b89e282571ce4235403180ae12c42098401007e00c409583f3045e37fc11a8683027e39a49a081e9013e0b3e0918127058107a60358de3038a097c715413f825637fc01f83f3006201ac25881e90d26048c04f813f0a2e393209fc4b50966384473d81c5027d07a602b812b1bfe00fc1f9803100ce01a4035812703d212d440841e9896239346ef934125f6097c713412b8062019c034806b00ae12c420984010256027c0918127059e07a425a85171ea2041416045179bbe096c70241e980ae00c4033806b00d2)) (q (ReplayFast.packedGroup 6 0xafc7bd911f106244da439c4b10c9a1954417801100321a7c04d9287024e123c59a482f8962195432686c3105d21c62139478905f1a7c00880190962026c23d811d013a20bc85a826322d206e4a0d4833851a3e6a418c501131920be25a90a6905b0a3c3898996900712c432a8bda8e93447c25b91288d3f11ec23e869f0db212c432a864d0d7a11ec23e869f0db21cfc8b346d99e0a12ec26284c123051a7e34f88030e7e1b643a4480388f611f48b347e98c5e181236cc47d08f61b643c8c4b309723cb23acca150eba27223a4c47d08f63cd237bc56d06be26ea34fc64d0caa12c434f847b08fa460435e8f3e8d3f193432a84b108fa1bdc259869e8def11ec23e84b10caa19347948f2b09721af479644fb89f628642d58a0c8db33ca4354c4bf1e6d1a7e25f86bd1e6d1a4e19b8e068d1f1b2436c468d8ee2001a344c6290c0919f623f84810c7218f430246698e7e1af2333c3db1151191619591f4891b18fc8d143a1884a11aa1bac5b114150b8e2e38944859f186490a42b58f6618ac90a422da276160482241b789da0b920d8c06b26b1015602a82b482eb10a4a4b41018202044c0858ed082033ef40838f1480b7363c92240538d963894372404d8d6e1aec63f403980721232002c005006b013434488cc80634da47484005800a06dc36a80350062014c734822d19c1014e33e882f19b213b49d886a9059e0b8c7374031806a06dc002803100a6391473484730cde19f402d83a106ea357c738887310de040473b813d8e7e1afa080c68d0d3e1a843528e6f1ce6378c3648749042a1fa202dc0051c5620cc732805b0d421e74739405b800a38ac0db821b0f6a1edc33e86630022500c011801f027a0014722826f04ba38246f18645264a23c49798d371a1a0c9c28081011235014e01a882f1c9a016c3338e3304ba37ac3588175105e38641708d3d00a6086c94286871d3238cc0178031036221fc43c88032699199e02d882f006a3a84245c7b3047b1d1498c41759cf61344416879080b700d44178e1104b206746f54035800a00d402d8e450a4a395202dc03500b605d20cfc069117505d60028175033e3364715848b264105d60ba819f845a4d520bac375000a3364738848b2719016e01a86b3000a00c403e805b1cde05d411e8375033e39c473284f10ace4f7463c423d800a19a20cfd3dd074639da0bac1b7000a1c3c38b8e771c1205d46f1819f04ba38aa0cfc00506ea0e8c9d3405b806a016c1ba85251d66067c1308df2833f4d0c1d4937880b700d429282751c7500d635980350cce016c51e803500b61a4c33381b70dee08f4920868f0eb213440cf475984ea389c7178e3d10da4f8c6ac468f836e00d4349805b0cce1bdc11e92410d1e1e84713887f1c5d1a3e01a805b0f42206c720423d8d1e1c4436488cf04c209d411e8dda8def33443d093c919d9016e349866700b508f69948e1880b7016c666819d1a39016e1ba847d0f6e180420a85f70bde086c3ac88310f3e1bdc73e93b911fa379c130805b047920c66768eb904c223f46fb475986ea1acc1f787990e8a22ba37bce8910363afa349c667000a336433482611bc623f49bb466984ea38aa333c005045a382409382e309d6399433387a51c55199e002846d0f3e39c2171c03f0de218042fb9242845b00c41164035836e1b541718035007e01b426a8cef023a0b3c99d9209046500d601a827319a900d617181b70cce00c401a866904e632d43b48ced0f2633c412d88ad1991016e66e84d100b519a617d86b314790b8e002827104b609cc7158de30dee33620dbc00505c639b40db8e090cd239a43498cd904e2096c7158de30def4df423693828d2719a473481b704e63822334c1b71c121a0c45f873519fe336412c8de30a6649c2171c21b08fa20bc1718e4d1d221a0c0db92851c2237ac12c8ce1007e01b426a8cef106208d2171c2e3036e19a40db881b1d5d19a673f879f27923aa2332c4d5024e33ba171c4130812015c01882e31bae09841168ad085c700c412d8273199208b626a827a833b104c2048057a4b23862002c057045a393400285a709360674278803127923a64a2c87a30ace1e546088e331d3a0dcc48f422d833a00142d3849b0f6a17dc3d985fd0f3e1e649e48ced1d7209844768df6833b4f240028057033a393474c822d0f4638ca11cc12303cd08b62b386730b4e126c01885f70bfa08b46b3803710de4a4411c859d1b2a15f464b4239807e00c42098401081217bc03480a303724fcc6f5809d0246049c43b855503ce1a4c2bc818707b204220cec005007e00c420984090d2219a40ce8e5905c648fc6cd823901464fcc6fb812704b6386a11cc19d04720012171c03110fa490401b8d71045a08e63d28e3c845b22e41b9822d0d060b3ca06419d8f3e0012051c06b27e60e9c08e81271ab62822002c2390cca001405187a11c5d028e00286650472028c11c863f080210243d987db258a1d1423240a38f423902002c0a300ae3a7473d8e4d0cca08e401887b508121ecc20786f70c8e1a0c3c387891d2215e42c983891b2a0ecc00288f319c100165b280051d2a05d639882e2800b38cc0ce802f00c619cc23a80310d2e1b24250887d1102220c920881d091a05d4002875910b91bde05180571d3a08e473d8e4d0cca1edc30087b50bde086c43880490466) (q (ReplayFast.packedGroup 6 0x1f0c3e38a16856b150c0f6c2cf1402282c0f687d70c6211243e684270c9a197c98a82b50b9e4f4c97a42b588fa0064008847b012e14ec31d827b056a086610c897e83db07b431d82b4919b0c2490c487d884e50ca294c90114510b7600282bc859f280429482cf05ba14ec31d86550c9a11f423d89f9119a485443e86bd052d23360e888cd125925fe4bf8d1885bb28a416786550cb61c3450080230cbe286422389071202074421487db08d211aca4d93d303860b741a9925703c90a5e14b931a943328a448b82cf8a8628a44df865b0caa1c342a182cf07fe2852167c6550cb61c3429485390a860b3a50bc1bd0b4a1752167ca15080210a41674a158fb650b2506c0050826100419282bc9243187410087bf1242522248bc203122d220e19288829417241c5144a0188e214fc33e89fd9452277e100892c920f07dc1008906939b10a4232494183fa080c4a049c98cb6007c235841706620a22480c20103fa240248bc201122d26fe10189ea92e307dc4b849bb896226ea3bcc2030ef126ee2ee812c935b29f45ef40298c5e11f4240817f00511de631886fd0ef227aa4d3c1d10c2e48524c6c3d908d1200e00c801f01fa14446a88803121e0c2449348038642200a4b3c75d2425255e0b381e092a71954326801900222edc2328249066e0cc435f8233189525161ec93d08473109411c46f7879208ec8734673a11e41ec12c8efa85c710941ef949b0142100c1988db484730d1c1ec8380841f0d1c1ec84450765058e107921505c608e423d8e5f03a2008c00881631aee15b44b381f112890b8e23d8e5f03a219f4745856712ce07dc506423988f6083c90a8e5f08fa39d41ff81d1080e08e417181c1038633cc23484b710560dd62e9827a85c711ec72f83ff03a210341c08d7707be15b44b381f513bd08e6107921508f6397c11c8d770ada285211cc1d1004600440b4420f881e100400282e3041e08e41ba80051ba611ec73086f71af10dd60028dd308fa39dc23d81c103862f84720835b04f617444ab4239870a070c1bf420f8f66195432f820f0f0e3afc51a8771143d083e1ba82e3047217342008005081e008c008847b1cc215b46bc816706fe1ecc32a865f1452254c339878907b2083c4f5467388020014207837f1ba611f424085a51d7e0fbc98184ef1bfa094c67a42398046004423d8e610ada35e40b1823913f10dd623d8e610ce60014200840f004600441ba89bb070a0dfc0b1898d134e12c411c49a78af211ec73080051ba611f473b8655090200e4437929110ee37f447e926f0b4926363d98a170caa197c505878726e9255e3d989cd0caa197c3c39375137d08e623e8e7708f6100400c801117c208e404c4375800a374c011801106aa0d7c0b38d7885c711ec730867d1d1a159c50682e31d1a1ecc33e8a0d08fa12041ba926d02fe16724a5c47f09023aec75e8604923f22cc31a48f38bf21902467c8cf021a044c7bf48cf9e32044476348cd83e625da45fc1d10c2a0ad245dc325246522a60009214906300146e18e9104ce3852401c0eb13591a7e8bb91d10f4a470a33ec53b08e119a6133824f21e908b6116912889f7189c2ce447184f604b641884710d3e12c432a864d025a4ffc27d8668825b04b440184b308f612e44188e4d08fa231433e887288e311c409685bd13bd20be20284649007200c417847d08f6004425880190d3e231404d847b08fa460c72286550c9a00640088127223a22a485292ed04b643aa457c3df16b922a623d847d04ce4472417c47d025a12fc734847b118a1a7c25886550c9a0064008882f22c2026c093912b04c6095c85792ed21e5220e22392a090fb004400c809a905f04b425f869f09620064008809b08fa047443e4669a6be1af2238c12d115212e4334882f08fa11ec23888c51c9a220a238c4b108e220ba454c47b0cd211f44178e431c8a220e33e8831825a170c2de8a0c8cd319a409684bf096620bc22884b108fa11ec41888c51cd21d1433e87e49063195432693608cd31a7c25880190022026c417812d096612fc25886550c9a11f441884530cd244aa418c69f023a04b425f84b3105e12c423e883109f621f67ee847d00224e4c43cc1eb20b120c625f84b309621954326847d0cd24582417c12d0d3e004400c84b1013621cc27d8831105d13ee258869f003200449c9809b025a1954326847d0d824eb42ac85a109f521ce23d8873096612e48cd487388fa11ec8c384bf236520c634f847d08f6049c22992d2905f11f423d915c891f185432044718caa1934334446d9262252a096c4b10caa1934361882f091e001400880190caa193423e847b118a4bb4096918904b643b2096c69f00220064258809b08f620c408e9287091e0014326865508fa2314976882f013a08d41aa818f08e212d487a8f991fbe0854032825722d206e4236837320ba46f4812856d025920c6008848f000a0064326865508f611f446292ed105e469412d90f0905f004400c84b10d3e026c23e847b105e20c40939128905f004432680190d3e12c404d86550a8a1b02247c4b10caa193423e848f105e1b0c8d2482f88fa123c856801100321a7c258809b024e099c894448f80220064258869f013611ec417848f1063049c89a84b5223d123e41788730962193432a86c10022006434f809b08f64a1c093848f0aa2) (ReplayFast.packedGroup 6 0xb3e59486d716fd0ad60fb81fd1589058e20c94808023058c008412b8ee2210a008c011040628a2008c01113d5039644c889081b709fc19382f48053160475f4019a9121b4a008c12b01ca036c1988427089211940b18a2900520ad432a864d0022196c00c85292446256c4b882350d7e0c246a88095038a11c2095c02902c628a430f82ce805303940b1802906a6006409542cf8cb6058c5148529056a25c42d182cf116247e436981f712f50b3e0b18a2901b611fc29f82ce8cb7058c095ca291262039406d8331056a196c32680cf29324c1c372812b118514a606d82b501ca196c32685288b47036c15a80e502c628a432d864d03fa256c49b8529819e526437280db01ca0cc4326801111860afc1ef823488ff036c07281631452181c306884b12ed11f637282be825722e415f40db82c628a4483847d01ca185c06d812a88fb14a415a892701ca058c51480290cb61954326847d08fe197c48d860b120200641a98e4f121e14c46f68631125e1bd4490452982c60804514420d888a0832011c3d91fc5007e30e86d28033039401486550032111c192827f042229fa00cc0230032004400f92f288db3f14751914c86a7111c1929228856b058c514854513bd08de06782ba84675224a1140e581ca0d4c0b1846c841b0f6434c40e5841a1514072420d86a6058c4dd8a2901ca14f44a1820d1231039629480e5293214fc2d140e582c6196c32686e70852195400c80110a52526415a80e50fb650b411b882b229649448838233049e4322072c52901ca4eac23e802929324c1c4a08d2681cb14a422489cd03a20d4c07280290cb6195401180190022007c0b391f506e24c0433682888a530d4c0b18528846f193432f875f0cb61b9c0148011046e1d648f4914f219a20b48f245a382c600a423e855b023e04942d14831996e094c13691028f2f09d41358efe8ef34c9c3bc826304ce093c87147798ef209446be473da8461bb693e949c86a70d4c0b189fc8d1f0f7c5b0467d9d560282240c44110bd0d4e240835308c6116c230812712a50d4e00c80230022007c240832b25e60cdc093864d0466039432a86bf0046197c625837b07ba0f7c1a989168b47349c91a44818b46151432a864d0d7e1202336c0f705e5168e29f81631452168ca4c87968b47151415a800302c6193432a86c10fb60044326823301ca00a432d847d0046006423f865f003e112431892230a62047407b828925e6312c1ee845f1fe111ee223832d08c90a5e21493c6825b1b5c464412b82c628a491a890681cb03940968adb0f66058c14b865b0c9a1b9c15a812a852f14f4072847082571f6c75740e58bee17bc32a812b09d2168c4a2902d01c904ae20084090cb6193414b847b02561b9a23dc2970dda24b42f7847d0032004423f847b0a360464418866d096219f2336c4fd000a00a423d866d1caa38146d98e4d0e220a3c4cb8549130d19b6014866d0cde001474a8dbf1c221c4c442828f0d1d19b600280190cda36ac13692d7199919b6002826704e64b5c66242978dda24b42f7847f08f6047c33682970cb6193439e86e68cdb252c376865b0c9a1524373866c92971bb4299892d023e11fc23d86ed0bde1b5414bc51b1bba100400c8297268e079214bc47b08fa0a5a376c92d08fa004423d86ed128a252c29e8bf3052d252e23e847b023a155c14bc29713f1251620084090e7e1d0c23549418022007c08c80e08ddb196c32686ed056a19b2496c5f700522b2233ec09b052d058e33e863f02c50b7620982dc82c719f431d8162922f115c22e832b1391058e326865f0ebe18a4072c163129500a60728a290a8200a245fc265049e099c7834873a0e2420412c8ef28ef3434412a9112859f18d413d85a7025908461ee927a81cb00a43bc82cf01ca27bc2a28211125d039616780e500521cb44ff87290de218743df88fb11260804101863510e627723e3c5e90b490b3e3e380290e621cb416788a987be0282415c42512891f1e3e389410f8e00a4398872d014220ac1f342cf859e00a2415c633088a11ac214846c8f8f00a439887290e5a1f1c4df4803a1261f26861825b20fd1f1e326865f0ec20044050823507ba1d6432a80192602476c886825521990b3e2a2890083db3ccc3e38f3c81cb14dc014c2cf140207b401480e5137e28a2072c7b3117e18ac31d8011003e1f2406e854f01c91f1e25a8f4c80530b3c318802910560b3c40181ed0f6614e43e3482b8a86200e01481ed059e200c50047c98cb61934373847f08f61f22401c65b0c9a1b9c6ee87b308fe11ec4838a290c5618ec3e4d2150a360ad400047c78cb619343738619056a22a23cbc1f712ed0ad6517899d0dae2812014c2cf0852074422481ed0f66280432d86550c9a008c00c8011003e18c438589a70512105c11986bf25e600a429f84eb0676200a014c8bf08521124011865f0ab617742ea82b5005204945538352890328bc639899c856b008c32f93c724460d4a0f6c1ed059e0ad422488bf085e280424080cf0a7e0cc40f085dd03862732240c2cf03da22fc4fe42b5859e07b445f8a29122e0b3c45f870b0fca10bc50086550c9a006400880cf0a7e1af42ee85d50fce48ec0f0925107c608d43cb8c4a83db0ad40f68481066220aa240c1ed0a7e0ad41678a29140211f424087c908da109c2248d8108ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21de009800901bd20b60b983c50eea10ec902482b868e3f82413c5bd090a183c2bb439388320e4a285c70b0a1520763bf877b0479206e252829c902318ac3eb84490f991fae3858a68871f185480542a7854e0adc20b438b871e0e2c86d4781a0960e3481c477d81260234012474b814a010c00840398cea15a401c4011802247ea382c0110ef91b6e008924c8d37004460e468180221e02331c01115f1197e00887048cb700445e045db80221a02245c0110fd5102600886da876f0044a3d43a3802222f215ac011256508f60088662804b0044012405588ea4af2017c02f096e015202ec7db05ad015e08e8bf2805300a402e881b0052017431f8057080210249ea41b1a79a0edc122405d80ba015c00281b11b7609ac71741b18362017402b823d0f6a17dc3d985fd11da38fa11ec05d00ae001411e87a51b5d08f60d8805d00ae0ad411e87a504da334215ac05d00ae0ad41338e00856b1e9402e423d901a4d0c685812702fe30d49d241b180ba015c002823d036236ba11ec00504d6097c6d341b184d609546ed419d800a38f46e582511bed065660f8ba10dae30b202ec05d00524e7402e802900ae102420084650f662042090c677014504163528cca81471ccc373405d80ae01740028dbf1c66098c708405d800a36fc02b8e3300ba09a4670405d9a1600a402b80050802103c3a2812700ba01b41d1810501460df40ae809a820b01b409380051b7e38cc1ac94451acd028e73d8127080217bca5281b31ace07940518e4d0ad22a0c0f98b3c80bb1d141d18e69024e00146df8e33080217bc2078e7b00ba06cc1be8d6703ca0d640518e4d096615a460840a39ace00146df84130802010408284931d22144c68982c303b20a4c58e405d9cf639a40028dbf1c6610042fb8409081e17f46ca859d039609ec2be803d09664e9472683b31bd6467c1c5837f1d320d6c603405780521ecc0908057033a08f473480a319c20174033811d0e96071473d827b0966205c726405d9c22028c67080051b7e104c20085ef1a7a06c40918d130576079c14681950a8601720d8cd3d014633840d88195837206520d8c0a3013e33820cec0290f6608f402b8121000a36fc708819d0561028e3d980a3047a3842051c00504ca36fa02ec2b51d622ca202bc057070e015c014805d000a099c32d405d8146209c32f8011081e06c42fe82fb104e04e403580a311fa087420986010bee10243d9811d00ba0094047848b1c32169413d93410c7e176a245c2f50e5a150c3ed40578052122c34d8dd700ae333440e8827837231bc9c9481d8146207432fc09f038a197c13d481d9b0604740f58d2c814700440d8806b043a104c3008409081e17f40208817014601749e540578826102413d84bd00ae38223acc4c504f51a6e12a869a8e97047404f448b891600a232fc65f26811a6e00287b3047a36aa158c2670561197e2fb85fd26fa167c406465b84e633121c3c25b000a099c6d342b1849e37aa125c0051bae36ac1298ccc824300a401bc73f0d8900a60028dd3070e39dc32d8ea10cbe35e41258e610cea0ac474684b3006e21bc94880291bfa019443b92fd0af2221475f402982420e1c73b865b1d420ac4746865f1af200146e9824b1cc219d4259803710de4a4434d8cf50ad24c0c3a5937d1b4600a463a469b800a374c12988df1bfa23f475f42b18cb63a840028dd3056233d4132869a8563196c7508121070e00146e981c51056388c1278dfd0e961762125c65b1d4200146e982b104961a946fe824f0d374b7c71142b180220e1c73b865b1d42048433d93ad1d7e1a6c32f8d79000a374c3db87b50bee17f4746859b0af60ac441689f11102198c40e86a51bfa094c0328cf500824e4c6d1839126c90ac6746865b1d420e1c73b80051ba612ec1588cf51bfa093c3ac44a38946209a442c7b50f661a843c3474b8bee17f43a5482d90ee12846fe80632606368a3a5d30311fa169232dc65b1d1a1d2c416485f897a09ea415c9e30241196e09080051ba6099c1368e2313c633d21c3c121000a374c2fb85fd10560e1c750826704aa09b47118dfd19ea20349b3859f038a196a1c3c65f1af220ac75f8121000a374c200840f0d46237475e838506be217c730856d18221e5474686c50a8a0e1c6638a8290bf00446bc80051ba63af41af840f08020e143db87b50cf6092c3318e8d0ad626e2421c1231a2d20b63cc8ebe905704843a58ea111fa37f40028dd304a6093c67a8759836e388a3a5c121000a374c3a58cf526fa09546fe474b800a09b46e941219c8200146e9812104d233d2090ce41000a374c09082631c4512e63b18ebc8563004410e87b70f6a12e42598ea11cc21a9433d86628243049c72080051ba6104c30084010bde103c32f8d0504a235e41be8dfd06b2048403582b11a3e205c75782c30a362e647304099807a01a40d980988da7191c3c3465f800a374c32f8e4104d209441318cf51bfa388c01e81272749197e0028dd30cbe388c3698cf504da0b9475046d3837e342a32fc0051ba609941278cf5036237f232dc0051ba64b7c6858ea104da33d232ac0bd05791936008844b04fe0d1c9078bbf03aa35246518025177638722d1c4491b71033600880c3019914a600880c9270911fe7fb8edb03223b9205ec011017a02ea238c74b1c69085e6b4821716d1) (ReplayFast.packedGroup 6 0x261246ec3f9043e086c46e81250585237622d854311ba138a479c1b9038a167a46ec65d0c9e47bc3724161889e0582428cd25030a0e1a3c0c427043a0d4c19284471a4a16bc9e083868dff07d44b943f78442086c9a7438b8be223ca125c62b07ed060e127826721fd058637f82f08147058412580a3088e111422483f90cae005c01086610f121e044cf89b105fa0e2c0c183df16450e2e10e838b07be23744aa47818cc2028c22484450cae1e240b0824b088e005c010878107be060c428821d04361dcc480893502de40dc127903e9203087417e823b126605bc81f48518ee6214246ec23b02de40e2428c21d21b6412c11d816f12691e0633080a30892111432b878902c2214446e438b92020e2c3c0904087170e441c590d0920344641c5904a91bb1dcc1e4911890a3028c3308449088a195c3c48161043a086c3b983c921ce093c85041618496028c2228161130519ce10e821b21262b1c88d4161888a111c4d182fd0892276c1fc8657043a005c330822104361e2446e885106fe0e14339845907be35548a893590f2a1dc40b0913d0b9a275246ec4450cc2112432b87890c9e087410d906f2122424c22c877921021b0c12e879d1de213bc8434851888a198422486570f12111c4d182fd13b6087400b80210436214412a82511202355488d9151228a0f7c3b888dd0306275426d84ef0b41240632b864f043a086c22c813d0ef121463308449088a195c3c4864f043a086c86e90db08b21de486886c304d21e7478084ef21a519ce1fc822104360dfc22c914e8497028c22384450c9e198410d88fd0ec2092c4c189b313460bf4166c225211d092e051844708920b344e5824b133d0b3632786610ec2028c22484450cae1e2447e844704360b344be89a1044a1dcc86542cd8c9e19843b0821d04761dcc88542cba13e445c1479176849726c410e821b05fa08ec112906e82c3275c0fe893a82431bc423682cd05963ee2051c64f0cc2058420080a30ec2266423588fd0cba086c6e58e1b051e3aa409082671d31028e0b0840108ca19cc1ef83d902c2028c3d9895513b6267c32b864f0d7e087410f80170042092c17e89b105e21c9c0c1816f1b45028e33087b30cae1e2432786bf043a086c12580a31bfa093c6e940a38cba193c10e821f04361c9c05182f110a2371c6d38dcf05961dcc4d14851843a093c6fc8def0ee60a3c4c1424b8cae193c35f821d06b2092a339c161070f087410d82b11c2236ac12a8dd68563087410d8387056236fa1acc00f002e21420b0c359120210a4212899902c223f432786610ec2003c10d801d0ce6048c06e490186b2087c00b8221082e02ec09189308d7b195c32786be8ce719cc1498291211d19ce7b8828f1f010d660b08359043a086c4cc8d55051e3bfc12c907e86b3087c1108359082e086c10e802686b3117c212821d0cc2086c3bc876504360874105c8fd040d0586001921d0416058422f865d0c9e087410d877901464a920b0c425043a086c050816107ba24444c083591aaa087410f824f062a22fc13282fd13863c2448089a086b326cc32b821d043e198410d8359062a0bf44e189a105e21bfc33989cb0f121af2488c0a107ba26641128657043a087c330821b13b20d6418a82fd145626bc17886ff0ce61e2451886bd8ee63bf2339c21d0436096413990770e4241e21acc21d04363552103c673125e43641298f1a82c310a44b982070c9e195c0b086c30aa61afa0b0c21d0436058445f8d5082c310940108429001e05844a0894f02821af2103c429144a253c10389728417195c327820b09da1b0a105c003243a1094214820b06b2117c4948911127226624a1d3bd20e9250610e821b20023ffc12d900692730894401c21d0436200a488c42508be1af404a81c5136e1aec2a189c10b86470235ec425085225740f8893886bb42fc12d907a86b30d6448883d106b90a3684e9115051a3e221acc35906bb028432e864f043a086c3bc80a3213a4394127911486b3087410d87790142197432b864f0cc2028c3b2835906b7025436143598cae193c0078021043605841ac835b1282257449c84ef040e1af49af89c086b3086c0d1893906b20d7486249418436409c1ad81af127124de787825321a10d6e80d902b06b64022105c003243a10a4007801d01fe037410e821b041624dc4678f7f2116435c0818fc11282095489f4941801e13b45f949378cba193c4a0420b800648742148937001e007407f80dd0cba193c10589418dce14dc7c6420b821604447af852d043a04447bb821f05e23e8c16589a90416256249bc9370a8228aa49bc64f001e007407f80dd0cba1c3c37389371efe26640588972926f0c6c4cc4931801e005c00e81d101ba02ea2d7c21f0442109c6928c2b082d138e2d784e312d924be132824f1e1524b649681a5035a06bc76d492d925a3c7c0d18edc925b06ac0d09016924f249c496819703423fe2496c9271dba06447734927834a06b40cd8ed8924306ac0cb904e828b109c007821f0436007419981451a49246e21780e09233197432791ef085e1b94692491783e625ca487c5250b41240e48781f503fe240a487c96103e6244a483c00f003a03749f280e091fb23f44e249018e420bc247ec75d142123b69868a7291934d0c1a948bd8f223ca2442c00508260b7415d87230bb5)) (q (ReplayFast.packedGroup 6 0x200c4d241618376067410e821b0ce6037c6a88161012a0fdc37f41619236086c10e819d0ce6037c6a881b9038a06ec1ed820b043e08840b0908704aa434a110c21b043a067433980df1aa206fc0dd864f0cc208842168d1482c306ec1ed821b033a087433980df1aa20714439820b0372246c10f86570cc2058416487890e410b2601087d309c505860ce86570cc2086c12a823b20620e44265878902c20b2210fc017001e08740ce83870042195c10f8661003a435489a904710e60e4411d91430f121f140b086810591246e10d821d033a19cc06f8d51037207140dd83db1252025448d89f50d7644d42de8a0e9253067437f891910a1246e10e819d0042037c1c38657001e087c00b8661003a1adc86a9135208e21cc1c891430f121f1434086fe90e727442de89d290a321cc37f4673841621444f28673062a0ac2339c20b03760f6c3398021139e21444f286b712362694227819d043a087c17887c30436354486a914303720e44823491b833a08749494851841606ec1ed8673139e06741c38021001e087c00b801d0fa605844d2823b10061c843e2868109c5200e17e82b08e43067410e821b1aa2436c86a81c50f32434a339c9cf033a195c10e866113da1e243b984cb0ce6450c12a90da8ce7132c10e824f04ce4402265c19d043a086c84890c104b641f20ddc1bb041700840ce86570146109c428820a837706ec4f34359a11e436412a9140841700840ce84590b5d06ee0ce864f043a198410d81bb0ec2082a0ddc1bf08a2008400b81bb0fca1bfc9978123250e151c48d41bb837e00840dd87d3125106ee2288021002e1f7c37f861503c6154c94340df86220ac204bc4cb04b209947d44021833a0d6405184271a4a0a2c3b3821d001e087c00b821b0562200c3398d55004206fc04b82370376045c06f872108d90d661ac82b10622279a46ec00f043e005c00e83e907d6112c340893486b306741ac88dd0ce50d660ce86570c9e087410d88031aaa0d6435f48dd8042067410e821b037e355234ec8fd211e067410e90d904a2445a01cc1eb209100860ce9011043a067410d8d550ce6200c86e90930cae193c00b80210d864c2c25884ef09b6449c89e91330072019434e886f252248fc25092fd209a15e48a881b9265920c622092028fc71f948a54767833a087c10d933d01451b06360893d03f62522386c42d01a11b0649e89e0833b1b04093819c8d8324cc418819d0cae193c10e821b023e150c29f86c11896118c27187e30f661d9c46e870d067123760ce845b11ba0ce2499c831033a195c327821d0436049c29f86c10f0124c667590e92146094c79349298406289248bd0fb2176094c7a248318a8a06723c0c831196e41fc13090c28ecf087410f844f1a7d1c360e8842f24390676327821d0cc21e04386846308c2116c48b81d1243a2c8c3b388fd03391c3648b89290e1a1e041968931040215044d4493192521c343c086610c9e197419686571c9e03ac21481d1043a086c7dc8fad1a96094490e84571fa10fde327866110e6056c3af83f692371854007801d03ca246c997470d94561e043868429122f245c494470d92521c341008a248e1b1c34494893103a2245a498d21d120f14ec014470d8cc2193c32e8657088e393c224844508b624a4386821d13b626c4075823b1f7121ce216815b120e2a9a36ec21d043621cc36e8936925f4d0c55849258e720eba486c34d18f5240e194921a92030f743c548858d76020c2de8f3e8fe3074c1db8d4883bb07743f847918fce2ce236ec2fb12650a9e00282a68ceb12ec3c8419f807a067a011c4450045189633a92b083df18940f742dd88020b7227ac6dd09e91c8e0028dce87e310e44c742d187e20b42370c44f1a751b6e4b78a368c8710b436d4349881a0d221f6c43928c90d5e1f683568ab319dc321436f800a0dba158c2b11202087410f82fb0ab21b841fc8427085e51541644147878a051a370c2fb0dc2221410f821b0576033c39189ae91ff4b3448981fb11fd221617d86e1043e086c15d80cf0f03279c0ff89288dc3037c37f89e681bf087c10d82bb001e007469286e101be00844d7942d088e221449745598562240417d89190ab206ec481878113560c84486455985f6246410e821f07f2109c16482ef01ee0bec48c890285931bfc4d242b192020ac41648305060e244a164c2b1043e086c17d823709c6156417d821b043e08dc37f830913c90ac617d84271a4a1b5400182c9124a1ccc10e821f0442086c17d82b11262105a492c2fb0436087c2138d2505760b24492823708d6111449d895f03ee150c4eb493b85f6087410d823b100641fc39082650242045c7864925860e24a2164c42705f606ec18383091249048617d81211fea0b248844723925e283410e8353028a1c8c0ba4909889e105a11bc42f046d240617d80a3130a240418f8909132a028c4c282030ab226420a3c345028d06ee32e864f043e086c15d81bb1a4924d637f893490070874401893921ba09548a24939849e099c88149359ca62582499c21d043621cc12782651e0524c622c87788b5f16bc051470d8cba195c386864f043a198410d87890d7e24c43b990cf221e09548ee493193461bd4a3343c187820d1474d4161843a087c0b0492f888e0c942d74911843a086c7b38f7304a23de2480c31d0626) (q (ReplayFast.packedGroup 6 0x2f3a326c7650d362ae43e684470d0219341908ca48f9b0c1c5fc4767994e1dcc621470584fe1c123a8c3ad0ea2372234dcab90f9a1a043b38bcf0d360e9461287650852325c8e98763044a0f443ae908f213e118c86647a784fa1bd407588308ecf1a042a08ab90d361a043b287a71952109c6528767064a1c2493d82112856240462287730d6e450c70b818527821a941a947cd83e62dea3b3cca515721a6c34087650f4e32a45fc86f50a761d9c63e47a7884e1ecc22485e10fae204432d887110fa50ac9e98a4d29622dec6528bf9276e311497a86b704761d4429a8de925f232340598f748ecb1d9463246818d0232823bec06903191236246918c8ecf1ad4265476583fe2ae23aac42f22f1035e06b92368e9709fc396873914fe0af432382348e431ecc27992750c6252a43024709864a22ba382c70b0dc20d4a37fc44f13591bf69188b7c8dbb1adc1e887ae8d9b09d46e642ab853e0aac20b46cb82b6072a361c15901aa4c1a34dc69b16211b063da926281cb039442e40d981b2051234ec2eb24fe4cba34dc1f915711a061008ab88cbf1eec106465d8d6e0d9c1e8922e8cb7509c30a81d10f6618ac2f088110a3e52ac30244e7827a139a327c7d7249518463ec81748bcf08f48b64571889a1e0c2b844738d0a1242072c47303ee03922c1c55f0ea911ce23980e48ae318c42c144738ae211ca06bc0c701ae00722d7c4ab053915c62dd8a1288f3056c1738aa7047a05f404481c888ef09f441840e581ca289a239c0e5144e11cc3048a1288e725d4239820313d111ce239847908ee187c100892b2932280c509949d1166223c44b85050ae202bc41e439988921f541cc45838f9a1f4437e87e488eb05dc0bd823c87330cdc923414384760e62072c4750286179c34e8a130b0625e430a9409275602bc09d86c108e611e423b80e48b071a7432e853b0b061a6ca3a85d88b07050c32d838f12e911d60a185e70cb6284c29d85a708ea16ac4fd838f12c911d60a185e70cb61974511838f12d5050e509865d0a76160c4f985bd0b06179c32e8a230286284c308847308f2193c23a41438d3a284c32e81430292251c3e089bc88eb160c32e869d0bce288c29d89f308e611d444384c71ae61ae450d45838bce197c51986231426184434e847308f211d4408876b0b06227444b85af12a215c43e08149138d197e2d68a128bcf14ec13d85e70d86284c30885ab0cbd179e29a86810d861a742398477140625d4a0480af0a0a179c44646819426183c34046c38cba287232dc69d0fae197429d8a1d0cb628ca2f3c47908ee1ec431085e68d8314d4503465b93ee110c32d46bd8d6a1e9a32fc7b108f211d423b86210ee2227a32ec65f0b9e25440f886bd0d8219742a189048cbb1af432e865f0b4e11cc23c84770c2a50249d580af0276150c48e80e58c1e141407285708d8325d432e86bd1406526449546bd8cbe173c0fc89508cbb197432f85cf127e07e435e465f8c4e14d434d86150c821a7450187d90a7609ec32f8a2c8d7b150c48a469d8cba27a234dc69b03e625d234dc5431255197632e86818a6a280a339c0290c09197632e8541145919a693f82eb2221196e2d9865a8cc716f413d46618926124400492088cbb198432e865f94261ad423984750c1e16f432f84c711122242330c53b04f5197e23984770a06141436b80af103e266a32ec1f512e9196e23c84750ee22d443108d9c8caf0d1c1ed88568c9f225c2b8464d8fb24bba321c7830b41177e3eb86408b5f07ec44b847308f2284c4f4857103e204eca1389748aef109495445758aea177c2bb45298cd2250a28cd1751e9a097488144e784fe0fec1a682bd1206011400e44e389c6466c25b91b289c7130c25e918689971c7446b87be8917010427393988837106c6e244099e3a097486e411f8ab6047c69343f7885e079a1dbc40324410e8e36586cc8723048c01d8067256a0094421400f801e1fc21c3c00f0e950d6e007877c8593003c40e42b1801e193211ec00f0a51033600780cc8023003c0084221801e1c1210fc00f0e11087600786428437003c510420b801e1a6a0ddc00f0cc50676007937282c3003c32f4145801e196a09ec00f0811037e0078b9c8147003c1db409d801e0e8a012c00f09150086007823c803b003c0124017952e07d452c400f803a04f410588ff0146067400e80df002e003c10d8021043a35442aa809c81bf007409e820b0d8100860a2813d04160074010819d0376037c2258dc10e4e0e1c46e4145827a082c00e83e881bf0ac409e820b01be0c544f2413d833a087410d87790147195c327813d0041007600e83d50146067410e821b02c21de432b864f06b61b72051c01d01be067410e821b02c21de433080a30eca051447e9116828b0f5400e40a38146007421588508147088400e80df033a087410d81610ef219843b2869c803b067410e821b02c21de4010865d0c9e007410f814501461d9c69280d3100905160a2821f0443086c0b08518843f06741fc84010b5e279a0a2c9b5003a067410e821b02c21de432b864f0d8602541e886dc803b00744f3819d043a086c0b087790042028c21389190e66349200ec161003a067410e821b0ef2195c32789e7028a1afa00ec19d001e0074051898501ba244c4b08313016224420b0c02102c21cfc35e41bb81be) (ReplayFast.packedGroup 6 0x4c44838605082e13e422284590dca191c33b92510ef100c63268b19008610a40e886eb14f6350405380a902ce0d240188933162d00c601891f50f161a32018c45b08c6294420b836d06fe1d7c71b8ba70cf21e1c01844c98a761762143cd930ee216cc47b87f50d79039635a84850b7a141c446889123f2222444c88010f7e131c26485750ede1db437980590eb60a1c07249a5934a269e2a18b14934b2bd40ff8a4893470f2411d8143118e07ac5bc43f191f2210447b884f07e124f61fe828514f5242e48582f8917b1cbc161465ba5021b6445e45898fae204431585e10f66074430a865b091e147c2c44385927a102c1c249a18fb6266a4c6c4251319267e54580b117492676142801c933710a4a1642ff85fe29c24c1c3d9279d0fd614289828703102c1fe838086c30fd41b047aba5461eaa4ccd4a1116d261622283311309218600f8860932f1b5c635498f8dae142446d949e92ff18cc716401f803e263c4bf8633029e08040fe8a49131e007c227897f03fa18cc1958995129227343758b17126603dc93a82f70a7e4df413d85c30bba04a41758b0d090a462a4cac1fd1005263e0fe898f1323080c57a498f840207f4524801f088e25fc0fe8633065626144014987862a089484549858fb6491a4c1c44b2551260652980b5163d090e12182f292e71fcc0b3496d8c3e18d24acc0ef01e6007211fc005047d2526195827f12f60dbe067836e919b0f644b9401f803e21860fe8b04803f007c44e47f19bb218d200fc01f072f07f4572401f92d6007c0fe8803073211243d986330c3e21843f885a3162e2c342dd83090d6e52741cb8dd912b11fc64b5801f03fa200c4308399162e2bbc57483c50fe21bac56f86d70b460f9c4b648738ec6451a430c399129e1bc430f8b17161a52746ec88cc900707dc56b47f188920cc43f843978852074419880cf1a622734983837106e6055c40182b5061225246a8808b0bb904b621c823b072d007e0fe8b0503fa2b940fe8b190c3a07f44bf801f023e26040968633257e21ca00fc60b0c3a218400f88fb112618d429f85c290c325fc0fe8b168a13182c44988610a1126061008a3892ff151444e497d8dae2e124bdc429019e08dc53c930692f3497c0f649778d562c824bac07b0145256638f89338dae2b7a2e3c5c7016602d458d45c7971e293a2e1c5c70b862bda382c2b51265179e19287048a33074c740449f877e14621c8c00d0bcd0c5e1c892e2812f025c24f42ff862e03fc17f437992b232ea1b6c37906d91b2e1ef86ca8aef11142bb4973864a2d724aac0ff12a90dbe93d827f088e0c946a4842706dd25c61638b8a92d30b744b442b188560ac24aec6f112b925b611d90e492bb1b5c4ae496b840625960fe8af492c315143f2495f8a7e17724aec3030e3508ce30e8232862f0c5c5f5831b17190c5e187830117610bfe19182ff062e2e4a273c447064a09fc2d7829d1192356a11fc27f047d102600184e71a9109be40c91bc84af095c88d90e904b23c9a12bc40904de095a4adc4451319256670c9371074e168240ecfcd103924a655f941f1585201e92f8807057911b6139825922050486090846c8abf157c2d0467f910e24a2233c7971e990e1633f8384869f11141ee8466847f08fc1a780bd082d04d6037813492ab000c08784e78daa4c421a7c34f0482139a1b7c36f0575254e70c8cbb0c8705fc32147e98f661fa24a8c17f121904e620581390569253e3178bfe8d8f192c363455f8abe1e22487c281015924363168bff0f06243a0c0c1811219252e2d0855f25852526294908721a6095489a47539c260b022cfc4170ea63f342cf4947a1ba451412a9092925717fc495494580824b024a1c32504fe109c59888ba9283191c9a2493f8bfe1d4a464c52f11911fce0e987f2927b505415f493b8c162c1249bd249292651cc12294b1197d095e12b8f0c926b441477a81668d070b0434182ba8ea717f43a98416926700743a780ac9257157c3a98c15004101860028427053e0182494c5d110351b6e24886850db524762dd8b749237170c5b1491980824e4248ac1d31b310506020804b039103b60768a5b1486050454149098f6609fc48449138e8a1cfc525491180de493a482d2d5181d240e2f593d88d9b0fcc6ff84f08a331b3428c436d800a0db20f6c4e303d923fe2f9829c91fb0314443c17d110d1d3e062874e87ef05f42ce806d0391035621785eb0ac20fdc0f280d502cd23762e88c36823f047c46bc1f7040229821f8c77307e1231e1e488c6915f4a0c13d489f864a084438245a3a8e652c42d1489d84021cf2443c1790039047e100811f0e7921ce0fe8a468e7b07f4524411f94ca47bc21786330d861cf4905815b07be0b9c55385eb0bd2031400e880502fa071c035806d041e16943dd84030696488ca4d92c30666047a39ec201156a1cf4100861f150e2afc42ec5bb0eba527445a885187a250f239ec201156a29941008333052e21c430f873c908f1d74421d4230ee60f14a18473d95861cf4549483d82f2054c0e548318dda007a402c5d11009207615a8416900b00741ad884690070aec15f867728251fc61f389cc8f9b00540048166834f00f40d347af8e4a36a458747658b7a1d743d7435790760d5a3a7c0d500391a6e3a781370ac91a062eb913c8c9b2ae434d864d0626)))) (q (q (ReplayFast.packedGroup 6 0xf7c4488aaf017e2db244ec23b11330f248724891840207dc9f3853914c122362dd8ab4847b1f6c17140bf85ce056c55380bf019208f44438089038d218e431889c91130cc4a354371811e0dc21c3c3870399218e29c886081a3080c06882010a8a2a7a2f1c27d05fa178a411ce1907711c66386882327ce1c62068c8630406319431987e501a222160fb8b5a81a310b4068886108f30b9c5538479019208f42e88493011209ec36284ab03d911de37a847690c718cc326811f067a0bfc411871927ce1bac3f2914b040223b2264c39717b911d61a3842d02b62a9c23a84c890ab0cdc911840307be109463b42818f760a02426c3df0c66056c98380c905c61f6c224812513991e1690585ef02b607441ef8425088a0d1c14b82ab279d1cae2d8864c872f0e5c3c281f704022cdc540920b2932056c98387e70c0e2fd45fb80af172a16ec4268399066e300c395823317cd21364c78c008f0b080c5f646b187b605fc3c283b90d6216823ffd4891b251fee0d8820e8fe71f5419d47f1861233f22c1c23b0b051fbe2d88c548eef0c0c3bb47878eea2a523bbc61d0dea1b5c916476f8fe21c6a185c7770ffe2284185475f808600f40944679a9320f4c324c6eb21150f8641688551b2d0f4e21491d2845f1f6c169417782ee3882017c539005d064e1178efb217e098483d402f805e1d7c1988bd2805f1514017828b0dd6395c0c9832b07a630a41458e570dd608943ed90c887a75004a0382d32816118c3b742b3a192118c84e41938516395c37582b30fc2063c1e9917b07c2064c86482251851064ea06940b280240bc8ea8f530326098483683a7220d0eb6006800903190a2624c81c884933c8c0d0901a8463191c118422f845e09541368f0a845f43fc1298f48805f049c017415182a208bc135825121f908be85e825f20f105468b7909d04aa4392017c75f066208bca058787066e1bac72b800106561ecc3dc80ff254a49ac3528e19048e2c84009838905a6118436293050962192433c867b05120eb4003802f049209a47a78f3902a23baa124d17722c60544829402fa13a3be48589035215606ac017422f8f0e1d7c19b83311cae1bac1958791046208bc323800904921dbe3b787ef04be09d478447efa1fa09747a347918f221fbc134826b1e8d1fbe791826d22dd1e4684e90bd04ea3be23c3c75f066e123a3afc5450ebe0aca3b7d16f1e460984872476d8b7e16d464a4765809612523afc1fb18d11d6e7a381ad23751cde0f0861881230244045801c87a70f3c1e98c0c8e4738e48bf47018196262a379c1b107651af635e831f060a2fea35ecbe90612319a237c18f08dd058607b816105e51a664b788bc82f705ec0bb80a28d1b18b444385a48cef1fec3b2466d86624f1a21dc8f9108223dc427843b05fa268a197c32f0e0219b22edc7ef109a231a2c1d0dd296245422bac5bd18ad0fb61f691ff283d0f5e1eb86b722dd141e1ec83471b7a1afc40486a1004513e62119486899337440e3448f88c60b4a237c5b70f5d10de2c2846f07290fc604a8baa87971dc4a188cf686d71aec3b242b38566323a1b1c32704fe1e421a4c3db06d90ace634834900620acc655836304fe0c9c3c8836a86c71ee43f086eb1cae0fc418f914b17a603dc7f981eb20da0d8c6148125154d0d8e21b83cb02c645ec4318865037a47e441d8845238e20043ca836285670d240188cab05660dac3f3843717fa30a4a0f91f102c5107607a801c85671ee43f086eb1cae0aca1f8c3d5083a0c7c21b845510d21fdc0fa82cf07e110ce051812887e30c7c6c2853f16bd0d261a48c6882871dd41e481730b0a48e40a1434980620d246578cab290610cc1f8836b0fce1d8c71c87e507c645fa219cbfd06d610cc425842f0fce033c3038c9b185207840b1813b10ca225c3f2923b12ce32821a4ccaf1956053c1a443f1878e31221b8c08900390db61a38dd48693395c375834886d707d45c043498fca0ace19c831f22950aa63ba85850b5a226ca4642a181ea3a5a140c44d1fc61a644bb87d082ab0f3439b413182aa057400e40e58592160a043c28101e100c658a89a5134e150404380e5006214ec13d8b031482185429d8589160e50240e886270d3a04c424786b50052059c9ae8ae128563a1436281ec82632c0452086c5013e18fc44240e5826200c42bc853b149209eca139409008602bc21481d1005204ec58b8b0d129a039435a893302ce2b94223927b04fe0daa0b3c6f5061e132a098c589163100c62a08b050062021e52481f315ad00c630a80310c5213243204031962e1854a0494270b1218a4018804308520744043813105ba059c223927b04fe25a44b94167826219342c48b1914921dc40b391f50f16061c5778ae502e60c3c82541678262509c49a87cd0c9a29242148d2f0a7618fc13d85b3020104c6a04864d0b12509c58c804308520bec22d82a1064a04c40b381d1120e15da0b3caef15ca364c37a83f0826304c40b340878c2a5024a1385890c5200c415482b30c9a2c64021842903a21dc4043844724f604c40b3874f0bb623341b88d5d26f633c470f82650e4504c648387f2810f19342c4942716321dc430a94090c5200c415c82a90566021c09891f50f1614ec31f827b0b66463c89d8a43061e2b8a098c6292812509c02184290c2a07443e681670266) (ReplayFast.packedGroup 6 0xeca1b5c3d106d506c62a28503052608f431981b1293210a44d087db27a60f4c30f86770c661f6c37680950ba232ec48b46ed8c661f6c362822510f6430a33bc23d076730b438c8c1e8363140c149823d0c661f6c0d88677047a0e6a0d8c3dd02fe11149e98e0707f60cac1d981b1011219e61cf81c68cef07dc5c48b75108e2d322a8c6d70edd141607b94288a070a4c11e85030aa20cdc2828399052e19dc0a38c971952211c62241478cf2327c61f8173028d19e630f860b078a1ffc628467798463094617830b18151546149823d0a0a15443b183d30cee19e2349c225218919e66528c9d0eba0f141e88225189a0f7484f46778c3e1c64281460d844a0c5433c45518a0608f430f871918591416281860b047a0e6c30f81f716ea18d45bd88b3112e1bdc29f8b628a070a4c11e8505293215441cc8337052e140c6468c8b078a183461e455185261414a4c8c8d0526526411e85510ec6322c1499499047a1d741e28c3b07ba17962b78c908aa3526460f450583ee2dd428285e50aa22d9a2f2c23d052614141cd85e50d261f54306855116dd183630d86ed1b2517961e28b4c8a0b07dc5ba8b7b052608f42828763078a2d341ee8b850eba08f42b7c3d1044a1adc84f940b22e114160fb85391675140e6028c1918360c2c61043e187a20f2a1cdc1f716810a4e1018bb30406298c101860d047a18cc33b82930aae1c7a149c2030c3e19dc30583e10c1a08f4319827b073618d44598845111e225c38f8c63181e107c242875d0ec615bc2f285050a060a4c3fc8c330f7a1f7c396894e8f7b468c40590cc8e33182c3cb46778406183462f43678eba0f4435d867706cd0f8638c85570f790f163ae83c507c11ef611e860d0406317c319871f8dd61f944cb8763120a479238cc23d0c1a080c62f860b0c3e09ec3f786351166225c6078c6518c61bde3ae8e6a8d5f107c11287f886c315c43ef429586c20a5233ec1ff1565183629c8a648c0f1ae45da43bd889a0ef223bc31b08ed1756a208852828f051c61f4585912e259a23cc7710eea2d3a11ec01f0c12182c11e84790b0a1c340fe82011485161600f823d0c1218340fe8ace88f307f4580423d803e181c9058d7a829f03dc09440d1802a1c2c0a284f315fd03261e48d22803f07f4101801f15ea08f400f80c90406080454f84751866080c631861f0b0a053c068423d803e08f21b6c20316b5007e06481fd0c3e08041aa8425003e02fc4ca80ef149252644308725024b2c5c56f87971609007e064844924460db400f815b024a4c1a00fc01f087f07dc5ba401f86aa0db4551801f0b5203246c381f70c3e2cb45c287970a722db221dc71f29390e5e98088e902a10db646b93e70192361c30f8201157e2234557879714e50326064820303fa2bd4064836d14ca0e5c2a284750c661f7c38c820308f2318c619830b18c90e5e064820318d90db6064823d84062212064c39703fa08041aa8633019202fc11e8a492932218439285d70dee10fa11ec44707b21abc4c640c98c66056c983836d10aa032411e436d86aa18cc33e801f0af2056c1ef836d0db21b2c0e384eb0ba90db61ef836c872f07f40fb8ad7084a07dc10086330cfa0e5c3e48a61066e4f1c21d81f706aa0e5c3de801e8f930d54319867d003e0e5c21281f70fb64f4c3de843b83ee2c945bb843b168d1ef60a18b4c8cfb0f7c212847b15461abc33e45858b0a48f4a4e430b82e60c2a3cbc6d7133218d238fcdd90e3d11d61ed84748d5f1f7c37787da88cf4d0c357930084d309a42338f2684d309a470190a284d309a43cb90c28dff0d1c6ab83f50261053e31986ff029d0fd60ea83f48ddf109423d46d9954e4f9c6a08de1031913de86c8f1b04c24502142c0b3133d03be1969352815b0a1407784f7018602b2357c6af0b41087630b86ef04391aa64a387c91272251a33ac60d0c162b3232dd2810cb61b6433a86a888db34e42368ead22891bee4ce8d5a84871bec1214777868e109416d820e8abf157c2ce40bf803e02fc26445098b621ffa05fc1fd0a1202fc4c885790e4a18cc2eb84ad066e47d437bc1870f162bbc32fc173147514260fe820112d6109405f9353066e292205fc96b040207dc0fe80bf14922b5c212850723ea0cc42bc86332932175c39286eb15be2c5c58286d7151102fe0fe8579030e15e439286330bae2bbc0b9877520be52c411d903a80eb10944ad401f8992034400f80bf0a120ccc43891f50f1610fc1ef80a10c9a1f9c0fb86fd169201d450486f68a1310fc6c3864d066e21548fa81f7164e2df421d8b48887f07f458840bf803e03440fe81f704022ae4588884d16f5007e06884c910c602fc2a281f70402298427e801f07be10940ad865f09fa007c6c38201023e2b0c1008a7308762a4a05fc4fd003e0f7c31981f70a12224444481f70a12224427e801f07be02fc21f861f0eee2cac5c38b73087631340bf820d0ed61ef447d889325062ed221dd4230ee610ea3bbc1f70c3e1ddc597883116491dde0fb843f0c3e1ddc36b8b7713325272448c4fd003e0f7c05f84490c5e195c9118e0b066213f43758b4d165a25f444e4509840207dc53084fd003e047c9058aa70bda02bc5998abf023e13f4476863314e62ad42dd85091bda236c4ae48899112047a431c0d11122218a32fc34702fe197a448c20103ee)) (q (ReplayFast.packedGroup 6 0x3fba069c0bf067a0bfc1aa86eb18be2ecc4cb890510e502fe00c80bf18c6327c2c48c9a817f02fc069811f0b120f14628411f80320f1462440d386aa0f7406994090b1214ec3b18c8919260bac3ae83d1090a4562069c01906aa32ac3b18e390b5a0f4435b916b155645c205fc019085e0d546348c5f27b614ec62c82eb120a1d8c24285ab0919007e00c8ac30b122af200cc20303ee080400c814701a6007c05f81fd149206c408f8333156a193414b830a80330c8c00c8147828e298200cc0d3003e1cf400f8abf0c3a06c41cc84ad023e3e1c55a8a810c9a16a400c40d3953e034c4b2436d8cb62f12191c201017e0c8c05f8ac2864731b400f8b8884830c8c18c8a74847f0ca413f844b0d820db4120823f027a0af2256c1b1017e25fa23cc325052d03f60ea80fc877305141dbd2750e160eda1ccd1ef03610d4e191831914d502fe0fe8353040602fc0698a6286a702fc4c841438fca48ea05fc0bf02850886192842724ea1c2c110835308120e64484414383fa050c256889f0361088613f8325084e1ecc318850b24ea1c2c07d835309ea1b8411091ed0dc619520a1c1fd0772007c0a184ac877326540a1c3b91ae6034c08f864d0c3611e48f7886b028613245fb85a90c6a300445a875d10a1050e6b9820123de21ac069811f0c9a186c55f872b156a050c54986350f0a22d454392a310a111e606988d687730ee40d8801f09590ee60d88994803f526400f43b787320eda1b7c4790df90a1614283b886db0ca491441e3a5b250340f14125910e489c00e40c1890a09ea05fc1fd017e007ca4c80d3100502fe0698990803f034c43081fd162207f406980bf028e049457480d303fa030400f836c828f07dc06981fd15ad02fe06981fd017e2ba4092c12501a607f4060861f162e16c431a88b50fea1b743ae8b0c824b04946b9836c824b034c43081fd162218cc2a287db01a607f4060836d0b0a266c05f81250a0a2baa092c0d306da051c2f181fd0182187c2d88124803f0dbc00f414781a607f458288610e4a051a2c2c1f703fa16142828ad886db25ac069c1f70a8a06c41b68331084e168c5c2836d0362109c19880d30b47027406781e10d8610760948153010e1072069c1b106da14245a6866d01a6182c32e85b903620db428483310cea0c2435b823b0baa2dec2d1940521a9034e0d8836d0a122d3433685b903620db42848427066219dc224846516da034c18486b70476152c362891b226a43540e29493025119de336865d0ceb2e2430f8ecc8cdb16e459b465d83620db419886330cba11249118b408cbb1f6c05083df1681179e16c82c08b7306c41b68509084e18cc2f38a14898f158433f436d8a720db41018c6b0c3e06c404e8755019e212c21781e102a617b42f48c5f0362021c00e80f5025214fc17d827b18c64a0c2dc84850d7222dc44587f7098e525438e45d58c3e16c42ea882c8c1b1b148c4412b8b5a04aa304c3db0dfd0a1607f82848bcb0bac34c4507884a141a2f1cb4313091716198897a87334efc1cc439b87364a5a068c00901a110e621c85e28863188421845c38b8a1db2155c0050555039632580e482ab10640aa45bb8b862bea23ac7e708e916160fe86748aa310a45db4509884e19b2060c93b006102fe1aa80be810f030404343b386521d2a1ccc40b0ea10e261c4897085270d6c900801c84671adc119423d8cb609ea119c2252456430a0d8c1b1179a06c428485bb05260ecc19b81b10aa20a5c119875d047a210c5d4423d85260ecc0d8855107322f62119c29307660cdc0d8823d0aa20a5c1cc8609174608cc5cb455183ee2cb2284c20114e50ece0d88bd70766187c42e43b3836208f45d0436b87662eda0d8c20103620dac55a45058c3e142221dc22518450dae1b5853d040210ea21fc1530e4110ee11e87630a0a0dac0d88293150e223455f92a3087617442a886eb11da470a21dc1b1047a4a8c55f888d150e1d8c30f82930a0a0dac32683c515260a5c1ee82fb0aa21bac47691772386527421d843f11621e6c275813b11363174a4745518852185c0f2813b0cb914160d888d68a071d7432e436b84020daa21fc6090c36161448f436b84f606c42dd823d150e187c304863506d622d21e9c4ab0d190c2e561830b15250ee64c08b44873708040fb8a5e870f0e1c5658291261d0e1e85b8833226d06c60d885570a050ace1c381ce836306c421f83b9047a0a4c1cd83d3077e52640d886eb0b76308c2a882250a0a0aca2a8d4990c1a141636b8c8a873706c41cd843f8b7632721cdc1b10b4e0a4c2818095077210a45db9499047a1bac1cd850507a616c464b8953087e322a282c1b10b4e0a4c2818095039a0ee42148bb7047a18cc3ed93d307a6528c4984503952206c221fc6d725490ee60d881f712390ece1fe8504873716ec0d8436b8fea0daa0d8c293036235cc11e82930a0606c41cd8763087e526443583d30c3e0ee43ae83b30ba2089485c43b990d632743cb8c8a87670a4c11e875d076619dc14b83dd02fe253c3c182fb0bca1bc41dc8551274232140e3813b06cd19de626879718750ece3ae88af076622ca21fc1b10a060a4c11e843f07ba05fc4a7878310ae0ee41fd93c725ce4e8433c443f852606c411e839b1af625b4459843f03ee2d3221fc43f0eba0ece42286ae873735cc30f839b2932) (q (ReplayFast.packedGroup 6 0x1b0c05f864d0ba2026ca348333052e091421789cd014210140c28a4a82c701e405f864d0ba251a419986c302c508460be81c100da07942f587c6830b1ccc3a9416380260a5c49b83d30bd64eac0e181c1122602820acc4a7011a1b320a2c755085e07940f088fd120504ae0ac81530e0901e60b680250eaa00540958145025609fc0b680bf0c9a189c30a85cf0c8200940be8755085e0844014818504960ca4396824302c60bcc03c855e830b02fc326817d002a07443ee91fd030a167a108c0150026189c2e786410aa6237440287dd0f060f8a095c16d0a8204aa0fed13902263d0a095c16d0c2a02fc32686270b9e190401287dd0256061431386150b9e19043ee842f0ec6207c012817d23de14eca2785af0cd21dac3e2877f0f8617ec49f892b15fe1b3c1528eef0d160efc35981ff085e18540f2813b120a47bc3d488e3112e317c62c882718c506160be890c825705b405f864d0c4e18542e786410fba10bc3b181e5027600940be91ef103e14eca2785af12a219a43b587c50efe1f0c2fd893f12562bfc36782a51dde1a2c1df86b3153e2a1c95187a911c621141e08a9281df019c11e40d38032487a05fc0d3074a03bc05f842d27ce0f7c384834908f6111ca4d87db02b64c1c6ea857903a21b640e392e3076d03be06983a502d9034e0778535017e03bc0958429284e054c0ac94090c22034c30a818514da078c6f086eb032a07f429d844728961b1404d879107ba118c37d41fd8ba64d6c0e186c50f21061605f80ef025610a422394270c2249ec19281c3037e09fc29d92590bca059e362823c8257034c60781ff150d034e06980bf01de1624308812b030a364c47b884f0fea20b46268167187d061662883c5193d04aea13813b0b1250243088211052e0bec05781851b2623d441d884502562f3420f843b07a20a52095c4430ee2188c3ae812a830b32c464f81fd17b1058e0e8842f103e031411f40d381de1504069412b8b5a0f4457e40d381a604ac0b181ff1569058e1e281ff152504ae61983c518c5034e11081850c46034c33e812b03fe2b02069c22102c606140698353072607fc55b40d38442058c21a8623079a10640c2875d0b5a04ac12080d308a9058e0c280bf089603bc30a81d1085e09fc0f2813b050e1d740b18343082e1f7425c428783fe2adc18f839282c710d41e684190eba0d94422886502c508866358c63030a03bc3ae85ad0fba31b43b191cd050e0dd20c2c22103fe0612110c0ef18d6061405f822117660c6c30a8763120a0d040f182cc830b03bc16a8a9f157e29cc1e684350836219c3fa8185071e1ff42d3876b0f55061607782d5153e2afc53983190c5602fc22586150682078c5de82250d8a34840c28547261a422a16ac0ef017e08862bc81d1085e00943aa8909002a0ee2077c2d1003202fc0b6842905aa0884077847b1c720efc00c8579022a32bc64d82ff1891088611082ea85ff16b4310943a85d700643ed8a448443088405f816d0af207441758617087e4eaa175c0190852474c5e986eb1cae38e43b18692844302fc0b68579285608843ed42d582da02fc14b832d07ba0844100c01917a632ac71c87630add06c600c8fb2828f006455e40bf817e06c41d28bdd017e06c417582d504020e946058147184508062c48429074a4f4c61787d9040230b2175c2d503620e9405f81ff181d0b560d883a5017e2a1a0d8c1b105a700645fe41b185a6006413081b115790b4e05f816d05a21e141a442d1803230a20b6c01902da07da130c0191935080e00c8c6083df00640ff8a8482ab1dc43c341158032310205fc0bf0a82045205fc01902da02fa08ac115017e07fc5404115822a07fc05f4115817e2afc0aa88670fea2afc1aa92a3022a2ad20b6c1ff1579059e3ae81158b5a1b72069c85110cd02fe00c80d3017e15045fe40bf817e034c2a0801919360d5471c85ad07c1034e06981150c2e47bc9d5813b02ce30045fb81fd1729059e06980bf022a48dc05791ef02ce03ac05f844101a6045410191ef0f62364c47a88f711f223ec4278841104a20b40f7816d040231345eb844507ba0c041688e6282cf18843dc8355156a2afc5398929083e0c0c47a92a30b5a059a101c019022a47bc05f8621157a32ac5fe8bd301d611da0b3c48106ae0f2a08ac0d3017e0454a13813b02ce2fdc2b98bf482cf02fc08a82030402327208ac019017e18843d88c8f157a32ac5fe8c9b0c1e1bd4187844301d615743df8167245a23d447c885b1026210427f811504c20b52101c5ad0eba0f82069c0bf0c42034c101854d03ed080e8f7853500320bfc54d8be9175e1e9c63340d381a602fc1aa81f718be1ee4631853b18b21a7424287dd0ec624148d142018a76507c37a88f904f61fdc3f841f7803231a205fc019017e185c100842923de4eac09d81f7003e2f646578c03193e03ac10187d927a610dc6284203996207f464f41f7a3de10a400f81f7052e1fcc9e94201803202fc29a8c6883fb16b428141f7803216245fe8c9b036331240a3c0eb086d047e00c82d2817f006405f80d31ae6150465740d38032150463440bf86aa02fc0698147156a047c64f414780320d54375801f023e32bc5ec8c03192632c4a0486d701d614ec59982eb04f612147ec411f80321bac2c48e57191e2ff45e987631c7203ac05a8fa51666) (ReplayFast.packedGroup 6 0x5400782b9056e04a429087ed122a070c39b4049867a100c1a881c9190e0a7402481690bd6212a201c4ab0a4e10ca1a8c54523c614e429f925f067a021c1a8800f003a0ebc11482c086a314fc2a280f502521da416ec2c107be140a160c04d0996036e8cb91af25163d22007c5390a7e497c19e8087001e028c00e81290e02012407b85270392478c3b184f6801f003c16e862d0a72158406d81c302a6186414e851d0c09036e2b082e7001a003c29c853f24be0b7419e862d18f604e40e483fb08060d4416091e30232033c90686190a324d7428f80db09ed140e3f284ff83da09ea27bc4cb009a104c8cb91af1e9212dc19444f59e92096487f42bd8ac231ec09c83fb05790cf6043809501120dc49ac82e7005e0cf2209c04d09964502137c09d0a72186404383710ac2023c443833d03820a7428e89150802104c13782dc867b048c2b0808f011231ec09c83fb04de0b02194c32906120cf223ec23508f9139e0fb81f5091912fe25f886d114a11e200cc0190d7900be00c802e80630064018405d80320172167c019059d013600c804c85af006416b44cb803238e2264c0191cad131e00c8dfa8987006457944b98032314a073c01901cd12ce00c8adc895b00645c844a980322aea253c0191955123e00c8c8e891b00645c0448180322ab223cc0190b9511de00c8c9488ab00645a54441803230c221fc019189110ee00c8b0a886f0064650441980322e7a1fcc01915cd0f8600c8aec87ab006458943d380322c521e6c01914dd0f2e00c8bc2878b00645d743c180322f421dcc01917950ede00c8b28876700645b4439980322cfa1c9c01916e10e3e00c8a5c86eb00645f4436580322dfa1abc01919310d4e00c8cae868700645ea433d803231fa194c01917dd05060a084928647002400a8956863745a412a90e0861f174c0e6430b8c7e13c2180c7dd284e1f6a052c0a5022e38a217fc877250d0bae00c82d5153e31a40fc81f315ea2d6c16cc6152416058a16ac0190a8631a2166c53524fd0b2e3da87b700410a96184830515390a1607f828482970fe40a5429180da12ba143c019170504f609e8286851f00647d3428d85f60a3414782911ed10a5612581f684df048c16c424b84961c3c2a187e5003200bc18f80d2849707d400c85430a8a2dfa0b1c1450a82051429a8145017e19342e7816300361a74362826f049607fc482424b84de1d8c0ff86eb04f631ac35a91d1237a16f4125426f8dd61d8c95188ed23a246744c991c28487090c13742879e36041c7e1426f84de20648b8879d23b1092e5d686d718b5090e3ab88ab103246fc3d1917283df235448541638a76051600c8e390ec6090c0b1801b281643340a2823f044a07ba121c0bf0c9a058c00d87e50fbe1c9c4a7940b07c6090a0b1c01902c60a540df81c504961d8c71c828723b6473464084bf2346477c020939e852b0064143824b00361d8c71c91db1eae09ec261826d0f790a1e05f864d02c60d841f1424b849614f40c2424b8a7a1f920b1c16300f208820b1c16300365004121c01900f21d8c71c909f028a07fc3e581ee82c700640b180bf0c9a1f9400d87631c720d846fd822f1e4a45c426191590e721d1440582cb048613140fe8a6e8487006405f864d0fbe058c1b08dfb1c721d8c1178f2522e2130c8ac84bd22ca074412181c70b0e49fc28686170fd1090e00c8e390ec605fc2c88dfb22ca08bc79284bd22e1058e00c80bf0c9a006c2e881cd039e05fc6fd87631c723c940b19170848300642ba8c60847f00645e9422f80323202110c0190ec61c8a0c2c0191489058e136940d213d051600c8baf044a3032077c0a70b3d01e600c83d51f5d009600c8c57079a304a00dc0790d8602fc326842f003609fc2238479127e250c062888709ce01e400d942b08f210bc22386c323de02fc32685cf0ba205141d987da803701e436191ef017e193400d85cf0c4e185401286410b1205f43ec853b09261b14255944f02c61a9c07788fe82c702fc326801b0b9e00940be80790c2a189c32087d90a7612ac3628589052e0f7417d8eef11fe1bc413d86bb02c632742658c9e82c716f4a0d4125a35e465c25991bc803701e436191ef017e19340928163003608bc249815906660a5c36382350442061411f80a0844302fc326809b0442054c0bc81c8830b08bc03c80bf0c9a006c8f7815906660a5c09286c702c632ec3618493030a08fe9d6817d095616bc2f593ab037e08f20c2c6c306660a5c3638235085e273420281850ef108be00d80790a7a0562110c42f056a1d3c15d4159803208ba00dc01902c6049403c86c323de02fc32687b3089221c43c181450ec638e400d848f085e074441e88050026207200dc0bf0c9a1e0c31780790892382c3d986c3085e07440ac881d0036131a0acc159011a081a0b1c019024a01e436191ef017e19342e8814502c60ccc14b87631c7252c43638235275a1de40e2819282c702fc32685d128d10516438855a827b044c0858ed6824b01e436180bf0c9a10bc092814502a604f43a782b5246a17ac48181b525ba51a41998b31118504f609280bf289a1932092c01902c601e43b18e39017e19342e8946906660a5c361842f048a026c11081c3037a07940f085eb018a4b243a781390d1a04941a884a9027a1d4c0a384f702161442110c16300f2))))) (q (q (q (ReplayFast.packedGroup 6 0x74406fc535027d02e6015832b05c20c9419680df07fe103408f800901f61cec05c86c4823f4fac0ae40fba67e374206fc32d064a0b84195802b01be07440a2809f0a7604fa06fc463000602f44768535023d02f60e885f90be20b5c32092df02d61adc74f40b98a7601ce0e8813e805700ac1ef807301720cb4231811e804f009c0bd8009017902e601583dd029a104422380df05e229fc038934303ae1a9405d8047017209ea06fc07300560f741ef814d05da14bc13d80df0d8a013405c8e0f1bfe31c206fc14d0056111c1ff846b07ba0bb4297827b07be1c9c05c80df02f101ce0a6807304f502e646281c5043101ce015814d07fe060436283dd03a60754039807105c24d0c00e80bb017a06a402380b91a3101ce015814d07fe060436283dd07be03ec2e781c506f605e44648073046212ba0c0c7d9292d05e61bd8dff043103ee01584110bf217c4223864108c6248a015c14d07fe111c293847b08d249ec232802b01f618fc362827b118a3d4426e80df80ce037a07dc44707fe1194015927b08f62edc0a6855b01f605e40e885f10006051436a80df255a2ee20bcc0fb0c06074c1ff85f1081a0754105837d073a374493081cf058a146a0a6c3ff088e053423280f707be05340e981d506b605e400e807102f7009c1f98d091add05e600186d5001202ec2999310829b0cac192832d0299057626e94030e7505360e8853b029a000c29981f3059e0eca0a6c3cd0952000c36b85330901051626e940b0e7504e601e803b260d04661b981e2822b16b421d40cb849206ac0d18ede811f47bc09f405b828a2302027c347017e056c2168dd5154e482c32681810f7617ac2f4817f0e9e169403681c68093063c2614025801e056c460800f028e0ccc8fa83df24f6056c14781f308aa0c1c0758388801f0534047804f052a14fc215808f009200940a6800f0a72151402d827f2906201c3f0825704f6203408c81ec80b7151429f808f009e01240a6800f0a72006408a8af1019604a40bd86db039a016c8f18a4a80b7386402d81198ab251fa08ac545029a023c02480250229032e2a2842b010e03d42938119026204e40e381cf003a32cc92f91e300b5023e29f8335029a1f9419383350092003c29c86c5009a45d413d849f04d238644bc4049829a003c04a85450fca1b140268029024e45d403c91450032114c15883c908810096043862d004a0dc4173802f04dd00962a280cb009e003c04783f10a72071c93f814d0fca0124265876301a608848d18453004a085c24282028093003c04781cd029a0122065c00f011e07340a6802f066a01263f28048811f003c29c8087110e032c047802f066a05745cd8229075e2392047c087001e221c04780cb02fe053429c8545027205863f284c70441053e4a09206829b0cc4213800f08ca1124050812b8a8a1f6a007c545001d04961ba823b0881013e3aa809d019e10bc20e81e0801f013c0958125001e4dc40bc8509023e51cc0a64125a9060d8c3ed811f04960b52007c12b009e003c29c816102f2053c21380950112023c0dc81c5049a045c2f3804d0d8a0a0c23e86470ec6132c2098493095e0494194424d809a1b143b184cb20ca07ac7f4416184fe03dc44182ef08960f8a0a7c12b009e003ca0281790a12047c0b087db0c6214fc1df804d029e22e411a8045075a04a40e480e90a5a169c9eb876b0f5a10fc4708821072a10da0bcc7e50032034a0b0d4050256013c0078509023e29343ed84590c621f4429f804d029e37fc13d81610a4a016a0b0c16109723c1a0b0c25921de12dc29290f2829f01346a888bf20ee096477b414d8fb618c49eb412b809e0f7c3f2812b029a5014236414d82560f7c02787e5010e02541b881b90d8a013460486a9228a158c1158161003104ae1ef83db009e003c0439343022a0dc40dc8a091996302407b86ab0be50456a0287e50256520c08a878b23ba3d64139915082571f9400c9145014714fc026404f8a7200bc193833107b61f9402781c501464d0c122824700124b7c29f8647092a13fa051c331005e0f6c19380a2809f0cc401783db064e013ca5180a38fca14fc362804d0972440a027c331005e1f9421585390a7e049c64381c90d8a013401480a31e9a3a7c0a6927f09c609ea007c539010e003c0dc81bd02f204ac29f85450806013c92f8166809f06e40bc817d036a013a09cc42b0e0208a4a0b852a8257021c0078887037205fc0178335064e0cc411489370fca14fc051c6c50f01003e043833d001e00bc19a832706620f6c49b87e500920724150813080931f9c29c85d10c321b6c362804d00523a7c13d935d03d9003e19e862d0a7214fc02481c9001e12ac28e8527080604ac30c80291229003e19e80490392003c29f85450c5a14e42ce856124fe028c09c82bf023225d209cc941240e08f2051c62d0b3a15842d083a90272028c0a7824c827316841d4862d0b3a17ac42585ff0bfa17ec0e480f5073e2bfc215921705d251ca024c00f0a7e0cf404381c30092100c02780f500f614e429f80090926151409c82b70ec6478c16042b787b647cc13f893682730024249894105be0ebc16e404f8146007415f8989009d012629f85450a72074c006801505ce158463d82bd09261d8c09c840f12820b7c11b861926ba0b02007c545067a18b429c80050092) (ReplayFast.packedGroup 6 0x340c3a18de10a2a07940e081bf21f1011605782c71a16031419d87450e1e01d40124005800a011415680dd03aa029c2bb42238a6a00c2110c22323b608848f5422384461e4c3cf91ce844747743ca91c084431e648e6421d924e00c210cc1f514c108461e882d0823f0d1c22287fa818b031400780cd028d031600786c3023e109c00d80bf02b62a9c905878507be193406285ed05ce221c00e86cb038e084403387bb06964b0c57f411f823e085e0078146823f0b5c19980ff042e109c199834f10e2525c143828f060e047c3b98582842f22a400d4195884a260a0b9c1951859059e2e781c8816b03fc05a4025887e085c1e98219094e0f240d8816707be361c377835305a612e43b98307004a0874a5894a3126e41540b98436843b10fc16980ff07be0f2407581f31f62123477a93e7258e2a9a012c3df0dde0ccc0128fbb1a35059e2538219042e0f4c07f8167003603320b3c43f05a208741a98773087a059c1a2823f083e0884169827d0bb50886168823f044a0c4c0d8832d03e6123421491d30ec6132c847421d9ae606c210cc1470a8a129a05ac0b3016a0f2a10bc4a70a8a07e40a3420b89921922101c3f70e9d08069da80ae809f0f6c02741ef8eba2dd20f6c1971dbd076e32586d2832b1d7464e41818a8607b432282d1032a109c11f822503b612340c0832b03de0ea40f883d304020f4484d90810d7609cc11780951de508061d482d10f1e0f44265909e83df06541fe84470656522a0f6c195084e076c246864505a20604195940b281a50040f781ed149507be1d883a9038e0f4c1e7847e832b076c246832b278e06520edc64505a20604223832b293210a44e6894923a60ea4197823f094e1bac264898683031914195818105a2151425381db091a5264214894923a61bac2648987047d076e0c081db03db0f740cac1f107a506060ed83dd0c8a20440ca81ed03de06045c28cb1185a5264214894923a6509c2218c9117ae04ec3b18c9d06ce08942e0875d0c1e321485c88950b9a32920c0c447154a06020f6c1f103b60f740f641958aaa06520f7cad7293200c20cac1db07ba19140f681f10d6e1c3c362876303de2d0460b808529322524a1386eb032a1f349ac8f4683df09ec2e486b703de1d748de863f23b507be5ba84291292474c1198bcc83db153c01841db86560dac19581db014107a61468db683c7184c279868883b7150c0ed41d783ae078c84582712179078e1358263227d076e195872d24ea51aa0ebd11522de099c84e41bb81fe2a9c0b140b5816a120405b838e816b02d405883b2835306840cb8ffc83473b840c88eec83172d1c3b98b7682f71f7c26586de816702cc05a8b2c82cf1ec41a9414f8ad212fa093c7df0441042621582bf070a0aea07ac049244901ee2bd857d20cd01262a1804902f6257a024c12702f60cc402480310a6a47bc08440498a8601240bd8331021101260d181a900f60dcc29f8b43066a0cc4024407b8a7e2d0c19a833100f6012636280490fca01348ba407b819e06a404381a3037603d442585ed0bd217ac5a1870d085614fc0bd8335064e0cc40b385af03ae01ec70c93710a6251cc3f2818a80f701ec29281db080a0b0c0a7827b0b86311a0edc7e50f9d075e3f086c50b7601348e041678352021c0d181bb0e1a14fc0af833500ee059a0d4c1a30856511c0bd83310a8604220d1c17b066200bc5a1816507d624b20bdc543001d05e60fd803082e3099c862416b8c56177a0aec31f062a0f120a2c145078a0c34256414d8fb60e820a2c30306320dd208dc11b1e263c5208dc749098212ec88e410f9d1e043c89484c52255043e25d84bd226903462318f20817705c46c988a1086102be16980bb015e0cb407d832504020b42057c1f9065a0cac19280d107aa02bc26493e7073502be19680af01f60b5c23081f907aa043c195832507364f9c553868f02b637545d3874d25e237841cb410f83d2043a068c0cd065a0b5c0fc846101f602bc195832503d2046c35b80d1079210fa068c05d01a24f9c347815b1baa1324375874d11d245ba068c03108760f8410e82a901a2193208dc32d0a0e046a09fc1f3076e08941cc411f83e6115208dc3f5279e0d1c0e881bb0eee0b6c0348c4a817702ec169410f8c124f3a07dc32b065a037a079c42303b60a6a057c32d065602bc06fc463030902be1968325015e4b64a05940d280202ec16b846123a603cc1e08365185a02c406f814906ad03cea0e940b01e61064a2183b881e75004a06940b25b20b4424680b104c2052406fcf631ec209d476140af8656051c196832b064a0bec06f88f10c8e1a1c0668223088e02bc1e081f90966056c1a493e7070213246d68de126020be4378871b11a647e43df870b068502be0578447094e07e41e9815b06924f9c1c084c91b5a378414c9301107607ba06fc0cd154e48dc06cc1f9006103360f9848c817b07cc1db40bb8656051a05ccbd919621b5c6494073965625f45b5402b817200ac0e983ff088e01cc4ac80f3023602ec2328043019a00c49448d8b07b20e9c01340738172074c039840901b23522039c0b900061b5401581d100e602ec06f931080e700ac05c841107fe0744223807100ce4a341788cd700e6060408780030daa180c2f888ed0a36232c68440b980560cac192832d0172118c00180bd11da)) (q (ReplayFast.packedGroup 6 0x8446f840f3883214f41e8887b22e1012630a80bf28be1932017c04901f600bc22884e703f611d41e94049809208fc0248539027e132437584a7005e03ec13082fb091e0b54307832b015e03cc246847500620f64253850707ad03ce13e83d9084a0d1c05b84f901e6045c09d8631050104fe07f833704dd03ee10180fb01fe09bc02485390992129c09f8435087e0f1c20d94a110d104fe024823e81f701240578337094e03ec11f843f07da0d4a08bc83923f2507c1a940fb809214e4195833709921bac224843f097218c4705910708c6226205ac42727a5025626a85a08073025400bc01707be06fc01c94270372071409f86c50412484405a8b4101f6198c61140fba04a07647cc941b0076045c5f940b58072005c09f86c5041248441ef81bf038a1d8ca1380b516ea1d7433191bc816b00e400b813f0d8a082490883df037e1d8c05a902903e6093205ac039002e04fc36280fb041248441df81c503720f740df81bb07be052464f807d016a0d7c61f8773100223dc41b8279064209362a192a2816b00e400b813f0d8a03ec104921107be07140dc876303760f748ed81d908c63e848a0803b064209348ec937d0d8e08d405a424d8ee6048c54641498292198c8124209802e071401c81bf284e0f7c09f86c50ec605cc2a1887b237a198c94f41bb8bc205ac29285eb09f503ee01c85350072150c00b813f0d8a00e40dc81c50c9a03ec23187d712020a6c43d807b226a203467785288307484455f40fb838a00e400b813f0d8a0f7c0df876303761d8c477942705fe19343628d0303060a6c7f280fb157e4a8c90891bc81f703ec0818f9903523e420ddc64f120208820c1c7630d8a0eec110413f8a8200e2092c90328bd04860ea81d306b5005e00b80958a7600e200bc125024202540e281bf05fe23bc43d8183050e06ec09c813f0412005c120c0c12321082617f81ff049a03047c88111036e447a0ddc209047603040dd8663203d06ee0ec86631f21060e0c181bb0412030411dc1f304b1082600b8209049906ee81081d91f25060e09f91890272030452c817b83fe093209fc663027309640ff8b54825b465c8de8213235d04962a18038824314d401c410583fe0c8412b40fb9f2a040c7ed40e9a24244ac1099134813b447c34a911c812b00e416c81bf02464cba026c229051a29da01cc02507b60f7401c809500b501162528642807300941ee803907b6016a01cc0ff004a0f741ed81c500720d8491d804504de05ec33181f50725011601781c5013a05ec069866304820c441dc403981d200941ed81c510f61d8c265804d237900960e28025028e025401c80c507be500401780e10ec6132c43d80e9237a041402240e98cc60a6c23b40e1804a051c01c83df005e0314a008089012a06e40e28467009a1d8c2658359016b060c1ae404d8a8a1b12022d0b921ee093c89c4039804a051c0078025028e025401c80f70372151402686c50fca3fb40f59068807300940a38095077e01f4504803908820f141ba812505fa21ec13b8835107e10e409680e90de2151413387e5024100e603e80390406099a01cc2d3087e09a411d8cc304061f92012c02501fe06ec0fb402580720c84012403987be0314a0080ff00720384147804502720314a0080b51ecd011607f83df018a500401c80e1051e10fc07d80af141208ec09f8f650206011209fc0ff02734ab42a480e281c30f7c06281bf03a210a49838139275602fc9dd8763099617ac2f485ef0c9a3504070908f11e63f340538457082d00e61ef80c501fe06e40df813f05724c1c9dd876309964b8c01c8fc2827f0f7c062843f037e03ec0578a09047604fc98393bb0ec6132c97180eb1f6d04fe1ef80c5027d0ae61ef80c5027e051a147c3df018a50040a384a705ae118c09f86b719fe4222101c70f004906ee0df81c5057211440a381bb051e02fc90593e70c9a17ac2f4823105ce080a15cc45111810ade2588478856312c424342ad89621282154c4b1093909ee260827a8107020c13d42a58b9209ea150c5b504f50a6e2d9827a846712ec13d41a9896a09ea03dc07b0465047e1ec811e834706a40d14299885e0c8a14ac27f1279013e23a804e851f11440b1428d860e0a92143c4ed006d0a0e07f82d884e703fc0b140e58cb20392138c009072108de024823684df0b5454f421b8b2e1a6a08dc2cb0435043e13d811b24e6043a134c311060a12b2133c33900920cfa131c5bf04f5096652d81f51531095e0f98b58849b07cc5a9422d845a15f42bd904a80f701ec82e8581237d092e821822d0afe44c2124c27f084e111c20b4233a0b246942bf91b08103020413d4231819a06c41ef8231046627343a280ff019a013c0d8823107be08cc4e680af087e2a9c1638b3302b623642f48de10dd6132402e80eb11ce3ed47e580bf0c9a013c0ad88d90bda0e34003877b258637b2119c0cd085a2a9c0ad81b107be3ad2118c3df085a3b2a114c31d045108be95b81fb03e22952114c321060e2faa10ec1cf125a00c209bc133026e05560e4821c81bb055455c4085810a09ea022c0af018a0b1c19d853d015e0b1c68580c5067601140a394011a060374956813f1eb602d629b80b481bb02bc1638d031a16031419d8731085204e404d806d01ba349c0f340dd9a1602bc16380c506761d1409c809b0852) (q (ReplayFast.packedGroup 6 0x30e431485410a6a255405e86c510f6019c08e8f99102e149c0a440679872029495a8d6b0566038c7188ce103920eb422383df084e02ac12488c9127e3f342cd403780c60444089806501fe019c01b806f017a51142a0811d8d8a21ec76240bd8a760192037c0430a6a4ad201bc06500c6019c29d81110216044c03282fb01fe5114760806f27161b1401b83df0a9a1cd408e80e280df21ec769406780c60444085811300ca0bec02880ff002a0024033816907be1f049af806f0d8a3f3c6d28f8a80df0054009835b1d82151c43b406780c60144033806f039a0f7c1cf40638216044c03282fb00a203fc0e88429284e012430a83a5017e054c00d87d9017a189c0318763088e119401c81b519da3b5c2cf8a6d24d2151c785803704b63d220b1c13f1f3205267cb82131f2504fe09f8f9103523e5209fc69513263e3a082cba7048502f6190817280cb019418980c5047d014607f80510ba6174405f88c100a2174c2e880ff017e02f2028c10500a20c84253405180a2041405e81110216044c17d813f060e0b4a09fc429088e05d423d9223038a132c3b18ec91dae1cfc8ef8f491e62149c0d48f3a817b031418980bc817f02fc326410580a20bec08281c50c7e0282082c541020904769778427080a1d4a082c1130d8a21ec073c63f1e9902460ff8256808f011c28992b480a301942a0805081170c744824065863a07da031c321060e0c4c5c940558eea1dc46274051863a041414181f6805b052484380511de200b43ac823304f6422484290830d4604fc96d402d80a23bc40a49087035a0524843805521221e54847909300c6422439f802c80ab424c02a80632112137c84280511de2420c39f81bc80ab018c844805500a23bc40a49087099a420c032908f10fe159c43a88a7056d019603186f92111018e0288149210e1acc3d28799210242441268149210e1e64848879f211e1acc028820909e101460a4908702c613b484493c502c60524843803900a2151c2aa803100ca40040cf806280cb058c01c80510a8e00c40a481a5210d01460b1803909aa052484380510116152c2ab811d024600c40cd81a5206240040979397249e02441d585f5121e082a028c1630072014401884ed2112052484380650f3242441d5806280cb00e402880310292421c67d8063833640c2028c4fd02c613b484484d5210a1a440d3886f2522014407382ad00c6019481883a720dd039e0a490870af615f40df909080a3058c26a90850292421c02885790afa2164818405182c613b484484d5210a1a4427090830292421c1568051267e039c80041a782c613b484484e1210619ac0a49087056221b42b39001211e0ddc0d341638292421c0b190850d2a06e20b1c16303734224143909282c70524843899321064e249e140558292421c14d85b700aa422412787a52102058c01c81ba82c7052402a908721121e6484885b70b5a085421d40558292421c14d805509da096202ac149210e0a6c12e816300aa40c42be908509b6080c77840558292421c02a8ef1037242043d186f9211d058e0a49087053642442bd816284bb052484385b7044509660a490870b6e16b421d824f1de2052484382030535093e0a490870af242243cc879f0f4a4244847908124b63542126c8ad1aa108560a49087211215e43cf87a5211e420492d80391aa1015602a908504064d8a02ac149210e0154119420380aa058e269908480ab01f40a4908700aa420c10181630afa40c492984df1aa1058e1018055210601f40a4908702c608548448d510f3e151c9298289211d085602a84df2105058e02a90830292421c0b1908109be1e948444163a126080c02a90830412423c0b184cb07be155c3f24163831e016402a9083040608248478149210e051c10a856b2002012c08681071ece3eac2898e93256a03140ad8162842b052484382b711464a4415442098d0a2122101c0552106052484390910f32137c84441bd8292126c03e848309e21a8484393330d7e423c2b3887f10ea229c10140558292126c03e848309e2063c84381bd10de21d494888a711be424435080550d7e499c847856704070adc3d185790afa420452681bf875640c202ac149093601f424184f1210e4a4446f90910d4201643948735211a422c34b866f0d920ab42bc857d2062494c837821504ba0154840874724c906f60a4849b00fa120c278908710fe423c09f802c8377151c0184149a12606fc2758ef1037601fc07f8149211209d48408d5109a2421431f86b7094e152401885d1037a193481881070b023eac5549090837706fc29f81bb028d06fe0dd82030412420c2898f67037e3bc408682118a72051a0dfc2092106080c2898211038206fa104c2110292422499b81a91de242140e2824c840708441048ef1038a05248448203210606a4842824da7024952101c21104123bc40e290810292080c84442098292422442f9337210a420c5e4908f0cc2163c104421183761772104c7932121080e94e87a1211d05260a48ef109de04fc36241498376052484284e92516420c24b92ff24e606fe7b3900103b24e8c24641bb8c7e424a0a4c4d7027f1cfc849413b83b64c52017c543005d03ee19b80fb0a82051a08bc87b23a903ee29b80f38a82033421483330a8207e4018823123a6080c1ee93d30e82132c3b180f305a2) (ReplayFast.packedGroup 6 0x1f6c048c04f012215540178e0702fe0fc41df801902290246027853b0309022e908808981222afa03cc0c100b705ec557404f809e173c29a805b02fe01e41ed8657074a1ac46418383039a150401e944505fe015c36284ab00d620ac47f820f0cce099c968814b0786027203cc04f0b9e14d402d817f00f2073426c92af288a185416c80cb0852407203cc04f0b9e14d402d817f07ba00e40e4927f0a822434362823d0a4a149c03c834104ce09fc22582f907521f7409240798b9e0b6403c813910f6198c89a40798a82173c29a927f0ec61f74045825b2399016e2a1804f809e016c054816d001e15c4044854500f202b40694089809e02a4091803902da02242b8817f0de6101403c80f10186049a03cc37105ce01e2093c0a902da016c2b8800f0a8a034a091c16d08160d341b8812301e1034e3f0815d034d02a602d804f007205fc22280a9028e016c14b80cc80b700bc0b680c501c1013e02d8147009e034c32b80d901f60172069c05b028e013c062816f09961d8c02d814700ca013c1ee844502fe3c6c0e384cb0ec6051c03280c508ca07740868f8080b7013c1ee802f1c0e4f1c1fd88570255013e0b6800f0ae21f7c02783db0ec6016c265802f02be453a027c5710fbe05b4017804f024e034c22981f6809f013c273415f8a8a0572096c87b02be04b43d1941a82bf41440f58fc882af46348d481a9237905263ac827b233502960528f4480f300e403c8126815302240c080a9278d03ce1ed83dd12c2016a075d1610916454a070c02f0291022e04592a281b347d40b640b782fe4b2a055caaf14c202dc53940638a8a14f42a08537028e036403280ab02ae031411881f3091a1d8c265806305a603ac7e18b330a4e3bd49838f81225e124c08691251e36084c0e0913880c715042a281470a6e0314118829709961d8c05f842900ca14f40ba847b0e7e018c0709141225e217c78d40ab82be14dc2a28541028e03cc05580d882bf15042a2833302d903662a28541028e14dc06c41578a8215140b640ab8a8a051c05588c0824308bc0184115a2360f6c06940138026026a065c3a5003500b61128313005902a61fd86f280c311bc08a87ae80bf1f5c673403391da1bac0034005800a1cbc1a383d9084a35840ca4005828e14ec03a91f501f60d1c2128029037e001437588ed04e600040de82db1c3100160a3807523ea06fc01480a90af2007c00280fb157e1f5c1a3844507b210941aa828b119a484403080cb04a6105c60a82ab054606740198d35004602642c9823c806749a46a78121215246548c18f931fae19c401982270d2e017a090c1211f3e3dbc7cb8f5d0d2e189402fc05f094504862808aae819738640de4061828e007c8fa8075000a0d1c1ec8425279e0abc0308275000102a61a383d9084a032c0cf80a88197055c11c83d9084a051c00f91f500ea001407d8347088a048410e85d300622e9c36887bb075e11c410680cb164222ec476412187b210949e78347007e374403081d302424e5c9f7820e815347d40a3807502ae02a41ec8425279e007c00280fb157e0d1c0af8273055e0184908819d04eb35947258d110a021652139c275028d055e03a91f5068e0f642128157033e09ca13ac6eb11da0672139c15f028e06fc31f823d288a4aac035820e84a7399c7258213251639e42448cde833f497c547419d8c7e066a0afc80d0379055e29d8146815303ec28340058fae03ec1a3844507b2109443b80e31c62328c002801d056a233493c819506fe02a42bb8507023e305424c85ef0bee00a40cf830b1c32008c2cc81db0339007e0a383a500622ad42e0801f0a822afca1381572812185421280bb157214ec0af9211005209cc13a874f0956027c3628a3f0c7e466c1298f4c84eb051c30a853b14da1bac6f088ed249e1b147f3427383a210948fa8445068e15dc97c80a714f5092e0a3824b04e608c406281b084e7092c130c0d9028d092e0a393e703f20f4a112c3f9044a12ca116c22d04950136026831f157d05760ae84a6840317743ad419b84c2066c1008695230909868c591bb0352469a039c8ed03e601ca0fac26103e909a6291929883eb07d4530426183fe0baa12ec6630271096e7ab827b2345096676781eb1dc508ee9ae85d8827308ec09c41f583ea09ba12bc63d0ce5094e94591b2849f40cc7748253207907be0f78b4084930924127869510be3d02127cf390eb2469a126c627268624bc27d42499e8e46ec11991ac842b3d4c8db928b2341082e1048f411e5e264c7a342098412462c3ac919284134cdc13d91ba8407080c79c8f4104263cba101c203231608cc8c2420384f64a2c8d342018336464a0f6c12f2291015602a8766831337940c4407380e62cb436b8b6c832307b40d081911dd507b60f68ffa837f03ec36241bd841e4d8c01141b983e212320d3c6eb0992452a0cdc993042646b20b7c0ff029303ec100411d82de10fa089c29b242244d2074c22307a502f67c982131f310276074809d0352264c89440ab846209ca052cf4d13263cca031c52700c501be0378fd51fb606a47ef406f80de3f4c4c98fdc80df084c34a8fd680cf3d147a686951e79018e9a1852505e5014601c93a8806f00dc03181110216044c03285410a6a14ec07f86c510f63b4c17f8f5c806f00dc03181110226019417d805101fe)))) (q (q (ReplayFast.packedGroup 6 0x18e400740718c2a003a030c613001d016602c911f266e3c5202cc75913263c42021c535001d00860d281a11e81004600785fd0bde17dc20a86010042004402180590051017606e803280b3003c31f85d309d6151c018816519ea06846bc4043801e004431f87b50f6600a42e985cd09d615542a38031024201d497a804319e20374102836e80871ecc021807f01b9010e0d081971aea06246cf4011801e00441d285ef03ca00a40dd800f0c7e00a427584e919ea065c0d58da31c824dfc1f7932b1d7d0046007863f004a01242f781e703ca010c3e692cb1cb600a42a38763002200c2012c543001d0086320853b04ad007629d800e803351c40074011a51e07e4951400f801e0064008805d02b1006602c800f812a00642268011004a003c0c7801d028e00bc06780210302273498382d30b8a0a649bf840b00c21e0c4a792bb077a02dc296875e80c3007400884cb001e063c02e84a7028e00bc2eb846f061244e2010c0190022003c0c7805d0fca050c3b184cb0bae11bc8e640198022003c0c7805d00320f940b04019804a00740a3844901ea0044007818f07cd0046007818f00ba028c00880190122008400880a3001e063c02e814300c1008600e814700220174051801900e2129c01787e10c0e4512008c00f0372008400e8147005e004402e814d080a009421580cf03c20dcc11b402181060092008c025001e00740a380810152003c0c7801d028e00bc8fa88d1014e021c012805d00420424008924f00d204a2010c01d028e00bc0128d4900ba112405491f50106003c0c781870c5e23441d0842b045647141b480e5182a0084164870727ad02a600e8147005e112401280a3001e47d404a884b0bd2382c08e805d094e00740a3802f05a612e41849038810f009400e8087028d028e012801d028e520c02c8025003a051ca4180a8804b017400e8147004a14e4264402580e2017400e8147004a1f6c05386eb01464752054c44700ba00bc0a64025804a00740a380f7005e113c3858539249649d417b82f507fa14fc00e805d0dd60094007818f00e2129c0a387e5176e4df49088200804b009404ac48d03e2003a012c09500ba00740a39499099201c401786eb047e009489f86b7094d009602e8315094d003e1e9801d028e14e400e8147001e007402e86eb099200940a3802f0fc601740ae8025804a00740a39499006210a4138805d005e02a4911815b08920c0417140a9803a01740128147293200c406286eb099210a4038802f0ec6132c8a391d123a605c2012c02507a5029e00e8210804b017400e8147005e0094831848d004a031411f801d018a0174253814700e200bc7be82d0804b009402c805d0fca492c04ac05d003a051c3f28071094e00bc0a286b72289024602e801d028e00bc3f284c307d2446a047c44523ee4f1a030c05d003a051c3f2802f00320184340408380ba00740a3802f1d4e03d2040c0cf037101c602e86c5003a14fc0a3406592824c4a02ec01d0a8a051a02cc01d028e151400e814705aa00bc0fd83d3001e14e40694025842e007603181b100b20d540388065019a0074016805d052e132c3b184491e3600944e6407183f203a202cc1f3091a0b4403881f903ee01641e9407188a206c2022c071008a007403e80fb044603fc32682a1005a03fc04f86c510f6176479f407d80e2011400e822301f600b407f807d013e1b1443d8ee91e9a0664068407d81fe01c40229427013200741118615005a03ec362862710f6039c3208f3f08c606bc79040718a76011200ec045284e502402180ff085207440658049074a02fc0a9850f0a761d8c313846308b6173c12b804f23be24fc0538887003a0734777806d036e04b2022c0ff008900b607f802d017e01fc074402d805a020c2e8809100fe0f4a02cd3e7018a08c2016c059012201f407f807f011e00c48f780e1006247bc25993bb0c2e111407f80d9139a0464016405981220164038853301020f4a02cc0ff085201640188081012a02b40548a6d0bd6206c46889111a8902b604a80ff0122016401880810a7a0614252862d00fa030c0568911015d030e07f80910b3a092c06a40af806210a40e8821d03ca249c22c85ef026a338a054c0c30061025607f809100b200c405780c7058e02548e580a880b315e404880ff0852063c03280c500c6156c26486eb094a038403e80ff226e44b408388cf00b20aa47e0888114da3a4c45381df22460adc2b4900c818f03ec06f4071a46e031c2148815277647bc30b809100fa4f9c0a9888701ae073408c84cb0ec6038409e8071040d024603e80ff284e01fc11180490c7e023c0488459036a02fc30a80490c7218fca138153074a032ca04842903a214d429d8a7b005203ba048c07f044603fc03e80bf0c2a012431f808f006e18e4a0494270086032c28783a5085207440e688870122029c29d802904ae148c49f845b021d030e03e80ad835a0402054c1ad020e06ac7e34095835a2482047c0bf07ba4c5a022c0e1018a023c0224091a46e4eec40a80c7025e4b2c00e817d017d011601780fb015e0b1c19d80c504c1006e027853d012202a402280ad0fba013c2e8817f088a0c3c1f884d9012a02340498ccf023e1bcc998834d0676006c0b440ad87ba1f72022c04f0ba20112054c091009e17440bf80a90f06190c07988228153) (ReplayFast.packedGroup 6 0x3ce80781fd029e4492058d14122861e5489a40a78ec600941b69343157e4a8c11086b708c613d48a0406181e6029c03080b101e1029e05b81cf039a05f4079813103aa004400e8383014e00aa079c0b7039a073c0218763003a49fc08c836c8163010c05b81cf039a05f409881d500220074053c38306da0204291405d814e037c02e40ab815603cc05980b116d903ce05580b3178d0046200801081c315842ec40d5803a1b12067c2bf070e29ca05ecec91f3a1d647d0409589360252052c49b0222042c03780e1012b04fc05e400d80c614740218025001a002461384af0ce6191c3288d0f08121ba2010c8290041016e02d80951cf209ec72540958eb24cdc723405b99be336c4c98cd2809716b455a40018002016c04a82490106475442f91b6804301fc061927f0096144c28693fb0ce6192c0108133016e159204ac0a50002080c041821480b7000402d80cf012a1b1412440cf8002016c12492730405016e0418f528043012c09988eb1a55000601081230906082c067800100b63bac29381eb1da9033e000805b266e149c7f34021808600840678e911ca219ec10f40cf8042000428e80cf08e6198406a9273237601ec28b91d0819f018c01086c52325029633d806980861242010c0211e5e01a47a78099808611ca03dc04326c649fc0aa406980d21e7c7a0406981321644034927f032201e2034c0990b0e339400080f2804301a4010807b0133010c3304085815e1474339407b80f61644021927f03210086034807b0eb2010c93f8021204d01ee3ac807b26de09b485b407b808601e601880b70cc101a635982090106468202dc07f01864b8428e858b0ce5016627288ee80af020c8ee404d80b2013402b4059809a475202bd1e10e2a452a026c04d0e221c5c8a6404da3ae1c4c8a2402b814a05248e093372321006e2039223004d000e39c80250dd60134362801b010626241b6802b01021b54014805708c625040e6800304d1015e04189890d8a00ac065805a809b015c04186c50036262402886eb06da149c3ee87eb0452013202bc02b01061b1400d898900a21bac36a800306da149c0408029084e4f1c4a09411268600dc134818302aa07341ef845924ba0a9c04b81eb049d014602c9121226a09ec78b402b90f6006c362808300620a940428f3e8037009436280830036015c04f8017124a086c121401b80ae0264041809f00a2033c03489190d8a01d4492811f0036148408a80fd005601e200dc6c51232020c02b811f0132027c00b892500ea0e8c03d80a30dd62504a08927b0486049c00d8788823f027c00b8075093614740098115081a101c5f8811e80f7027c02880cf0d8a01e202bc09f002e2464362808300ea072c01e944500ae01b41d18125053a193405f887b00f6016c093c0a303b61b92092c5f3024a028c029927b0dd5049607b805a824303dc0fa411f80d20eb404d40b98ee202e2075c76325461a7a048c6eb00e60542046c08d22d2084c8ab408d893606a408f408992960a7203cc139011209749088157204a15b48c4405b8272022402d825d242203048c4406b80b604e412e8240807701e409c403585161bac07181e8802700ec01a8039016e03140348eef00da0234035829d009e17ac0438091002621e40374091812203ac4c9825f21d503ae12f90f08123454c4c9915e807700d401c80b7004a15e40c78091012600ec01f803d009e072c0908127024a03ac84a814f2131049e80990170246264c80c40eb8af2049435980eb2686166409391550f32456a093c6b3029e0c6a092c1250b32048c8b04125824a048c8ab41258af2048c06780eb22d245cc2928569084204e4063818a824302dc01c8091007a072c01d8093009e00fc01a812126861664091812504a23faa092c0cf024e0494801900713264012092cfeb03b20492093cf6d1ede264c7b54125a54e049412f90a8824b264c2b490c1071a2d1a090c0930242048e03186c4824300f401d80cf0126013c01f8035016e04843d2826b215904868c191a520463e5c2b481d907922d1a075d15322be45840a790148123009400e809a806b00d424580250242010401c80eb215e425c048809b00d6097c8394091816e0094090848b01d642bc8568091128a1e7c85940eb816e009409084830072048c8af80eb024a02444a2879f22c904962418025024200e40758041013601ac12a90de8247122c01281210082048c270809b00d6094487941238f4a122c05b8025024201048d284e125d61e848d44121808201b4267809a81532a340608043155d004e36285a10d420314054855e8017002c009411fa2aa1a548a9411d8f461e848c440658e66019208cc599048504161d6849280bf1ab4082400f80be003a065c0cb001d045612b800e821f059c0074109849a003a024c049001d0406092800e81f705ac00740f785b2003a07ac38b001d03ce0f1800e81e3517c00740ef859a003a073c69d001d03962c4800e81c30c5c00740df9022003a06cc87d001d035ea13800e81ab163400740d38f82003a068d3db001d033e997800e819b4bd400740c78bc2003a062c627001d030e31b800e816f173c00740af8c52003a056c5d3001d02a63e9800e814f1f6400740a38fae003a04ac54d001d02462a3800e810f190400740838c7e003a040c63d001d01fe31d800e80eb)) (q (ReplayFast.packedGroup 6 0x5c1ee83df004a00d4011800b001a4b3c0088033005e26240264011801a191c32580250016001c061807f0022018c0568023006a0f7c1ee8017001212bc28e8015004e33e2006c0250016001c061807f00c602b4011803507be0f7400b80090d8a00dc01985270072003411a40398d8a21ec04b8d510216011a01bc007015a01a2004c6c51c32091c122864700124ce401940358016009405f4023800e002c01180bf01ae070c2a840238086008a019c763002621ec06d402f8f161d8c02a817323b23d5442f91b8804700940318007015a008c37580730002071404180a1036e045a011c007010650aa003c01d000e010c011400785ca001a011c063004a002c326802f017e00cc01a80230dd602cc648829b242201cc8dd4023800e008c01283251a0500d601180250066149c00580bf05fe23bc0b14033806a008c012800b017e001c17f8063005e00dc01983bb00da199440682911282001c0118039004a002c031809b288a072c1d68445271e0ed417c83fb05860cea01bc8ef004500d601180250a5a149400580bf000e0bfc01781b711de00ce037810302c500be01780070016008c012803900c6010c01980c701be034c0078703036e293421386e711da03aa019c02f0016008c0128ab900c62afc003878b01ba012c0db86b7237d00be0058023004a2ae40318abf000e00e4021800500961adc0db916907a22a1a003c00b004a02fc031864d006600bc00393c7084e29cc55f8043155e1bac07188ed0096011489b83030b8d001e0178063004600940198abf001600e4050864d014602fc3c580dd008600d4025913b000e472402988c31c621df432f8a92800f1c5438991bf00ca001a017c023004a00cc01c927b16ba002c05080a3017e018c02186eb11da5004017813b03ad00d6051878b00b900ce02180330016008c01280390142193405180bf1c62038c21393c70f1600dc3be822d273649da019c0330016008c01280390142193405f8063006a024c01f803d0d8a000c15f81cb008202cc6488321022501060058023004a00e4050864d009e058c22293c707f62fc201ac00b0046009401c80a10c9a02fc03180350006230c020829b008b01cc7cd40418016009405f80aa806b008c00580390142028c01a804500a21e2c01b804080a3008c01c806323ea1d8c7c293151012023a027c0630dd6028c005878b006e3e0c05c8f7e808b002c01180250072028405180bf00c602ac21388c3278e01941d7878b048500d6011800b004a00e4050864d014602fc0ed8035006e010402280c905090116213882f0d0501067c18f7b0f3a3de201ac00b004600e405080a303b6191c2228177011e0a4c07c91b48067008c020800b0072028405184e1092a076c407804109c212543428242804700cc011803507ba47d414b81cf03da073201ac043006600d40e4801d24fd00d60198043001600740824033804600b4005836d006a028c03a80810086007428e805b101a00cc33981cd026e4d8c03b808f031900d600e8023014200b41b690c70067018c016802500460f7402880370306002c48080dd23323d2c13d91be80470074057800b005a00cc4068035010e118c0e781cd025e4d8c03b9299031a194c32380230ec2090a01ac00b005a149404080c7006a073402f9298806b00b400583df12021d8c11040338016010c016836d00660204239849101de073c1ee8a4d044100ce021802d06da02bc00580fb010e118c0e78765233e076c121402f8dd6038c5398033019e1e7401a402d80c60352005c06301aa002a009c0a72545002e01680130936010c05b8025001601c406b84290092032c53681b3003a013c04488fe8017002c00e804e801700740168045005e004c24d8043016e002c052809c808b0074016802f0072004c24d8063008602dc01282ff012a002c081806f12c6340c93d82e10121002e0168039016e0094017801310f6010c17f808d00c2002c022811d079202a2005c0d3016e00b4012800b005e00e4009849b00c6010c0628ba7075e157c0cd888725563efc476404589360112030c49b0ec64a8c022d1970426055a017c04309c223ba016c0b700c20f7c1ee80451bfe00b403e802f08c603c42f58763254604240c9407d80c600b40128abf00c20f7c0228dff0d6e011e3b192a3217e45041328f48805b01841ef83dd006e011c01680f3289100b6021804700c20f7401b80ff07be01146ff80b700fa117c22c81f31aa207bc1bc8071019629b401682951b6101f607f8049014d011e03083df00fa011c053c1f303dd011e03083df0ec601f407f804501e63d2408681071f42011c7f44045817a0114058810f00c202dc1b683dd07be4dfc9a1806301ea03f406c80a70d8e22e40c940fda81a081a07ac0450162043c03080b706da0f7402183df26fe00949a1801100c6118c22e845701ea040452b841701fa1bac47691e481fb0a7c0c940bd808a02c40878061016e0db41ee83df26fe4d0c00880fd08c6115c07a810114ae149c08892f9003a21ec05e81031fd10446a06819281fb02dc03083dd006e0074028404580c20f7402183df01620094951803703e607bc016c0710852032c536802d008a0962058c06107ba02dc1b683df0af2018c0da85990ec6029c01b80b108c60882079c01d10f502c63b18063031e02c407986b702e5) (q (ReplayFast.packedGroup 4 0xc407281f114c1004e1378013004a114407b82188027010c0bc4011804a001c0768025000e4a8c3b1816520510036012800701ed002e00c930901a10026012800b0012027c005c01100fe018c0058029001a1b1400984ff01d2065c679823a802700440058021034603a2008c1230056004c8e080111e8a217c03d91aa8027048c009801500ce1d6411991b2802b01ec0154013824600ac008c0990441003e00380e8801b010c00e802d20d20044830800d20b606a442f800e801b01fc0058da11b460214006935d01c201b46134011805a41a44c98759001f415c4778eec801b3bb400e8759266e418482b800d0086068c03c400d80161344010933720ad002e01280070241002600e8043004a002400580590092001c031808b0076466a005c1410092001c035400980c633fa003c009004a00d403180070146034c00787630026109c02186eb00e64792003c0070016003400480250046001c031808306760282006c0830169002e003800b015a21ea005c007015a018c362800b000e1e2c01a802500ae03740f9836e80130f7c0038063004a002423180ad006a21ec3b180130d8a476a004c063000e02b40118035004a0f7c1ee80170012002c03f80c3001a24043c680cd149a031c329851f0036046a006c0df000e020c03180ad0d8a) (ReplayFast.packedGroup 3 0x1001a000c074400180060004007800516b500060f98000800b07fc000400383f2000600e8025156a00940008ab90086004c003803101760052000c001010600940008013000e010c00485930006035c214801f025e002a001c063004a2afc90886c5004a0054009804323ba00443b980051525000601280630026010c0038031157e000415286c524224702000c025156a009403180430006004c0038031155e2afc13180c1000223b4908860d0026010c07392730db60042000c02500862abc0608013000e00c4131800111de462a00ac025158600940218013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35096 : (runProg 6 (evenMask 217) (s35096,get4 s35096 0) p35096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h62 h64 h79 h80 h84 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35096 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,Z7203,(R u1 Z8 1)⟩,⟨(R u16 (R u15 Z786 15) 16),Z4608,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 Z1488 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6452,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z159,Z3647,Z7501,Z159⟩,⟨(R u93 Z1076 93),(R (R Z4824 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5781 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6638,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,Z3976,Z7621,Z354⟩,⟨Z1204,(R Z5022 u106 106),Z1204,Z1204⟩,⟨Z1943,Z6052,Z1943,Z1943⟩,⟨(R u103 Z2823 103),Z6806,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z554,Z4318,Z7734,Z554⟩,⟨Z1356,(R (R Z5185 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2209,Z6246,Z2209,Z2209⟩,⟨Z3043,Z6979,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,Z7251,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4689,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),Z5624,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),(R Z6490 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3722,Z7520,(R Z193 u84 84)⟩,⟨Z1124,(R Z4861 u106 106),Z1124,Z1124⟩,⟨Z1789,(R (R Z5855 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R Z6672 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,Z4028,Z7646,Z391⟩,⟨(R u20 Z1220 20),Z5092,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6102,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2867,Z6833,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z576 16),Z4370,(R Z7762 u64 64),(R u16 Z576 16)⟩,⟨Z1391,(R (R Z5441 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2239,(R Z6290 u64 64),Z2239,Z2239⟩,⟨(R u60 Z3067 60),Z7024,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,Z7332,(R u65 Z65 65)⟩,⟨Z980,Z4742,Z980,Z980⟩,⟨(R u29 Z1568 29),Z5693,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2484 u80 80),(R Z6532 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z276,Z3773,Z7555,Z276⟩,⟨Z1145,Z4900,Z1145,Z1145⟩,⟨Z1833,Z5968,Z1833,Z1833⟩,⟨(R Z2677 u84 84),Z6713,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z471,Z4080,Z7675,Z471⟩,⟨(R Z1253 u84 84),(R (R Z5125 u62 62) u126 126),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6154,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2884,Z6864,Z2884,Z2884⟩⟩,⟨⟨Z606,Z4450,(R Z7822 u64 64),Z606⟩,⟨Z1414,Z5475,Z1414,Z1414⟩,⟨(R u60 Z2258 60),Z6382,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3237,Z7113,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R Z7382 u64 64),(R u1 Z102 1)⟩,⟨(R u20 Z999 20),(R (R Z4766 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1647,(R Z5733 u106 106),Z1647,Z1647⟩,⟨(R u113 Z2519 113),(R Z6568 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z296,Z3858,Z7581,Z296⟩,⟨Z1180,Z4970,Z1180,Z1180⟩,⟨(R u104 Z1857 104),Z6008,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2776,(R Z6763 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z506,Z4146,Z7699,Z506⟩,⟨Z1328,Z5153,Z1328,Z1328⟩,⟨(R u109 Z2122 109),Z6206,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6906,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z718 u80 80),Z4534,(R Z7845 u64 64),(R Z718 u80 80)⟩,⟨(R Z1460 u84 84),Z5526,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2299 45),Z6414,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3314 u126 126),Z7155,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7210,(R u65 Z19 65)⟩,⟨(R u16 Z791 16),(R Z4649 u106 106),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1492 93),Z5593,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6460,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z172,Z3654,Z7506,Z172⟩,⟨Z1091,Z4839,Z1091,Z1091⟩,⟨Z1734,(R (R Z5788 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u113 Z2558 113),Z6648,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z359,Z3990,(R Z7629 u64 64),Z359⟩,⟨(R u20 Z1208 20),(R Z5036 u106 106),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z1948 u40 40),Z6062,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u103 Z2832 103),Z6813,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z562,Z4333,Z7748,Z562⟩,⟨Z1360,(R (R Z5192 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2218,Z6256,Z2218,Z2218⟩,⟨(R Z3047 u124 124),Z6987,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,Z7280,(R u1 Z36 1)⟩,⟨Z926,(R (R Z4704 u62 62) u126 126),Z926,Z926⟩,⟨(R u93 Z1529 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6498,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,Z7525,(R u65 Z227 65)⟩,⟨Z1131,Z4867,Z1131,Z1131⟩,⟨(R u103 Z1808 103),(R (R Z5862 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),Z6680,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4042 u62 62) u126 126),Z7653,(R Z400 u80 80)⟩,⟨Z1231,Z5097,Z1231,Z1231⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6120,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u104 Z2872 104),Z6839,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z581,Z4402,Z7779,Z581⟩,⟨Z1395,(R (R Z5452 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2243,Z6354,Z2243,Z2243⟩,⟨(R (R u60 Z3074 60) u64 64),Z7082,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,Z7340,(R u65 Z69 65)⟩,⟨(R Z985 u84 84),(R (R Z4749 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1583 93),(R (R Z5700 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),Z6544,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z284,Z3816,(R Z7560 u64 64),Z284⟩,⟨Z1154,Z4910,Z1154,Z1154⟩,⟨(R Z1844 u40 40),Z5980,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2682 49),Z6728,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,Z4102,Z7680,Z478⟩,⟨(R u93 Z1286 93),Z5132,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2068 104),(R Z6166 u64 64),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u49 Z2895 49),Z6871,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4464 u62 62) u126 126),Z7828,(R Z613 u80 80)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5488 u106 106),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2262 60),Z6390,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3258,Z7122,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R Z7387 u64 64),(R u65 Z116 65)⟩,⟨(R u20 Z1003 20),Z4804,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1655 u80 80),(R (R Z5745 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,Z3864,(R Z7587 u64 64),Z300⟩,⟨Z1187,(R (R Z4989 u62 62) u126 126),Z1187,Z1187⟩,⟨(R u104 Z1861 104),Z6016,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2783,Z6773,Z2783,Z2783⟩⟩,⟨⟨(R Z510 u106 106),Z4165,Z7712,(R Z510 u106 106)⟩,⟨Z1335,Z5160,Z1335,Z1335⟩,⟨Z2151,Z6214,Z2151,Z2151⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6948,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z722,(R (R Z4547 u62 62) u126 126),(R Z7850 u64 64),Z722⟩,⟨(R (R Z1464 u84 84) u124 124),Z5537,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z6426,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,Z7160,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R Z7237 u64 64),(R u65 Z23 65)⟩,⟨(R u16 Z797 16),(R (R (R Z4666 u62 62) u106 106) u126 126),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1496 93),(R Z5610 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6472,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z180,Z3674,Z7510,Z180⟩,⟨Z1111,Z4844,Z1111,Z1111⟩,⟨(R Z1759 u106 106),(R (R Z5812 u62 62) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2578 49),Z6656,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3998,Z7636,(R u16 Z367 16)⟩,⟨(R u20 Z1212 20),(R (R Z5045 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u104 Z1962 104),Z6078,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2841,Z6819,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z566 16),Z4350,(R Z7753 u64 64),(R u16 Z566 16)⟩,⟨Z1380,Z5426,Z1380,Z1380⟩,⟨Z2224,Z6268,Z2224,Z2224⟩,⟨Z3051,Z6994,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,Z7308,(R u1 Z40 1)⟩,⟨(R Z931 u84 84),(R (R Z4730 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1553,Z5658,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6510,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z261,Z3758,Z7534,Z261⟩,⟨Z1135,(R Z4883 u106 106),Z1135,Z1135⟩,⟨Z1818,(R (R Z5871 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6690,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4052,Z7658,(R u65 Z440 65)⟩,⟨Z1241,Z5105,Z1241,Z1241⟩,⟨(R u103 Z2029 103),Z6130,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u104 Z2876 104),Z6845,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z585,Z4418,Z7785,Z585⟩,⟨Z1406,Z5460,Z1406,Z1406⟩,⟨(R u60 Z2248 60),Z6362,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7096,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3577,Z7347,Z88⟩,⟨(R u20 Z991 20),Z4755,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1606,(R (R Z5707 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6552,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z288,Z3823,Z7567,Z288⟩,⟨Z1169,Z4915,Z1169,Z1169⟩,⟨(R u104 Z1849 104),Z5988,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2720 113),Z6741,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z485,(R (R Z4115 u62 62) u126 126),(R Z7687 u64 64),Z485⟩,⟨(R u93 Z1299 93),Z5138,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 Z2072 104),Z6182,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u113 Z2934 113),Z6876,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4474,Z7834,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5499,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2277,(R Z6398 u64 64),Z2277,Z2277⟩,⟨Z3263,(R Z7127 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z7490,(R u65 Z126 65)⟩,⟨(R u20 Z1007 20),Z4809,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1659,(R (R Z5759 u62 62) u126 126),Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6592,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3880,Z7598,(R u103 Z330 103)⟩,⟨Z1196,Z5002,Z1196,Z1196⟩,⟨Z1868,Z6024,Z1868,Z1868⟩,⟨Z2787,Z6794,Z2787,Z2787⟩⟩,⟨⟨(R u15 Z519 15),Z4176,Z7720,(R u15 Z519 15)⟩,⟨Z1345,(R Z5173 u106 106),Z1345,Z1345⟩,⟨Z2158,Z6224,Z2158,Z2158⟩,⟨(R u60 Z3005 60),Z6956,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4566,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1473 29),Z5547,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3327,Z7165,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,Z7242,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4676,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5618 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6482,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z189,Z3710,Z7515,Z189⟩,⟨Z1118,(R Z4852 u106 106),Z1118,Z1118⟩,⟨(R Z1763 u106 106),(R Z5843 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2588 49),Z6664,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u104 Z383 104),Z4012,Z7641,(R u104 Z383 104)⟩,⟨Z1216,(R (R Z5056 u62 62) u126 126),Z1216,Z1216⟩,⟨Z1969,Z6090,Z1969,Z1969⟩,⟨(R Z2862 u64 64),Z6824,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4362 u62 62) u126 126),Z7757,(R u16 Z571 16)⟩,⟨Z1384,Z5434,Z1384,Z1384⟩,⟨Z2235,Z6278,Z2235,Z2235⟩,⟨(R u60 Z3060 60),Z7016,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,Z7320,(R u1 Z45 1)⟩,⟨Z936,Z4736,Z936,Z936⟩,⟨(R u29 Z1564 29),(R (R Z5670 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u104 Z2469 104),Z6518,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z268,Z3762,Z7549,Z268⟩,⟨Z1140,(R (R Z4892 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1826,Z5960,Z1826,Z1826⟩,⟨(R u20 Z2647 20),Z6704,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z455,Z4070,Z7670,Z455⟩,⟨(R Z1249 u84 84),Z5117,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6142,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u104 Z2880 104),Z6851,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z599,(R Z4442 u106 106),Z7794,Z599⟩,⟨Z1410,Z5469,Z1410,Z1410⟩,⟨Z2253,Z6374,Z2253,Z2253⟩,⟨Z3211,(R Z7106 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,Z7364,(R u1 Z92 1)⟩,⟨(R u20 Z995 20),Z4759,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1639,(R (R Z5715 u62 62) u126 126),Z1639,Z1639⟩,⟨(R u113 Z2515 113),Z6560,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z3830,Z7575,Z292⟩,⟨Z1173,Z4920,Z1173,Z1173⟩,⟨Z1853,Z5996,Z1853,Z1853⟩,⟨Z2757,Z6748,Z2757,Z2757⟩⟩,⟨⟨Z496,Z4134,Z7694,Z496⟩,⟨Z1321,Z5144,Z1321,Z1321⟩,⟨(R u104 Z2076 104),Z6192,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u60 Z2949 60),(R Z6883 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4506 u62 62) u126 126),Z7840,(R u16 Z682 16)⟩,⟨Z1440,(R (R Z5508 u62 62) u126 126),Z1440,Z1440⟩,⟨(R (R Z2292 u106 106) u124 124),Z6406,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3310,Z7132,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7496,(R u65 Z130 65)⟩,⟨(R u20 Z1015 20),Z4816,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5770 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6630,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3884,Z7616,(R u103 Z342 103)⟩,⟨Z1200,Z5015,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6034,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2817,Z6801,Z2817,Z2817⟩⟩,⟨⟨Z542,Z4187,Z7725,Z542⟩,⟨Z1350,Z5178,Z1350,Z1350⟩,⟨Z2189,(R Z6232 u64 64),Z2189,Z2189⟩,⟨Z3025,Z6971,Z3025,Z3025⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R (R Z4584 u62 62) u126 126),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1484 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6444,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,Z7181,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3359,Z7205,(R u1 Z12 1)⟩,⟨(R u16 (R u15 Z787 15) 16),(R (R Z4615 u62 62) u126 126),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1489 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6454,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3649,Z7502,(R u20 Z160 20)⟩,⟨(R u93 Z1077 93),(R Z4831 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,Z5782,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6640,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3978,(R Z7622 u64 64),(R u16 Z355 16)⟩,⟨Z1205,Z5025,Z1205,Z1205⟩,⟨(R Z1945 u40 40),Z6054,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u103 Z2827 103),Z6807,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z559 u79 79),Z4322,Z7735,(R Z559 u79 79)⟩,⟨Z1357,Z5186,Z1357,Z1357⟩,⟨Z2210,Z6248,Z2210,Z2210⟩,⟨Z3044,Z6980,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,Z7259,(R u65 Z32 65)⟩,⟨Z883,Z4691,Z883,Z883⟩,⟨(R u29 Z1508 29),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6492 u64 64),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3725,(R Z7521 u64 64),(R u1 Z195 1)⟩,⟨Z1125,Z4863,Z1125,Z1125⟩,⟨(R Z1791 u39 39),Z5856,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),Z6674,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4032,Z7647,(R u104 Z392 104)⟩,⟨Z1221,Z5093,Z1221,Z1221⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6106,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2868,Z6834,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z577 16),Z4374,(R Z7767 u64 64),(R u16 Z577 16)⟩,⟨Z1392,Z5442,Z1392,Z1392⟩,⟨Z2240,(R Z6292 u64 64),Z2240,Z2240⟩,⟨(R u60 Z3068 60),Z7027,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,Z7334,(R u65 Z66 65)⟩,⟨Z981,(R Z4744 u106 106),Z981,Z981⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5694,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2498 49),Z6534,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z277,Z3774,(R Z7556 u64 64),Z277⟩,⟨Z1146,(R (R Z4903 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1834,Z5974,Z1834,Z1834⟩,⟨(R (R Z2678 u84 84) u124 124),Z6714,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z472,Z4084,Z7676,Z472⟩,⟨Z1254,Z5128,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6156,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u104 Z2885 104),Z6866,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z607,Z4454,Z7824,Z607⟩,⟨(R u20 Z1415 20),Z5476,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 Z2259 60),Z6384,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3242,Z7115,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,Z7383,(R u1 Z103 1)⟩,⟨(R u20 Z1000 20),Z4799,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1650,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1650,Z1650⟩,⟨(R u113 Z2521 113),Z6574,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z297,Z3859,Z7582,Z297⟩,⟨Z1181,(R Z4972 u106 106),Z1181,Z1181⟩,⟨Z1858,Z6010,Z1858,Z1858⟩,⟨Z2779,Z6767,Z2779,Z2779⟩⟩,⟨⟨(R Z507 u106 106),Z4148,Z7700,(R Z507 u106 106)⟩,⟨Z1329,(R (R Z5155 u62 62) u126 126),Z1329,Z1329⟩,⟨(R u109 Z2128 109),Z6208,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6911,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z719 u80 80),Z4536,Z7846,(R Z719 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5527,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2303 45),Z6416,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3315 u124 124),Z7156,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,Z7232,(R u65 Z20 65)⟩,⟨(R u16 Z792 16),(R Z4652 u106 106),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1493 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6466,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z174,Z3656,Z7507,Z174⟩,⟨Z1095,Z4840,Z1095,Z1095⟩,⟨Z1735,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1735,Z1735⟩,⟨Z2574,(R Z6650 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u16 Z361 16),Z3992,Z7630,(R u16 Z361 16)⟩,⟨Z1209,(R Z5037 u106 106),Z1209,Z1209⟩,⟨(R Z1950 u40 40),Z6066,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u103 Z2833 103),Z6815,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z563 u79 79),Z4334,Z7749,(R Z563 u79 79)⟩,⟨Z1368,Z5418,Z1368,Z1368⟩,⟨Z2219,Z6258,Z2219,Z2219⟩,⟨(R Z3048 u124 124),Z6989,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z7284,(R u1 Z37 1)⟩,⟨Z927,(R (R Z4714 u62 62) u126 126),Z927,Z927⟩,⟨(R u93 Z1531 93),Z5646,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6500,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,Z7526,(R u65 Z232 65)⟩,⟨Z1132,(R Z4869 u106 106),Z1132,Z1132⟩,⟨(R u103 Z1809 103),(R (R Z5864 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),Z6682,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,(R (R Z4043 u62 62) u126 126),Z7654,Z406⟩,⟨Z1235,Z5098,Z1235,Z1235⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6122,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2873,Z6841,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z582 16),Z4406,(R Z7781 u64 64),(R u16 Z582 16)⟩,⟨Z1396,Z5455,Z1396,Z1396⟩,⟨Z2244,Z6356,Z2244,Z2244⟩,⟨(R (R u60 Z3075 60) u64 64),Z7083,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7341,(R u65 Z70 65)⟩,⟨(R Z986 u84 84),Z4750,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1590 93),Z5701,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6546,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z285,Z3817,Z7564,Z285⟩,⟨Z1155,Z4911,Z1155,Z1155⟩,⟨(R u104 Z1845 104),Z5982,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2708 113),Z6734,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z480,Z4104,(R Z7681 u64 64),Z480⟩,⟨(R u93 Z1287 93),Z5133,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z2069 104),(R Z6168 u64 64),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u113 Z2921 113),Z6872,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4466,Z7830,(R Z614 u80 80)⟩,⟨(R u20 Z1424 20),(R Z5489 u106 106),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2264,Z6392,Z2264,Z2264⟩,⟨Z3259,Z7123,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,Z7390,(R u65 Z117 65)⟩,⟨(R u20 Z1004 20),(R Z4806 u106 106),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1656 u80 80),(R (R Z5748 u62 62) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2525 49),Z6582,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,Z7588,(R u15 Z308 15)⟩,⟨Z1192,Z4990,Z1192,Z1192⟩,⟨(R u104 Z1862 104),Z6018,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2784 u126 126),Z6774,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z511 u106 106),Z4167,Z7715,(R Z511 u106 106)⟩,⟨Z1336,Z5161,Z1336,Z1336⟩,⟨Z2152,Z6218,Z2152,Z2152⟩,⟨Z2999,Z6949,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R Z4548 u62 62) u126 126),(R Z7852 u64 64),(R u16 (R u15 Z729 15) 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5538,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z6428,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,Z7161,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,Z7238,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4667 u62 62) u106 106) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),Z5612,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z6474,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z182,Z3677,(R Z7511 u64 64),Z182⟩,⟨Z1114,(R (R Z4847 u62 62) u126 126),Z1114,Z1114⟩,⟨(R Z1760 u106 106),(R (R Z5816 u62 62) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2579 49),Z6658,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z370 16),Z4006,Z7637,(R u16 Z370 16)⟩,⟨(R u20 Z1213 20),Z5047,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u104 Z1963 104),Z6080,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2844,Z6820,Z2844,Z2844⟩⟩,⟨⟨Z567,Z4352,Z7754,Z567⟩,⟨Z1381,Z5427,Z1381,Z1381⟩,⟨Z2225,Z6270,Z2225,Z2225⟩,⟨(R u60 Z3054 60),Z6995,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,Z7314,(R u1 Z41 1)⟩,⟨(R Z932 u84 84),(R (R Z4731 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1555 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6512,Z2435,Z2435⟩⟩,⟨⟨Z262,Z3759,Z7536,Z262⟩,⟨Z1137,(R Z4885 u106 106),Z1137,Z1137⟩,⟨Z1820,Z5954,Z1820,Z1820⟩,⟨Z2628,Z6692,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z441 65),Z4062,(R Z7659 u64 64),(R u65 Z441 65)⟩,⟨Z1242,(R Z5108 u106 106),Z1242,Z1242⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6132,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2877,(R Z6847 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z593,Z4422,(R Z7786 u64 64),Z593⟩,⟨Z1407,(R (R Z5462 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u60 Z2250 60),Z6364,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7101,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,Z7348,(R u1 Z89 1)⟩,⟨(R u20 Z992 20),Z4756,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u16 Z1623 16),(R Z5710 u106 106),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),Z6554,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3826,Z7571,Z289⟩,⟨Z1170,Z4916,Z1170,Z1170⟩,⟨(R u104 Z1850 104),Z5990,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2731,Z6742,Z2731,Z2731⟩⟩,⟨⟨Z486,(R (R Z4116 u62 62) u126 126),Z7688,Z486⟩,⟨Z1304,Z5139,Z1304,Z1304⟩,⟨(R u104 Z2073 104),Z6184,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2939 113),(R Z6877 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4486 u106 106),Z7835,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1430 20),(R (R Z5501 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2286,(R Z6400 u64 64),Z2286,Z2286⟩,⟨Z3298,Z7128,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z7492,(R u65 Z127 65)⟩,⟨(R u20 Z1008 20),(R (R Z4811 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5760,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6596,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z332,Z3881,Z7599,Z332⟩,⟨Z1197,Z5007,Z1197,Z1197⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6026 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2789,Z6795,Z2789,Z2789⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4182 u62 62) u126 126),Z7721,(R u15 Z531 15)⟩,⟨Z1347,(R Z5174 u106 106),Z1347,Z1347⟩,⟨Z2159,Z6226,Z2159,Z2159⟩,⟨(R u60 Z3006 60),Z6959,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4567,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 Z1474 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z6436,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3328,(R Z7166 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3422,Z7243,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4679,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5619,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6484,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3716,Z7516,(R Z190 u84 84)⟩,⟨Z1119,Z4854,Z1119,Z1119⟩,⟨Z1765,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6666,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z385,Z4016,(R Z7642 u64 64),Z385⟩,⟨Z1217,Z5088,Z1217,Z1217⟩,⟨Z1975,Z6094,Z1975,Z1975⟩,⟨(R (R Z2864 u40 40) u64 64),Z6826,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4363 u62 62) u126 126),(R Z7758 u64 64),(R u16 Z572 16)⟩,⟨Z1385,(R Z5436 u106 106),Z1385,Z1385⟩,⟨Z2236,Z6284,Z2236,Z2236⟩,⟨(R u60 Z3061 60),Z7017,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z7325,(R u65 Z62 65)⟩,⟨(R u20 Z941 20),Z4738,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5678 u62 62) u126 126),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u104 Z2472 104),Z6520,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z269,Z3763,(R Z7551 u64 64),Z269⟩,⟨Z1142,Z4894,Z1142,Z1142⟩,⟨Z1827,Z5962,Z1827,Z1827⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6706 u64 64),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z459,Z4074,Z7671,Z459⟩,⟨(R Z1250 u84 84),Z5118,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6146,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2881,Z6853,Z2881,Z2881⟩⟩,⟨⟨Z600,(R Z4444 u106 106),Z7818,Z600⟩,⟨Z1411,(R (R Z5471 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u60 Z2254 60),Z6376,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3233 u64 64),Z7107,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3593,(R Z7369 u64 64),(R u1 Z99 1)⟩,⟨(R u20 Z996 20),(R Z4761 u106 106),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1641,(R Z5718 u106 106),Z1641,Z1641⟩,⟨(R u113 Z2516 113),Z6562,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z293,Z3831,Z7576,Z293⟩,⟨Z1175,Z4960,Z1175,Z1175⟩,⟨Z1854,Z6002,Z1854,Z1854⟩,⟨Z2764,Z6753,Z2764,Z2764⟩⟩,⟨⟨Z497,Z4136,Z7695,Z497⟩,⟨Z1322,(R (R Z5146 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u104 Z2082 104),Z6194,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u60 Z2960 60),Z6887,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z696 u13 13),Z4510,(R Z7841 u64 64),(R Z696 u13 13)⟩,⟨Z1442,Z5516,Z1442,Z1442⟩,⟨(R Z2293 u124 124),Z6408,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7138,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3642,Z7498,Z139⟩,⟨Z1042,(R Z4819 u106 106),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6632,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3885,(R Z7617 u64 64),(R u103 Z345 103)⟩,⟨Z1201,Z5016,Z1201,Z1201⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6038,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2820,Z6803,Z2820,Z2820⟩⟩,⟨⟨Z546,Z4188,(R Z7726 u64 64),Z546⟩,⟨Z1353,(R (R Z5181 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2197,Z6238,Z2197,Z2197⟩,⟨Z3037,Z6975,Z3037,Z3037⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4587,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1485 93),Z5577,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z6446 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,Z7183,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3372,Z7208,(R u1 Z15 1)⟩,⟨(R u16 Z788 16),(R (R Z4616 u62 62) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1490 93),Z5589,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6456,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3651,Z7503,(R u20 Z161 20)⟩,⟨(R u93 Z1082 93),Z4833,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1723,(R (R Z5784 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z6642,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z356,Z3979,Z7625,Z356⟩,⟨(R u20 Z1206 20),(R (R Z5027 u62 62) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1946 u40 40),Z6058,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u103 Z2829 103),Z6811,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z560 u79 79),Z4326,Z7736,(R Z560 u79 79)⟩,⟨Z1358,(R (R Z5188 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2212,Z6250,Z2212,Z2212⟩,⟨Z3045,Z6985,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7272,(R u65 Z34 65)⟩,⟨(R u20 Z894 20),(R (R Z4702 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1527 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6494,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,Z7522,(R u65 Z221 65)⟩,⟨Z1127,Z4864,Z1127,Z1127⟩,⟨(R u103 Z1796 103),(R (R Z5858 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),Z6676,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u104 Z395 104),Z4034,Z7649,(R u104 Z395 104)⟩,⟨Z1229,(R Z5095 u106 106),Z1229,Z1229⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6114,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u104 Z2869 104),Z6836,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u16 Z578 16),Z4378,Z7776,(R u16 Z578 16)⟩,⟨Z1393,Z5445,Z1393,Z1393⟩,⟨Z2241,Z6350,Z2241,Z2241⟩,⟨(R u60 Z3072 60),Z7028,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,Z7336,(R u65 Z67 65)⟩,⟨(R Z983 u84 84),Z4746,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6536,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,Z3810,Z7558,Z281⟩,⟨Z1147,Z4906,Z1147,Z1147⟩,⟨Z1838,Z5976,Z1838,Z1838⟩,⟨(R (R Z2679 u84 84) u124 124),Z6725,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z475,(R Z4096 u106 106),(R Z7677 u64 64),Z475⟩,⟨(R u29 Z1255 29),Z5129,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6158,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u104 Z2886 104),(R Z6868 u64 64),(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z611,(R (R Z4462 u62 62) u126 126),Z7825,Z611⟩,⟨(R u60 Z1417 60),Z5477,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2260,Z6386,Z2260,Z2260⟩,⟨Z3244,(R Z7117 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,Z7385,(R u1 Z104 1)⟩,⟨(R u20 Z1001 20),Z4802,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1653 u80 80),(R (R Z5741 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2522,Z6576,Z2522,Z2522⟩⟩,⟨⟨Z298,Z3860,Z7583,Z298⟩,⟨Z1182,(R (R Z4977 u62 62) u126 126),Z1182,Z1182⟩,⟨Z1859,Z6012,Z1859,Z1859⟩,⟨(R Z2781 u126 126),Z6768,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z508 u106 106),Z4151,Z7702,(R Z508 u106 106)⟩,⟨Z1330,(R Z5158 u106 106),Z1330,Z1330⟩,⟨(R Z2133 u106 106),Z6210,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6946,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4538,(R Z7847 u64 64),(R Z720 u80 80)⟩,⟨(R Z1462 u124 124),Z5528,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),Z6422,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7157 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,Z7233,(R u65 Z21 65)⟩,⟨(R u16 Z795 16),(R Z4656 u106 106),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1494 93),Z5603,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z6468,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z176,Z3671,Z7508,Z176⟩,⟨Z1107,(R Z4842 u106 106),Z1107,Z1107⟩,⟨Z1736,(R (R Z5805 u62 62) u126 126),Z1736,Z1736⟩,⟨Z2575,(R Z6652 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u16 Z364 16),Z3994,(R Z7631 u64 64),(R u16 Z364 16)⟩,⟨Z1210,(R (R (R Z5040 u62 62) u106 106) u126 126),Z1210,Z1210⟩,⟨(R u104 Z1951 104),Z6068,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2835,(R Z6817 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R Z564 u79 79),Z4336,Z7751,(R Z564 u79 79)⟩,⟨Z1369,Z5420,Z1369,Z1369⟩,⟨Z2220,Z6260,Z2220,Z2220⟩,⟨(R Z3049 u124 124),(R Z6991 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,Z7285,(R u1 Z38 1)⟩,⟨Z929,(R (R Z4715 u62 62) u126 126),Z929,Z929⟩,⟨(R u93 Z1532 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6506,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z244,Z3737,Z7532,Z244⟩,⟨Z1133,Z4871,Z1133,Z1133⟩,⟨(R u103 Z1810 103),Z5865,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2615 113),Z6684,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4044 u62 62) u126 126),Z7655,(R u1 Z408 1)⟩,⟨Z1236,(R (R Z5100 u62 62) u126 126),Z1236,Z1236⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6124,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u104 Z2874 104),Z6842,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u16 Z583 16),Z4408,Z7782,(R u16 Z583 16)⟩,⟨Z1401,(R Z5457 u106 106),Z1401,Z1401⟩,⟨(R u60 Z2245 60),Z6358,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7094 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R Z7342 u64 64),(R u65 Z71 65)⟩,⟨Z988,Z4753,Z988,Z988⟩,⟨(R u93 Z1592 93),(R (R Z5703 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6548,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z286,Z3818,(R Z7565 u64 64),Z286⟩,⟨Z1158,Z4912,Z1158,Z1158⟩,⟨Z1847,Z5984,Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z6735,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z481,(R (R Z4113 u62 62) u126 126),(R Z7684 u64 64),Z481⟩,⟨(R u93 Z1292 93),(R (R Z5136 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2070 104),Z6170,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u113 Z2928 113),(R Z6873 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4468,(R Z7831 u64 64),(R Z616 u80 80)⟩,⟨(R u60 Z1426 60),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2273,Z6394,Z2273,Z2273⟩,⟨Z3260,Z7125,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R Z7391 u64 64),(R u65 Z118 65)⟩,⟨(R u20 Z1005 20),Z4807,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1657 u80 80),(R (R Z5752 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2527 49),Z6584,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3868,Z7590,(R Z323 u39 39)⟩,⟨Z1193,Z4997,Z1193,Z1193⟩,⟨(R u104 Z1863 104),Z6020,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2785 u126 126),(R Z6778 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z512,Z4170,Z7716,Z512⟩,⟨Z1341,(R (R Z5163 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2156,Z6220,Z2156,Z2156⟩,⟨(R u60 Z3000 60),Z6952,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u15 Z741 15),Z4550,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u29 Z1469 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6430,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,(R Z7162 u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,Z7239,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4668 u62 62) u106 106) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1498 93),Z5613,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6476,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z185,Z3707,Z7512,Z185⟩,⟨Z1116,Z4848,Z1116,Z1116⟩,⟨Z1761,(R Z5838 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2586 49),Z6660,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z376 u40 40),Z4007,Z7638,(R Z376 u40 40)⟩,⟨(R u20 Z1214 20),(R (R Z5049 u62 62) u126 126),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u104 Z1965 104),Z6082,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2847,Z6822,Z2847,Z2847⟩⟩,⟨⟨Z569,Z4354,Z7755,Z569⟩,⟨Z1382,(R (R Z5429 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2230,Z6272,Z2230,Z2230⟩,⟨(R u60 Z3055 60),Z7002,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3508,Z7315,(R u1 Z42 1)⟩,⟨(R Z933 u84 84),(R (R Z4732 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5667,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6514,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z263,Z3760,Z7546,Z263⟩,⟨Z1138,(R (R (R Z4887 u62 62) u106 106) u126 126),Z1138,Z1138⟩,⟨Z1821,Z5956,Z1821,Z1821⟩,⟨(R u60 Z2645 60),Z6694,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4066,Z7667,(R u65 Z446 65)⟩,⟨Z1243,Z5110,Z1243,Z1243⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6134,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u104 Z2878 104),Z6849,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z594,Z4426,Z7789,Z594⟩,⟨Z1408,Z5464,Z1408,Z1408⟩,⟨Z2251,Z6366,Z2251,Z2251⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7102,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3579,Z7351,(R u1 Z90 1)⟩,⟨(R u20 Z993 20),Z4757,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1628 u64 64),Z5711,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),Z6556,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z290,Z3827,Z7572,Z290⟩,⟨Z1171,Z4917,Z1171,Z1171⟩,⟨(R u104 Z1851 104),Z5992,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2734,Z6743,Z2734,Z2734⟩⟩,⟨⟨Z488,Z4118,Z7690,Z488⟩,⟨Z1307,(R Z5141 u106 106),Z1307,Z1307⟩,⟨(R u104 Z2074 104),Z6186,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2942,Z6881,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4490,(R Z7836 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5502,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6402,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3299,Z7130,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z7494,(R u65 Z128 65)⟩,⟨(R u20 Z1009 20),Z4812,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5768 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6598 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3882,Z7612,(R u103 Z333 103)⟩,⟨Z1198,(R (R Z5010 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u109 Z1905 109),(R Z6028 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,Z6799,Z2796,Z2796⟩⟩,⟨⟨Z536,(R (R Z4183 u62 62) u126 126),(R Z7722 u64 64),Z536⟩,⟨Z1348,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1348,Z1348⟩,⟨Z2160,Z6228,Z2160,Z2160⟩,⟨(R u60 Z3009 60),Z6965,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4574,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1477 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6438,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,(R Z7169 u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3427,(R Z7247 u64 64),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4687 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),Z5620,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6486,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3718,Z7517,(R Z191 u84 84)⟩,⟨Z1121,Z4855,Z1121,Z1121⟩,⟨(R Z1787 u39 39),(R (R (R Z5848 u62 62) u106 106) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2591 49),Z6668,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4023 u106 106),Z7643,(R u104 Z386 104)⟩,⟨(R u20 Z1218 20),Z5089,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z6098 u64 64),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6828 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4364 u62 62) u126 126),Z7760,Z573⟩,⟨Z1388,Z5437,Z1388,Z1388⟩,⟨Z2237,Z6286,Z2237,Z2237⟩,⟨(R u60 Z3062 60),Z7019,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,Z7326,(R u65 Z63 65)⟩,⟨Z962,Z4740,Z962,Z962⟩,⟨(R u29 Z1566 29),Z5679,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u104 Z2475 104),Z6524,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z270,Z3765,Z7552,Z270⟩,⟨Z1143,(R (R Z4896 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1828,Z5964,Z1828,Z1828⟩,⟨(R Z2675 u124 124),(R Z6708 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z462,Z4078,(R Z7672 u64 64),Z462⟩,⟨Z1251,(R Z5120 u106 106),Z1251,Z1251⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6148,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u104 Z2882 104),(R Z6855 u64 64),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z601,Z4447,Z7820,Z601⟩,⟨Z1412,Z5472,Z1412,Z1412⟩,⟨(R u60 Z2256 60),Z6378,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3234 u64 64),Z7111,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3594,Z7377,(R u1 Z100 1)⟩,⟨(R u20 Z997 20),Z4763,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1643,Z5720,Z1643,Z1643⟩,⟨(R u113 Z2517 113),Z6564,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z294,Z3854,(R Z7577 u64 64),Z294⟩,⟨Z1178,Z4961,Z1178,Z1178⟩,⟨(R u104 Z1855 104),Z6004,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2770,Z6757,Z2770,Z2770⟩⟩,⟨⟨Z499,Z4138,(R Z7696 u64 64),Z499⟩,⟨Z1323,Z5151,Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z6198,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2962 60),Z6895,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z714,Z4516,(R Z7842 u64 64),Z714⟩,⟨Z1445,(R (R Z5519 u62 62) u126 126),Z1445,Z1445⟩,⟨(R (R Z2294 u106 106) u124 124),Z6410,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7139,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z7499,Z141⟩,⟨(R u29 Z1044 29),Z4821,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5777 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6634,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3886,Z7618,(R Z347 u79 79)⟩,⟨(R u20 Z1202 20),Z5017,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨(R u103 Z2821 103),Z6804,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z547,Z4314,Z7730,Z547⟩,⟨Z1354,Z5182,Z1354,Z1354⟩,⟨Z2198,Z6242,Z2198,Z2198⟩,⟨Z3038,Z6976,Z3038,Z3038⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z4593 u106 106),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1486 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),(R Z6448 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R Z7187 u64 64),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7209,(R u1 Z18 1)⟩,⟨(R u16 Z790 16),Z4619,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1491 93),Z5592,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6458,Z2329,Z2329⟩⟩,⟨⟨Z163,Z3653,Z7505,Z163⟩,⟨(R u93 Z1083 93),(R (R Z4836 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1733,Z5785,Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z6644,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3980,(R Z7626 u64 64),(R u16 Z358 16)⟩,⟨(R u20 Z1207 20),Z5028,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z1947 u40 40),Z6060,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u103 Z2830 103),Z6812,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z561 u79 79),Z4332,(R Z7740 u64 64),(R Z561 u79 79)⟩,⟨Z1359,Z5189,Z1359,Z1359⟩,⟨Z2217,Z6254,Z2217,Z2217⟩,⟨(R Z3046 u124 124),Z6986,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7273,Z35⟩,⟨Z908,(R (R Z4703 u62 62) u126 126),Z908,Z908⟩,⟨(R u93 Z1528 93),Z5643,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6496,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,Z7524,(R u65 Z226 65)⟩,⟨Z1128,(R (R Z4866 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1800,Z5859,Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6678,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u104 Z398 104),Z4036,(R Z7651 u64 64),(R u104 Z398 104)⟩,⟨Z1230,Z5096,Z1230,Z1230⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6118,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2871,(R Z6838 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z580,(R Z4396 u106 106),Z7777,Z580⟩,⟨Z1394,Z5449,Z1394,Z1394⟩,⟨Z2242,Z6352,Z2242,Z2242⟩,⟨(R (R u60 Z3073 60) u64 64),Z7029,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z7337,(R u65 Z68 65)⟩,⟨(R Z984 u84 84),Z4747,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1581 93),Z5698,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6542,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z282,Z3813,Z7559,Z282⟩,⟨Z1148,Z4907,Z1148,Z1148⟩,⟨(R Z1839 u40 40),Z5978,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6726,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z476,Z4099,Z7679,Z476⟩,⟨(R u93 Z1281 93),(R Z5131 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2067 104),Z6164,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2893,Z6869,Z2893,Z2893⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4463 u62 62) u126 126),(R Z7826 u64 64),(R Z612 u80 80)⟩,⟨(R u20 Z1418 20),(R (R Z5479 u62 62) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2261 60),Z6388,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3245,Z7121,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,Z7386,(R u65 Z115 65)⟩,⟨(R u20 Z1002 20),Z4803,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1654,Z5743,Z1654,Z1654⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z299,Z3861,Z7586,Z299⟩,⟨Z1186,Z4986,Z1186,Z1186⟩,⟨Z1860,Z6014,Z1860,Z1860⟩,⟨(R Z2782 u126 126),Z6772,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4164 u106 106),(R Z7704 u64 64),(R Z509 u106 106)⟩,⟨Z1333,Z5159,Z1333,Z1333⟩,⟨Z2150,Z6212,Z2150,Z2150⟩,⟨(R (R Z2997 u106 106) u126 126),Z6947,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4546 u62 62) u126 126),(R Z7848 u64 64),(R Z721 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5530 u62 62) u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6424,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3317,Z7158,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,Z7235,(R u65 Z22 65)⟩,⟨(R u16 Z796 16),(R Z4658 u106 106),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1495 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z6470,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z178,Z3672,Z7509,Z178⟩,⟨Z1108,Z4843,Z1108,Z1108⟩,⟨Z1737,(R (R Z5809 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z6654,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z365,Z3996,(R Z7632 u64 64),Z365⟩,⟨Z1211,Z5042,Z1211,Z1211⟩,⟨(R u104 Z1954 104),Z6074,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2840,Z6818,Z2840,Z2840⟩⟩,⟨⟨Z565,Z4345,Z7752,Z565⟩,⟨Z1370,Z5422,Z1370,Z1370⟩,⟨Z2223,Z6266,Z2223,Z2223⟩,⟨(R Z3050 u124 124),Z6992,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R Z7286 u64 64),(R u1 Z39 1)⟩,⟨(R Z930 u84 84),(R (R Z4716 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1534 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),Z6508,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z247,Z3756,Z7533,Z247⟩,⟨Z1134,(R (R Z4874 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1815,(R (R Z5868 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R Z6688 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4048,Z7657,(R u65 Z434 65)⟩,⟨Z1237,Z5101,Z1237,Z1237⟩,⟨(R u103 Z2022 103),Z6126,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2875,Z6843,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4414 u62 62) u126 126),Z7784,(R u16 Z584 16)⟩,⟨Z1404,Z5459,Z1404,Z1404⟩,⟨Z2247,Z6360,Z2247,Z2247⟩,⟨(R (R u60 Z3078 60) u64 64),Z7095,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3575,Z7346,Z87⟩,⟨(R u20 Z990 20),Z4754,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1594 93),Z5704,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6550,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z287,Z3820,(R Z7566 u64 64),Z287⟩,⟨Z1167,(R Z4914 u106 106),Z1167,Z1167⟩,⟨Z1848,Z5986,Z1848,Z1848⟩,⟨(R u113 Z2714 113),Z6736,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z483,(R (R Z4114 u62 62) u126 126),(R Z7686 u64 64),Z483⟩,⟨(R u93 Z1293 93),Z5137,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2071 104),Z6178,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u113 Z2933 113),Z6875,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4470,(R Z7832 u64 64),(R Z617 u80 80)⟩,⟨(R u20 Z1427 20),(R (R Z5497 u62 62) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2275,Z6396,Z2275,Z2275⟩,⟨Z3261,Z7126,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,Z7489,(R u65 Z125 65)⟩,⟨(R u20 Z1006 20),Z4808,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1658 u80 80),Z5756,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2528 49),Z6588,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z329,Z3875,Z7591,Z329⟩,⟨Z1195,(R (R Z5000 u62 62) u126 126),Z1195,Z1195⟩,⟨Z1864,Z6022,Z1864,Z1864⟩,⟨(R Z2786 u126 126),Z6793,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u15 Z518 15),Z4172,Z7718,(R u15 Z518 15)⟩,⟨Z1344,Z5164,Z1344,Z1344⟩,⟨Z2157,Z6222,Z2157,Z2157⟩,⟨(R u60 Z3004 60),Z6953,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4552,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1470 29),Z5546,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z6432,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,Z7164,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,Z7241,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4672 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1499 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6478,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3708,Z7513,(R Z188 u84 84)⟩,⟨Z1117,Z4850,Z1117,Z1117⟩,⟨(R Z1762 u106 106),(R (R (R Z5841 u62 62) u106 106) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2587 49),Z6662,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z380,Z4008,Z7640,Z380⟩,⟨Z1215,(R (R Z5052 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u104 Z1966 104),Z6086,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2853,Z6823,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z570 16),Z4356,Z7756,(R u16 Z570 16)⟩,⟨Z1383,Z5431,Z1383,Z1383⟩,⟨Z2231,Z6274,Z2231,Z2231⟩,⟨(R u60 Z3056 60),Z7003,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z7318,(R u1 Z44 1)⟩,⟨Z934,Z4733,Z934,Z934⟩,⟨(R u29 Z1557 29),Z5668,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u104 Z2466 104),Z6516,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z267,Z3761,Z7547,Z267⟩,⟨Z1139,(R Z4888 u106 106),Z1139,Z1139⟩,⟨Z1822,Z5958,Z1822,Z1822⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6696,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4068,Z7668,(R u65 Z447 65)⟩,⟨Z1247,(R (R Z5113 u62 62) u126 126),Z1247,Z1247⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6136,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2879,Z6850,Z2879,Z2879⟩⟩,⟨⟨Z595,Z4430,(R Z7790 u64 64),Z595⟩,⟨Z1409,Z5468,Z1409,Z1409⟩,⟨(R u60 Z2252 60),Z6368,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7104,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R Z7361 u64 64),(R u1 Z91 1)⟩,⟨(R u20 Z994 20),Z4758,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1637,Z5712,Z1637,Z1637⟩,⟨(R u113 Z2514 113),Z6558,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z291,Z3829,Z7573,Z291⟩,⟨Z1172,(R (R Z4919 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1852,Z5994,Z1852,Z1852⟩,⟨Z2750,Z6745,Z2750,Z2750⟩⟩,⟨⟨Z491,Z4132,Z7691,Z491⟩,⟨Z1309,Z5143,Z1309,Z1309⟩,⟨(R u104 Z2075 104),Z6190,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2946,(R Z6882 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z671,Z4494,(R Z7839 u64 64),Z671⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5504 u62 62) u126 126),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6404,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3300,Z7131,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,Z7495,(R u65 Z129 65)⟩,⟨(R u20 Z1014 20),Z4815,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5769 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6600 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3883,Z7615,(R u103 Z336 103)⟩,⟨Z1199,(R Z5014 u106 106),Z1199,Z1199⟩,⟨(R u109 Z1906 109),Z6030,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2810 u39 39),Z6800,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z541,(R (R Z4184 u62 62) u126 126),Z7724,Z541⟩,⟨Z1349,(R Z5177 u106 106),Z1349,Z1349⟩,⟨Z2162,(R Z6230 u64 64),Z2162,Z2162⟩,⟨Z3018,Z6966,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R (R Z4583 u62 62) u126 126),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2320 109),Z6440,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,Z7177,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3456,Z7250,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4688 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6488,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3719,Z7519,(R Z192 u84 84)⟩,⟨Z1122,(R (R Z4857 u62 62) u126 126),Z1122,Z1122⟩,⟨(R Z1788 u39 39),(R (R (R Z5852 u62 62) u106 106) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6670 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u104 Z389 104),(R Z4024 u106 106),Z7645,(R u104 Z389 104)⟩,⟨(R u20 Z1219 20),Z5090,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z6100 u64 64),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6832,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z574,Z4366,Z7761,Z574⟩,⟨Z1390,Z5438,Z1390,Z1390⟩,⟨Z2238,Z6288,Z2238,Z2238⟩,⟨(R u60 Z3066 60),Z7023,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,Z7330,(R u65 Z64 65)⟩,⟨Z979,Z4741,Z979,Z979⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u104 Z2478 104),Z6528,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z275,Z3767,Z7554,Z275⟩,⟨Z1144,(R (R Z4899 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1832,Z5966,Z1832,Z1832⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6712 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z465,Z4079,Z7673,Z465⟩,⟨(R Z1252 u84 84),Z5122,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6150,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u104 Z2883 104),Z6863,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z605,Z4448,Z7821,Z605⟩,⟨Z1413,(R Z5474 u106 106),Z1413,Z1413⟩,⟨Z2257,Z6380,Z2257,Z2257⟩,⟨(R Z3235 u64 64),Z7112,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,Z7381,(R u1 Z101 1)⟩,⟨(R u20 Z998 20),Z4764,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1645,(R (R Z5723 u62 62) u126 126),Z1645,Z1645⟩,⟨(R u113 Z2518 113),(R Z6566 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z295,Z3856,Z7579,Z295⟩,⟨Z1179,(R (R Z4964 u62 62) u126 126),Z1179,Z1179⟩,⟨(R u104 Z1856 104),Z6006,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2773,Z6759,Z2773,Z2773⟩⟩,⟨⟨Z502,Z4142,Z7698,Z502⟩,⟨Z1327,Z5152,Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6200,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6896,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z715,(R Z4528 u106 106),Z7844,Z715⟩,⟨Z1451,Z5522,Z1451,Z1451⟩,⟨(R u45 Z2298 45),Z6412,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7152,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3645,(R Z7500 u64 64),(R u20 Z158 20)⟩,⟨(R u93 Z1070 93),Z4822,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5779,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6636,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z353,Z3974,Z7620,Z353⟩,⟨Z1203,(R (R Z5019 u62 62) u126 126),Z1203,Z1203⟩,⟨Z1934,Z6050,Z1934,Z1934⟩,⟨Z2822,(R Z6805 u64 64),Z2822,Z2822⟩⟩,⟨⟨Z548,Z4316,(R Z7731 u64 64),Z548⟩,⟨Z1355,Z5183,Z1355,Z1355⟩,⟨Z2199,Z6244,Z2199,Z2199⟩,⟨Z3042,Z6977,Z3042,Z3042⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z4596 u106 106),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1487 93),Z5580,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6450,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,Z7202,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35096 ok35096)
