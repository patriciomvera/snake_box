import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s34712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 57349) (lf 57349)) (node (lf 15369281669) (lf 1008911876090257472) (lf 15369281669) (lf 15369281669)) (node (lf 1663171) (lf 7822338327135587500096) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 127557308735592) (lf 843843) (lf 843843))) (node (node (lf 10268778631) (lf 3162439) (lf 10268778631) (lf 10268778631)) (node (lf 1062952877763625100) (lf 7084369463003828371480) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5167996939) (lf 138002669076492) (lf 5167996939) (lf 5167996939)) (node (lf 1621357445551800420) (lf 101164465455116) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1220629) (lf 3539315) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 123155772080156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102158438002440724053245970) (lf 1130531059885998102) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084202545) (lf 828744798566744086) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10330428896601853558792) (lf 864777994370547742) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564843) (lf 8265105209906579554348) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1130534359494672422) (lf 761939) (lf 761939)) (node (lf 17249001657) (lf 135255500439656) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 963882483530252364) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311429) (lf 131955086458956) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 1130537662727225452) (lf 1990851) (lf 1990851))) (node (node (lf 3020136461) (lf 3539277) (lf 3020136461) (lf 3020136461)) (node (lf 1071961176664260774) (lf 123155503644696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 1130494775464869902) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 90169483231246) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 3473791) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107859607) (lf 7527091324072197799966) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 16845930564) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303419347153) (lf 140748495257636) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1286299) (lf 864785697394393132) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 8855301942174068244526) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 130852286480432) (lf 1728715) (lf 1728715)) (node (lf 8657952863) (lf 1153012772662280230) (lf 8657952863) (lf 8657952863)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 13221568645) (lf 13221568645)) (node (lf 127555698213000) (lf 15033720928) (lf 127555698213000) (lf 127555698213000)) (node (lf 13490512007) (lf 1130494775062216712) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 101164197019656) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691421747) (lf 7084333436405832597532) (lf 3691421747) (lf 3691421747)) (node (lf 14027415751) (lf 1130534357884059662) (lf 14027415751) (lf 14027415751)) (node (lf 130307900154029) (lf 107762072190996) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650343447) (lf 1080947480969371672) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107974297) (lf 6641611587432091074604) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104422856248672326) (lf 16510050422) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007157) (lf 17180917808) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 918829992434565166) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 7527136372163099492404) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1130537659237564472) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 1153049056546455600) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 6715389545532692463640) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 1153006725885853704) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 936849886690082824) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739465) (lf 3342697) (lf 1006739465) (lf 1006739465)) (node (lf 64324987412517) (lf 7527136358968959959068) (lf 64324987412517) (lf 64324987412517)) (node (lf 999913480043151502) (lf 1130512368053829652) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7449960495) (lf 9445624759837960749076) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782145171) (lf 900827138327379996) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526425) (lf 7822239236948668891180) (lf 12953526425) (lf 12953526425)) (node (lf 1761493) (lf 1130537657895387172) (lf 1761493) (lf 1761493)) (node (lf 7986896983) (lf 13960265798) (lf 7986896983) (lf 7986896983))) (node (node (lf 1351843) (lf 12080930868) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705568816) (lf 7379562420672666271798) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 193520556818524) (lf 1153029267149291588) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326217) (lf 1062963874422947908) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 12885450816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 117660629778496) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 130855843618926) (lf 1892581) (lf 1892581))) (node (node (lf 900803497552822404) (lf 3342663) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060967) (lf 7822284261949826400280) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 1130534357749841932) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551784008) (lf 127552744914956) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 46731190542357) (lf 3342709) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 7084324430306089467934) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 11007123492) (lf 16309215443) (lf 16309215443)) (node (lf 70926084153393) (lf 9445561710542689075222) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1261038683667202056) (lf 954870333990141982) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1466523) (lf 131952938975276) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 101165472088112) (lf 680011) (lf 680011)) (node (lf 2105589) (lf 140753327095916) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 15637733541) (lf 13690830915) (lf 15637733541) (lf 15637733541)) (node (lf 8412670170696942895236) (lf 123159664394326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1130538762775740532) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3424597) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 6715326497336932417564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960662733) (lf 1130504671069667342) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 13959806990) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 702645109250031640) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 8855301933377975222302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 1704091) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587536) (lf 134151559610406) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1286173) (lf 918841537910636588) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 112161863598126) (lf 12953559197) (lf 12953559197)) (node (lf 1663131) (lf 135250333057072) (lf 1663131) (lf 1663131)) (node (lf 1720445433782452286) (lf 1062950674377408560) (lf 1720445433782452286) (lf 1720445433782452286)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 11074183301) (lf 11074183301)) (node (lf 7181033515) (lf 16107724912) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 1130511267736879112) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 127552476479496) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497671) (lf 3473761) (lf 2080497671) (lf 2080497671)) (node (lf 12282405043) (lf 7895990175650529263644) (lf 12282405043) (lf 12282405043)) (node (lf 16040730823) (lf 9932333076) (lf 16040730823) (lf 16040730823)) (node (lf 130307497500845) (lf 134150351650836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836371475) (lf 13087473688) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526455) (lf 8264925065921484406828) (lf 12953526455) (lf 12953526455)) (node (lf 14430134471) (lf 90170355744804) (lf 14430134471) (lf 14430134471)) (node (lf 1675403390463279156) (lf 127555697705016) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10551960982613777399822) (lf 963877534318641198) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 7822320306140008218676) (lf 12953575599) (lf 12953575599)) (node (lf 794719) (lf 114362363895876) (lf 794719) (lf 794719)) (node (lf 3227907) (lf 7305793459875714990136) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 8264916047727113371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 10403020812) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 936857583271591944) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225005487863463944) (lf 3244397) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 64325255864341) (lf 7822320292945868685340) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978770662473870) (lf 1130538756333289492) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192090799) (lf 90170020102166) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145159) (lf 1080949679992627228) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 7822284272944942678060) (lf 499755) (lf 499755)) (node (lf 1761481) (lf 1130504672680280102) (lf 1761481) (lf 1761481)) (node (lf 7986667575) (lf 134153707094086) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 864791188510081078) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 105565330604086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 193522637217884) (lf 1044943975603830854) (lf 193522637217884) (lf 193522637217884)) (node (lf 3375377) (lf 1044949476047650886) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 954873085252239432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55530505150469) (lf 116561655005256) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876131) (lf 135253890130038) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3539273) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 8855337958876459368472) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 42336231399437) (lf 1153006726154289164) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145189) (lf 135249326424076) (lf 16175145189) (lf 16175145189))) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424767508519) (lf 94568603549726) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 393243) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 11006246948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416393367) (lf 10940039198) (lf 12416393367) (lf 12416393367)) (node (lf 2056347) (lf 8855247898978539700270) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 108862053597232) (lf 1810643) (lf 1810643)) (node (lf 2105577) (lf 140753863966836) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 14227767363) (lf 12416491657) (lf 12416491657)) (node (lf 47833655336967) (lf 698134917183275016) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693637) (lf 78074452492296) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3408215) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477615) (lf 6420241642551826022428) (lf 4362477615) (lf 4362477615)) (node (lf 121509793800333) (lf 1130512367651176462) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722712141) (lf 140747018862606) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7822122132367603810436) (lf 810731500307120152) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 7822338308443889827870) (lf 1515577) (lf 1515577)) (node (lf 14295802005) (lf 16846225512) (lf 14295802005) (lf 14295802005)) (node (lf 1990771) (lf 13153894448) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606860) (lf 11543273516) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 123156980039726) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1130511270958104632) (lf 6510321741) (lf 6510321741)) (node (lf 8657969217) (lf 1153022668266995760) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 7379400274593406222360) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 138002669043720) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 140746616209416) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 3162467) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 7527082315773431414812) (lf 16308953267) (lf 16308953267)) (node (lf 16040730767) (lf 1130493676355878932) (lf 16040730767) (lf 16040730767)) (node (lf 1080994218401956012) (lf 1098959680723877908) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 87421443301523) (lf 878296495806578716) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526453) (lf 7527082324569524437036) (lf 12953526453) (lf 12953526453)) (node (lf 14967038103) (lf 1130511269615927332) (lf 14967038103) (lf 14967038103)) (node (lf 1675403389523623988) (lf 140749837434936) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 999903581552459926) (lf 11678277678) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 8265060178308352278580) (lf 12819226783) (lf 12819226783)) (node (lf 778271) (lf 1062957274601717828) (lf 778271) (lf 778271)) (node (lf 3391749) (lf 936857586492817464) (lf 3391749) (lf 3391749)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 7822203197156533583896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490495625) (lf 85221546786828) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 1153035862943989768) (lf 16040911047) (lf 16040911047))) (node (node (lf 149536802701320) (lf 3244399) (lf 149536802701320) (lf 149536802701320)) (node (lf 101716973625493) (lf 8265060165114212745244) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 1130494776001740822) (lf 15101206729) (lf 15101206729)) (node (lf 16040943791) (lf 107762206408726) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026202252887867526) (lf 774708756708950046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 7527172396562072010796) (lf 417835) (lf 417835)) (node (lf 15101239449) (lf 1130512369261789222) (lf 15101239449) (lf 15101239449)) (node (lf 16577781975) (lf 15839395948) (lf 16577781975) (lf 16577781975))) (node (node (lf 10773348927599370608674) (lf 954863182198366262) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441906360) (lf 112162400469046) (lf 140750441906360) (lf 140750441906360)) (node (lf 17248821469) (lf 1071965573368102982) (lf 17248821469) (lf 17248821469)) (node (lf 3490065) (lf 1153035867104739398) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335435) (lf 3408159) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 13423108168) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 8265096220299510841420) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1130534363923857512) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3342667) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 8855392002071987912728) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124496039062568972) (lf 10403037198) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974505) (lf 1062926485121531916) (lf 1974505) (lf 1974505))) (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 7527082316872943042590) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 12349300792) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192074449) (lf 129753378816036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 237595) (lf 878297596391964716) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 8264961095818015064110) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 127553751547952) (lf 1827027) (lf 1827027)) (node (lf 1153056760913526968) (lf 1153011673150652452) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 78582687194285503361908741) (lf 3195179) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 101166211170440) (lf 14362632278) (lf 101166211170440) (lf 101166211170440)) (node (lf 98531217821732469624815622) (lf 16845438984) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 936831194992132104) (lf 6778560549) (lf 6778560549))) (node (node (lf 918820095354028164) (lf 3359067) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62126769446957) (lf 7527046286976412385308) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707800064226900869260) (lf 1130531059349127182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429734148749317144620) (lf 82473304375316) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1237015) (lf 900803493190197272) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 8265105202209998159902) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002017000365523092) (lf 16846274670) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 15838576688) (lf 16443662547) (lf 16443662547))) (node (node (lf 990878240020267148) (lf 864786796906020910) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 532543) (lf 8264961099116549947444) (lf 532543) (lf 532543)) (node (lf 6241755165) (lf 138002669436984) (lf 6241755165) (lf 6241755165)) (node (lf 17248952513) (lf 1153029265336860720) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617368583) (lf 3211577) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 8264852997332330070040) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 1071941932593037320) (lf 13490512069) (lf 13490512069)) (node (lf 7047274535) (lf 1062924286098276360) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480967) (lf 3178857) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579237) (lf 98966515908636) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966907023) (lf 1130504671472320532) (lf 14966907023) (lf 14966907023)) (node (lf 7584211051) (lf 936856484565254164) (lf 7584211051) (lf 7584211051))) (node (node (lf 118208171548823) (lf 819740898585133084) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515701) (lf 98967589650476) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 1130531060825522212) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 130855037943876) (lf 16443547829) (lf 16443547829))) (node (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 116560312827956) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 1098986071620747332) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 936857587298123844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1677795335) (lf 3195205) (lf 1677795335) (lf 1677795335)) (node (lf 1062952877763674276) (lf 7379508360984463310872) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012041) (lf 882790748511567884) (lf 15638012041) (lf 15638012041)) (node (lf 15503777959) (lf 936831195260567564) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3375473) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 8265096193911231774748) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 1130511268676403222) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 134150485868566) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745439023113) (lf 810734798842003486) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 1843353) (lf 1130531060959739942) (lf 1843353) (lf 1843353)) (node (lf 16577896681) (lf 17181573248) (lf 16577896681) (lf 16577896681))) (node (node (lf 11611185285) (lf 12214362166) (lf 11611185285) (lf 11611185285)) (node (lf 614467) (lf 123157516910646) (lf 614467) (lf 614467)) (node (lf 942181) (lf 1130538759688732742) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 1153049061915361384) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1080969474624847936) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 8855355995265201438784) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 138004280246376) (lf 942187) (lf 942187))) (node (node (lf 13490004103) (lf 3211591) (lf 13490004103) (lf 13490004103)) (node (lf 1433647) (lf 8264961083723387158552) (lf 1433647) (lf 1433647)) (node (lf 12175328511995280900106) (lf 1044920335097200652) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13282160193960349040712) (lf 107761535320076) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 15944596496403) (lf 3178869) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857884217955877012) (lf 131951865233436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 1130534358420930582) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186217) (lf 114359276011542) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1261021641035644936) (lf 900827138461597726) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564827) (lf 117659287601196) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 1130537658029604902) (lf 761931) (lf 761931)) (node (lf 2023657) (lf 140753058660456) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1080976068271767619) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 117661971955796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 1153059509154873452) (lf 1990819) (lf 1990819))) (node (node (lf 5167620109) (lf 3195219) (lf 5167620109) (lf 5167620109)) (node (lf 1071952929991475342) (lf 131951596797976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510062301381) (lf 85221681004558) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960523) (lf 91268994875406) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516071190661) (lf 3506559) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 8264961087021922041886) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916741) (lf 13288128539) (lf 14295916741) (lf 14295916741)) (node (lf 141303419314385) (lf 11140464678) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1302683) (lf 878307491996762156) (lf 1302683) (lf 1302683)) (node (lf 11658630518499183001628) (lf 105564793733166) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 2056403) (lf 138004682096688) (lf 2056403) (lf 2056403)) (node (lf 1720445434319454302) (lf 1071971071664439334) (lf 1720445434319454302) (lf 1720445434319454302)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 10000375941) (lf 10000375941)) (node (lf 127555698196616) (lf 15033172035) (lf 127555698196616) (lf 127555698196616)) (node (lf 15503909063) (lf 85221278351368) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 107761266884616) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 3557187603) (lf 7379481341585722294300) (lf 3557187603) (lf 3557187603)) (node (lf 16040730827) (lf 1130537656418992142) (lf 16040730827) (lf 16040730827)) (node (lf 132507057823949) (lf 108861583835156) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836387863) (lf 1080971123154092056) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639157) (lf 7084333445201925619756) (lf 12416639157) (lf 12416639157)) (node (lf 12617996332616565440534) (lf 16846340214) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 64329148440629) (lf 107764488110136) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10551816850382935736334) (lf 918841538044854318) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516143) (lf 7822284277342989189172) (lf 516143) (lf 516143)) (node (lf 14832738461) (lf 1130538758749208632) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 1099008059235991600) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 7084324427007554584600) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 698136016963354636) (lf 15638012103) (lf 15638012103)) (node (lf 7986798631) (lf 8560117987306438590472) (lf 7986798631) (lf 7986798631))) (node (node (lf 3288457229) (lf 3359083) (lf 3288457229) (lf 3288457229)) (node (lf 33538930286629) (lf 7822284264148849655836) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071971074081079438) (lf 114359612375060) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7449927727) (lf 1044949472692207636) (lf 7449927727) (lf 7449927727))) (node (node (lf 100615985488007) (lf 918820090991370268) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515673) (lf 8264961094718503436332) (lf 1515673) (lf 1515673)) (node (lf 14430150809) (lf 1153011674963247140) (lf 14430150809) (lf 14430150809)) (node (lf 7986896951) (lf 127556637229126) (lf 7986896951) (lf 7986896951))) (node (node (lf 1368227) (lf 12080144436) (lf 1368227) (lf 1368227)) (node (lf 11806492703664571351088) (lf 7527136373262611120182) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1585337444088922204) (lf 1153059506470518852) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3358987) (lf 1098992671441977412) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (node (lf 46734143692805) (lf 123158187999296) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925349) (lf 138004682899566) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3375433) (lf 1138699) (lf 1138699)) (node (lf 61026184060943) (lf 8855301930079440338968) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925323) (lf 1098963530625744908) (lf 1925323) (lf 1925323)) (node (lf 16175145191) (lf 129751768203276) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801155093) (lf 3211639) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796951) (lf 7527046288075924013086) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 16845668388) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323242032) (lf 936856484699471894) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 84122774184073) (lf 963877533244899358) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 6715425586424339398702) (lf 2056371) (lf 2056371)) (node (lf 679963) (lf 138001057775664) (lf 679963) (lf 679963)) (node (lf 17248985273) (lf 135255903092846) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (node (lf 12416508041) (lf 13691805772) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172895966150788) (lf 131955757547606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 1153059509825962102) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3473749) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416622125) (lf 7084261378811794538524) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301325) (lf 882790748645785614) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 130851414065166) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136348821) (lf 774708756306296856) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 105563719991326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443482325) (lf 2056400) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011731837136) (lf 135251071254566) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10478020865789331144716) (lf 1080958479508570156) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058221) (lf 116559910174766) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 138005219033136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1720439936224313406) (lf 1071957873766367280) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 6346382606463792283672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 891797947497889800) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 130851011411976) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239495) (lf 3490145) (lf 3154239495) (lf 3154239495)) (node (lf 12148170899) (lf 95667980976156) (lf 12148170899) (lf 12148170899)) (node (lf 14027382927) (lf 10403086356) (lf 14027382927) (lf 14027382927)) (node (lf 1080994218402152652) (lf 135249863294996) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 47830836371463) (lf 711654507528044572) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416639129) (lf 8855220876281263800364) (lf 12416639129) (lf 12416639129)) (node (lf 16577650899) (lf 137999715532836) (lf 16577650899) (lf 16577650899)) (node (lf 1675403390463148084) (lf 129754720993336) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 86441664369572064459407374) (lf 1080959579020197934) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 8855337974269622157364) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 138002669535300) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 936856486981173304) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 8855211858086892765208) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 16845471756) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 8560181037701221892104) (lf 15638257863) (lf 15638257863))) (node (node (lf 149534520999944) (lf 3309933) (lf 149534520999944) (lf 149534520999944)) (node (lf 64324987297813) (lf 8855337961075482624028) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 10403102742) (lf 14027432137) (lf 14027432137)) (node (lf 16175194343) (lf 91269531746326) (lf 16175194343) (lf 16175194343))) (node (node (lf 6715326495144419672198) (lf 10940022812) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499739) (lf 8265006130714777223212) (lf 499739) (lf 499739)) (node (lf 1761433) (lf 882796796832153638) (lf 1761433) (lf 1761433)) (node (lf 13798700558169410289718) (lf 135253218738246) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 29140078338053) (lf 878307492667850806) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231151800) (lf 8855337975369133785142) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321425) (lf 1130531063107223622) (lf 15101321425) (lf 15101321425)) (node (lf 3408145) (lf 1062963874557165638) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 963880284506996808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 117661166649416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 138005219770486) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3195211) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 109961363914776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 698139315632504846) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 140746884644876) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 7084333437505344225310) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158341) (lf 1269808) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419363565) (lf 101166076067876) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876937) (lf 10603749406) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150015983770) (lf 98967723868206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 138001997414448) (lf 1810635) (lf 1810635)) (node (lf 17248886969) (lf 140753998184566) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (node (lf 15637880997) (lf 14228676692) (lf 15637880997) (lf 15637880997)) (node (lf 12027736550504451858498) (lf 698136016694919176) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 81372987424776) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3424599) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446959) (lf 6715389547731715719196) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886822541) (lf 114359612325902) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930564993069) (lf 891790796242944014) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7822230220957885309074) (lf 819744752580083736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 7896125284738862252062) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443416725) (lf 15838961772) (lf 16443416725) (lf 16443416725)) (node (lf 7986913395) (lf 13288128560) (lf 7986913395) (lf 7986913395))) (node (node (lf 85837127663780156267462668) (lf 13087637548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 131953073193006) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 891813891691561016) (lf 6510321693) (lf 6510321693)) (node (lf 8657838145) (lf 891820483057057840) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 85772107743256) (lf 11745452171) (lf 11745452171)) (node (lf 1477220814650114056) (lf 1044920334828765192) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7449944167) (lf 882780298319101960) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480971) (lf 3195235) (lf 10671480971) (lf 10671480971)) (node (lf 16308920467) (lf 7822230220953321111580) (lf 16308920467) (lf 16308920467)) (node (lf 16040681671) (lf 747682760227078164) (lf 16040681671) (lf 16040681671)) (node (lf 1067481769849749676) (lf 1153002877057630228) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834835) (lf 783715955829489692) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703129) (lf 7822230229749414133804) (lf 106115288703129) (lf 106115288703129)) (node (lf 16577650887) (lf 891802896575283236) (lf 16577650887) (lf 16577650887)) (node (lf 16443662549) (lf 108864805060676) (lf 16443662549) (lf 16443662549))) (node (node (lf 999903581552459918) (lf 11677491246) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 112162266251316) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 1130533261996294212) (lf 1843423) (lf 1843423)) (node (lf 3449251) (lf 8560181064089500958776) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 95667712540696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638077641) (lf 828739301008433164) (lf 15638077641) (lf 15638077641)) (node (lf 16040911015) (lf 78074720927756) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 8855355975473992138780) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948553) (lf 85222217875478) (lf 16174948553) (lf 16174948553)) (node (lf 16040911023) (lf 108861718052886) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551489900678) (lf 783715955963707422) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11584834534455200006170) (lf 8855337969871575646252) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1745097) (lf 114360350629926) (lf 1745097) (lf 1745097)) (node (lf 16577781943) (lf 15973613678) (lf 16577781943) (lf 16577781943))) (node (node (lf 10773348923200854310916) (lf 954870335600754742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1597507) (lf 116560447045686) (lf 1597507) (lf 1597507)) (node (lf 17248821457) (lf 1130534361642156102) (lf 17248821457) (lf 17248821457)) (node (lf 3522833) (lf 1062977069367787624) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597579) (lf 3440927) (lf 1597579) (lf 1597579)) (node (lf 12282290311) (lf 13422362691) (lf 12282290311) (lf 12282290311)) (node (lf 125907571875973) (lf 116561923440716) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990891) (lf 1130538761970434152) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3375437) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 116558433779736) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124504285601153036) (lf 16845488142) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175145161) (lf 936856484028383244) (lf 16175145161) (lf 16175145161))) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 7822230222052832739358) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200348022960848916) (lf 16845832248) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419363537) (lf 130852890460196) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 253979) (lf 810742501865848876) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 100067235512366) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 138004279394352) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 828753594659766310) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9463472261) (lf 9463472261)) (node (lf 127555698213028) (lf 14362001475) (lf 127555698213028) (lf 127555698213028)) (node (lf 12027736550504384708614) (lf 738675560167014408) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 90169080578056) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 3391835) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703085) (lf 7822194192156302082076) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132620) (lf 1062934733740933134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 936831195797438484) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17044108140563) (lf 900827138058944536) (lf 17044108140563) (lf 17044108140563)) (node (lf 1405154423445291032) (lf 117658348077086) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1761367) (lf 16375832692) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 15972810800) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651873428) (lf 878307492130979886) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 8855256909476329340980) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 1130531062167699512) (lf 15101305037) (lf 15101305037)) (node (lf 17248821441) (lf 1044943972181000240) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 86871619387416) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 1098963530357309448) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 1152996279987863560) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745222791) (lf 3211625) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 7822239228152575868956) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040648847) (lf 882790749048438804) (lf 16040648847) (lf 16040648847)) (node (lf 62129856929839) (lf 9076680871163843870740) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118207768879239) (lf 878301993364799516) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 7084369473998944649260) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 1062939682415673380) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443416757) (lf 134153572876356) (lf 16443416757) (lf 16443416757))) (node (node (lf 319523) (lf 878307492533633076) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241712) (lf 117659824472116) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1826975) (lf 1130537660042870852) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 8560181070686570725444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4899020807) (lf 3227973) (lf 4899020807) (lf 4899020807)) (node (lf 1062944631225090188) (lf 7896017195049270280216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560226109437932765320) (lf 1130511268005314572) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 90169349013516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3408241) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 8855392004271011168284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069898653896) (lf 1130512368188047382) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946225) (lf 135249997512726) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31337759301653) (lf 819741998096760862) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548443) (lf 112161729380396) (lf 1548443) (lf 1548443)) (node (lf 1646745) (lf 1062940781927301158) (lf 1646745) (lf 1646745)) (node (lf 2023669) (lf 129757942218856) (lf 2023669) (lf 2023669))) (node (node (lf 15369347237) (lf 13087719478) (lf 15369347237) (lf 15369347237)) (node (lf 680003) (lf 131953610063926) (lf 680003) (lf 680003)) (node (lf 827459) (lf 1153030366660919366) (lf 827459) (lf 827459)) (lf 3162391))))) (node (node (node (node (node (lf 1106053) (lf 3424537) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 12885426211) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 112163071557696) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 129756331991148) (lf 942147) (lf 942147))) (node (node (lf 10268778629) (lf 3260743) (lf 10268778629) (lf 10268778629)) (node (lf 26941189349415) (lf 100065759117336) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679563) (lf 1062934733606715404) (lf 1679563) (lf 1679563)) (node (lf 1621353597059760200) (lf 108861046964236) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 29139004465171) (lf 3195253) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 6420241643651337650206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 1130537656955863062) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695729) (lf 1107967979624464406) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1261038683667218452) (lf 918821190502998046) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2056383) (lf 8855446056262632734764) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 1130538757541249062) (lf 778315) (lf 778315)) (node (lf 2023609) (lf 130857722298476) (lf 2023609) (lf 2023609)))) (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 13690830883) (lf 12416508069) (lf 12416508069)) (node (lf 7822338331541218279556) (lf 123159530176596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 1130538762373087342) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167751181) (lf 3375445) (lf 5167751181) (lf 5167751181)) (node (lf 1071961176664260750) (lf 6346391615862070296604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323589) (lf 137998239137806) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164705535279146) (lf 9529851918) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 100066161770526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443416787) (lf 13288824902) (lf 16443416787) (lf 16443416787)) (node (lf 9445818464107210014928) (lf 101166210285606) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269907) (lf 900827139401121836) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 8265042160611307880494) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 134150821412912) (lf 1728667) (lf 1728667)) (node (lf 1720445434319454270) (lf 891813885987192880) (lf 1720445434319454270) (lf 1720445434319454270)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 15033983072) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 828747552714588168) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 108860778528776) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080497675) (lf 3408225) (lf 2080497675) (lf 2080497675)) (node (lf 3691405331) (lf 7527055294175667142684) (lf 3691405331) (lf 3691405331)) (node (lf 14027415695) (lf 1130538755930636302) (lf 14027415695) (lf 14027415695)) (node (lf 132507057823917) (lf 13959856148) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830433718279) (lf 10939990040) (lf 47830433718279) (lf 47830433718279)) (node (lf 12953526455) (lf 7527055302971760164908) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672278) (lf 17181139072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 64328208916533) (lf 108863999754296) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10551960965571011592206) (lf 954870335063883822) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516127) (lf 8265006135112823734324) (lf 516127) (lf 516127)) (node (lf 1008927826794610844) (lf 891820488761327684) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195139) (lf 1153055653616320560) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3277117) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 7527046284777389129752) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512009) (lf 698139315498287116) (lf 13490512009) (lf 13490512009)) (node (lf 6912794663) (lf 936856483759947784) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288457225) (lf 3178861) (lf 3288457225) (lf 3288457225)) (node (lf 31339638464533) (lf 8265006121918684200988) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065159822) (lf 1044920335634071572) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13503521126143666995246) (lf 1098992668220751892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532423) (lf 918841536836894748) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 100067101294636) (lf 516157) (lf 516157)) (node (lf 1843415) (lf 91269867372582) (lf 1843415) (lf 1843415)) (node (lf 7986798679) (lf 129755660517446) (lf 7986798679) (lf 7986798679))) (node (node (lf 1400995) (lf 13087703092) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 7822284278442500816950) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585337444088922204) (lf 114362498113606) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3490059) (lf 1107999870696734788) (lf 3490059) (lf 3490059))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 918844280247222339) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 131954281152576) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 134154378502260) (lf 1990885) (lf 1990885))) (node (node (lf 5033517067) (lf 3424585) (lf 5033517067) (lf 5033517067)) (node (lf 34637770711055) (lf 105563317338136) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663115) (lf 1130537656284774412) (lf 1663115) (lf 1663115)) (node (lf 132506789404873) (lf 130851279847436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 29139004465157) (lf 3252619) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508531) (lf 7822194193255813709854) (lf 65424767508531) (lf 65424767508531)) (node (lf 16309182611) (lf 11141341222) (lf 16309182611) (lf 16309182611)) (node (lf 13577380161132323209264) (lf 936857584211116054) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10268893333) (lf 1080950779504255006) (lf 10268893333) (lf 10268893333)) (node (lf 1400987) (lf 7822230230848925761582) (lf 1400987) (lf 1400987)) (node (lf 12765570287955020955674) (lf 107762541953072) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2007273) (lf 140753461313646) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1409392645) (lf 1409392645)) (node (lf 15637880999) (lf 963886881576763476) (lf 15637880999) (lf 15637880999)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 76974940848136) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3539285) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719405) (lf 7526983236581629083676) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 1130511268139532302) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 134149948997646) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283269) (lf 878297595049787416) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 8265042151815214858270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803989) (lf 15570108443) (lf 14832803989) (lf 14832803989)) (node (lf 1153054011731804368) (lf 140748629475366) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10478164980977407000588) (lf 1080971124496269356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058205) (lf 117659421818926) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 140754333728816) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 1098979471933243440) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 6420169582758764707864) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 1130512367248523272) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 134149546344456) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154370575) (lf 3514795) (lf 3154370575) (lf 3154370575)) (node (lf 16308936883) (lf 7084360458003596869660) (lf 16308936883) (lf 16308936883)) (node (lf 16040845521) (lf 16845537300) (lf 16040845521) (lf 16040845521)) (node (lf 1080994218402152620) (lf 140747421515796) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 47832447049751) (lf 878288799225069596) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515703) (lf 95669054717996) (lf 1515703) (lf 1515703)) (node (lf 14430134423) (lf 828752501791981604) (lf 14430134423) (lf 14430134423)) (node (lf 13724904574675183108148) (lf 134152767569976) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 855771350710796430) (lf 1080971124630487086) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 109963242962996) (lf 12819292335) (lf 12819292335)) (node (lf 778327) (lf 1044942876092203076) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 8560172056890246201400) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 94568200896536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455598217) (lf 738675560435449868) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1044949471886901256) (lf 15638257831) (lf 15638257831))) (node (node (lf 149536802717708) (lf 3162479) (lf 149536802717708) (lf 149536802717708)) (node (lf 93089501971846011145191444) (lf 109961632350236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 16845553686) (lf 15101206733) (lf 15101206733)) (node (lf 132507192058031) (lf 10066722838) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7895918115861830975622) (lf 10469531676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 8855301941074556616748) (lf 516147) (lf 516147)) (node (lf 15101239497) (lf 1130511269750145062) (lf 15101239497) (lf 15101239497)) (node (lf 16577880279) (lf 140750776959046) (lf 16577880279) (lf 16577880279))) (node (node (lf 55528894341157) (lf 900819985864613942) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922748) (lf 109963377180726) (lf 140750441922748) (lf 140750441922748)) (node (lf 17248821471) (lf 1062958374113345606) (lf 17248821471) (lf 17248821471)) (node (lf 3440913) (lf 1098992671576195142) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 1080973874818842696) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115941660810297348) (lf 123158724870216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1062977065811017832) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3244363) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 7822338305145354944536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153092) (lf 698140415144149006) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1908965) (lf 828739301008605196) (lf 1908965) (lf 1908965))) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 8264925058224903012382) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045637) (lf 2056240) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107217) (lf 108862657576996) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416393353) (lf 13087522846) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 7379517380278345973806) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 13959913520) (lf 2056413) (lf 2056413)) (node (lf 2105529) (lf 828752495148138532) (lf 2105529) (lf 2105529)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 1080981565829988419) (lf 15637717129) (lf 15637717129)) (node (lf 12027664485213765386246) (lf 698139315229851656) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 936830095480487944) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3490135) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703087) (lf 7084324429206577840156) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132676) (lf 138002669092878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 1044913185855242254) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230218758660702340) (lf 819738699561877528) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 112160789856286) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510330671253) (lf 16846258284) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896979) (lf 1703984) (lf 7986896979) (lf 7986896979))) (node (node (lf 103914386137229) (lf 810743601377476654) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 7379517383576880857140) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 1130512370469748792) (lf 6241820749) (lf 6241820749)) (node (lf 70926084087873) (lf 114362363183152) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 6346391613663047041048) (lf 15772016811) (lf 15772016811)) (node (lf 12101532526851584983048) (lf 1130531058946473992) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7986815079) (lf 891787497708060680) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222795) (lf 3309923) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 7896017197248293535772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13624729743) (lf 1130494775867523092) (lf 13624729743) (lf 13624729743)) (node (lf 1080994217999302828) (lf 936849887495389204) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 87421443301511) (lf 878297595318222876) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526453) (lf 8264952087519248678956) (lf 12953526453) (lf 12953526453)) (node (lf 14430036119) (lf 1130512369127571492) (lf 14430036119) (lf 14430036119)) (node (lf 16443662517) (lf 13960249412) (lf 16443662517) (lf 16443662517))) (node (node (lf 8191210140077751713934) (lf 13087653934) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222010417) (lf 7896161325630509187124) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101321375) (lf 1071964473856475204) (lf 15101321375) (lf 15101321375)) (node (lf 3482023) (lf 1044949475108126776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 6715425574329711493144) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399305) (lf 828747552983023628) (lf 14027399305) (lf 14027399305)) (node (lf 16577781959) (lf 81373255860236) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570224147) (lf 3309935) (lf 5570224147) (lf 5570224147)) (node (lf 103915996881045) (lf 112160655638556) (lf 103915996881045) (lf 103915996881045)) (node (lf 16175079633) (lf 137998776008726) (lf 16175079633) (lf 16175079633)) (node (lf 1080995317913796782) (lf 13959872534) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551422750854) (lf 878297595452440606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 109962706092076) (lf 1564861) (lf 1564861)) (node (lf 1745049) (lf 138002669289510) (lf 1745049) (lf 1745049)) (node (lf 16577650871) (lf 16376266868) (lf 16577650871) (lf 16577650871))) (node (node (lf 10773348927598900822020) (lf 12214255651) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 8265105215404137693238) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 1130537660177088582) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3358995) (lf 1099005866386817128) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1335443) (lf 3473695) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 13423370312) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 117661435084876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 1071986464089030764) (lf 1925315) (lf 1925315))) (node (node (lf 1946263563) (lf 3391821) (lf 1946263563) (lf 1946263563)) (node (lf 131403384938639) (lf 8265105198911463276568) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601103884) (lf 738675560569667598) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1908937) (lf 82472901722126) (lf 1908937) (lf 1908937))) (node (node (lf 86321931657349) (lf 3408255) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 98966650126366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 13153894427) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419347177) (lf 134151425392676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 221203) (lf 810742495423397932) (lf 221203) (lf 221203)) (node (lf 4094074925) (lf 7896071250339426730030) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 129752774836272) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 114360349753382) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 10000343173) (lf 10000343173)) (node (lf 127554490237064) (lf 14362894422) (lf 127554490237064) (lf 127554490237064)) (node (lf 14430052551) (lf 1130493675550572552) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 91268592222216) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707914) (lf 3440987) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583834161) (lf 8264916049926136627228) (lf 7583834161) (lf 7583834161)) (node (lf 8707854107422429315212) (lf 1130533258372415502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 9932505108) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 30238247673875) (lf 918817891968114712) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115288719541) (lf 123155906297886) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003799) (lf 16846323828) (lf 65426781003799) (lf 65426781003799)) (node (lf 16309182643) (lf 16375513136) (lf 16309182643) (lf 16309182643))) (node (node (lf 990895282651873420) (lf 900815593925050414) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 100067638165556) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 1130533261190987832) (lf 15101304989) (lf 15101304989)) (node (lf 141303419248833) (lf 130855843250224) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131685) (lf 6420241640352802766872) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 1107970729612066824) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 7231952413996934955016) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745353871) (lf 3260777) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864371) (lf 7896026204447548293148) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040845455) (lf 1130511268542185492) (lf 16040845455) (lf 16040845455)) (node (lf 7584211047) (lf 9445615752638705991700) (lf 7584211047) (lf 7584211047))) (node (node (lf 100615985488019) (lf 878307490923020316) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526425) (lf 7379517379178834346028) (lf 12953526425) (lf 12953526425)) (node (lf 135804116066455) (lf 1130533259848810532) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 135253084520516) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 352291) (lf 900818886352986164) (lf 352291) (lf 352291)) (node (lf 11806492703664705601592) (lf 123157382692916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843297) (lf 1107993270875504708) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 9445624786226239815748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4899151881) (lf 3293509) (lf 4899151881) (lf 4899151881)) (node (lf 1062952877763674252) (lf 8264952076524132401176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663051) (lf 891797947766325260) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 91268860657676) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3457393) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 116558702215196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 114359612391446) (lf 1728595) (lf 1728595)) (node (lf 70926084202601) (lf 140747555733526) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 31337759301641) (lf 878301993499017246) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 8265096202707324796972) (lf 2056381) (lf 2056381)) (node (lf 1008923978503880856) (lf 1130533259983028262) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249001705) (lf 130857453863016) (lf 17249001705) (lf 17249001705))) (node (node (lf 12148056197) (lf 900827140743299136) (lf 12148056197) (lf 12148056197)) (node (lf 1614019) (lf 8855337980866691924032) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1153059506604736582) (lf 876647) (lf 876647)) (lf 3277079))))) (node (node (node (node (node (lf 1138821) (lf 3490073) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 12886237248) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 138004548681836) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490135177) (lf 3293511) (lf 13490135177) (lf 13490135177)) (node (lf 26941189316623) (lf 7527136356769936703512) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 1071941932861472780) (lf 15772262603) (lf 15772262603)) (node (lf 1621357445551800392) (lf 13959790604) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 29139004497941) (lf 3277173) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 6641602572536254922782) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1130538756467507222) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186161) (lf 936849887629606934) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1261038683667218440) (lf 954849988058832926) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466539) (lf 123156845821996) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 1153059504457252902) (lf 778267) (lf 778267)) (node (lf 17248985321) (lf 135255768875116) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 13691543628) (lf 11208532105) (lf 11208532105)) (node (lf 8412634141899923931268) (lf 131955623329876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1153059509289091182) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3391829) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 6420178592157042720796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 828747553117241358) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 101164599672846) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 117660831105059) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 7527136360068471586846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916693) (lf 16845946950) (lf 14295916693) (lf 14295916693)) (node (lf 1153054011731837160) (lf 130853024677926) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1269899) (lf 918828892922937388) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 109962840309806) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 138005084799024) (lf 2056395) (lf 2056395)) (node (lf 1720445434319323198) (lf 1044936275599491120) (lf 1720445434319323198) (lf 1720445434319323198)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 13221601413) (lf 13221601413)) (node (lf 3154485291) (lf 16107462768) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 882790748243132424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 13959757832) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154239499) (lf 3440993) (lf 3154239499) (lf 3154239499)) (node (lf 7717969971) (lf 7822203199355556839452) (lf 7717969971) (lf 7717969971)) (node (lf 14966988999) (lf 1130485979774369812) (lf 14966988999) (lf 14966988999)) (node (lf 132507057627309) (lf 127553281785876) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447000599) (lf 10201096216) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719513) (lf 7895990184446622285868) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038389123694614) (lf 17181925504) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1675403390463279188) (lf 13960151096) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10551960982613777399830) (lf 963865988708352046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 105565196386356) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 1130512371275055172) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 1153056753127964720) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 7822194189957278826520) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 698140415009931276) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 8560172030501967134728) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288440841) (lf 3195245) (lf 3288440841) (lf 3288440841)) (node (lf 64325255864357) (lf 105563585773596) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065127054) (lf 1071941933398343700) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175194347) (lf 9445777882225291624468) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782210711) (lf 954870333855924252) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 7527136367765052981292) (lf 499763) (lf 499763)) (node (lf 15101255833) (lf 137999849750566) (lf 15101255833) (lf 15101255833)) (node (lf 7986798647) (lf 130855172161606) (lf 7986798647) (lf 7986798647))) (node (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 8855301946572114755638) (lf 106115624304824) (lf 106115624304824)) (node (lf 193522637217886) (lf 138002669551686) (lf 193522637217886) (lf 193522637217886)) (node (lf 3326223) (lf 1153035866970521668) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109418018) (lf 954873077803057219) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 46734412128261) (lf 112163608428616) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 138005085552756) (lf 1876163) (lf 1876163))) (node (node (lf 80396297311661228071944203) (lf 3457353) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026049777679) (lf 7822320290746845429784) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 1107970729880502284) (lf 1679437) (lf 1679437)) (node (lf 1908967) (lf 134149814779916) (lf 1908967) (lf 1908967))) (node (node (lf 46732801187861) (lf 3342711) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 8855211861385427648542) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 16845684774) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132188991536) (lf 1044949472826425366) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10268893321) (lf 1080971123556745246) (lf 10268893321) (lf 10268893321)) (node (lf 2056363) (lf 8264952088618760306734) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 138001863180336) (lf 1827037) (lf 1827037)) (node (lf 2007225) (lf 135256305746036) (lf 2007225) (lf 2007225)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 1080980466318344259) (lf 15637733513) (lf 15637733513)) (node (lf 56630687899719) (lf 137999849668635) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852630117) (lf 5534662808028219293704) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3359063) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695688749) (lf 86871887822876) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629957) (lf 891797947900542990) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 135249460641806) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 810737553325326360) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 109961766567966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443416773) (lf 15570526312) (lf 16443416773) (lf 16443416773)) (node (lf 1153054011597586640) (lf 12348489776) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10478164998020038606868) (lf 11544059948) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 8855446057362144362542) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 882806692436803640) (lf 6510321749) (lf 6510321749)) (node (lf 8657969249) (lf 1107986671322202160) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 7084252369413516525592) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 114359612276744) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 135249057988616) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961448981879698046982) (lf 3539297) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 7379508363183486566428) (lf 12282388627) (lf 12282388627)) (node (lf 14966988943) (lf 738675560972320788) (lf 14966988943) (lf 14966988943)) (node (lf 8855504637150434525356) (lf 1062930883168043028) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546404981246148614) (lf 774708756574732316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 6715425585324827770924) (lf 12416639129) (lf 12416639129)) (node (lf 14967038151) (lf 882795697320525860) (lf 14967038151) (lf 14967038151)) (node (lf 13724904574675183108148) (lf 135252279214136) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999886538786652302) (lf 11677319203) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 7822338320538517733428) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 1130531062973005892) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 9076680890955053170744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 13355835527) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 7084333434206809341976) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638012101) (lf 747682759690207244) (lf 15638012101) (lf 15638012101)) (node (lf 16577847527) (lf 1107999866670202888) (lf 16577847527) (lf 16577847527))) (node (node (lf 149536802717704) (lf 3211631) (lf 149536802717704) (lf 149536802717704)) (node (lf 99517816152213) (lf 7822338307344378200092) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948557) (lf 738675561106538518) (lf 16174948557) (lf 16174948557)) (node (lf 16175194287) (lf 101165136543766) (lf 16175194287) (lf 16175194287))) (node (node (lf 7896026205551489900690) (lf 13087506460) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516123) (lf 105564659515436) (lf 516123) (lf 516123)) (node (lf 1843413) (lf 891803996086911014) (lf 1843413) (lf 1843413)) (node (lf 16577880247) (lf 15570960488) (lf 16577880247) (lf 16577880247))) (node (node (lf 55528894275589) (lf 900827140072210486) (lf 55528894275589) (lf 55528894275589)) (node (lf 140750441922744) (lf 7896125297933001785398) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101305041) (lf 1130533262130511942) (lf 15101305041) (lf 15101305041)) (node (lf 3457297) (lf 1107999870830952518) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 13422362659) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115943859833552900) (lf 131954818023496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1130533264412213352) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3293515) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 112160387203096) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 1130485979371716622) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175145161) (lf 114358604922892) (lf 16175145161) (lf 16175145161))) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258007) (lf 95668115193886) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 12348489755) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 13959987236) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 828746454143238280) (lf 783720904101576748) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 7527091332868290822190) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 16846028848) (lf 1810587) (lf 1810587)) (node (lf 1908921) (lf 1062939679261065252) (lf 1908921) (lf 1908921)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 4630814725) (lf 4630814725)) (node (lf 15637880969) (lf 1080981571400237142) (lf 15637880969) (lf 15637880969)) (node (lf 12027736542807803314182) (lf 10402988040) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 82472499068936) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907278172292) (lf 3539287) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477613) (lf 7379472334386467536924) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 1044920335231418382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 59930162339885) (lf 1071971070053826574) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7822230220957885309060) (lf 864780748853870616) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 116558836432926) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 15973179502) (lf 134704470204565) (lf 134704470204565)) (node (lf 13651122103080490516530) (lf 15570108464) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 846763051944411276) (lf 878301994572759086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 7896026217641687826484) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 114361558589496) (lf 6241820701) (lf 6241820701)) (node (lf 17248952545) (lf 1044942872669356080) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1543626759) (lf 3178809) (lf 1543626759) (lf 1543626759)) (node (lf 15771984011) (lf 6641539518842936737816) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614661) (lf 1062934733338279944) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 1044909887320358920) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911367) (lf 3342691) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 16040681615) (lf 85222083657748) (lf 16040681615) (lf 16040681615)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999))) (node (node (lf 100615985504407) (lf 878300893853155356) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 8855247897879028072492) (lf 12416622745) (lf 12416622745)) (node (lf 16577650839) (lf 1044925283906158628) (lf 16577650839) (lf 16577650839)) (node (lf 16443547861) (lf 127556503011396) (lf 16443547861) (lf 16443547861))) (node (node (lf 1335331) (lf 819754099167117364) (lf 1335331) (lf 1335331)) (node (lf 70922862534705) (lf 8265096207105371308084) (lf 70922862534705) (lf 70922862534705)) (node (lf 1827031) (lf 1130534361507938372) (lf 1827031) (lf 1827031)) (node (lf 3514795) (lf 1098992670636671032) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 7084360455804573614104) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035209) (lf 1130504670935449612) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 936830095748923404) (lf 16577781927) (lf 16577781927))) (node (node (lf 82814444134824463330082835) (lf 3342703) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859460773) (lf 7896161312436369653788) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178579145) (lf 1130504671606538262) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 127553416003606) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 810737553727979550) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 7822338316140471222316) (lf 1548467) (lf 1548467)) (node (lf 1843401) (lf 1044926383417786406) (lf 1843401) (lf 1843401)) (node (lf 1112522164304265398) (lf 16510484598) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12148121765) (lf 12215148598) (lf 12148121765) (lf 12148121765)) (node (lf 581699) (lf 117659958689846) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1107994370387132486) (lf 843877) (lf 843877)) (node (lf 3391763) (lf 1108013065641574504) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 100617059360903) (lf 954875276826345539) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 123158993305676) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 1130534364192292972) (lf 1925283) (lf 1925283))) (node (node (lf 5167489029) (lf 3457357) (lf 5167489029) (lf 5167489029)) (node (lf 855780147877691534) (lf 117657945423896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082885) (lf 747682759824424974) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 936831195394785294) (lf 1925227) (lf 1925227))) (node (node (lf 99516339658901) (lf 3441023) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 7084369466302363254814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308434414017740820) (lf 13154607172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057856721) (lf 135250937036836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 221195) (lf 819749701120606252) (lf 221195) (lf 221195)) (node (lf 4094074909) (lf 8265006131814288850990) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 138004547862576) (lf 1826971) (lf 1826971)) (node (lf 8658018415) (lf 1107976775717486630) (lf 8658018415) (lf 8658018415)))) (node (node (node (lf 11074084997) (lf 3440941) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279761125512) (lf 15033172003) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15503794375) (lf 747682759421771784) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 9127198728) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3539291) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 94568469331996) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1071941932995690510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873069) (lf 101165002326036) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 17044108140551) (lf 1080953530968047640) (lf 17044108140551) (lf 17044108140551)) (node (lf 12416639157) (lf 131951999451166) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 16509747227) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 16509747248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8117414155484147122316) (lf 900827139535339566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516151) (lf 7379562419573154644020) (lf 516151) (lf 516151)) (node (lf 14832804045) (lf 1130534360702631992) (lf 14832804045) (lf 14832804045)) (node (lf 141303352131776) (lf 140751448047664) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4764917767) (lf 3473723) (lf 4764917767) (lf 4764917767)) (node (lf 24741897609229) (lf 6641602569237720039448) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399367) (lf 1130538755527983112) (lf 14027399367) (lf 14027399367)) (node (lf 7449927719) (lf 7305739390291907379208) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206178758790) (lf 3309929) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 100066027552796) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071978771065159878) (lf 891797948303196180) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584210991) (lf 936857584076898324) (lf 7584210991) (lf 7584210991))) (node (node (lf 118208171532435) (lf 900805692213452828) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581241) (lf 7527091331768779194412) (lf 1581241) (lf 1581241)) (node (lf 9076798001593970114710) (lf 1071946881670430756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 140750642741316) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 954862087988478004) (lf 417827) (lf 417827)) (node (lf 11806492703664705601584) (lf 131953475846196) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1585337444088922204) (lf 1130538759554515012) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293449) (lf 1044949475913433156) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205143286557491204) (lf 3342661) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709974640019669132) (lf 98966247473176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7181279307) (lf 114359612309516) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960349040712) (lf 9395634188) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 117658213859356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 138002669158422) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 747680004737122326) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759285257) (lf 864780749256523806) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 116559775957036) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 1071947981182058534) (lf 778333) (lf 778333)) (node (lf 2105591) (lf 134155988795496) (lf 2105591) (lf 2105591))) (node (node (lf 15369412773) (lf 954870336271843392) (lf 15369412773) (lf 15369412773)) (node (lf 1630403) (lf 109964048269376) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 127557308317723) (lf 942183) (lf 942183)) (lf 3326231))))))
set_option maxRecDepth 524288 in
private def p34712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197437251618cba10da8afc055086d4576433890e91a7245446986069103220c86c46638cc622028adc6a70d9d45661fa802b0829453e1fe914ea2af203440c515584aa0e4a8a9c1db0cc60c64109514f8096453a8a8c1db0cca084a8a7c46f085145361438210a277219c44490d8905f44ec41b47fd861e0ba441787fca29714c40985141a28220da8a3c887228e19fa8a4c59b0969154631386848a9b15442a685aaa28f230446f5145a17a23628a1c289042145064338889086d430e1ff845d218544fe324852f218940a61fe9028a27b0c643fe513b90ce23843405139a232015446f913780fe1f7e46087de865b19d4034844686570cac1bf832ca26b00ec87a50b583b242d23fec1db0ff944ce0b88009011144c63108615213944be004800502d544b6002816c8ffb196402e8212860b23cc3fe4301860a0ddc180512b89ea44a62e985f4a24f2f1c0b9c39707322d620b7c173002205ba892cf911e420bac76651239c6639341758e3aa2430edc88fc5cb2155447624284e08dab005c055902e8da31b5430586d0908323fc420511b837203e4817409789ce137c04b80dea233195c3425117848e0a5288ac64d041114a629485aaa22719cc35386f4a223024405b510f81a60082111c3cf07a2088a42bc2e710ad44361e68324a217188c010510981f205b2883c6090c161bd2490c9210529441643388e0a207196403091018d0a43fe3e188d883e70764017826903e507460d183cb202a074487ec0f9026943ee09582fea1f3024406f50f78bae16aa87ac091017540fe0d1903f0b5543ce0f186778cee088a878c3c920e943be2c7859309bd43b61af83eea1d72494431c37310ea218a48fc31f123e214e4888852a1d309e4140824f017141ae1e8906a837b06840de50e786be0f9a872c3c90de9438e04880b8a1c3069c0d080b8a1bf141439f4905922a241286ec1e5049e0082440c31104251f0e3e18881086d436e0098624a1b3199421bc3f7086d435e1fb806108711d3e3a790d59052241e4798906a1a70b241c950d183c619cc31250cf81fa153428750cd8a464312865c6830422432681288d8a18f093414f48a9922222a2862c3fd08e2430e0208428a18323142f1441387ea104a219c3f7086542fe41190bd9226220285dc1d903e542e6031806909c11ce63cd8738a16f121425b47398e7216aa85ac2e50c5a00cc0fa485783b601741878211105f0cec417891310ad42ce74380e31d5142c607c8130818305642ec81d4817b02f400380c0a0570f3c81550af83360ef40a081c6a15b1a5c27b872ea15717941ef858391962334438449d8346074224cc4990b061272854c5af0bbd0fc62a287d31035074e2cb858f03a504de60587b1185904ce0998009026d0fbe1f8837507dd1f1e02584248f8b000c3e387c4a14f17943d490a5a032230a402c9111009428e31f8422a1431bfc3298686a13f18b40f9508387fe420a84ec555088d426e2a98446852f025414b80dea1331dac2fc8684a12f0b441c9509585920c9a849c04b026921664128858a1030684840509181ce0154027906ca11f0ff40f0804d0041423628185aaa117185c304842b09d610a2257c645095e108a844c5bf0b5523b684386848ab3244c47644c78982131c2ac85aa997f330465f85aaa10f209446d50858c9a0134213487d918221f2412c9151049420e2aa845f088d20b607c804905f204d23e7c7cf105902660d38098a10316ac1be81bea0ff16ec24284ed096d41f63d78b88a0f707e4010506f8996132415247d9904217943ec88ce902f41bc40b50798dae0a9283bc1e30445401e2de9006a0eb0934152507381ba0a92838c3af037541be48d88c2823304a408c8020837717040dd506d9e6a3a942658f32a0d7176c0d180dd03a5417e0d0905ea0d3078c33c8222a0cf0ea41f6505d834241723fcc8f30ff123a648688e8a0cb30b43638b86a0c7245443c487b91d2243443d48af923622ba45ac80d118920f648b883c9167233445a47d38fa622ca830c8b5119a215282fc5c320bb0ea40de505b90fa23044155059874e4122804c5c32011415e4268911101d415643c891511b523f647e870a9233093415048fd9232246c47c47d58faa23f2829c3a707cd41461ae83e6a09f0cbc1c382a8a09b02c40de504b83ca079c1c95049849a09f2816c3b32059411e435880d922e20323f8c87101da1f5e3eb87f0a08b0eac12681f7208612b413c504383ee0eac13b504187322dd281fc0fd03a1212e48b884aa07b100420185aaa07713fc2a25039857a0f7a81bc2c9206b09341d58392a0670eb4818c11f07c540be0de81b9075a04d2816c2c1063d40ae0d1815703a140a63248428a04f208c812c913105d0f6e49283db10e71f6443948d18f86234430349218f522484423c8ff108d211648d8844a04703e401050218346074a80fc869203b246c40b501b9246207e466881ea033246c48c501787ce0ddc193501586a2404e1d283e6a0230eac13c500f8c0e236448988d0a01b0f7c805c919123621a2804c1a1016a401e1d781bca00b0ed41cd819905560f7c05088710362400e3eb8812a003203448b87ea8377068409081ba87c706840dd43e187c60d941f04fff833216cc1cd81ae8bd3066c2e583b7038d179e2f4857f0bcd3ff619b83b307c13fee356838d0b55) (ReplayFast.packedGroup 6 0x47fe8e5882291db42d431688eca3fb20940fa51fb8bb612728fcc11f23ef0eb42e183e2a34700dc20a81f50a22468a25fc851063d12e625c8593097d47d63638728a3e742dc24291f18b1e137a8f7c29d23db19cc83b51eb8042057406f452d879e0ca2293c52d0a4d47a61a383e6a3cf0f1c1f447e590821f928f2c5e310ba23128f1c2c905f51a7e34f86e484ab095431251e191b619fa8a3d147086d477e2cf85a909c1477614586e4a30318ec8c051db885a138a8ecc6130d95475e0498258a3ab415433f51d387960fb28e8c5c32385473e4068ffe8cef017433b51cd8bba1efa8e5d0bd21b147263158684a38f18a434248e18c6a10523f3c7e711c14716020863f084d470e1d483e2a3830f2c0e651bf879e07328dec30f22751a2616580fe8d0f170c0dc45f78d1217dc34351bb8baa073a8dcc645233514de29b9028a36f01a446b4489891202628dacd531aaa16aa827c3cd209d46ce1c3832ea363176c0e751af832a08ea8d6c7cb1069461e004918580ca24328bfd1610c5600d446d9063082945de02c9184a2d3196410851618c561a0a89cc671088d2fae46c868080b7016c48b4915922a43625e5c6290d112a465f58a91066a2f2a899c0f91219446e34a87830f1a1cfc31250cb8b321684270509f879a0c9a826c065031e0222817c7bb07dd40b63de83ee9ff71754810491b8b7a06e248bd0d90cca0a1c48ac889106e0842489c7b907dd24462e9911c921b05b40b88901879e23fe2ed902091e71e1c1f748e38cf2111a46bc66b088d14d681e853491ab01ac89948cd889e44e2465c1a1223523060d0902e917f196486548bd8c4e45fa45dc659230d22e63ce8ffa91470ff48d6489f8df645a244ec06122ed22660ec909e835f06640d741c38336070a0e4c19b0391225e2e1904c83e307640f841f583b207d20d8c199036106ce0cc81b2835706640d541ad833206b220bc3f5082d21d6199902c8397066c0e541c78336071a0e2c19b038908360ed820c88730fdc21c421183b60842107c1db041d10ee1fb843a904321d4410481590ea2052404c87510111fce43a87f28f9323343e44867919a232a403c8cd100d1f3643387cc8fcf219c3f347e190ce1f823fac8c10fe91f2e46087ca910f2304443489591fe227a447c8ff111d1fbe47f87ee911b2444446484d9222213242ec91710b91f8e48b87e28fa3245c3e84039922e00e2449c91711391a9648d86a490bf246c42f40f7923603da047c91b011d213e48d884e874723cc1d14839921a20e2280c9150a011fde48a87f68497245412547c192261f0239bc9010e6d1a9647186a48c0f235c303486591aa181a2c6c8bf0b19218645e858c90bf22e42c6485d91761632280c8a30a01120e44c84829073225424147f79126120a3fac89709050e8e43283a286e721841b947e590be0dca3f1c85d06e5092e41c824a81ef1fd407b47d18fee03da047c7e3011d1f263f2808e80731f4401c40038f92000a3e0c7c100051f2e3e580028f9b1f340014881834222028a8c05b22c144c60399130a22b01848a8422383c6088a86fc1e12229433e3cd90de83e718cc0f944038806433a86cc06121b103060d180c08f8f0ff43e350538792414a257c3fd095d428e1fe90a2a10701cc841429780da0a5a803c1a1200d03fe0d280fe8e7f1e6c39f425983ca09620dbc1a1036d06e60d081b8837f06840df420983c20822212c3fd084910ae1fe842a8d5b1e74356444787fe111a16ac1e705a9143e201850e839f068c0e741d5834607520e6c1a30399109e1fe842688470ff4211517b8cea45ea834c07520d142161fe9084a35b129c2135199870e0e04193428182a20082109c65903b64664109427b84f60de414051ab8b2613928d4c6ef0e51469e37f86808aa704bc00b80b6865b11941ff8553065946962c7859309c1426e322909aa06f0f3481b481390260dcc4668860a3470b5c09a51a1918a178241bc867106d467e1ac8134a33b122425d519b890a12ea3ffc7330a7e0c643ff50cb83b60a2437f90caa193432434151418cae45028aec65721fd429e2e490a68fff053c3b5915d0ffd46668648684a20318ac32b9100a32f16842af51958bb6464e24284de8dab170c36a51918a32463e46288a7922e229a8c6c1e3047d462e82383d88a6b1ce42d580fd0a1d14a629a8528921f1954487441587ea10528b6c1db042519de0ed865922d90c8e03881e3064619da84cc657086d243e470890f2131462606a8020a30f1c24343514383b6450a8c2c6592299460e31586530dfe1a0a8c0c6a70d95441688287e0a2ff1c14341509d80e64272293c5270b5545f626c85aaa2f70ffc039855d088d239e48a88e689cf12142d544e389c6166c273474d8c6a145c3a648f1921a23c28b4c2670c62124c8b448f78dca20dc43388f6a29f18fc8a75179906e1d344338908a29f14c48a7485b9236216c1b9514d83b6453221ac3f7086945de1879150a2eb064c8b9c03d011145c634e8088a277018489d9150a2df1dd4195513ba27620da214c3fd085122062e081b890f321e448a806111011fee48987faa2db0c3c109509b87fa011c84d516b890a1392331c1db0cc545a635086baa2cf03cc0a7509d8cd60ffc231909ca2cb185c30c8020a13712cc21344b1896212842d5466987fe19a4231909aa2c7)) (q (ReplayFast.packedGroup 6 0x36741bd838d04fa16a40d281a10b2e069c0f0908f004212f46c68493135202844b2403186f60e3413e85a9034a0e0c2cb81a712a200c43e1829f129e07848478021097a0ffc6f68c6f18c631e463e8059122e112c2268c83046a30c26f6c2671c0a26624a7c38306f60e3413e89510f860a7c01885a9034a165c0d38ded04ce253c4cc802107fa12f4702c9a7092635ac1438caa9bdb31bc6318c6d050e09944cc494f87060dec1c6827d12a21f0c14f803104ce26646f6894f09de0ad44d5494f8342099c4a780a3134d37b61bd838d04fa00c43e189510c2216a42cf8597097613844d3845b18ad1f0e018837b071a09f44a885a90b2e134425d84db09a206940d38dd104ce269c62b83fd211e35cc6f280211e2e1994030861103e6109c41184490f8537462688c7e99770edc1ee49a7834a069c4d389a90041315e63f84931b9100c61bd838d04fa06940d38031004232140f08d5b04c606844a78c570146269a62bcc850b52165c25d84d101c632ea22dc5a90b2e116c919842688b7117422d823c80630dec1c6827d12a235ec64283fd07fe37446f680310cca018462b8d5b04c618e485d88231c0a40948a684d11975315e9908e15046a315a990cd7b07fe37b4030866507fa37442259321110e10da990c0610cca069c0d1883522ee084465d828301bd25462d481a50b2e069c0f1802107fa12f49908c8512a2356c991c22718af039c62b49518342098c4a853218b2e16a41fe84bd26424c728f0d1e111314c8613289b2a63f209446d8680a63b0ffc1fe81a1263a099c4a8c9a90146254298ec1a5034231e463e8c6d0c620894113822918ea30c4641802b08a2015438286570d06236c46f90630fbe105403f851102ee05fc0988c64a637321c642862706f60e3413e8c71034a0e0c0d38c6f05420a244cc826518da0784847802118f20ffc63e8061089622fa4ccc1a5034e26644cb8020a63309946365317834e06948478c79004600fc0248c3118ca114434188df0fbe4c5c0bf822518e94c5e03f80e500aa318c98ac4cb18f94c4e0a181c4a623029c0d8530f8d7a1b0c312530d90a621b2985c5b324c54c260af816500414c1e2e481990b662172982c25305494c0e1fe84010969403e35b86b3201d4c061e785d902ce127297fc5b325c94bf61e7815703994bee2ec8159039d4be62ec815909394bde2d992e525eb22d42f252f3902e179a978c5e701da4bbe3f988cea5db02c40df42738fb20722137c27306d209ba975d019203a0f1496281c90dae4ba606184e8a32f175c8cb84e8a5cf13bc8b552e5874202840d84fdf890a12f2736cfdf1cda11347f4515b8e2a456a971c21505454b8610d832aa01f403c34152df89fe147296ec11f06014b661cc82ab25b14b6e3258208854f175c22284e885470a9c1c082a2a5830eb496052d9848e09c296bc21506554b5610a9199a3320a82969c5bd20654b4628580fea59f0f2482852cd888a4472965c361255d072e2e883c50ed2072a964c3a506a60faa963d17b11c60c9a962c3c50ba21ea2961c48d01314b0608f81b6a57f1cec28752bd84ba0bb295dc2af24e5072e0a687ab2036072a83cc0c320f14ae61e492b786aa0faa424c81f10914ad61d49264a48f0e9492352b38f724992958c5bd22554abe1d483eaa55b10b427452ab8b7a4a72954c48509694a9e36b87a8a54b04e42a252a3843e4432950c6c50d7e189294fc3b90f4d4a763db912aa3d30f1c8f4529b8f7249ba935c8b30a8923ee47e870b0b0a49ac47d5299868a0f9a94bc2c9252b07dc17d52938dbe1ea2948c2c905fd4a3e2cd84baa51b1914214528b8ebe04e4195528984360c92943d061063d4a16429881aa50716f41f152818dde0a82456c815115949fe08f82fea4fb07dc17e527b874e496293cc7b924ef0d841f7527580da0082939c6df11f9020604082428c37183430d52698b7a49a2938c7b907d949be1aa83ee91fb23f43d4526d8f760fb2935c893093549a63de912aa4cf1754815525b8ed20b0492d5265878e0d241f55263820e06ba930c30324bf0e1c13c525d82560f8a92dd0eb0f5549661e483ec8a4b14942d552578b7a470a92ac7690f4d494e160885a916722cc4914803901a200a30dc61b0d9549461e3833d2025493e09c875f0651493610a829ea49716f482e52498b7a06f2923c3c7068e0faa922c0a5019a0ab40e4924381da49063f7881ca47f18e490651b788ce46da811c06b204548f63328210a3df01b48f7523b8bb2127291cd09100fd238628b88e0a46f193423488a2a46b19643425233899212ea90ec64d2439468e31c91a2a4631764810522f91621502916c047084948ae316920c8d571934026842a84b31aac12c5229805601fa913c6f70bed48962d5922381f6143a910c62d0ca61bfc8f0920ca43f155422c88e2a43b0134214521b8982153e2a785490b55486622b88a2a42f14c43e3517d8c7e11ac4514537809614da451c0471145135626a917ca287197c8a1521385ce484a90ac6390825484e31b81f4a423121c356485985920ca219dc1f510b20cea907c65f042147568ea8412a41b00bc13190baa41700d417281f4a4130174187916c90c322a44305205806e112c90281f4a40f0b241e68328a3c320948f05205904a236c88c50f78a0643da901c5bf2335480643f87cf03e9) (ReplayFast.packedGroup 6 0x328c0d381a5211e31e46898653230631d446c8c7d217a457a636cd13186e31b437f8c8b1947328c6434c578c8a315a651cdd118c5322e68980e7186d31b66428d13186e039c636862d18ea31f432b8055228d32166898c3718ff039c63f4c758996344c631c0e501ce318a638c5a90b3e137a637c061117d319e2648dc498af12948ad4b978d4e43425bbc1e103c608ea5b8c64510f92d4e0d281a30aaa05b255bc6550d0925460d281a70c42442a475c64508d221f625284268ab30b9c18889d688b706940d391648323002c00683890b4a1a9c88d4103834a0e0c1c481a302da05d40c88326813b1c7c25286d080630dec1c6827d0062116c6ce8c710ab23634026804b19ae010401189511b2a36646a481f3105609a40ec8c43034211a44758d9107ee0154227887d156e040c04e87ca93531be43404951809a31c4025837b071a09f46a48d9d04d2335c1bd83890f1a369418182eb16b123ae26580e1194521f647581f28ab3116c6388d9d006216a42cb84050c62124c25e855904d2352401f8c43004621f4209887710fe40943f0804919ae00fc6218023034a068c91c817702f205fc6798d89225e05b411283070aaa359488a8d9090fb0e341c1838908a211346cc8d911b2a1324334909d099608cc114906f1b4236a41978ca31b1235941478311172d15662cb85a9080a12f422d8c711b3a124c1bd838d04fa2dea22dcd3306f60e3413e803108b6267461b85590082347c2cb85a9008212f401e803f04ce124c4a88ce30926165c2d484bd06f60e2423a84c916e2337c2258ce50f1a0c0c3cb887c92a334a423a84c916e225444d3cd25089634ba4a8c041007e00f43c681a115720dec2cb83890b4a0c0c29c8b51021e2dda2acc0231862010401f803d18f2254463689a719061e346328c6d18f20dec2cb83890b4a322c18185390ab1269e31887051132209446d8c7f099231f422586570d0526760738c6891d720ac3ef923891cb0b9c5ac489f87ae2db243ec5970b5212f45bd84931b5e376466d82e916b11f0e03b866d8f2e08e22acc51705d62d4a22dc45b0062008c33687c311d6099431990bb1046209c2ac88e910fa31640208dd490fb23ac319826505060e341c186a10df61b9435d865d10fa010462b906f1b8921f61c68383189641bc62747c386f60e3413e828307060a942d48597080a12f43e1887d0d421bec4ce8c31113e313c472906f0ab2458c625499d807e342243ecc59007e357a3e1c6310046068413290bb1046209c415855911d221f44ce8c8718b2124c01e8ab90f86105a4cec631080a1a8437d86e5113e1aec32e931518ad23ae475804d008230ea475cc47007e353a336c45b0062008c47589510cda18cc85d88230ab20e341c1828301ce31fc643906f0d421bec372865d18f923ae1c6838308b60a9414181a5034e423c0738c7f190e23ac83786a10df631f432e80550dca10dc44388f491d731e422688ea91ef132c70448eb98fa132c63f466d81ce31b2190c1a5034605dc0bf81791a9a33bc190816a88b7116c3368d089173172c139466d8cda116c69b86a112a21bec31981f3104e23a435c466d91d60dec1c6827d0062116c69b89510b2e167c2d485a51172008c6368c310c6642ec41190250cda31bc398c053228519b635086fb18da18cc01190bb104a236c41187fb03b2002c006837b071223dc641866d045a31d44ce8c7907ea269c46887310c4a18f43498c8b05fa0b9c5ab49a78cb61974647866918f9267663a8c6d03b2002c006837b0712012c31f8c6505f618941728731133a2d0437188d091ef194c341844908a2113c63c8c7d0096487c471906918ca319c29d830700a205e48b348eb98d2165c2d48031008212f41bd838d04fa116c69b8951034e068c47581f3104e23a444f80e301be32aa475c041034e068c6a78493168a0a2c06f8c9c8f870214673810914c9116e69b85970b52069c0d2908f097a00c41bd838d04fa012401f81a7034a423c01181fd08b61f0c0738c468f87099c0d084930c62227c5a28ab916a223ac144887d0826105c0878cd3186a08a42288ce488b71bec350803f034e06948478c79186218c422d8c6f0452320c329931718fd116e144865f00a623dc108403186f60e3413e85a9034a0e0c2cb81a70062116c0f081e9211e1f0c01084bd07fe269c4d48267263a321c63c8c7d18de4c6c15086fb0512320c4e682350d3630c422689be9353165c2d484bd071a06841c18c851c3a4c8c1508d7b0512270c0538954934f34cc1bd838d04fa165c2d481a7034a116c84784bd03c200843e181e900620e0c98e82a1134d116e018837b071a09f40d28383034e116c4a889a90542078c4d98020935325444d3c999122e16a40d2859f034e253c0f1802112cb0ffc274495192a24c64642495184c6099c6ad494f929e0a2c1438d7e929f16a42cf85970b4a327c1448cbe922f069c0d180de88b700c41bd838d04fa16a40d283830b2e069c0d18d9d18e236846a4891704d212f41fe802103c60a846b28999051e037c651403186f60e3413e85a9034a165c0d380311b3a31c43e18d4904d2245c25d84bd07fa00840f186111aca116c0f98d911046199403090250422068c4b884d1019a328a48bcd4904d206940d389a7092636546c683fd0042078c308842708da11ac11e47c398e2))) (q (q (ReplayFast.packedGroup 6 0x96c13a887f19ce3c5a68fc48f1a9933ce69980051a9233cc2478d1f20c6353664e8ca29a930114002825b1a3e209444c8d089a3f347c44190991a49347e0d381a300aa014c0278d6f195e0a7406f4cf3834202f2673c7cf113131a604e8d3318d2364402a8cef0046339a677c5a90b3e321c26f4ce78cae34cc0d080451a92365425680bd04b633ba634cd33034231a402a865719ce38242568c87017a008c022825b1abe33be44c90bf086d339e32b8d3303421bfc6738ca321c202f40118047008a096c6a7862d23c1339e32b805521fe460a634cd33034237c46f284ad190e31a405e8023008a371412d8d532306421c44c4ce584ea3c5a651c4ad0966372264ec62b0825326610b829e992b32748a88d5e88af115c5b84c919b3211446c64c8f88ae1294842495180962542643c4ad21c126660d281a71331320e0d281a70c3a187c0104c7d80c6477a636c5a90b3e42e40184c69808e129c8704c63871a0dec0d081a7017202f462bc04504f121e643c9214988f06940d381e300ea00824fecc572175270e2d481a10b2e069c05e80b7008e12d24dfc5d1039126f63138682934f407c1ee49a390d60f624aac84110dd25460d281a12295245e38f84de813b00c46898c6901c6039c64c8063186d00c60188d13013a34a443e8917089211dc2308951044e31a468f8d2f1a4a3434071862b18de32642688d3692a30274694891708ee11246898c691386038c2688c98922f00c404e8d2910fa0dec1c6891704ee07e422d81fb03c225444aa86c10c4a0ffc11882350d8e344c1c183e719de285415e89fc922f00c404e8d2910fa344c0d28383034e245c0f08647007e08d4104802107fe405467789fd056e269248bc031013a34a443e8d1f1a260274694803110fa255463489a3071a0e0c07189169347123c6848d1f006e18e4672923e922f326448b84d109960a8411789a692ab34a4018837b071a02744aa803f04ee268c8ad887d1a260e0c63489bd054a0a84265822f19de270a4dec9171379268e018809d1a52255401f8d130c76268c38a89bf138734bc6348d09244234da4dfcd290062027431d887d1a2633bc2658c69137b038c64c49a380620dec1c6809d12aa00fc6234955834a069c4aa89998c1e1844010495580620274694838d034a0dec0d389bd004218744aa871f046a318a4aacc69034e06944de80210c3a0ffc018809d1a5221f4689837b070626fc8ad86cf0e422554115822707d226646368c9504c6355c6a68d6308960f5c4fe499999a6268a4aac38d03420e0c1508917129e25544cc80a7138526fe63481a7034a26f401083ff006202746948d130b520e341bd859f070609dc113823118fa26fc673887d09a2328a63ecc7d09a2038c65b4c7d87fe16a41c6859f0706339a4dfc3ff071a0e0c63e82a1122e253c64189be98fb0ffc1c683830e2a134414f8c7d1907112c0718cae98fb0dec1c18a15137e0acc1f389fc937b00c404e8d2910fa344c1c6837b03420e0c0f081e30c3e09dc367915b0e3e1c841508917129e26644de8953138231b40538c83190e3244225879f18fa0cb4647487d8c8a0104236887c99df269c68f4ce78542245c2744ce5a0b6104a63cc3ff09bd31b66368c7899bf04246654cd39a8a0f5c68c4c958b52167c2cb85a518fa098c8da4c85834a069c1fe8041004131fe30f86d298db098c6a74c67871a0e0c0d381a301be136c1504c6384ee1b3a62cc42d18e1312e31d86a70e221b32623c2770da130fe8348c358eea0ca2619d069045a2e361c183890cd24274194409d813a313c689809d18fd27ae2658cb6813b312c6978c33071a27ac1bd809d04ee2e340f081a5034e0ffc83d4c3386f60e3404e827713d60e0c114899d8542245a44fc025005631e204ec0311a2602744ce889e9863347c2268d24971b16a42cf84e891cb1c7c368489f93d630c4689838d0706227c15089171929227e68989eb006218ec38f8c310d9a069c0d2861f0c3a00844728c59045a30c468982291876098c3c3889e91cb2e341168229188a316c1bd838918760bf413188e4971b311c62d863518b20e341bd83830b2e0e242d28c3f05420a2448b8c3300b2318c0248233186a14e417f8b8d1889318e61f8c3b241a409c8a14b8d8a2e0ba45c64c5d86860bfa44fcc4506f60e0c63083e90e02227a62bd027042127ae01886a70e2a27ac62b863b0d99315e6258d2e93d7312c6978d13189600c4353837b071a09dc4f581a7034a07840fc802118a71a7450e49eb834e069484781e106f60e0c1c485a50992315c6298667045208cc3c88783223630fc622832707d231844f58c5c98af07841bd83830712169462b844d1bd2199c11482330f221e0c88d8d6f1b660c9c1f48dfb13d637da62bc1e106f60e0c1c485a51b9a199c11482330f221e0c88d8d6b1b5e0c9c1f48de11bba27ae18883d713d5312e018838d034a0dec0d38c6d18c63214625908f04ee315a625c4c9189611442278c669897312c2258c4698eb313c2288dc898c732146368d1318ea113c0738c7d0996318a651c0e3195531d663a8d131862316461d86ff0ca618b498f922a98eb31b468981a5034e423c63a8c31188e112c62584cb192b038c6194c75834e06948478d1308a2039c63c4c6d9a2630dc6428c6d01ce31d2645c04f00a2420c64a4c759a26) (ReplayFast.packedGroup 6 0xa94048927496e30eac5b84b8d87560d640fb8b71a4be49f2548c48509da12ea48bc91709c927ae025852925192676277919a929f028c0d84917a1f201bc26f49158d321c9a47bc3b30556091c1ec837306120a4244fc04504ea082243fc4850b56128c27248798c862e5a42bc223093919b602991688a07418c41291a289cf46dc2eb84670c7e430c8e285bf0a06139a334c0370c7210522d2c5bf090a43da239c06501f2062c0b84321834a069c190410380e645ec081445b85d607d2081c5550205104e8648210832313ac88e40bf894a1b2a04ec639006e02fa011c02308e6199c034846508b6111c2b5808880f746bc0444023804630dc04e807b1a66199c20986690062426c33680311a6616940c8466d9bca112c6e4466998fa104e333899d1a65027604e8d2e80f702742d4859f089211cc23884750cce104c6cc8de900f635dc27085a90b3e245426f407b8cd2069c0d1806100b632dc03d80de8cd3019c0318d7700b632da333c005007600c2209c667082516960d081a70b49199e69981a1034e31b42d2c275016d104e6368449032306840d380b9091e02dc12d8dc90c56064478b42f180c223da0c8c037082502fe47082eb2401027634e802306f60e0c1c4809d04521e34117822d0f220bf46218c5b1876318462283e905ce0f5c5e3409d817e34cc31d809d0d4e199c0c885a518961e3401882750f061e5c3658239095a1bd4044904d050605dc6b98f171c2236dc67e8de51c1a198442b409d813a34cc178800519dd11ce0118c3688d700dc31c90ba85e300c4235803b05e111ae6998031017e18ec0118c830f221b2c2568d950cd20e341c182a1006206941bd81a7189e253c01d83ed046e334c4dc89bb004102fe69987110b52167c48b404f8d8e02e2011cd330b52167c0278879017e19b448b8d33004621e405f804f08d619b431d85a90b3e11cc03684e888e711240188c8308e519b6224863b0d4e1c442d2803108e71b2c84d84ad10fd11ae699804f017e01dc23585a5189611cc018446b817e31c4699802310f202fc027846b186102fe04e83ff0046311c0278077034a069c05f806f0042078433640bf9a660ffc0118c47009e19ac1c68383053e227c2d4859f09ca34cc1ff8023188e013c03b81a1034e12b423980be90f3008c6998879133b321c04e4879933a21e4692499d80460ffc623899d18ce32ca4cecd1300de322a44fc6a70e221bd243cc04f10f20094013899d113e453c632499d90f200a46848d33004621e401581a1034e09d465180be90f3008c699809d190e316404e842d1a66013c31d859f0d4e1c4436586cd091e12b413a8f17223a24546b98879194524560d381a3053a01b406f47c3802a436a2d2c38d07061a9c38886670dea16942688c988b4b16a42cf85a50de9104e209905b2175169606d84e088d711ac5b844738f2e09d411c40238046344a03dc28311ed008e0028031008a011c011804f00f616943e1891508e608b44ce805515222e340bf8c9300fe27ac3ed90bd19292e360028031008631a2548c0e5194d27ae3fd817f226e20aa4cec0e5195d11ce699804f00f616943e18915000a00c402280430b52167c26f837b0712069c0d1871f095a11cc3c684fb01be1e5c3c883030af208546a28d191a6e1c045484915800a00c40238c308f8734cc48a804e8b4b1f0c00280311a66013c2d280050cd2039464f4915800a169401847c384161f0c02748f78cca24523e1c005006201143e1487f9b9211346f24669871a0e0c4ce407b809e01dc03d820b05e1169631d86a70e221b2c05986cc80f7013c002838d070634342d2807b009e00140188045008619a23fdc639241519a6002837b071219a484e84630f2e0bec5c68ce31e2e384467e8db705ca0c4c5da42f1800a00c4022866c80f7013c0028031008a010c03d82f08b4b41bc619407b8892235c69985a500f6338a2d2c71f095a159427d407b80f601f422488d70a763c5c334909d0c72384467e80f30f2e36dc905831310461fec0a742f1800a00c402380e50b4a3722027c0771a660274027844921363244178844f08a231d46558dc485e3013c04e8d330892426c6488dcd089a0bc46f4432183c2011401042f181ca27ac700404f9a5e027403b8d330342069c43f83ff009e008c0158029004e311c65182f1017e23dc672404f90fe32fc04e887f009e0ffc1908c47008e37246c68cab81ca16962658caa8643027443f804f0b4a34cc0d281a7199e423c47b8f171c1236546b9862d0641333e6338d8d1927039465548f78c8a48622d2cd3319460014870404f90fe0274699804f000a01bc6438cb2809f21fc65f804f0c5621fc04e80770b4a365447b8045047923de6438d328b4b319c0728c9f0b4a0c8602988be809f21fc1ff809d188e010c68980e5009e338c2658c92809f32fc1ff8c47008a19e403a862b1a66068407285a511ee194c37f88db11be45fc83188250fbe0c8468f807f017a013c12d84cb11323c5a65fc4db099232ce6ca8c8b81ca32ca634ccd701ca324a47bc5a52306344a027c04f191632ca2d2c5a90b3e165c2d288f7197d0c86190810b03e90bc66a78cdb0c8e09d410482f1048121fe04e8d3318d221fc011802b0052009c65181a1034e02fc13a8d4f199e1914298842a90ff34cc0d081a719e602e464380b71a3e)) (q (ReplayFast.packedGroup 6 0x30b409b82bd07be21a480c8c9f1852468c59e8c831ea135ce6d0835b148a290494a86af0d7e008c89b82191ae54a561268c33875630ca8b1cda1049a0eac1ad8a4514821efc90681f7226e1a641219043091e09e410c808521c21afc6b9c6c525421d546b94da187560d6c580839b148a29041dc8bb11b420b248a89163167a306440c880d247e4a5293fc75f249f1b5c3d54da197620ac4580839b077249fc6d08b3d1832206480e880d10d2253c1ef8c1f026e1b1c95d924ea4ff0d6c1cd923f101a21ac1ef813703ee1a640c982429b432ec415883ab06b62c041cd8a4514820ee46d083df026e07dc34c82fb048602041bf838705960214010818f208602440e64da197f22c0443490191b4204dc93f4da1873621ac406894f183e1b1c95d81b10b6e30943ad8da0a577026c952c1f704f54a4e1ef8869251f406493fcc9f247949566439254a4eb026c05281bf24c7170c60f526182a2443a18ac31521b7436c40e525f8eb207fc1805005970e091c05082b107360d6c1ef900510d616dc406883d184a2df4135925d8eb646e292ac5751849493e1cd8819101a253c0d88c1f0b6e1b1c612875b17194936363827aa48b07dc180523f820204940d785b7184948f62b58c28a4730bec1c981e9048a09aa4aac95525b148ce85c894ea4431d7c952521f83fa0bea90ac1fd06012df60808125035e06ac2db80a116f948465cc8bf916022ec45c38b3d0736091c18a520d8756307c3638c32862b033418a4abd87b2324c1cd8abca4170e6c4a7520581864b9a6e4cdc91249480621e84e283a7074c04281fd25ba1e3412141d3875a0f448fc92c1206243d40e951e18dde13bc39651df994e471680d81c6a37f329c92781c6a35f176c37791aea36b203415b91b4a37307a418051b590d60f7a8d7c0dd25cd38260f38e08a0f34b1483c89bea34705640ea51899a8a351c81b517f8b1e4a3a8b4c37f05f5459e1e78c4302ae082c14880c3039945962d69032a2c7068c1e78157065235dc8afc79d04a20e4a8a8c3ab040a1d6417e431583364074422831510b545362eb92e69833174460c428182aa0a02700c0b51c01452e09c810100ee065a885c09b2215451e34c8724a21f036488751378d3207dc11d512f87820722885c3ad023e3802880c0db231140d60d282cb20692fd606b8bf4a1f7049c97650f783d20bea6e2c0cd0782371286fc8411021436e40f884710d223da864d0f9000a43d243dc87b0d7542fe08b8127004142e682383dea167055c0ea507ba03e0f7a82dc3ad21f52c561da83b71629403e984849c975f0ac415e8bae953b0e1c1bc838d04a9020e10b8083047d296654e814d14b138761c3837905f92fd6068802092cb10044b24b23893a40fc0b84a8395062fd40a18b229c2b0b3439f4e11900e21c2706c48b0d5938261658020862b0a4418a81c29c0b030c0744e018b8606fa6fdc21701ae0a8a6fbc1170041270e2cb85a9138612ea6f6c3e31bda06f212ad04b04aa0e4a5a4c2b1056e2d226f8c04522212e661da8b989bdb010c05d4de9875a37960de83e3008643d26f0d0b31e692e661d98b989bbb0b341c94c19819a072257ccaf9129e30626bdcd7b060531e62008c789bb3269c8574dd5a03e0f626e8c12b037d32ae2e08caa9b9b09449084dc990e60f726e2c5cf039136de275919a9b670ebc05a827c9b5f0f3c1c94da983ee30ec17d4cdb875a336a6d2c14d0b9e071a6d0c3ab03ee49826cec5a1096936661d5812b016a06fa6cac1ff0485364637682a09b1b1bb43934d898dae0a4a6bfc6251aee08841934d7b870e09fa6bbc76f0ee618926b9ccef06fe31a26b7c295108a21a26b5c6e70dd618926b2c2c90a59358e1d683e29abf13cc3964d5b83ee090a6abc5d709c9354e1d582051a9f093413c46ed8dd21bb43124d4d878249126a4c3c3257526f632c89bc9a6718e49024d2f8896440236ac0070da931763ad8c5c9a3f0f0c9494c71890a31c2689c5c720752ade3148ab688b718dc22d4d0d8b9e4c4a67ec3ad24fd33ce1cf9262804b009491c4cef875649f2673c059229903de0ce80f68a030fec28047d1833a1f423e4c19f0f91023e0cf808e84970774125483987f220e23fbc3f90fed120e1fc84828feb0fe43fa47fd82f61ff2659c3a11965329e2e88ca6993f0efc64f4c958ba63252548c5bb1521339601b921499c7018491e4b5380e62d4a470c03511c1336e2e0925c99af01cc90f4cd387963fea44bc1a1112d238e1d481ba83ab176c0ea489f8c8e227a03ac07511c5333e02690de997f0f2c97c4cb78b621792659c5b9262132be2dc918b262132ae1f181bd0122046262ec2c902563172653c3c50f4d328e10a910c993f173492a4c998ede1dcc9874c95890a13b42724c9387320adc1ec4c918d6a403a645c8db156d321e2db92e49907174480e9019038e0c4c3d3494f8b72253a0eac3d101ba075263ec7b318eb17242f14c71a37212da636c24d075e09dc13c80af0152008410b823b04721c4403182a298d3319c312879b059a40d2633c2190dda2462632c1410bd131862e385b30bc5316e0b391be87e30fc40e34c59839249040774c4f8b9e050c0e34c4b8b961ebc2f290a711861b5c80e90f101860722623c5e3214a1e9a622c3cd2499310e0ab83cf064930ee1c38377186707dc13c4bb58542) (q (ReplayFast.packedGroup 6 0x34b60418c0b24a234b459e808318162fe41de8dd10f7230b46d08bb11c0b0f2480a4dd1810635ce1f78c0a9a5b020c60583cb202931b6121823b00ce43ca2ffc06723d9020e1ac83d30bfe04dc1e98c6d17620ed42ff8c2d148a29040408aa1010606841d58d2d066e2fe41648cef22a21d546b983cf167a368636f8c191b1b406c9624d73a2be18946bb821d064d354e0b192889a5b0f4c2ff8c2d057a3ec41e985ff0f7d31b61e985ff185a0af40408aa1010606847978a4514820cdc0e18bf898d3173468f45ff810606841d585ff049a2904522887903ee09e435f8c6906fe0d64636811705f5241e126825490f31b146a9425587a209523d0c0af04ed17fe37b80830756096c04082d7154229045228bb1056207dc1ac8699226e090c03385ff066e1e845fc45ff9f2a3e9c31681f1104e20a441288e9120e236c34085fd0bfe194432a86530d721d2483b8faf1f563ea47d6876f10f1332609c903a863b211442782930f3e0c725bec77502ce0ca255ec141063d233609c849c8f430b2410e8cef05f61d5409381172542437413c45a98b8237422c5c5d1215d0bde05a85c32335020e04182bd185a020c2c585a905ed070e1649151206e1e6c0e145a9879a09341d581f7067e085413c89190e2208ea2c5c3ab0102162c1268aa1148229145808bf9241a0e6c1d981f7129e09e440586af0d8a1afc80e802318d20f442d446ad87660cdc1ee458b81060bde1588bb081070eac1dc82f7026e162c16481f7067e0bf417d810116020e6c1ef875b10d6309440680828b532cf42e88141038d162e04082f7026e1efc5508bf9066e0d647a8431582823bb2185cc1916790bde1ac83ab05ee0b245208a4522a207dc6779137043a1d54950862504a209e217bc08115422fe413fc3371e5d0956377907283a70dfc165910f2041031e36b92048183462c0d540838b6e06ba040c3b91482291406081a1075a047c0408b8707320adc93a835b01060b2467e82fb0eb21d540f480c717620f346bf879d0c260952063c247018e20ec1354083818202045c382b7075a047c93a835b0732291452083b917f2497c04187ad026e1a6413f81d3167a0bdc3f4883b06150bde2e8901d038e053491e41d386b6074a13fcbf9170e0adc1cc83b91762091c13f8b3d03363064066831484ff2e1c5d8824717f20d6c1d6811f24ea0adc1cc83b92062336c2c78593184a09fc649856b18520bdc3f4883b04d607a417d837f2042030c0764587a0d247bc26f42f7915e40645c38247077217343b484ff0f561b5c17b80c3039e13a409c842d0a8d0bde457884505220c3c2a2427f848e0adc1cc83b902ee21a4435886f115e20f43f792d904d618cc0f482fb057e0dfc3f192f9204212742c3858b1a5a332461480c3027200cc3b480e9119a151a041c3b9252502060608a451482020c15e80811859020e1ad80c1023e0eb494b808283870b2481b83cd0f3a35fa041c35b0182047c1d68e01148a29045fc81c3185a1efc09b81f705f60dfc1c382cb04fe2ec47df904309f602a4057869d0106008213fca4514821b7c94787e911f21c2c357827f013602a405780ed0042030c0668b3d02aa07320e1ca45148202061ad811f075a07dc34c82fb048602041c382cb010a0084054904281830ee4580839b06b635cc5c382b701820bdc0e1813707be21a4859901d20322cf42e88ca7038e1d7c09c92d683870bdc16480c106b6070c10a8ca30d32062c120430d8bae01d20e1c0c105ee0f341648d73170e0adc1ad8b0107360ee4186880b1022407442085a906f208546518c43053e04e459e80c3038516a61e682c90142291452090f705fe0bec12287590eaa07a43768d7f04de1e7435792390b521ab2186d255170d0bde0608d73170e0adc580839b07722fe417b813725250bde5808b8701420adc1ad839b148a29041dc87a1061a1a6492f837506f249544058811101a40643f7884110d60f7c3d68abd0eaa0bdc3768243054a01dc7024abd86b60c043cc81e90ad61d7c1378c290d5e173492787268f432e1c15b835b024a1a642bd81931e6e30541218e3f08a24874798430d970e028415b835b07362914520869924be4954408880d0fde210443583df0f5a0c2e18587551b1a1abc13780f103d201dc121430b86020bfc0f482cd04de1abc6c640c1960235cc5c380a1056e0d6c1cd83b91762091c06082c9018e202c41d8b7d190e09ac92e8c24818f40744228c1922ce2cf2060c3b9160235cc5d88b87056e0e6c0cc8bf9018e030459e92111832033486d40c187722c048028b87048e0adc1ad839b06ea36840608c2506131d6c092830081832e1c1238b01056e0e6c0cc83b9190e202c4069003108a22bc42d886b11ee2af4061830906160c34060829318521e8481d4da1814207a413588430aea400c162cc871849031e1dc8b01170e091c05082b706b60e6c0cc8a43147e368455e90f7247e202c4089003108a216c3f7884111ee0b14163830925b209ac06380cb052618cc37186e110ca1f2c01480f0a1ef02840cc90f704d607a417d8301057e1d6c42d8c251016321a87bc1991076210c42d9003057e321c17f875b18493686050819910d221ac42d880d107a0afc5be90f704d535ce1ad8da11ae6458c3df81372311458e10a91369ae736841ad8b0107360ee45fc91631ae6) (ReplayFast.packedGroup 6 0x4a5259cc14702822ce29a7c6d701860a8a9a6c1632545081e093820706014d2e6e487a8a69307940f182a0a67f440499f431ba50a0c6a9a3c7690f554d1616487590eaa35fa8aac79d22a91bc637886f30c494d0e9989110862f406418b86d725890c5e1de819b203a40644df83170186216c12282a4a683058c0ae8020a67f0a8c982821f00410c5e1df85d1194e0c5c0e34ddd8f363772998c043008a0c02846c5bf211909662c9848d1bd9025604a825884ff0d6413f532d92aa485287dc5c3075a43ea6afc69b1abd4b6628585aaa43f0eb4093921ea4830c4c0c1521587320f7a86fc54f0bae459a47dc0a50d6a16d447d4df784160c926c4c20b1b111f5e40d830b900a0612162ccdb075a06842e191f9112e1b546fb427f858a1f5c185827f0f7e0f2c1d683e69bef37dc6b14b1583c2079c17e427f86161f5c16283ad0342020c5d88a41148a2e1c86f82470786176c3dc8c0b01022a8466d8c2504fe307c2e184ef112e1b546b18b15022e443c0108073223909fe3d68083170e0e641ef886b114e20f405285b504d607a413f8bf905924c0417e82fb1852416e3a0810125bd2df61e78b7c9f4f1d6c82d4b15822e443c0e7430b8fae1eb41858bb107863e9c59e430b8fae1eb4041921511fe490458a8b8707320f7c434901d06162ec2931c0c30dae4532920d215181546fe2e883c5237d437e86f8b86a37f407480c91bea42b1ee43eb4d7385f6192c17f4b498ebe157a421c3cf064d1f5e1f78b490fae020c47f8af91ae6020416288431e5d074e2ed81d2a4070eb40938301008a06da421caa1148a29042ed83ad066e2fe434c82c918ba1e6417e82ff0eea1dcc3b7804903fe045c2be86251ad6443c279848b09c920fe03981708faf020c1f788ff15f22ec41628cdb01060fbc5a48b8726860eb45208a451542309490187591816291452083c30e82020c47f8c1f014a16d42ed933d242a451c35786d325b2122c41f8843107a139445487d710d6030c64980e9066e05fc5fc92df260230a2901c5c3112e480c1f152158b6a13cc60a807d080e03c43f58893114e125c2c48518a407045c9a04d53879e354a6d7c2c91b5d2d2659e808307de2ec41e182c5170e03341d68c191692026c052926303792d2692188ff969223fc5cf4d0da03a343286fc2ad1761423e40d880503012e1611d824300ce41da5b5d24101d123fe15882ad16d523de05e8e8a9077437c13842c5858a2c02191c12324290b1604188ff07a62d2457c832301064cb447f8b4917620f4c04083b50736020c5c38247107640745228a4103320b5c60c885b167a0afc0d185db170a0dd41be90212472127406180d311ee4b9465982c5035616b460f85a5020212142778b23060240fc8f5908f008a42da500c4ef240523fe47f8c0a82d701ac0b5483b8742202c41d81ab140209aa5c2c3a105fa0bfc0f48101170946e608d82fea007091c1354b85a66206aa500c10123710c8e5808b8501062e1c5d882ad14020c8c57cc7bf026e3d02500c0a10742066416b88f70eb60b1247bc3c3048e0ab44058811101a400c422885b0fde210443582950522077c074827104d61b8c37080530c6600a40fa8823204a45b416388f714022342191c0c3170a4d0c5d880cd167a176c810837506fe46c43ad832303c2002c85882fa86471d6c0618083170e2ec40668b3d0bb640841d883852362068c15680a107424cfc57c8323101a21ac1ef8c0aa67f176c277933f07fe4472191c75b017a171481e933d1d1a0a3c3cf8e7d06463a429a1c08118154d06887933ea6730f0c36f8294a65f0f2c810532b8b7e12d25c2cb0111ff020c5d8932b170a4cbc12380a1185a0f0c36f88ff052a211499a48ff91fe4ce299fc5db267a4b9a47fc3cb11fd4cf63ac87551ad54cee2ed92e6a6574ce41e5932aa6732ec404183c3265e0ab49968b3d019a490c4df53378bb640aa47fc0c311fd2be61d08c8715f14cd63f480ec970b0ad41568b84a6671a643975331a1be09aa997c083170d4cb65c380a116014cae1d287b907d54ba644987ef093603b423e92e8a6530d646775327a08e0f72874c04321d14c9627d8f78a64713fc1f8c5cf07e123ee15a83c30dbe23ea401c80303114c662db9318a64343e400290e282ab05548d8531d8a16157a98dc5b707364c6608481aea62f407c60c53158f8641da989c3ab04061e827d6c3ab04063eb2988c00d003e04c2976c3cb07d519ce33986f4a3bf1d7c09c91dea5bb028c0d6459b8b364a5e0548098a52b1bbc1515293a21e46c2947c6c7251313bc39552758a121db43aa8e14a4c34a847068624a4bf1eb41f751c5878a17448e292c4a4bb3cb41888f50a4ab112c7344d8d878a3632928c2c90649493e2038e42a47f176c91c523d828e3bea027c04f04ed48e624e806b204148461d58127015e06da906d019193d48167918ea5051e3cea8f6d10f0399468e2c7859309d1459e24284e8a2c710f487bc5d709bd43ce1c38276a1b700ec0444d998b823662839c00701bd40c628785aaa037173c1e28c9f029a47126d0c3c11b4140561778392a00b176c24e926120413efe1d58203024e0bea696c06502e1020e0418c0b06aa34b27d6c03b04ed3eae3af87aa9b1b093414f891901861b5c6c689be9f4f36846164f958f5a0faa6e8c221054134b669687ad1ba1))))) (q (q (q (ReplayFast.packedGroup 6 0x50b242bc69b06b2090c0fe824100da1ee427987290d5e008c3d683ff087a15ec3c48a6f222250b226cc4d907fe01b406e910f10ae05748344a6f818650a406980d50daa4fdc79a8a6f160950c62d985b10b5e2bba589c04d1625311e2e48c46a85f0eb40938047036d50b6a048f34a0630b2c818542b8f160c0a818c38b059a40c2a14c3ad1c120bfc17e81e1217d509e2e184b4a31b07848c65425856e2c42a0cc1e12831508e8428300a843028c5524d0d856e0ac44cb4a6f8b9622e413983c10bc62e745378d0d118531fe3088c7e8fb3172c3ec81c4a83f3cd40728e468a5716cc2d88af48a4b14ac292541d914e1462a0dc5b30b5e2bf2a0cc1e30471505e4068cb2a82b3c4c1348f4aa8271914211541181ca038c716540f8982153c222940d98c600c2a05c39b07322afa6bdc817038d048e2e587d9038d04560918115221d2c4e1d58047009635ea582cb051625502674380e71c8d501e22386150a1d5016035806d24a1500e2d88b34a80316c460253ff85160a1c79353fd90ce1792589cb09055a2c4a17bc6c709de0bda582c2b705622c129fdc3c111714fe61da921516214fde2d885af183509ce2e583b704e54fd62d084e8a7e7219c2f353f180fa114a9f7c5c70a814fb66599047242921360cc810f109a4d929f5c3c1189d4d7e0998ebca50b043c9af936486370f140a0831b0b152a0e16093d294b32964541507386e24a143124b3980c641cc044416ba6de05aa52ccb3914b11e860fc87a0a7cf02bc08e81b690eb0ecc43a4ea59cfe38fc0708ea4a6df005c00880dea50b1f0c00d80de9da30b9c1728ed0a4b70b041de92848533170c08e93e682a7054c14c43db87b6327a466c5db1199403e123925a8fcb176480741b383324dbc3f281b29c030ebc70053e9879647ea9a3c3bf268d4f260668c5898330f0c60c5369879a4da2847d08f038d2be69e483d3185a0af457c53e7816206e29f2c39707322d529f1c2cf279d4f868358b3ca7bf059c0ea5391a7222f729eec6af0e154c5e98b83d8a7b714242d553d9986a436a0aad10f02aa00829ebc50b01fe0e2c2d553d582164b7a149c7ab0ebe0a4a9e9c247073a1f8a6d9c6c71b652af6160833515794f4623a9174a79f0d3465153598bae4d646ab4007800e005c09a53cd8ad213ea9e5c0af037d4f268768c0aa3bf0f3410a83c50ba2328c8ef8326a78f1ce43ae51d38752474a1f5c35f07d54f1660f8b870d6a30b29d7c1f9275d37561998dd4a78708ac72853c189a2466a9dfc34d064d21d61998874a77b1bf479b53bb83f608ea986c757261937de1b1869904810dc600c801301bd0afe1b882bf1bee0a429dcc33307b14ede1d383eca76b0cd418f52538776494a9d9c39f020e4d7c67953b1808604ba9d7c0b304ed4eb63d6927aa6b70f149ad53ab85a20c9a9d4c215079a36328d5c58f23554e9e10a83cd12314d2e1dc934aa74b1184044450d8a1a1cfa48fc3bf268e1da40a3891ea7471dfc3c4873ea2e345c411c53a18f360b4c1c9539f802e002405c5079a03a406483c539d81ba43c29cdc6d70f454e6619a82eca72f0f248735395856a03b294cc3c725314d1e2e69346a4670e6c91953938e5e1344393539186662fe27dac4071f694e3e19c932719e54e360fc808504854e2e27791f485270dc415f8292a71307e4059827aa70f182437a505187964142873c3a721cd04360a3810ca70b0b3c19451ad87ee46b29c1c14303094e0680e90190d1a4b1406193808fe31fc41f04e75821e39d29c0c6d70551415e82b81aaa6ff13bc392537d88a21a12335c66b0c494dee1bb83288fcb0b9416d87e504d54dbe1ce936ea6eb0b7c135504f842a413a8d6c061235a338a8ccc3c50ba20f2410a834526ea466440f87ad12460fa41bb8379064e49fc1505335a66a407434653798f5a43b29bbc69d048146661e68215068a4dd440f8923194e4b143af86d723314dd61a283c50ba21a340e380c302724af695e8c44a6e71ee487652bd870e328a185c30b101d154e021855285330b3c651409585320252426c80b101e216c42692bca6e30d141f7525b87761b7c2e6925aa6df202c408885b10824db280bc2150796405a149c32704160a4a9b6c37105b209aa086c3bf0ed2247c64f4105820a04343e6536b8e821e62867c21f053d1d4e1688753219d4da680e9019237e0e1c83c536782c64b1a986c41d0c9d21d69868874a5131bbc944530da61a0f629b2c39f0b6e043c0d7536387660f7283cc3c520f136961de8da4a6c320340d7535f901e21341765285829a173c18f9285038d4d761e483e88ea3006400580b88e97011402182fa8bf31d442fc874aa6b313a421e84fa9b2300140984c8385fe012417e4c35801e001405d4a9d8036003405b49bf8ba20f140e34773878a320a346c3c5137d09fe279868d087e11ea040c27f20d60202041d0f50f124cc2040c08106864d62040c27f26b20f34164935d181602045508b3d076e020c5c382b7148a290461a8869242a085419387730ede04dc34c8d15047607fc54e8d90986b174460583b7203a313c0e38c3518514d669ae8c0b01022a8459e83b701062e1c15b839917f20cdc9ac83d8a6bb0d5413f90138792404a61ac13918694d6e1ee9359a03e162a9abc6d11f114d5637792e6a6a7094c0558488a6a30ecc1ec529581ba) (ReplayFast.packedGroup 6 0x49d439087890f2a0eb458a92030efe1e44049857d0bae259493a83ad162a2dc405482051bd250a4128919700e219ea049c5d712ca0eb412c80bb09d2024c2218e0d1b2b36543124175810605d40c64df1876e313a4e1c071221105d627787950f22020c4e1411b810615ec2b5811b09c601d46fb411b8ad61e543c487910236020c2778175059233f44e14175938640cc08f8cfd2346065c165807302e9270e6ad80bd05dd1f0e066912e8b3316649fa471780e6111a286c6790c49135e2e592f485df3a94a088e3101ce39ca101c3c5214d0636a0f8ea88237020c2ed811b075637c4389871b0dde1bac373829b040606343ca87890efe15d42b08b710f86081486584e11c2a1004312418d840637c408d83ab0e260a6c38d87170bb6020c2ee8795031a447486584e1286a10043c4877f1b5e38546b5418d87561c4c14d83ff267a2dc44e18205031a35ac93a857c840715cc6f8871b0e2e1c4c08d85db01061e543c4877f0af6080c88e84d684072dc4101820507560a6c1ff8441138635ac177850d0262008486e80a904f9270e1d5829b16e20bfc10289c2831b06348d84de9962615f46d790848f87215c6f487c305fe0dfc1658dfa9cbb39742258e5e9f6f3edc2268fba9f9b3f342268fd29be30d6408d80830bb637c46ad5085a4ea110c1284daf8eb236ba6f8c96507561c8c34586910efa1e1c38e84e50536168470a825096272c4c2124daf840a193a128c62504a249823e1c2c9079e4d9c92842238b9242aa092c39b2155046e2ed8083044604946f887170e361bac373875b0ac21e543bf9085223a46948658e151b5e046c6ca87c2a10b15842ed913900e6073a6f8c1250446176c04192e70eb615843c88795210a13a46f8811b236201c412050858f2a1e441118561024a41b603a82409bf720fc0e64df18b42164c6d74de9823601cc8d84db79cae394c2258e549b5f508c29c4ac18c12111a092c5730445046e092811b121a46c2111c5db0106088c390871309ca4b9c24587950f121b4c3238ac084470d642ed80830d32090c0fe82230f1240848d8837f06ea0bfc0c690b08e534ff4491422386b21a6412181fd1b2a09042ed80830bba0eb43c48daf044615f493a8c5b0e521c6c4b28db710ae13a427782588e531ca48d486eb0dce4c52111c3590d32090c0fe8d950482176c04184f30e52088c242911d08b2509a111c6eb09e6176c041842b08f6110411190209b6f37ec1e89305285136be67e837f20412b068108aab86fe0dd417e49c3859a35aa42bd06918b601d2296c5e70b060f8226ec017001202ea249c4931d0d025607d81308107020c04a87171b6d135e23d87890d562dc214dc1e110ad0256041871b0e26025466d8aab017a50b204ac3590106135c377871b0e2e1c4c04a84dd0536270c8fc86d501be01b412044dda19250b204ac3590106135c38d87170e26034c06c809509ba0a6e296829b048514b626d871b0e2e1c4c23d84190efe1e241fe93432336164470a918d1ad5137687d942707fa1e24a14409586b2020c26e86ef0e361c5c38985dd012a1714296824123de4c04815857c8a5b136c23d857b0efe1e24296409586b2020c04a8717075a37a42ca8daf23de0902555c4d70b7e4cac20f9111278104b61dc90a6810704b41ac80830e3a356a041c0830eb62e3409645a987fe16742d384de825b04b41ac808301861eb46f884ef09e6133c39184cb098a1ee43ad93310b5214aca218243210a2aaa096c3590106176c3ad8ac1025a31e43908b8c825b0eac83682fd0602079c09681d2a0db0eac06c80d303c2080c8878e0923712b0604187b919b603741ac80c30f5a37c427784f30e46090c842906d0bce2314406852b156a2b04972940b16dd37c6041875b06b2336c6f845a9875a16a26d7c1a31b5d020e04183590d32356a87cd0bf07c530061cd81b090af079413c42978b6216bc6004083852e0d6c3dc885701861eb487c84ef099e1c8c26584c527ee50d4a1c808328862aae83694250b922c2497b8aaaa8730d6c06e80d301b240aca0c8241048607f483b943f0c2e50e2a1fd41904820a0430b907681070d6c04192c095832ad44a792ff158143e614b835b287e47e43c48df1a68650b226cc5af14650a6e90e94271be212e214bc857288213bc24284d906b21a6439486af0d861af401194190482090c036829703fa4874a2290ef09be47cc2ce90f922220a6c1d690151ac551161ff867900ea49d431244d9a88213bc24285db09be0d6434c94190482090c33c81fd09b151063dc885701861eb49fb869906b250d48c6943f099e1c8426584c50482090c0fe81ff28820a5c8368e0d28862c1410c85dd0afa49d44ca8624a887172c2f292eb1185510603684cb099e177406e80d30afa1dfc98090770c2e0084984931ca87f0d6434c824303fa43d4a16506d9c7e3cc479b906d287b01546975331a66243d2a1dc6af004550e608a8196968b0e641dc82ab07bd2b065b382b116892ad65608ab505622ac2560c2b7055a2b02a1ad08508461f1c3248300a85f50bc212536f8c7e10a242bc69b10ae36de0fb8359048514b6a1a91111b6e1aac2158301047e182409890b100da41dc165852d26dd50de2d78c06a86b07f40258300a867407c90a4a6f8b920ee485548578d3613cc39483590486215c23d86ab0966)) (q (ReplayFast.packedGroup 6 0x10e42ae867508920cb433b8bcb243a44fc29884571b6a35c464b8cfa88af0cb433b8531227e12941be838b05fe19bc89d8385064a1dfc3b8857507d2115c46c90250dfa362c6b48dbf1982450a37ec6fd1ace33c466a8d831b0e05ec17483d714ed1bf6030889d19ea450c681445788ae1bf43404677a2761ffc2258cf91ada36c46c78677204a23643bf877b1bc64bac38486808fff44ec6da8d931ae233ec6e386770c56409446c86810e121dfc6fe44578f361ddc3bf866f08ae1a0233ac55d08720bc42248231044e0df41c28b9522761ffc33a8add1b6a364c6b88cfb1b8e19dc315902511b21a0437b87091bfa17cc1f387be95bb112c69047ff8b3a168c2af803f06fa0e2c326921d084e44fc288853105fe082470087ff1b8636146838ce90ffa38a23ffc37d07160bfc89d8385064a2fac6b48cf71b6a33646e083190a7e03cc3ff8bb7020e2b725f5cbeb19e235c466a8d83062614fc1748bb697d70c445f58d05198e33ec31482e90e6645e488a4beb97d614fc64bcdf50ffa33825f5c31117ed2e56695806907fe157421c82f10892089c01f838f0b4e0e2c2d181e1099245d407f80210996026491b8d151a86326c69c8d210caa409437f862b17d51bf66d186fd1b5915762ae82f08ceb379c2258dca8abb112401f904c894b189c31492eb1c1e21f471044578e121bfc7134439846a34c2178c231044e08d41c2838b197240941788dbb1af2366c21c8d01094a37ac19684651c360c9c22b8964894b0bc411a8cb9044e472c6bc443980ba227418791431bd608342528e1885e332e485e90250462089c65282f11b0245dc32c843919ee325c2ae8d07062244541078cfb0512136c681455d865a436467d44398cb2482489e8dc3065a43646da42f1844e08c465c8ca505e2236c83184390ca219646be913a8873089c1188cb9194a40943cd8b951b0245dc8b68307198a10e433a855d0eed10e685e9025228645b4183879b08721ddc33790d91be510e629d84391a4d331665c9025228608c46628ca91b7e136c8e58db4998b32e48129143217a198c6628e2509b643646fc4d81844e343a6bec38b070a089c118832d064e0ffc3ce879b03c22f2c3128d6d0c96360c4708cd50aaa11ca5cacb95065a089c6be4b95844e2e546becd2700c2343a660cdb500c235a2650cd7500c2379a5cac22704622e546878d1b0622350a5cac38b070a089c118832719723294812838f1afa0a7c5ca8ca122ee0a2466084c919693286650828b1b0213246ba4b95841e2e542308d749afb089c118838b070a0c9c46a4ca5a04a0e141c58d671b1619dc67a8d7d064e36ac1888663222a01646c98ca511ab11942aa818f11a935f685e832d21b2364a65cc227046a236465c8d9b1ace19648e38da70d0a18ac89f8d8e997323641188227046a0bc46984bcb8f3a1e6c0f083fd0c9a1892252c28709b632e222bcd7906220e3c1c2867105423864144846517290bc601f879d0f36078417883ff094a193431286510ce222f48508e1f08ae382a252c3ff0f3a1e6c0f084a50c4a194433891c92142375a252c6470c96129432c8d7d1b061c145e544a5917a471c71042f1871e0e1498584a5227638ac141829f05e213446ba42f1a38e0bc46e38df522c21c243c48dfc9c5744ec7158db51ad236e4268805b195144ee32b86591ae138ae3ce8e2b0cde489c37a4e2ba38e4c5489d8ddf1c52458438487891c5544ee18892350c5644ec6e353159ae244646b644a5807e1e743cd81e107fa19343128651117a471c238913f084e38842528e0ea6174c2c8508df2a617195c85088bd1c3e44646eb887d1c15326e6878d1522ee326a982cdeb1b9e113462a52eb8c5618a46ed52dd84ca42ea963c7b3253d49863dc92b8a23318ac2259118a3df0ea40db443b80be14fc21d44138cb2104a185c10906164c628f5c5bb225546e636f90a6a35317541e5849c8faf050485783350fad42262429088822305ec0798035022146961c48383064944de0318088a1af199486b512f84ca07c288dc77517d13f5e78b8fd722130bac76a50b9a1723ffa875c5bf097943563d78c14a193172c3d785e5214a329a7efd1a31fbd36460088d908bf343542fc50b1835a421645a85e0a02f16bc2e392df1fa7463c2f047e587961f927ddc141077a048a7dbc5bd037d0436160810c9f670ae490a4ea9874e47a2752c70b0faa2322739c5830bcd397e12390eb1a3d38c61cf81ae9c2b0f0c6234e0d9f6e11442278fb29bf70d1480b4df78b724b726f4c359226d1b560d086d482a70d2c0a9432386ae0c8a62ec3ad18b9116e019845a9b2b0e7c985438d871a008c357837b04f9312e1e28c4a976b4d245da4d578ba24baa035c06b23d532be347911a8fff01843ff4b15874232ba509c073258d05d61cd817493df06949d04983878625d24b2c5550e2d1106307861d0da510ae2d9896e86130e840d8425986ea0ca212bca1313de406c4c1420586b60c220bad3270361024e324842a8107024c38d80830319046e06693fa8127020c2ee87890f2a046c0ba81a119b6480c049848509de1b546ab84e30afa0ffc22094288127020c0c687890f2a05d41d68b152406336c08d879101061774279857d0bae49d44b28093037a164c8d182a7088650a496182571b29024e04185dd023605d466d84f30afa) (q (ReplayFast.packedGroup 6 0x170c81e430b828e0c2a55ec77b0ad205b41954ab787824f221f4d16907d127361e7815710b122b69b2851d915a14724dec4071d81239e4738fcd1cc5200620083fd0d8e20024d4c6af097925862038f5491d70cf48f348dd874a2372473ce5d089e11447e448e1889a392246fd047035d2376164833d05fd22f6164833d078e0c9245dca2b136621ec65948a187964ada239c3ff1eda11cc2258f82913f0d64922487b916a179a416ca3302122522403cd471a8a40f2400c5c3016a12f23ffc5c9258d1f4608490b08f931ad47454715802a003487080308dfb263c06689cc8d73005400680888d1f0f2c918435386a6404a33cc3c9218d19de75490768ceb163c1f144398ca610e2337d18f0a3510ee330843a8cd71ebc524464794921ebc5224641a37a3d3a301c5bb26051576350887a8a2b174c63c45138ba616aa286c1a10aee2582239c3ff08e61e447b6447388e611343c88e510f061e343cb8f931f223d4411a822f1e423cb492e8037222a409c909447387fa1e447af443788a2495220bc1dd03be1f8a20ac3a524c10be617c8d291a563de42f885ed20790e8e40788a90a350dce1d283ec863f0ee41ee42f98be635142f985eb0bde351c81e42f18a2e105a028c05105e10bce316868285e300a40be807e858f0ea492c42859c1a36da100c3a9195507f631992dc827b1a9c9c386ca80ab0c1c29d8472804f0154013817f00fd03de6938c39089a348205fc55d189a112c624408f8e420fb2012c38f070a0e2c178808f04520894012844903fa19e403a8bcb01ee04f405f8e02827b112403a8679071e0e141c58451017e314207bc44900ea19e41c783850716372c05fd06f12ca30fa012c1fd027a009407b808f044a08a40f08679017e191c0fd820105e634c416382f9063e0a146dc431f8bee237c3ef8ced00a205f433a42f99b1633d4028817d0bee441433a42c785f2367c1638d9685f303943828e07099632f2179c5a70b2a0bcc07380e5210612d464090f519690bce8418d96858f1be42648da2850b0b1c8c184c91b7d04f66908025804a023c0f0813c83fb0094693413d8c9a349c05fc79d0f360ffc286402585e230e4012808f045234c2012c08f0f3a1e6c32b844f004a0ff432690d10dfa1e742a885f70dee04f48508e0b017e387a09ec79d1b3e02fc6cb4025889e023c1128285004a362c6d88dc1027a07f40fb9119058f00ac46d9063193a123c07380e518ee43d4654402580aa34bc012413d8c961e6c3ae85112232415409e4025850a376c012817702fe05f466e8cf90a6620b2012c2851bb6363c227865700aa10dc44488870fc2237c03f8025117a009c63d8dd319ba0be444f4285889e195c02a8676811f343c04780f785e230e2047c66b011e03dc2278053228104f6315845122b103de047902511b219ac32c86410f1e04f45e582c7050a0d6407b42c78c4e18a46d38df51c42039c22c909b19190a166cb8de70ce2469c705413d8c821e3c33592eb050a04f42288dca827b014c6cb8de7117e039409e8e0a850b19043c7808f204a2364335865925d64df49758d8f1b8e13248d38dd6811f014c3358641011e11442278359050a363c07b8d96850b45dc8a1828501ee371c2648dd681ef03dc66742859c16379c09ec4db196903de026838f06fa1a3a047c66b0c8219bc68a808f0f1604f407b88bb1bc504f601582f2811f19ac337841501ee023c69e40f780a619ac3378d1511b2450c8bb8dd7195a136c8e58dc6811f014c320866b0cde345420a88df0fbe039c46d906311ce2374975866d050a45dc32c916d0776076c19883f5005632748ac88e10a2a144c33a87ff056a0ac4156808f11a60b1c39987430d7203dc24087c5027a1f4425f40f78e2a126c1b988a1074620540d6408f8c8219ac3378d15082a237c3ef802b11b6418c029867525d6456428988e1193a0fd407389050cda0a148bb865922da076c198860308fe1c5442a874905820c7c89e81851002023c07b87c4863f19ac33686411a2a0cc432c805322da0eec46f87df0cea0b041588385157a0c7c09c814706be2cac91d8c088e2b201c3e48185027a1f1220ad2eb24690bce315879b05e6192c3ae8511082a415491a466f9a2a014c8a187151c161c543358bcb0c8219bc0738e1311d626f455b89a91c0e227c64049a98c9a1e7417981f71c42323425986d291d719ac029871522ba2f2c3388de68e2b014c8a1866b22ee2f2c38a88d901ce23ac33889a909a232c24d4c66b00a6457438a48eb8c9a322490c91cb1be51c560299143179601343358641046626f438a866f11d6387a38ac9bd00a6450c8bb8bcb0c9a1e7456e867113523e1c38a80be95bb2f2c33d8c8f1c3d26f638289bc93532adc5e5804d0cf6422c268852f19851a3e91b88eb04f919ae32082331a61190632089a91a61190634781e10c8219ac5ca8d1b0f3a1e6c1c2838b1796189456e8d710f060c9c6fc831113f52b7656e844d18a52b7656e87831bbd2b7656e8d6c972b26a468d82f103c23154320868f0f3a1e6c3128b950f06317a5cacc4115bb0e141c5875f06220c9c4fd466b8f3a1e6c1ff866a93530bc433e82408fff06740cf8c2f03b61f2a37ec44f00aa457233bd0ff238d19d622892288abb113c2288dc6894b42f484c44578a62487221cc62713510bc6113823105e2) (ReplayFast.packedGroup 6 0xfb62e592f6853b13dc2bd81d107fe0fb427180c30802465427b916309e2291414e8647132a28f431889488c8f07443d686970e5918c60a187d90b5e15cc51945a98e023de227bc4f7053b0fb430e860f08020ff414e81d107fe43ba2aec6990e5913de27b83ed03a20ffc00683fd003602dc8f944f7943a0fb42e183a909ee005436944f78d323122220c3a923d10fb61f684411ee10fb635781d1191a1ee439540bf89e2191a047c59d0b2a13c42d4808f0f220fb43238806811f16a41be83850c3a183c05f808f0d9902fe35c848f0b5200941be838507fe005400683fd0cba13dc22480be89ef123c01281d107fa15746eb8d8f1aa2373c37c8265135a13dc4d2455d804a07441ff855d131637cc6aa86f90ca6330a2aec631004a38646ac8d9b0df63394132855c931718c401281d1002a195c4c58d4b1b4600dc37c91d4931718c43828cc323aa00940158035187a4f44668465d804a07441ff83fd1b3e37bc70f8d5d1ba6385c37f865d006e18e422591d48da745d41f146b989e216a435c81d10c3a183c36983ed0f721c9a1f6c37d070a1c8c1f64989801a006c05d46b98c3a183c369802507fe0ff43238c8d1bde35746e98e230f221e543c48e171b7a38841738d32817f02fc03d822b07cd16a60e885a889e307441ff840109e217bc8f844f189e217ac2bc85770d72145650e80f787fe0ff407b8beb207913c60e8851486cb007c00685790ade04c2101c7b70be907460e88a450aee080c3db84f10ba628740e88a4506ca16f40d0903d0bea080c1ff8015001a0ff438c8089017d180e1e7849c86cb074452283650b76080c27c86030e2644aa4c1c015006240f41be838f004a09da45dd2c50f5217344c5436586ca13c40e88a450ade4c441fe896f1456252451989bd14390d960e8836489e307442bc8a4486cb15dc52241d186ca2f2c0e88cb50b9222ea0e8c2030dde074427889678f5a49da278c6d706ca07442e48bcb12ce4cdc278496786ca2f2c4b341d186ca080c006801b13120f2c0e88957017513c62ef88c320321ea41e183bf136d07462788989001a47bc82e85c10bb60742278c98309e20d94101800d003602e47bc871313f9262665c8983930613c41ff801f002a100400d8949132a262406f89d509c203342eb8c5493131bbc101498387961eb42788365276e003400d80bb0c3a183c36989fc92fb1ee416348bb917617924b3c5c90dae1ca496289830f510d1e1a3905292b71ecc09649578f724eda45dc2030dae230c80c89ba89e3255c45d836504061c6c5e584f10dae0e9485383b107d923ae1d288ea9177080c38d88bb12b649dc50547a38b921e8a45dc8bb12b70f4c4abc4f106ca1b5c5e58c9c9177252427888bb105a279245dc365179622ec4ab895b13b522ee1b28bcb09e2080c38d86d7003e00344b388bb025e282c4adc4f104061c6c36b91d3075249942f388c32032256c4aec3bf214d256e962897c91772f2c4c4895d1176429c1d383bf24ca256a4c4c5c12386282a4b3c365179613c410187190e361b5c00f800d026a31044b389ff23a62622620c3ff07fa042c76e8ee11dce112c2798a1c905b21ec6ca44f1996a080c38d90ec894b4214659436586ca4de465a4365891e080c37b83ff08020ff41b28c411982509c38984a486cb1b5c20083fd0b9213c44b785b3214e17941b283c5077e23144ca89fb101a06c40d7809b096e163c2df902b105913c6101871b09ee11cc50e44a59fce3fc47fc84f10c56195c8b091d511b200042524cc38c5600dc8ea4cc189de080a65ec3a720a132e61018cb91246207c4ca8c190dde275265cc5c904061b5c96287a907861bbc4ba4cb58f66282a650c3b9056e4cb24ddc7a907720f0c37789ba937b04244de4c97876e3eca646ca4913661ad45154c8988020ff487549fd87fa124c51544cd992e265225ac3b507bd124e7aa84931ee10a7636684b48407292410186170c3a1bd426682830c1e0ffc2008c890ba616ec30184e10d5e0a74011903d0d9a096c01283ff07fa35d46508dcb1bce3c5c33280370c7227f2644c6170c3a1bd42668c8d0dae32245224ca99d4a179a644c7af1911080e30b861d0dea13341ff84010406174c270829d1952005400685790aee02246248a1c99531c5400a800d195211242bc8797011208e4012903d0b7a438ca164ca98aee2872101ca451796191c30b861d0dea133464686d70406265245dc8bb12dd13c61ff83fd1fce3fc42258ff8899b133465484f109da17bc1ff83fd143a1c5481e80f7002a0034658c57901112fae1ff83fd17d532b61d492ce817f02fc9824ca98c2e187437a906b148a1b5c3238c899912179a652d2f5196526261018988993b04b45054c89918640646444c9b804a0e3c1be8278992f28f46e289d4991f10041fe85c3016a12da646c3ff0802176c06e84e099134b144ca4c8187520f9a63dc3b7073640e263cc2bd01dd2e562d98b9498ef0d3496b4c5f819a3a7262ac16d147a050c74f4c538b660e6c8904c51a10a4d92239c3fd08e63d7a624c3ff07fa3124736844b189b113c7324c4987fe0ff47ec84371fd1310620083fd0e321c44a134803a63204244014895912a232261fc8171be130c62c183dc985f4bfc4d94beb986230da5e5c5b114552ede08587d6972b178445a8d94902f205c2f04add8342)))) (q (q (ReplayFast.packedGroup 6 0x3437646fd801a35da37cc00d26111a86006930e8233003408c406b801a01aa32ac00d195d189600690dc8a5b0034868450d801a1892010c00d00410fa61d283e885e7196417944cf8686425225bcd47096e17cc69544b786fa12dc1c283e7004a12dc6a387890a1a34ac6a387bf0dee14b43c484cf0efe1c6c39086550d02236c41280251a2a342c8978d348cef010421246558caa194c712450d8a1a342a281c0f9031600f4281465da10e42d2318c8730c5f0ccc9b1450d8a1a346a2c1cbd316b21ad45ef452d9a621e446a34515866e4d6a286c2e71a7913c638e86cc89d305ec53a8a57029a29ea26cc089007a06fa209c28f00b2104a170c2e127a621aa267c0250c5a18a46b044bb8cae0bca25bc7951a8d125601e8065031602221fec00d0b7a174c06983fd070a0df424e889720460f8a1fec00d09da12142de81a10ba616ac1fe80b1221e11ce07d903f07ff0dd41f143fd8b7a068425d84b713d6246a1f9c39b0b66135c0d84365821206b2190c4bb13d642da17cc2bd21550a1600683cd049a0b2481b9035034e0e343a58021280a433a0e8c38706f20bea07bceef1c8205e475f4031801a0c8401840f5801244b2016c341240d006e1989368801b00342bd8a1d005a13c452284e90f66006c239409f856e4852016c02d01ee2652016c4f1148a13a43d985e71186406480e83b90b92066c0e485e901863064062809f0b5e00b204fc4e909e2291400685750ad61ecc0e8863125c62712016c057018613c452284e90f6603dc006856b0772179c461901911761ffc32d88c5114e224c37b85c903a20ffc1f98285124e138c2778a21080e00b442f8495092e03d4350809f0dca23c4001402d8cb61624351851b0a321b94079873311de234c3e2862f005a1262142c4f1148a13a43d980f7001a15ac1dc85e71186406445d87ff0cb6232444786f70b920ffc1fe84ff0a7e479435186e511de1fdc2038fdd08a61e440728e0c81ef03dc2ba800c81ef003400d84f1148a15ac2e48cb509b2178c4618a3d2032327c99b89fa802b0b248df400d80360a140068cb51489003600a800d01ee16542ce85770112145207bc1d107fe174c26782850f5a40f42fa81a10cba15bc07b857706ca28442868cdf12750a1614282f9148913de15e852c850b006c50583b9050a26cc215c2b71ce64852142c285057a0ac42f389d503a24e9c4a488c32032233c43989fb077200540068337193e0f7451e8a49072e1a644f283591ab615a40444285850a27544a48e7303a23ff49d389fa850b0ee42e48285179613642158801016a322452486af24e50a161dc83ff002a00341fe8c7d214e230c36f901d149230644ca84f70112287434c8284863f16cc63e8583063d19ae8e788c48c430e5c19c83dc8c3b0d0c8df46178eea31da307c27322420a2c85344738f7e11ca274c01b1415133e2f790ee863f0e6c18f44cd8b2a16742fa440181861be216ac53f1e65007e3d791b880374dcc2788a450cd60b5400d81d1003e43c44c585c3016a323c2678982803f0b5433b89ad26e6074430e86170c1e0ffc00f8015001a1004310907309d2468c27185d709d605b404484cd1286263c37e8a37142a050c03e8e2e899b13c452284cd12ea24b44e487d9878a1c569798c4e899b13c452285c9003610041fe87d9134a02d44d442d5899a1c5416a44cd899a4dcc4a68a48899b26b42788a4526e617240e8861d0c2e183c200862103420b548399359179613342f242d5a6e6006c1d381d10c3a183c00f8621079209343658c9b07264e9c61d82d4935b4dcc2788a450cd626b400d90091317262c00d9397129926b64c589ad136e1b7c4ea49b7935a13c45228bcb214e0f0c4ea49ad803607449ce49a5856a0f0c939498ba6e629224a6c4f1148a4dcc335842b100e27523ecc4f1148a1f644a685b313131ebc40347d989e229149b9866b1b4119de2788a4526e6006c0e886770fb226243358995149236844ea4989997a006a047c3c7011d0cf619e909492df172468f4807878646e233bc01b074e4b3c00d8617002a19da3ecc3c912311c8e7958f8b051e3aba37dc3a7259d1be69ff92048da70f2c9db44f783a20ffc20085db09e6137a220d2ef0bc10a7608081ae8037006c2788a4512de26cc06fc5b325ca172484240bf87424c62047c33d10b1006e00d829d09e2110405f808f15ba13ac06f425786aa04d206fc5d70af9006e1d484f7017e0ea4220801f002a003400d898923de04d41aa901307ce0f2c06f40bf817e17041d4801b1bd908261e28c4e817f0a742e081a1011e40f41d4820923a613bc93284eb0bae02fc239825684130a742758441001a00540448cdb0f22183c104835f0485197600a800d08ea0222318ca2d193e27ca27bc1d107fe006c8d18dec888318c427b829d09e2185c307800d0036197405d92c10412110435cc57b09f51976318896709ee023c2788a4515ba176c2eb85e7099b230c80e84cc88830d7422083ef0e462e12323c3c31cbd18c61ae84f1148a191c1e5925f132a172c318896e8c8f2a74323857b09ee0a7427881d10c3a185c30783ff0c420ff4828927120e61b347ef84fa8c8f13dc1ae860f001a0ddc1d2820907de185c3c8877f04862e140c783288c6316cc97a8c2e89ef0d741f7835d079232044b787ad09e2291483589951366) (ReplayFast.packedGroup 6 0x24be1af81d69087191c1e589910c8e0f244e888430c8e0f1c4fb81e30c8e174448e83b11032072449787ad24ee162c4a2492f87621ea436b84009087066c32383c7076227844d78a8313ed1df61a88b768c8f0d7c4d783e7072a0e941d483ef13c22ddc34c896b148e06643d681e303ca079c3dd877d14824efc2d985c913ee0b0432389d105421b5c4ae46f5820e2512343c1e503ce0e9c14d943b072518ce2dd8a74809f0e9c00581e503c20064027829a8bef078c009801d03ce05b442181708ab315dc308800b0af215bc214801d026a188c3ae8013011228642ac807d128915660f08e431c66448c726851713bd14a630f861120120ebc365829a89e3078c0f080011e823cbc7918f110f0e1df479e85591e7d11e615b82bd1355119e0f181e7213d0c963d88a4685e7078c005801303c245c45bb42e18ed23122131c07d0311075e34c8b7682630af41ec40e18fc6268a05bc39f271d021e0438335066624da043c92f066e2762017c00b003a079c0f082fd05f61d6c09840018c3e18440f1800b0026079c0f08019060e00bc1a680870e8203840eb8263064a0b844d98301016e062c73d8e7d011200043668e8b135e084e1328e7e8003112431b86f70d363a242fb821311b600048fe42e183ae2782134c0c31219098e0eb80e100ee021c3a0834d005e07841e383cf079a2aac4ec897704d226d44cd82b716d630620ebc34d01c2075c23c8b7683af0384005904d069a078c0f380e10016004c0448c43010e18640eb81e1064a44341e3837104c60b8406680c5132e26e48b782b7088e271c17982e703d63c947778f45029246b2179c1e11e210b860f0834d010e078c0f3910d064a0f1c1d8897112fe25cc58282e105ce3c42170cf131a2e0b8464942639d4e0b9c75041b5816e3a02070c34d2831021e1a681e303c208e4043834d01c2078c005877b209a0caa043c34d01c206d41e781e300260074a0c8087157906d607081e3069a079c3bd832681c30d34017800b03ca004c0f381e100323a3c69d8f4d1a7a3c7405b80e113663cf41318393036a3b24172899b056e2762131c1e31e520f3c1e6837104c63ab2134c977019a26d2131cd0d050e26e2070c1a118a900be13182f303820dc401780a1014a09a404d800b00260d347538f4701c2033472089c112a6119c644808888cf029427589c085e726440d185db205600bc05082690136119c179896a88cf078463f834d28290bce242861f0c22170c3438c8f037a0df429490b7097a13bc3664263805e09a4835826305e62642131c1e1068a13c413142f3940e0e6415b83b707b221a480e83b703ce17440e38139279d00be1a6826908ce265c01783cf12e20dc40668ea6805f119c0f182691e4a0784789861f0c22079c1838327064a00bc4118825204a236c88a8f4522f60bcc366863285e7112437b869b05e63d22017c02f2176226431b8f490ef23d32233c1e104d23c4c0f18f250c3e18440f3830705060f34651832708ce20c441281f30dea3d2a233d115041e08347a28659212245ec7a484671c811bd636681e303ca2ddc38882a089e3187c3088b7709e20fba134c269135d18ce4cb89ab0892187c30c81e303c20c1c34e86f50dbe3e1478d8f271efa18cc32c8a150d0909a664681e104c7099c78c82631e71099e13482671e21323e005801d0b862302646cc8d191e0cc4a0c4c8f8c3e1844005801301121b34198869b16ed3236050896b014a0cc404d81e303ce078451385c3191206f411f83750f064efa644c1e303ce170c34381bd03160dd41924c55878e0ea48254c4985824ed2620c33324b507e604281f9047130f610a9094987730ec71c8f0702fe3aea61dcc3b1c6a05f476a4c3b82f605e4730485590ce2152617c2a5269224ea5fac00f000a02e20c8c5d7087a06424d3c9a7038d2fae164834105fd05d62dc80a302e92f2e1db82b120f61f0a5dac5b122412e5e0a18122970b1efc7a04add87a2284254ec40708a529ee97780ee94eb174c27685f494670ea42de924914660f8a52bc5db125b408491c892c9493171c8544a4586be320251ec017002226ca51bcd2d00124132519d1a913e6334a516c5cb0f8520ee050883b25fd28ae1cd80a1236a0c22510c7b30c4128763d98a0a81ab093405480d52585285646d88d9104a409485d800122d928462ea8ffb001a127228ec51d035d282e1dc8c46915b16dc08788ac93ff050c99149fd86260c3c7cf49fb9e0a0c4477f44e985ca13a24f9c091008600324f5d02106ea06f238dc61306860b2430a86090e352796126891906ea09e24edc6a70ce214324eac0e9200206c24e4c7b70ab920fe2e889c487fb13b40d084850ba616ec2bb85650af212dc1fe85ab1ff644748d880fd079e20fa4e2c3c5203a406434687a901861b5c64a49bd89fe171c2a149bb8b9635ec2f0400d801a408a100c00d04011f9600687e4936f003487c49b3801a50a2128c00d04a126b60068e08822b003408a49a9801a42fa4d2c00d268105560068154850300341404995801a4a4a4c7c00d267d262e00693448de3003437842c5801a0b124c1c00d1ad525d600691ec929b003480241d3801a074a4a4c00d2201250e006910e927700345fa41c3801a070a496c00d1955249e0068bb49177003464c4801801a2e5a3fbc00d25411c6e0068d7e8ddb)) (q (ReplayFast.packedGroup 6 0x11b42738f8703e6236c412922b11323a4412d8211808e12cc87a41f39c9e3e041088f6b08ee3ddc37f81f289cf393c7c080330e0a07f441288db08ee12ee1088f6a88ef113c25d446d9f0211b441288db0a063e1c38284e708ee3daa273cf871f02136c273450390fa3dda236d22b113207f4748825b1f0e12cc89a426784ce0394727846d1eed11de31686570d01099e1338f1f04723e04765803301c63a4484d84771f0e3dac0fe882511b63ddc26484e788723e2a23bc6570c5a426c7c38705263e07f2133c0e51c9e19347bb846d1146099a230c5a500e9099e0718e90847308e478f8f3f046a393c7bb917d13f908e603d8f2b1e7e3ddc8be8e91045e039c727407b9e7e01561338f5d0472393c02a8f6b1a863504273804108ba01a40f4820b00f5099e7bb82671d5e01542658f6a84cf00dc02a8f6b0472393c03481e904160a1c02c80e31d2200ec7bb846109923e2c32f9143106220cc41288f103fa11ac7c3825b057612b403d863b0e3e1a7c367423980aa08de7b580e51d5e08462658f7680c313247c5405583d2220c02a8797041608e202ac8830cca018402a8f5d006e3ddc11b8f4f042220c44128213a426140a108d14319ce3e2c2688eae80ab01542248883008218fc2148511227e453c7c782671d9507ce2688f8a80ab220c332806103d227ec7278f7708ee01547ae887d22fa3e1c13d8e91042607cc4119025228608447c582b50e322dca02ac88313f6393c21680550c8127ee7bb89fb13fb039c74849fb8052220c8be8f5d0c72472c411887703fa42ec6728f8704b6123c47248839f02220c7c0866503d2082c224844f0896393c7bb8f5d13f6010403d922b00c6208c757902519cd27ee7c081e904163a444418449089e112c7278f5d0076129c03d8bf5186a48b42e083af0a620f8a441c62d220502768bb8eae80ab0154765809d0a071e347c740558cca01842818831110645b402a90d68c833dac11b86411df52796765850311b5277e3b782d1065114162829088884f109c21484a3093e148c2d549d9801200140b8414f81e60c4c0bd814e93af1ecc54649cb9b2a22d4630498f879a263a4c5c343131522861e48a4486cb16dc1b242f1874a228201ac03505e1043619a810c938f172c6a649c18f5e25ba4dbc3a726b926d60048a3c867b0f1c19e49af8d823732426c3a1109906ce1d081b2863b0efc18e436da4722c8a15fc36d057d26ae1ce900e931f4d244c7498b879a262a4d1d4131625266e1d689b684a3260c128497f871240c243ac39710e9210e1b3936c83870d0c0e1477999b650ba0e9c1e703a51d460908e008d9b0edc04f44f1896e1692200c24d1b650dc6156877884ab30c42f1404f9336095436683a7053607940f08277009e02d430f86110d9627440f184f107960dc43a88713080225fa3a8cf2d050e3ac2027c9d1009e0ad452346cd84aa281c15889d089e31abc011904b03c6343c6a382890e261b3212ac255140e266c25b879284ab266c12a84f10bf30af452344f183c607842fc86c709e117e60f081e50ea209dc1ba884284ab078c0f281e1075e0a6c13b80b504aa0e5c2fc8de913c117e630f86110d9509560f281e1075e09dc05a829b0c3e184436582550bf20cc40eb45f983c617e212ac1e504aa26422fcc5f91975266e323899a934300645034325864a281a4cfc3590ab1266e04389a0932f111c271497f9d560a24751495380ba450c7c5913d1ef91a1e343864691e70edc6ea8da48f270f24343478b873642e23c3c3b904451e061cf894e84471ecc111477d872e2ed23bcca2d019a490a3bbc39b0b7206ba3a3c6df238900662b280188d9b07940f38d371a720e4a181c3030f1e0bea2fbc4ff115906d69058a26805f0cfc61e40198016004c2ac8019066215e401783ab010e1ec45238699231a15dc04440198af2156430c86230bee1ddc1a18559005e0eac4d7896b0ab200bc1d5800b003202840da45f78ab2007400985f702e227dc51c89450ed248f2184c19910d221ac42d880d04be0c222fbc1e3068617dc19545f990d2407480c895289e31bbc4f2433b86c6075a043c6470c22002c00981e1010e05dc1b18b7728321a6434e847909e20b5c1028429067645d4180433b83c607843c387791f423e647d88fc71f720c4431c8037067513c6323808706c62ddc34c847909e1119e3c38f4088b71e543c88b7685e71e1c3c58b7684cf0bac2fc845a810f021c1ac82f2810f119c288808704ce0adc4d7426785e6078c005801303c23d0479e8f110f021e4c31b8f3f047a3cdc39980890e8e11244828c8a8427099c1098e7a88cf021c2338795003a002c09a81e1224a2782233c0870c3e18445bb86990d9a191c2ac87830f7e191c0f08f211e823d447c4826511e5021e323878f16ee1e1c34c87791e823d443be8467010d25de2e590ae92e70aac1ec497187364c9c98d49538d1a4d3c9624937885a04e42a14933851e0a2c7ce492b876a42aa421c1e303ca4a0223cc47914060aec4d04087810e210a479c1e303ce07844d0892b11e60ce49df8aab133523ce4d0892b066e267a421c9d713ce0ce4499477d8efa265c4dc82b913951df63be89a1056626aa3bec2ab055e280a323c1e703c2191c1ba884306aa0bf4479877c863324dc18c89fb1e010c6618c89fd1f3524de7d789fd1e09) (q (ReplayFast.packedGroup 6 0x1432010c0010041013e02e9152803306dc0dc83750027163c24e400b872e1e1a000c1b5000204bc0c7804f0032177402981e30016079400981e1013a021c19d81d70d321bdc1d78277066208f414d809b1e223c8c7a08f3707c201dc04487130c5a21bc2248f3b0fde104c07441b5836a00020edcf410e423cd20dac019140d06561e18920809f00642ee805303c6013c12d8479032a0ab494a89b8832b00642ee805303b5063e0008a4103c6079c0f08559133e0eb417e878d0475027600c8529013a021a097c001025e14a400c8325010e281a097c0010032075c4cf836306b20d340298a0713ee26444f08945003b0e5c28a40198c8e24bc29440018c3e186430881e30c4607840008647074e096c14d9379009e34547a086870f260f2c1f2823b0e3a4394839920513a100064b58195140e000400c800b003a063c0da812f13c2076c37a8ebc836b0e6c0f281e103b60f7c435880d010e404436381b483b7013c12d8086831f065450381db03e23d040c78a4683e3079c1799329010d076e0ca8a070032002c00e812f13c2116c7a08ecd031e041c49f41959342014a00cc1950032281a0cac36303ae027450381e303c20d8c11d81e7010e17e47888f2f08ce3cf467782e713c100060ca80010772191c1df89e6832b06541dc8a06832b0ec4873418f8572013a0b5d0af203e3ff200cc55925a60062088c247267103ce1cb88f2813b290450387b5148d014e0298a4081171abc9bf4055a03240742e88055038d01fe09c8b4880f70284749405b880616aa02cc5d509f2080a02bd01d203226fc02ad28b194d014e3d98a0680a31cb4353872e809b035c0688021134a4f8a014c699048200fc11d4027804e3e040148f5d00a23ddc2258f6b09923e2c029862b1e7e1bfc41780271f0200a47ae805108a2393c7bb844b1ed6015478f8f3f0992015c2aa8efb12a6013202bc0271f0200a47ae80511eee112c7b5844900ea3cac265809c80ab01647a78051089200a47ae80271f023ddc2258f6b00a6114472783f51a82350c0ec803700b6063c0c98efb1d9603cc85a82e5104620a481287f92412044479581a900ea132c2608f3f1d5e153c02a80571d221f0401d84ab011602e202dc051089200a47ae80271f02112c7b584511c9e01a486d8e911e7e01560138f8100523d740288f77089601547b54059804e3e040148f5d00a211447278f7708963dac0348449032a436c79f8e9100ab038c02a40519eee014422f80291eba0164727802700b63e02030c6750939016602884751eed01467bb8f3f00a201647b5405180523d740288e4f004e50f47c0405ba87a3daa02cc05103e2393a02ac4cb1d5d014e0138f810ca60182028c0271f02014c7b5865700a23cac0148f5d044e08ac78f8f4f00aa446447689e480ab3bec02f80271f0200a46978f5c80a73ddc79f80511e56089c78f822b1e9e019c0138f8100523d742648f8b22ea460c32e8eca80a33cfc0288f6b00a6016c7574053804e3e040148f5d0c563cfc0288f6b18de3e2c2688f7680a33cfc02980511d5d014e0148f5d004e3e0431580591eee22fc03040519e7e009c7c0865900523d7431584db1f1622fc8c1828900ba236477d9025041e0c1c46a402b831e28da013c0271c9e01ec02a8f2a804f009c7a7802b04663c7a015c07b04cd009e03d8f2b00a600a47ae802b00a2009c41a87df110e01fc0be8efb213a07f2028c0291eba11347b58f77099607ca013c1f3004e3dac03d8f2b09b63e2c3988f3e804f014478f81e100f63cac02980291eba00ac44e8ce3222a3bec141830703b622243f0802700fe3b2c0bb804901f207cc4a1816a83e73abc0728f3e83b701ec236405180f63cac02980291eba00ac31c81f300a21f743ed9063104a42f423581f524260b641718f7703b6132c0fed0d91ed5076e7c7863d04b600a47ae8ce5091e19a485e902500f63cac31c81db07ea34fc75781fd22b63e1c13086b309923dac3328ce321ae234414684ff10c61cda0fecf2b1f161c8c907405180523d740f9802b00a23bec84e8f6b00f63cac8ff821283e701ec795805300523d74015844d1ed63ddc84e84cb1df61e341878f8f2426208c812820d09921c8a03dc0291eba08bc7278f3f00f6113411b41f1899607c203dc1f31d9608a478f822f1c9e08b47a78f3f03c6039c748807b0fba20940fe8f7680f70394028807a83fb00a47ae82291e3e3cfc1178e4f01ce3a4401581fd08d63e1c12d84ad11c907ce0148f5d045e393c1168f4f1e7e08a478f87fb10561f7c0728eaf0976009e226802680ab08d479f80551e3d01361138f2a80530134014914f1f0107c60728eae80f73bec4f98eae805307cc02685371f1e00a4314804b0a621f1c90e928d1e7e123c78f8f870e0a099417381f1104e209447488db0d7617f43404029809a00a422b8f1e80533d3c02685371f1e18a4025823900f63cac1158f3f1c9e00a429887c7251a123c7c381fd0e0a0994413882511d2236c35d85fd0d0508e611c826780f63caa11cc04d1a82350c1158e4f089e3dac7bb8531061a01d42a484cb099221fc3e3404d809a3cfa0f9c4691eed013613381f31e3e013411c8f811d9611c489f8f8f0462089c8268f4f1e561ff477d446da1b23caa133ce4f03e63c7c0738f77246e3a420f9c2671d5e08e47c08ecb0066) (ReplayFast.packedGroup 6 0x171c1fd83f910ba46822fcc3d103c207322a3c3f507f60fe42d7867488930d3c1b7c21500a901be0378946830b0fec1fc819b23c901be0c2814300de252c0a38959079e2332094c3fb07f2178c09488c306d6217a037c465030a11240a1814700de17e409c836f130e141c4f8436f8f660dbc2a345f9827226044f48507879e47ea238c50721110dbe1fa83f707721884437888f27e215cc50d4201872e0ce4094c3fb07f209541b791e480df0ea40a1813900de0f8c2e08653130d01be09c814300de0ea40948043130e06f41e5801280df04e40a1814700de47044c9406f827201bc10093e9130d01be09c801100de01b42388135117a27c2238c3f507ee14c47a94185889206142fc896d0f5a28c434f8cdb08e2278a2fcc1850a8711943d98a08830b1124232896d030a150c518899308de2822283c50703c5150e2248a3108ca171c1fb83fb0a8625b445b8873077218842a3ccdb13c506161fb83fb0b8e150c3e988c7116e2024410819b0bf2187c2d6896d038e0ec450491c3075204040c283311f2a179a290c087110114463df8af888e317341df8769028e151c19a82c1250d11be1d483cb05e50a161d483cb050911960cb8a428893065c52184490a2214ec29044498b5e1734288853b0c0a0fd41fd86010bf60fdc1fc86830c3e229428d8519021605ec0bc91e50f5e1d2448288db08ca19a4224867f08b211c42378e6a8cd3065c2be465f80d22b048614465832e15f430085fb089219fc1fa83f708ca3f243cb8fda88cb11942318e668a43065c1fa83f71a46148468e46598f720bc2329c3cb0026470a323c09b092e224c8d046398f660f72290c4590af911de087851a832f18e432f83f507f619642e68521033216dc34188a5032e194c334851b0a3204e43b48101021e1d048d4897b11ba25e20cbc6590b9a197c29085b7033211dc40c86831016191c31c8577078a313c0cb89391b4a4d944f6924713b9065e29083c50cb2173432f85b7033211dc40c8c4f0d06229444581a90c720fd41fd83f708a6194c334851b00ee04e40a6875f02021a1c1b081968a43191c31985210cb218e41fa83f9145225b492582670136264c24b819b0d06226a290c6590b9a191c31c865f0b6a18cc4b18267130a0f14290857912791a7e4b692b513f11a1e31c865f125224d4087808f12611a0e1fd83f90b9a217a334c3fb07ee1a7a332c5bd225114860a18521038d197e2b78a308ca7173430f46478f7618e631c8a088c3f0fec1fb861e8c73194c323865f0f6e15e42b7893d143e18e495889628cbf191c3db91ea8c8f191c2bc85650d05191e33282bd0ba615e432985770c8e283449e807d0ade1a1c3348a1f1122026c31c87f312c631e42de80c313d5191e3328579090a16ec0d185d30cbe12dc2d58281057a15dc2b786a10dda191c49446a18d42283a376c4ed0b7601f4334809b20fe31c48668e468cbf13b43d686110cbd1aee2e981d501ba325419d86f312c919962bc86531446250435d898d0ade199431987ad05011aee2b285f914691a9e3e3922d1f6d0a6e1d7900701520f8c057829a8d43257c31c89388d3f11dc917468787ea0fdc9f84683928e28ec2fc89928ccb19944b44681884a108c0028ac08ceb218428d4665928218e451746538ade15942bc848f0aee0fd41fd83f707f219d433289471462194c51d89b100fa16d42e6900708a648b44458d1d10bd19d605282b70aee251c50d866980fa0fd41fb80f108a622343f646658aee286a2fcc5cf0bf1197e2b786528cbb044c0aa46598aca28ea32bc39b0672462c6794655857a48ca329c96d0c8f28c431c89468c83051c43a463d8e82146231cc3f507f60e8e2db810907464c6a314c1010216358c4f1462385922df230fc4771162150a30cc7bd276d18462ea85bd0be9151e1fd83f70ed2151a2fec19b07f60fe42c68821038d17e66f8852190361f4c2904559856248ca294c83f10d114861fd83f70286150a28fc51f0b021482286c1fb0d26090a281c2c9068635cc097885881c30ee4123839901c1139e1268377059e09e482484d1808a008225dc0a30f86033415a924289670ff445a8780895b07dc636447990e63ff223bc3f907f62172239c4ed122111b61e692d488d701bc46b44678baa08b424e445b8eaa014a150c3c719464b5c10a83870ebe4e6c150400d8bb612142e181e308b60e141be849d001a0f8a22dc1a108e616aa22bc3b905f1104e15890aa87fb16c463a43e587321e1a19dc4ed22390c961d781bc861f1da450e430d8ba613b48c943078f5e4bda0fac1f5060e29440878a8e860f041c0858ae883eb2b3c53c810917910136175874f03e90006000804c85e7000452b42e3800227ca162c00113b50a6e0008adc851b0004508428980021c6a142c00112590a0600083fc84cf0004519426580020a12006c00100190806000820084c300043f242518002266a11cc00104a104560008114846f00044d4422d800226920aac00102a9084e0008280841f00044ca420d8002262a101c0010de107f600082c483e700044c141f1800225d20f3c00112990796000894883c700044a141e1800224ea0e1c0010385075e00088ba836b00043fb418f80021bb2097c0010df904660008c8481d3000437c409d80021a82043c001023101ae000806a80bb000432a40538002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x304a3beca9f003e099c3be8afe8c331ef430c80bd1d251fde3cd9096853703fc01041058b7a0a6a037c06f02091fce0378c90800701bc00147cd80de1f323f6c06f10c91f9603788d28c0f01bc30347e180de23423e5c06f0f951f1603787c48fbf093c116446b875e119a231c46b09f21bbc18684630e591f76363928888d713e42e9846a8a47148c84447db80fa31623e0ca91251a41fa3c9c3a725651df63dd82f10ade04cc766874f820e04245ea446b8dde4d54396846b06191d2612382ad04e11c6e3aa875903e5148603e80f088b71eec93d935686e748b43e3891a85e70eb4233401f803e30a2068c3af05e502d612683af07a2068c43c8ddd2626063c1528c2f01ae0344290903480ab02d4926401f86e6007c02a8a9f1812116c38d8c2a8e6f123494b44978136101424b47318d6a0294650471b8f6a172438d8bad07a203740ea87311706093406a87370b5e16c46118c1d1c0236640438bdb00e20e5c19c82a90dae4d2a39bc12d0dae41d2398c3b90f6a0af490a872390e2219c090471b8b921ed430289890b5e16c41cb8399184630745ed8d991705116e604845b153d1bf615883b5048e35bc649445b88b62eb48d78907183a2e0c2d88675856e0f92290c59504a1116e1dc87b30b920ac42ed845b1706485443488712032219c3d483fd21521b5c60e8c2325ce0364069800d0162148222dc7b305620ee42e481a3075e0bdc60e85b107fa42ac46188cf072e40644398bdb253e3ff41f0875f17ee0cc41e782c922a24254677915f043a116a1b9c01f00aa302457f85b307360dcc6158413857a1e1a1b9c5b3153e068c3d983b9145602dc5c18bdb07560dcc5d683d1049a21e46ee818f123208640fb81b51a9d0dce2d983b90f6617241cd8412803f007c61441fda47e07f2145c7b906e5007e02a93731856007c142d06b1759007e1e1801f0b6616bc2ed8aff050a308a075c0f1051603aa1cac5b315fd015602a8c28862b0cdc6ec40559676172c18a8c09153e19d43d983950f7e30ac6a28d47057a314c0b58aff17ee015481b900917b61df460e4055985630241db8b831f6608541a6805510d10e5660487b30b962a7c38d8b830e3e0e541cd83970dfa2bfc5ed88c3034240741fd8c6517ed1c7e28a871da7522fda38dcc090f660edc54f8399056e145490a8bf70e3321a480e90190d1a4b1406186d725c51bf61cd839715fe2f6c8048cdb27ee178237ac3f318a61bb607182728ceb172459d8c09175a1ecc5e58a2d0d0e0e6c1cc901d15fe2e0c46182f707fa307218acc29153e19d459d86f507921bb433a8b3b0dea1bf41d486f518562e0c15d929902de0c545fb46fd8dfa1c4e57f8c2b0b66312a37ec5cb060f2bfc615830717051bd654f897d0dea1be63dc927a8deb2bfc5c192ff101640742c58689a3322fda33ac6750d111a7e8ab8d948ceb2cec37a8bad18324074461867507fa3074804905f1706026c1b8467596762eb460c901d11861bd41d485c90f5a0fbc198869f0ce91bd654f8b3b15fe2eb42d98c1910322034679929b17b51bce0a089ba8de31b1c85646ed849a1a0c59d90790d43230c2f3469f875249c41c08db3183a1a3e2d885e08d131a0c343cb3b175a368461546838f5e30aa33ac7ad153e2cec5c1926517ee05bc0a0867524b22eb233ac2ad06be3c0219ec08f13860cf2233c5bd24920f8c0218091879e119c0488ffa8cdf06d42734013a42240cc960811f0b2202a4109801306fe03fc0aa4653878e0d1464046478012143a321c7bb0c6518a680c92a7192918161dc82b3201a347a2fec0ab0425150e34b88d688cb0b2419f91de87f709341e690371b1a377464d822103690fe64618cb686af1ef416342cd8ebe023a165c3af03ee353c12693132086047c1ab830105f60dfc16582cd0c863634400892680df11942e4854300de16cc1fd83f9033247922c6c75b11b9150e23285430f5a01bc1fd83f9260e163440c88150bfa0d8497f89b10da626dc4c98a2d13a517f62c6881500de11944a38d9524de278a2c6c06f08ca16cc0cc83fb07f217242c645598ee21db4029454784a608b21fbc34912250fd61da855886df10f424284eb21ed09861e585d90c8e1a3a100cfb306de21a20c2c445025302ac0588020801b034c006406f80de28ec4b68129075211942e481851326066c1008a290b860f8c08085470ac228c2100c3c50cde251c23285c90b6218142fe87ad02821a7a0c2c3f507ee17641e58261050a1a3c24e810114620b8c2a3905f1a3a194c69141298cde11942e4896d1412251c3d98629145216c40c282010252264c4f18331066e188c4fc46298f6617243148a310cd3068427846298b8618a4334466f80de15ac51d466987ea0fec2d7866f215109862ec83f507ee1a3c1e591ef0122127413080470aaa3d4a329c4590f8d191e171849c8c3f48440f1460587f60fe40cd85cb23c917ee3dc91d2832f142c0af81170d1104863da85e680df25b403785fb032e0fd41fd8a291486171c2d88605020204845188fd30a3518160cb8a430b62171c1fa83f90c0a17844628893092e02944d883af036d18160cb8a430b62171c1fa83f90c8d17ee037857508ca171c2fd8993146247e42d7900913c626c41ce933713f2181450482b707661ecc8554605853218061e581e68bf71194518819b0b5e) (ReplayFast.packedGroup 6 0x83c30c85288c6317645e08a770ad210945df807d080e390c30fc089209a018c0e74619870248e431245fd8bb20f44810849d02be07822fcc561260240249fb8c75118e20145468c0717d2042c19a82630bd315a45ff459b8b5e16c459845878f5e2cfa2b6c7af154514a639b80e882b3065c30f415587d24be41bf92fb02b2034c0aa865d25a1140e2e489c1214a42a21f9c011000a04d2060c339020e03021aec3d90697384413142c38fc223620cec011088d03860ce82c301c10c4e2d884070bc2225424c4285907a0e5c1da824726ea4f4a0f6c0af004107ae0f581ed0675033e06786dd0fce1a120fcc0a50d6a09c20cac73b01fa143a0a8c343240d02de05b819502a207e45c182bb24f230aa0fcc0b702a2065437d8bad056a30ac1ae8313205a30a20a8c19518120af41588c2b175a0c6c0ca8c09056e2e0c1588bad049a02dc61487b302a22fdc0a9834b188a08549d481f903c22cea0a8cc2918121ecc0ca82b1175a0adc5c180b720d62cec1428aff0b660542142c7b32012307416583fd17b6233c1cb863084271a641b1938c82a31bb41f9406187a209341d783e900c217e40f082130b364082030c151022601820cac0b70af202dc142927903290c1e1e582238f724b2a0cacc29044617241838285016e088c5c18c2918561a0c0ca8cad175906562e486df048e27046a48195123a1ad4066880d183a2cec97f829915fd0a161118b83016e302461483e50b5e15b2111c0b70af202dc11183a7259e0a120d8c39f03610a161428223185202dc189cbad197a2cec2e58a2d0782407440f88c31246259c1fe87a9183a1b5c3dc928e84470a146148c09044609344838b3b0f660c4c1fe8c1d0802314c57f43138f66172c46188cf203a406483c88730bd24a7c1e683e106262fda111cc2918120a1405b8bad04462cec5168819101a140c60e86c70a522bfc2d98c0101364a945ed93650adb15d46114529985230245d682231676140c8048c1c8a0728b480e88c30b961a3a111cbad076a30a42818c1d20122bfc2d9839b0445140e61485b10a52140c57f4529985202dc2d88787072e004c5ed428598520a1429490090ada161c3898b3a8b0f41ac2b6cc29050a402457f85b3185626245d64529850a30a4604900915fe16cc281c39b0f0d116e73983de850b30a46158c1d0b620a142818b3b08b6312c5d64503816e307465e8285985216c46158c090f6a0a1459d8bb50b9609cc1cb8cb7019a2f6c46188cf175a21cc1f083310ee62fdc231c3cd00290a16142845b8b6226221f4c3af27cd0f56094905e810b0d8497687b90d720ea41b092ed07964cdc2ed81e7204204740428de523de164c02287910b0e08fa07fc0a90b22055410980fe86af1fd43f6433b8f961fb214cc5db0532170c00691b10bfa27aa08ac3ab03460b240ab83cf25fa457c08a850282eb455c97f40b7803e02dc0ba833b185613e41ab8c09056e2e0c36387b726650d5e19d8c2b06ae2eb43de846286af0cec61584f905620ab46048b830f7a0d46363933286770af415d82b518122e0c3fc8bac82eb007c05b833b02ea30241ab8c2b06a22cec1ea87ad08c50f561dc852907be48541cd8b8308022bfa1abc1751812007c54f833b016e0d4459d83b70f6217440b58bf7138a21a490a93a917050d46835833b867602dc319801e8677007c3db87ad0d0e2eb41a883b5016e2a7c00f83d507d20fd427c861115fe0e6c2ea85bb090a0d5c2b785771846304c2db807d0cae200c4ea8bdb06620cdc061897f17ee325419d8d5322710fd63d88c2a87d30f545d68351016e2a7c00f83b509da184457f839b07be21ac406931b0ade308a1eac351175a02dc00f87b70f5a0ed4615828115fe0e6c1ef886b10de20343ea86df0c0a15fc600809b27ba2a421abc09b014226743638b8286a330240bac01f0c8602de00f8175181202dc15e82b118562eb418dc6ef09ea272205bc01f153e05d46048c1d016e2bfc90580a30636204205bc175181202dc3d6801f0f624ac461541ad86a207dc1f44175a6f202de54f801f035a302405b8b3b02ea0af415b82b118562e0c5d693a90e3e2fdc0b7839707aa05043db8bdb06b23c220bac1ad181202dc59d83b7153e007c0ba85d102d62fdc1ab8b830e3248521b3c75f209d0d5e54f85d102d61c720bacb3b175a03342e8868717960da427a8357032902de54f81ad1812307400f81a306ce0adc1588b83175a041457f83b90b7205d405b833717b6070c5fb4367803e2a7c60e81ad18120a141fa8aff0b7a0d9c94e8c2a86cf0fd457f83670e622e0a1b3c3af200e119c04d8bf71ffa21bc18dc7ef0a4215dc60941ad983a2a7c00f877d167606b422d83c90ada2bfc05185b90c3230ac3de831b17060e84972880b062e1a2218dc3c9049a36344db907904160cc440581b119e60d9c5ed831b11d62fda30cc2bb0ff22e0a2b6c3c9075249b222dcb3b175a1a1c60c881f124613d496283578dae27220d6cc1d0efa2a7c00f856d07920d5c57f80a3035a186461541ad983a007c54f877d167615b41ab8aff0b72028c37b81ad170602f436887c8835b4cd406183c9049a43c483c86d70fd2202c8e280f102f206b21abcc1d06ae30ac3fc8b830d6a116a3fcc7bb24f515b659d8bad0d0e306440c881d101a1fbc9348aff01460d942908c230ada)) (q (ReplayFast.packedGroup 6 0x1a2c9c544338b661bd421988c5101a1532219c5b318e90c161c380c70b661bd41cd85c908ae2cfa10cc30504310e1e219890708660c161dc804f018e155c363856909de21ec2d983ab18023ffc04d8101233612e490e83870609155e1cd85e7118a233c40688732416155c1ef4433a0d60866063839b0772179c467887307be0af41588bb2818f179c027812d043210cc31088c30c9e175c93a84ef018e21e437782390d1647d2063d019203a031c553464f896e188446788731186177456587bf1a8a40dc58182bd07c22abc3b98ade8c43230c80e8a2d155d10ce2b4804f0bb249d44619019025a41ac1dc85c90f521b5c3278b030d8e13bc973827d01b2110c219856b053608e4044863f01061c9210cc569025a179c02786210cae49d433088790dde08e43b8868b0886086433d46619596230c80e8c19155d195e2ee87bf095118862f388cf10e6230c80c804f025a188c57e86210cae241c565465785622b7c7fe856b14a5188631082bd07c20cc4a1a85dd09f6172468f906b15862584562464f92de2b2a310c5dd09f62bac579840706b250d47aa44b5856212d230cc5b30de917162d98ae68a9f112c7b6454b883e02cc25c427d890a13bc26f404f8ac209f4027864f0c32152c2b586211655152e2b585dd025a186413e85c90b8a50c46a28d470bae3de42f28a1d118623143af901d101a153c90d855f0b42355c2a58aae8c33013c13e86190c9f13bc7bc4619825a09f430c856b180e04cc5468ecd0212042c5664619809e241c2b593010c3109f62b0827c8aaf0ac45d4427d8ad609f22a6d20b166913466078aed0f022f3213ec04f025a506c2eb879104fa13442e485e31186407480c80c7165613bc1dc90a70dae47d2268c27d0ad212dc3ca87890f221dfc027812d0bae17742e284d10e42179c46188c5203a2034a07854f0abe16846ab854c8a9f04e44df854d955e2cac2a5ca5b24161a1c58c44d18266153c2ab85551d8a3dd47a38ef505d205ec53f427d8f221dfc2b4812d0266013c2eb827d0d8e13bc268911d01b2034c9c480e9263a0082268c5d70aaa110c222849d039e0dfc06986b925a210cc010427d825a177402784b70bae17142a5864f0e42153424e81cf0abe0dd41c080d901a6142c13e84d104f115360d185d70a9a123426280e920420dd41c08c5704f9193e2a785579ec23dbc2ab844b084a3d522abcf611ede112c2278f550082391a2a7c13303ea3b122a5c1a30bae15542a48657039d12ae80e9019018f1a3406392c4886b059421a44a98bba4c92027c5610ad6013a251c4a30952112c47044a99ec6114472244a39ea63d5c2278e42887707ec327443583c61c4a219c6c10166132c26d84b9135e1084029430589463de2115c1a525b1053e41b916c809f15a4027405f8a7610cc21a866100be155a027c4b7025a04cc2ee85d70a7608ac24287bf1ef23b346a281f509523bf42558f6d009e3e4c3c1854b1f0616ac22584a31ebd013e02f843b110a22241828837029e3d443cb8f83009e113c9e18f2c8957351424284b70a9e132c2558eb11d26038c7a044a99a8a12dc2aa854d1eda12a42518f5f089a39449c4904c8e271c4c05680208e6f1bb40db4731875e0f8a2abc0270aae3bf231cc3b91186233c3b988730c71188e1a186228d9307b4192432f85920cba360c6c90d82014a389c713004112f61dc8a20890f121c25e471f94f6179a38ec025202910de7368437189a3f621c3c277070e50ac0e846ed81521bb238cc5e725de03c2389c62509111bb605780e88d7314249d145938b260262342c24d0c5d186630c86848caf13542af462f875e1e82229c3970c5d07b605481ec853706d411c86911b5d04b62b08657025a0f142b585cb201206849fb8453242215a409182730bc6311c853813901860334464875f0dae223c14d8fbb232e10b435c8ba903862fc235cc6b903862fcc2fc8bec8d732eac2fc8ba685370f1485386d7188e1d7c13980cd0186048c09c919714e611142a480d5046e26b414d4453a0124fdc1e285cb0ad2048c13985e3188e429c09c80c31192233c3af86d7111e21cc8cb842d08a628845e983c514422f642fc8bcc88a74fdc2e585e31192223c1398a7f152e2a6c5498397176a101c07284528d1f0ebc2c8850b064a0f8c05781348caf15842b5812d2012188614b8c75118640744df8a2d17462a340a093a917d117f603493a48bf3101c9f8412d825a1bdc804822b8bba17f2096c6570ad617e4804812d19b6296c59a83b90b6231d446788730c422c72096d00914b62cd480486870b361a3c59b8c75118640643ff875f025a1b5c80481a1167e2c742b4927510f2070c3bc8b2f04722c9403e84070d16110c33d83371c8608ac7a1468fa0122c7459b8b170ad20ac43bc8b2f0d13101c79846878b360ee42e48631872e18c232bc56b0bf22caa2fec7bf279a3de22fcc5f90ac24c041d785fd015e48440db80490cae41ac3424657a0120ebc30c824d04ed17f62fc85fd0cae17f42b093010a521a1653f8bd90b9242a4467887317260ac4341cffd1779195e2b090090c334fdc30c46318672095230cc397077231d43c388cf056221cc3108a728bf317e42b09009075e18640579211036e2f045e18a77007a012c2b48bbf00fa493a30cc5f9201215842948631178514a62ec819702b2) (ReplayFast.packedGroup 6 0x1ee409687fd0b920ff4461901d169a4bdc5398acb075249948e98b9b215e2c5a401c3cb24e120063fc8e928ffb013c40083cb0bce23243f788c5101a15a440185b10ffa4b9415680a514a6148457647fd879604b414587fc90070ea493848018bce23243f7812d0b62046c2b48b11055a029452d8521165d1ff655f84b316b11fe605294208fdb10f403f47eb878e0d249328377237d1f9e35a8a6c8fc31ad45b2407fa03240742eb8d57137e01fc65347d18b921794461901d0bae355c86489bf00ff168403f46c18dae1b023e5c0ed01864cba3e4c39916f519ae0bd866a87bb0f7438ec87110ce31f204cc625013119fe0d293d683f30aec0fc44f78f6a13da302c7b10c09197608e865c8cf719ec33f42f585ea1c72088c2af022114163cd850480b316ec02c42e1877e0b8218fc7b3063d04de22b8136815f0e5c057465f825a02da22ec45d0cbd18d61268c44805f0f340174289879a0a2201ac63500690c261d083088f470edc4d342e1828e0b823d0c3d1185d1df61d0883a84cb0eac13247798b9e30fa35cc5b30bc114a62d9839b0c1d138e1cd8af487cb0cdc35c42978b9643020e3c3c5087a175c80e90190392071c06181392402432c36b8fab0abd013e02787b31746013c3d983e52802155c595404f87ca0a5c3bc8a73162e2ea42b0852914161d7c4ad86d7076e172c2f288c3203a071c1398139119e21cc464888f01862eac0278b4d073232ec0be8569232e1df45d342978d1e0a5c1f285c90bca233c4398b450236138a3bec42d1539138e0278b10881f0e6c7ff817b19750a5e2078561052d103e08d877c8677103c206833a850f030c271906912660a1a3c5ca87215e2f8a3c3d4010b961794461901d151a42bc5f4477d87ca2caa349c5610d250a1e75b8fbd09c60a1c8348fa28ef32e8ca00812d0b92179446487ef0ad22a34389cc0516de1c4c5ff4773a80230145738b6f0b923292349cc0515ce301c5b785c90d251dc64c48c0c87cb4c041f247598b6216bc54a473b82121e2a390c2ab14d51a4e2d886928e270ab405285208deb2d345cd83990d591ae61cd93628d27029c3e845e982122f0a2c2c0e9093911e629085b10fd61fbc44988c9093616142f043e587ca17a423c812d07ca2dba2f4c3e50d26172454685e90d711b0646292e9119117a605285b1088214842f446b987ca3012349c12d16dd11e61568ba287cb1ecc09683e5056e0ac45a643e5825a1a4c2d883fd07ca233c536847916c91a4e0968b7b07ca1a3e2b093f68d0f1ebc601467f8cfe2e8415d8b428cff0ad41568b6c8b2740841c0859313d519ee15e82b1056e2d2a337c17304a908ee11d8241007e02221c6cf13199e3d0a018c24d0061008e011866f0719074601f803d03a23eb233cc3c513750b4617391088063087c1688031072519be3578c6285a30b44110866e8cc3087c33c46578ebe1b5c3d1454f8b661f42182c58f229108f62d98aca83eb07ec11e412d825a153a0c6c5dd21aa305a096c04f0f2a414c182804f0f7215ac2b4812d031a0e9c3ca83e707620e041bf92990ac2506c3c887890f5a33bc0fa8b39275e022424282a70dae429a0fac1332836090c120921d20d2128c5978a9303ea048c75f864f82fa38ca0c6c5dd09f6063479a8b3926425022317c60923b106360c68de10c432fd486d441b8b622a5a182c305009e1ee420d83ee860b0c143d6854e860b013c182835507de013c1828355074e0f9c1bf878919dd0c16182854fa1da013a182d009009e0c143ca905282d3087c0b4916e860b15841824099804207b404c45298b622ea2182c56b060a04b49fb8b170d1e106c2e585e5118640742eb804f074e17741f38381076218bc45c81c7018604e42948445087a13ec044818c8a531dfc2af441b86be013a182c12d27ee046c9fb815593122cfa096c04f07960e9c3ca83e6818f1a4c9dd40af873e2b9a027c54f025a031c05785c9009e30142d881550ad6106c18289d6883717240d089d716560f144dd85e10282230c5f4901d038618820acd0850f0105560638bc70ad6031c02785c9180a153c4eb81550b621eb40ac40af815e14ac02780c7180a15ac4eb85c9060b2b9c05187d102ab158460340af818e153c02780af0ac205543d693f70b92275c6038c05178e05662f088c5118e229c40286990bd2042c20382630a3e0cc419a874122361e62096c6c7009e049e3d6812c815f14a42b09275075602bc09381bf08360c14221815923450c1614d83050471106e37581f305360c1620d830488af1ecc22b4557945a172c40b454f818e013c22bc7af1819031e3d9804f8ac2013a02fc54f1f05013e02f85570c9e017c0278569095241147bc405f818e115c02f412d89de4cca02fc04f00be031e063812d0ca3506c60689891745193e8e6864f08af013c363927508ae1d645c6464fa39a017c027462b97ca2f8c2038be08c4328b45d14557809e21e493a845700bd079611581e48a9b16446ce4387875607dc19f92a521d20e1a02fc6f724ea15842b58569060a0a6c32886eb0ee21a2c221867b0a9a3d7c7c18f6d0c56112c33f914500bd15363c487950106089c0338e1d1f5a022222bc5d7047210ce0f9844304f90e1e1d58da8860b108c32489a28433351c6a285a4818f158410c8387018e013c93a830510f2063c21989af00a6))) (q (q (ReplayFast.packedGroup 6 0xdc03c85f88c5b00dc03c80b70b9217e42d885e31186406464f862d17d20eac0d183cf06860b248a8915f025e42541c38cef043a1d540da462d978e12cc57345f98b620a5e14b80b686cb0f2c522407986ca01e223ac76924d5103e069822c83ff07fc097436586ca41ac1b28037016e16c42e485e31186406464f85fb0ca618b21b2c037016e16c42e485e31186406464f82070ca62c9203cc45f0b6217242f188c32032327c03c80bd06ca2b7c1fb86d1081e2afa1b2c5b10b92178c4619019193e231440680a3106a37dc97b836502022d942c68b7e80f3117c2e485b10bbe230c80c8c9f00f217e43358adf1c0a11d2335c5b10c5b2fec4c48b9a8bf30e9c94c447589662ef203cc3a7100601e222fc037016d01e62d880370bba02dc10385f9017a20043fc8e870f223a243dc84fb08d211d422f8e831c5a3a1403c8d2e8bf300dc05b85b10b92178c4619019193e081c5928037016e17e42d882070b622cfc4c48b170692414a2fcc3a70b6217242f188c32032327c1038501a5662c9224cccdb180d10263a092de87bb327c5f442979656081e1e28b96809f0f045cb4037806e013c54b416983860e44430404f893200dc204804f077204b43e4856127ee17248558255066e17e2027c169027617743df812d0da2013c14b816108123e242c18339069a3d420b4c4090ac200dc027829702c20ee49fb812d0a021dd437783dd066211b20b0c775079a06841d6834305120b2493a815102d245540298161041a35cc103802105fa185e12982f48bf30adc5af450187320e5c5a84297852e1ecc14b80370a0204b455c804f0bf241ac55645f98b961b344388867215215845774501852e1ecc01b8297009e10f483585b3025a2c2c24dc3b914550a5e09d812d017a00dc0278ae116ce16cc97280a11016407414b849b20d62c9a24dc13b006e013c2e5878b0d0e1dd4013879f0dde3a3214bcae10b664b94406906b052e2c9a24cc7b3081110f61cd85b30b960edc2f182550cd6048a204c037027630120e3c3b707320c5209dc037152e013c83581c7006e120401b8b35006e071c610868f078a066c2e4853b0bba432485388b90fa2179436b86dd0db2030c216843d118a23249ac888f08fa3eec091885d02761cd43b5890b0a02289460787e508124fc2240c7af1841071e01b8a97009e105424087ad006e12648e981c70a5604b405e8af516f62fc45e983a101420efc19a82c1104a4ecc1af825d1d291266240804f0f5a0b1c0278415006e2bd459a881517a61a7c4df4481809e0f243dc9067009e00dc54b84150a5604b42e485e5118a203424092f715e912063e58ab8881f02944148e8a806f013c835803685430d1415041c786924acc1bb8b7c806f071c01b8a5a838f071c01b89d726f2071a137ca6d1966294a0e3c037038e04b42e585b10bba179446187eb0da22a8c3f38f70838f00dc0e3812d0b62172c2f28a8d119e21cc3668a6c838f00dc02783c9082a1ee49b8812d0b9616c40278a6d0bca230c53f8a85073a0c5a067d41714a500de0e38037019e21e20e3c0cf006e013c2d887b3078a26ec09c81410c2e2fa209fc7b316dd033e9bc8037806e103c02785b10b92179446487d50fde2314449883d05062cfc09f80a50d6a0aec13780f10a42126c076870b0e1e18b403c8481019d04fe0968b10806f172c2d885e51186103c02785dd006e1efc3c340378b62172c2f288c3203a1a340629019137e04ec09f8ca7215e23243ea87ef118a224c41e853b038e029441886b505761264387826f0a42243c0ec80370f99071e2d885cb0bca230c80e868d20324b14653865b0dae030c4df813b0bba1fac85788c9111e066c096853b00fe4d640e3842d08fa217c39a876b121614042fc919916b920c68cc88308fdb085411f47eb8fda13ea3c3c7ed0951103e1fe8787081e04b402788cf10e625f45888b2b0772027a3c3c5b10b96178c2e5840f025a013c46188cf203a21cc857897d0fd61e1c1dc809f16c91fae3ba887d137d1a4e1e690d2881f0ff4207812d017a218c59587b91001103e2d885cb0bc6013c09687eb1186233c43988c5101a172c80e90af025a0f144df86932816103c65d83df06624da415b8ab28d2704b434947eb8b96230c80e90af0b6210543dc87eb07de0d2456f4881842a46cc622487f804a00c243ec13918ed21ee3d987af165121e63d98b2a90cb2abc6598b1090c723144068aaf263632cc2b08b0c90c30d0c132483b866e2c9241bc5cb176d20d66798cb316b120ce97a8d948fd72314a0b87ea9063230c80e90af17f51fae46188c5203a20348578cf30fd62d3a417c22b004111e63d78bb2809f013c9bc8478905749945f848298d6a2c0a413c3a9256520960cc881325c9205e40b8c189047230c2f04815827205045f883c70eea2052410c5c9138e02941568b2f08831104290481586924dec959480998224d945e647fd87862a0a23cc47917521a3c3fe84790786429c36f8c208ffb013c3dc87fd23a611e408d8b348ffb013c096847916f62bd43dc812d00f702f403d47cb99e62d42360d0a9116a02fa23cc5b10ffa1f2c40480a514e62ecc15d86b508f22e9c1fe88c90faa175c21e86c10e1520263e5812d16991f2e3fe804f025a16c42e4898902362cfc2ec8b890b62179446487ef055a02943e547fd809e) (ReplayFast.packedGroup 6 0x2941388ba306d60ab4389885f0bb603b4279847d018613840e6842d027226f2252c037016a0a2c2fd85c9094a12a405b44ad828e1da481d44a98b622f1c2f088c3109e0b845f444a580d600c405a828b0bf617242d8813f178e0e742f088c3118a2324422883d0fde1a641a6800104e304fc05287ad17461c4c1e182ad048e13cc13580f104e207a403b86af047e36243924441a0c240ea1c3c6ef131d0a2e01880b5051600dc03585b109ee02da145c03700d602dc1c3828b02de0a2c20a85b109522c5c5928b1110420ab40a384f31e050e1e01b838700d50a2e1d4828a870f02dc1d485c90b620a2c1c3882285171eb493240b5806201ac05a828b0b922b9c09f85b109490a2e01b80b70b8e0f2c220828b0b8e16c4256883515b22b7c2f0885505c112b62e385b12109110632c80bd0b6212b455f80a50bc22314406800115960ab42208e9709e61342256c5b1210a20d205ac031006e17242d880b70bc2230c462901d101a08244324031806e01ac2739379181217243d685b10a7200c45e380b50bc2230c46288af114e151c5f48769028e40ec603869906b212b43ad87988a8f0ebc62e8079180d00c62d885e11186213c1708be9118a229c80c87ad00622e8c1e180d1180e13fc08593d50a361d042038699069a2ffc3cc927f1abd00c61e783af034600c229ccae7172a2f1c35c80a3118a153c4068c071bee1d6c080889e81af0eac0d183cf06860b249488c8305fa457c8a882f5025e035a273c0370b9201ac2d885dd003e139c27bc49710f1139e3c987ad0b621784461926f070d12a62d88497828619e21c3d01d109e082459282e116390cfe0a38b248587171c2f142a9867e4a4214fc5510c4e0b0a14bc75f0a890a1e3a78ad502162bda134cd95160509160278b2a83f30ce415b83e083b70ce427b418f8b8206fc24b853880f30b2419f81f705f6416c677406b80d616c401b8079016e287433a876903b607e45b2803700d601e40ed81f9016e16c433a82450b62063c50e424587fa233c43988c3115e16c44ad86d7143a1d7c33a877905620f8419882c9162231746b2921f0bb62dfc09c815d045a078c4de848d255907e62d8895b0dae02dc50e87690ef209141348b9b03f22c92134c3fd119e21cc46188450b62256c36b80b7143a1da41dc84b513120ac41b48bfb07c20cc414181f71bd21a64121820b00ce0744044829109e60a1a122c0b70b621de412282c9034228743af83430386454458b82c91f7e0eb40d083cf1aca457c84a815d02c618943fb821d00a509161fe88cf10e60ac41f08331059233bc3c48f4083b701ac1fe88c5101a482c01b80b70b6228743b4875f0cea1de403c81db15662a9416483cf068600bc6a993bf1aca2ac4105815d07fa233c43988c3108a0ee425a82b106d209a414841db80d60ff4462880d241600dc05b85b1143a1da456f806b07fa2314406920b0b6201e40ed8a1d0ebe09120edc3fd118a203490585b113120ac458181db070d09160178aca831f1d7c0178b4c81af1f7c6b2407980d616c401b83fd016e2874467876910e612f403c818f02e6035a0c7c07900d60ff446788730b6200dc05b8a1d0ed2063a0fcc0dd07a241d20c7c4bd0b62256c36b8bbd17be26240c7407980d60ff44678873097a16c44ad86d7006e02dc50e87690ebe19d41dc85c903f205cc3378b4f096a0cc403c41f980d60ff44678873097a16c44ad86d7006e02dc50e876903f20dac5de818f07fa233c43984bd0b6228743b48bbd118a20349058ad90ef22c7445385c905620f840688bd909fe479448080c325e21c7c248817f0a3507e603583fd119e21cc25e85b112b61b5c01b80b7143a1da43bc83b90b92095425a818f1076241c5c5418fa74e2e4a06bc5b118fa233c43983b9214e1b5c50e875f0b920954855833101ae2d1415c8bbb08da2e4206bc5b116ae2d3c4c4807988da2d02035c06b01ae16c401b8079016e081c1fe8b2b1186068c80c8c9f17d20b241e784a906860eb43b8829f174501ae06b806b006e01e405b85b1040e0ff45958bc70ee223146068b6f021a0e745d1883d0d6a0aec5f481f907a232a412280dd0dae085415440d781ae063c1d6803700f202dc1fe88c32032327c0d0806b0b62081c5958be9079e0b241a18297053f45549a6820d19060bfc17e861713650a5e2d8820716560ff44619019193e2fa466d82c911921fbc4578ba307863854853875f0dae359409c815d180e1c4c90f89bd09e6078c8ed418f806e01e405b806b0b920ff44619019193e16c41038b2b17d22f1c0c78001869a08540148001188a151c95e418f97460ff44619019193e23145f488c90fde20f42d883c31c2a1d843b28b6f014a0e741568247140a1c4c1a6869904e2110427987f31bfe3f540c1c84327a5035e03580790ee501ae01b8079016e0ff44619019193e2fa4316803700f201ac2fc80d717461a14000863481af16c43b8406b806e02dc1fe88c32032327c5f480370b620a5c1d781a1079e01ac018c24d00621fdc36281b5031e3742035c0370b620a5c1e783fd118e20141d785db2042127491c80d30272057403581ed036e040401e818300fa2ffc279942c806309341e783af0342412413c8c9b015200c41c9829f01ae139a068c3cf01a118b603c862d0cd612a62ee87bf095215cc83586508cd7)) (q (ReplayFast.packedGroup 6 0xf4c2ee820b026e015410585dd17be2ecc31183b50562007c2e38125160631741d68c270b5e42a485588c50732229c03c8b88824b16cc092420b8f66076c1058b93076a172427785e71186233c80c88730f5212d436b81730d3247d2105c1db0bba188c00f820b0bce230c1e7834320321ffc3af90950772171c3d486d70c46176c277848509be0b1403a84ff0ae62eaa105c3430bce230c4679019108a21cc25a836905620ed42e383cf0f521ffc36b875f212a082c14880c326750b162e39019115e1ea43ff86d70ebe137c49b885880ab01541e985dd17f62ecc09b82b11ce63ff202ac7b3058a2e4c0ed8b9b0bce233c43986f507ca2b2c0fb8054858b1ecc270418589de078c0c292e7223a1b0c16244e18562076c27085e7119e21cc34144e18562179c46788731ffa12d45a2839b16ca07dc02a8ade830b170c2ec848503c626740c284e0897f3b3c17282e91f2e4b6c7e1425fa03e37c212ec25d04be3a521ddc2c107764f4c25f42bf81860afa2a7c4ad11664d1a2a2d21b00fd000e41c8002895b173425644418b9a0b843b48147088111de1e2901d20321a344df80c302724b8c93f84768a3b16dc16491e305fa04043a0851c89c7138c0294285901a0a140d5452d9092445a23bc3cd11010f6e27f847684af0ee41ed41fb8d2a07ec12141df88fe1b6c35882490d4907760ee81df10b506b60d68721151506b615982af14c5033e3dc86d2815317642c2405181522a8402880cf0df22a5c12b8a5b0f7a49a42e881ac864b2a143b48a9e84af1ef436941ad94a629cc3e18819101a1e046fb8a7f020206b2067c051154202a418d8a9724d202f412b80cf064a14b453943259496295432c856f02660c92296c2ad1cfd033e53985d114da1f0c067881889ef0d148164051954202a418d805089c70f3410a834d025e4eaa1fdc3ab07f5014654b8a8d154202a42718a730a8a0ac452d84f507721a643db86112666272402886c514a614b41cd920b150a13dc4068a7f10d64ee22a2ca730562306440c880d2416294c1d784f50ade15dc54d86a71f6a2a4a296c6990f6e0d3409787990aca15bc3a08a9f153613fc4568a7f1bd21d5429644f78d320d646f485ff1ab5138e55080a906362a840548a9714e62a3453692ab04ae02f41da82470556294c27a8b15014e0cc453f856f0aee2a6c5499435080e3a6a25dc7691881029e2dc80a703662c521f0cdc9253d0d9e1b3870127790d9e79d87091ef90c9652f8e7514cd099e4f787a0820b293c544810f14ed02a655081050151095e05280a3149504163dd8aa3152e0c943688a6d0fce02941338a5b020a095c539426784ce23da12bc3c9064a0d9c9259257255e1374021856f04ad0d9e551832514da0aec54b80a50fce1b4405e8e98864b2a8c54b927b14e6041452d826719a60bc452980c314fe028c9ca90010f01041615a85d1019a12ec99a8a530136492a054c4e709c62a8c54b8a8d154202a415e832514b6119c1d78104864b0af41dc85d11b4229cc1928a6d0fce02947d988fd266a21a436b80c3203a40644df8ca702720d9a192cda109ed02a65428a8d152e0af42a28a5b0152041636887e71e7102a60828a730dbe02a480c8c690a7102a62de83250152026c15e87e910d223e407880ed08a60f843868077018629fc198867d237607dc128854780e208fa2a2ca85203614e62b280b689c7139c27144f7a75229ca273caa30f622a32271ca9715462a3452983b90ca9134652d84a9953e120680d8a84809b18dc026446f828e050c59042c7858e2b440858aee858f041c0848bce851717241df876908ea160462341db80620a2c2408c21058e50049fb852b19b6076c5e942c789024fdc295846f058d120616380310516120401b8c1d0586230c80c8c21138241ac5d442c780620a2c24080370952500c3ec8c1c851700dc018828b183a4fdc2c0857f09a20b1c60287b309c62f4c62e8bf108eb327c0a3847489c71ecc1f8ce7309790b1e145803109a216049fb82c708de2cd2163c037006230740a18209078a40741f888690ed22fc462e8bd3097a30143dc82c685170a2c3d987ad09a200c401b8c05183a0b1c32c849716690b1e1d4880300622f4c01b8c1d07522cd4104881b10a60b84415428b89c61344018803705160eb41638c1d0586287446288cf0ed2229c4398bf118ba306c000807916f62d145d442c7806200dc1638c1c851700c414582c3119e21cc25e8bd289c713440188037183a0b0c4619019193e081c2718be30bf62c82271c8271809134629584d10f661344018803715ea307427182c3119e21cc35688c5101a33cc98d84e717e22f4c27b8b7b168a00045d444f781ae1d6c60d44e7887a2cd2268c52b09ce134401884f7180a1eb417844f7851600c457a85c7172a2f4a273c4d10062139c32c8c0489cf0a2c16188c5101a00c457a8cf317a5134629584a980622cd424b828a894b1b5c2ae42c7840e2cd2145c03700623072138c339072e0f62035c399076a25ca018c06b0f6601ac018845726f201aa0c7c7ad058d02d60a38143163d00c603585b1006e00c405a828b0bf617242528c090bc2230c46288af112609c41d685b117d2051c3b48d130a8a301c2c484fd0eb604ac0c7427186b21a6462e83cf0002301c27f85b10bc223243f788c5107a230c4578845027e) (q (ReplayFast.packedGroup 6 0x4c0a5927903920bd42d98b170cbe11e404742f583922c5c23c832305ea197a191cacb11c62eaa17ac5af011f0f1480d8123188e04e43af808f1735072693c8b1705ea11e42e581c885eb2b2c2e591f9023e238c8f78ba917562d345d9809b0d6a0c4c2bd8ba683934bdc5a6414b832e15d4009814b06462c5a0a5c2f50cbe171c1d581970026047c70089cf162e2e8c5d580791752066c1db84ff0bc226ec46188c5029a05240a5901d2032229c5cd81c917d61ecc0628741194e429c28c885f0cb61d84351833a85eb065c2ba82f48647074c5d1861915950bd60098b1717462d341cc82b70f660edc03c911e84c316cc2d78ac6832f2e4c0cb8261053b1eb4937426194e6004c0cb8b1706aa1a8480e897717360f1c00a4197832e074e3d98ba2832f29cc009819703a6076c8048b170b96076c66d80790bc609844678873076e027c5a6426180f20f141038b9d214e498c45c41978026065c0e9cb17174610f4565419783b61774804867b1709035e1d0829c80f316bc5d540558a7e009a009c055002601e45c98197174501e60098b9303a6098400985f914e611e409383a505ea197c2f388c5114e2b2c2d9828b1736035c3ad807917550bd656585b318ea231440692ff1699098600981d30cb22e4a0e9c01300aa2e8a0ddc0a301422d4208acad925ee2d62009c013022a074c0dd85e683a71ebc5ef41bb918640644e08bde824f176c1d48897001a4cba08ac05500262f1c1af80550026244c5e3401f918a2922009c01f032e007c02a812708ae06ec09680b7022a004c2d9898903a62f9a0ddc457002617242d9898925ee2db2093c01f06b6015400985b30b9206ec130812d022a15d405b8be9180e1da40938c050146178446188c511924064457880d0fde4d1c6898df7229603aa130c13f03fb4bfc40688c50d7106ee02a801f002606ec09680b7022a16cc5f481d38ed238520ddc0550c2e2dba009c013032f0f2c96486010f120c8a009cae723f24b042b5801309ba02dc08f8d630b1e40ac1d681bb180e13fc8fc8c0528020d6c5f4876903a61d040fe837f032e12720fec35b03a61d0427f91f928024b041d6874b041e065e2bd813917fe344c203941d1161037e461901907b9007e06f8055003e1eb4178805501be007c4eb805501be007c57381db08ae07f466d84ef05ee12142ed80b721f6170c1d681a3180e065c4bf86d70dce1c6c2a78be9079e0d0c94889b505fa07c40f182f502c644748eb913908b242da0fed0fb09ca115a00fc1fd151a07f40ed8ae721f6007c27280b70786076c1458be918ba50dc85386d7032f43ec006933a803f07f457381db0b8643ec2ee87bf04c2007c09681970ac219eca1b8dad0786068c85386d7090a078c86f4261a1f60a2c13085af17d2317460342618786262470a90a717f61d7c36b83cf0686133c6b2840f04c112662d7849889cb49d40cb81858bb206120fec35503fa294c204c3cb190107f61e581db03fa0e941e592710bce230c80c89c11605098624285db09ca459c2758856827704ec2e191c304c206f206fc40901be076c2b6865913ad0da6156836881bf189c06f84ef0f5a0d4431246278f5a0bc422b46258cb204fa204c0550812076c31a85b30c59102631286270c2e19441e185c90b6602dc8538e150bc61b7c3b488c51546229c6138b8917f6042420480d68ca3185c1e185b3016e429c70a86df0ed22e245fd86378eb6035a316c9891545189e09685b31312185c5c4462580aa189c31683c309de176c2d990a70dae4b9c13e80d90c4a150c8fa46358cb22a32316c0b70b8e4bda313c055025a185c312c65916dd185e2e492f68bf7076c53f45f983b629ca2d2c56b006d107637584850a0a07cc04e841d265516263da8aa28b0b0aac1598b8889130e641559002849f093c244455d83b62a5a2a8c5b315b1147695d8c0089bf14fc7b641d399fa480c0e9449b8b661ecc24d4369848e1df2187c575283508163da85b307360be202ac055061e2e4c3d983690026197c1d5835b159616cc1cd83b903ee08145d584ff188e14743b48b9a86d31ecc5a682b7077248544358871101a219c97f83fd159647e45d4430f80aa0c3c32f836909bd14ae3b7875289bf1ecc15883b50a562b6426f9337118648345de452b8b8e04921b4c7b306d1049e363812686d3015418780130cbe0d6c2ba82b10b8e0ed4a0d8e15024a1d7c3b489cd15bd0c3e18787b306d20f4c89384b510e2219c02a84df87fa0a645e9436987a6449c25a886b101a2b6497f8b58861f01542b580b706d2137c1d681bb20664fdc2c7902b09c20c3c5b244e18f66172415883b5073242aa26fc7b30b920ac41da940b08fb14ac85543698f660d6c8fc940b096a21a480c8c9f0ffe1d7c4e68b6506b6273425a886b101a47e497f8ade858b1724302820b873229b204cc561016d015604c8054826f39cc25a40998bba1bdc1e987bf057a1ed47a0405580aa2a8c3d981a30bba29fc53983b50562172409b83cf06860b24311801f04162a6c2d784ff024a311c8558a530ebe0dac1cc909506524794536815d00e211f47df81e30131082e66d875b14a6035c2d98a2b14d904de5428137006e106c1928a1c826f04dc64f8923124a219c4398a49168a2a6c536875b0d8e2e3209bc0b70cbe29b425b85a5153616bc33a405580aa) (ReplayFast.packedGroup 6 0x296c5368a8d07320ae41db90aa831b035c0ed856d01ae0a7422f81210b8e0b5c02783c903b62a5c10c83f88243076c52d40d78242115c09080d70f5a0eb416b92b9009d048606b82af19b604840f2818d153616bc8fb811721f60eb40d08a9f059a0b5c02783cd05920d0c8aa820d0b0a0bf41298021043e07fc26741c78b9616bca1b8b7f038e2fca157c12103ca063405b82d7009e0f24350821986aa40746d28015150906360f280d7024243ec16b804f0ac2170c54d85af031907960f280b70fb204820f2c0d7024243ec16b804f0ac205840f285af17e64bcc4bb41e58b8606361e290a711721b5c06184850bae0a9c9a984b7105d048614e8b3f01ae0a740908cdb06762cac58882b9073229ba090c29d14b6035c87d829d05ae013c0908b3b0b8e179c46188af0c4e2cec1e48355075a06841648c5d22aa2cdc10688dd0b0a26d419e825300421d7c66492a282430a7487d85c305ae013c0b08479164a257436b84850bae12dc0f2822b26a60a9c01040d785ae013c06b87ad074a115a06bc1211546048406b818d160610f4606418d853a2cfa090c18d055e086406b83c502420c54573860f15fd0c562d9843d040e3022157c0d704320a7459d8aaf16222cac2e382b90772049210cc2190b96035c16b804f078a0abc5738abf28160c5464b8adf10d20b0e1e682c90c390abe10c85cb01ae10f42b082ae8433035c14e8b2b16220ae42ee83b90f7e0f7410c8b3681af035c0c6ca6d053a296c1f68a5282432e0c55f85b3172d035e09080d705ae013c8cc818d0b660c8c1ca418d878a2e5c0c6412181ae0b5c02781210eea00ba090c5610949035e14e86350c4a2c442e4840f16762abc1618121118a163440680d68c6b0a743128627835a2cea312c5610b920a74090c40f0bc6231440681208c1f37c480f8c96859b0b341db83bd150118065b28fbb14d9162627880b685eb0ef417a41e58bae12140f245878f662ffa2c2c2c90d26009417e457d8f662b9a294d361118907360e6849d222245fa182d17f008e0c1228ed1550419140e3c6830089d705ec3274481918a203446190190b664b9464f8b64874b0e9495c429d85ae41ac02742518b8e1ca4634404f809e0a7402793730026052c041804f04a20d542e38a5b09020f1c16491bf118629242758c5d09321792240c48114b513ae6d08a98893316cc5294251809e0a74041814b04a20f0438a432385162b7a159d01b17e50946027801302960e9415992b309d6317420782508567004c04181ad85162c92090caaf166e02fc588404f82421ecc090804f0106052c0d682b3076a406c5428c5d0a52294a159ca9b0b5e046a0d6c04f0026296a090ca8d009f004c0a580830242013c3d981ac8393313c40d88051032229c15941ad965606b466d85c50aad06b659583c1009e06b46038c4f1036201440c88a713fe2b9c3af94370f5a04240e441ad83b6402459581ad009d0ace4ff875f039314ec2ee938325be0cc43a087990d2e15f20d6c3c1189e20744238c0716de27fc1e080cd0f3e0a52027c04f076a1c5402781db0392336c20782c3118a233c4068873035a1b1c28e8aae8393013c0ed833b05862314467880d10e606b48048b3726362aba0d6c323009f2cac02784990b890486041814b002606b4090820b151a07241598aa2858b1a7412142b3876a171c1598245824a294a0e4c20b19b62a8c2818a9a8243115c12281c9058a10f46f8901d1606230c09042c58b8e2cfc1da82b3024a2aba122c1c90b8a09120e4d00903b506b6041814b002606b454682c5154506b60d68457039216cc20785c5157e16141e094331be1072602781c8835b161c0d68cdb08ae18020d6c1ad0417162454641ad835a161c1e08a8d0416336c54d420b8b8e16bc10590aa8c030f04627901d118621a40278a49286e2d145bf458790f6072466d833a8393072416188cf10e64fe459542cd8b8e178c09188cf029a21cc5fd8a81192e29820c6c12302722a7c7dd8c47059a2fda041c0b70ad6063404144a58b96506c2f188c5101a3eec5f98b65017e2b7a0c6c14b031a052c2c38561094917e624284ef0bae17e2252c03709de1eb409683c10b961f0c066881d108e155c2d78b7f094a0a522fcc27d122e110c2c7c09d1339161e0a584598b964bcc3e14295855a445a0c6c12d006e0f042e584590ada1f0c066907d103a091c1568847052a1b5c0c644598ac2046c6d08458831b0dbc3ed818c8a33161c275cb3f0a062cda26ecb110c2e2aba041c0830296004c9b984dc89cb1cac396868b013913760aa84798ac20cea128c807167d020e05b85a5016e11e40a580830f66094217ac5af0de509462b085cb286e205a041c14b08f21374041865f28161584a0d83c10c1d020e17a80130ac215a42b584ef0bae170c36a8251088a447459c80831ef1137617a847909ba17142eb85cb0bc612ae25588c289bb052c1e08561286e13bc2b585d70b8622e436a825101864b3223cc01310f2004c59d85610026052c595865f06460cec38e440f8b662aba17ac457016e052c17a8c0d0562103a22cc5af184d0bd60a582f50566103e2ee8b8487bb296c39d8aae867716bc59b4323968a2c4217ac14b0ac250dc40342af96de2a3460386c115cd07260e482b305562c3a0e4cb29055e2c220cbc14d1375052e5c9808f832e))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc0428015016e172419182cd0236000c4508ba6800700b41b085af0432046c52488c3203a066c80c84ff080e102c4508bb3139e1a344df92c523ca031406481490db2000a166c02d010a0b32191cb1d023622840a542cd91420b3218ac02d06c216bc0428323073a0cbc2e48aaf02362b2c1e4839d065e16bc2f18aaf1186231408d8acb26d20c5c18a432f8b5e043c18784dc864715ac00a80b70b8e4bdc56c4315901a2b7c9b28bf2861f172c29485e285fb2ef480d8bda84ab13ec4cb42199492231445384ff002a054428d82e905d60e320e3c5c904a9053635186e50fea23d2016c5e704321724461802d203a26fc3e18ba3038e15ac0a64219810a00b459541c7878a1122016c575010a0bf401682190b96071c2f1421984322c32016c2fd010a230c80e8b11145a233c43988c3002a05cc5a68cbb0c720cc40164305856e0e642d78a6e84ab0ee412a42fd856e0e641dc845a85eb08ac09442cd8a322c5a161c5b102350ae60428b10855f08549bb429d802a2d62137d365180d094625f8fa8844746bc009420d8b660e6c20940858aea021206fc01502e624aa042c29d20d609bc2ee80df0752021206fc1c901be0a748358bab0026005499b822316d22d840b982b10419088e9fb84e1180d037e137906b03924cdc00982af0b9216bc2ef88c301be40641e58c9f04462e6c1288bfa855f17242d78015077205cc12b90ab056e2d9214ec29904dd0496158812484df0a74137861716fd0a761378abb053a32fc571941b0ce90a761378abb002a2b4c57b906b158e0ab499b8adb193e247468887fc84df09bc2e4808f26ca203446290a884df4cdc137829d197e2b9a14ec5af0b92178c4619019016e327c56f426f8b9241ac00983b90b5e0e5c1e98ab52155095e64f900b08a508662d78c7c841b0ccc12b41cd893a0c140e641559186406464f8a84811f41ac0094015811e083416b8015002600bca0191f9081d023e0aa82d7002a023c10c820d0106171c00985e3119e21cc5a28b2a82ab083416b80150026023c017927902a9086610682d7002a004c588420d805e08648b2820c84a7406c5f44219805e0c3c106c2d7002a046c04741e5a2ca506a0bac1751b890536604814d17d10056017857520d600bc00a81e5046e0cec2b585c90bc6230c80c820b964a327c59d41ff867631d20f2c015005e459400a81ff005e49e411b81e5016e082c10c8399056e4482105c015005e079405b823704a6079410541ff805e005410681e5046e40cc2d6826f053a07fc615429d873200bc81985ad05724482137cb8316ca00bc81985ad076e053409141ff87320edc0919121029a07fa129c1c7076e048c0a68b64846f047c1d681a105920f3428e8bea8433172c2f188c3203a36945f4420d802a079405b802f22ca172c70285e5118640746d2846517d1082e05b8e05203611945ad401b876e0e642e585e304aa082c00d88c284170e642e585e3224218e40ffc2b917f5071e2d78b7e805b4da45b24015802a071c2e5941b0bc6230c80e802f03fe0f1462389bf0ebe04e40168ab3029a07220ffc1c70b96506c2f188c3005e0d6c0f280b708c6172c24085e2802b071c2e5941b0bc6233c43986cd25ee230c80e802f06b6079405b8ae71b4a0f2400a8ade83cb15ac01741c7a0d62abc01781c725ee171c0e4c56b016d071e8358b10835b327c5f941518b5e292427f9190805f054406b802f05ae013c9d689d682a300bc16b804f02d2035c017812d038d035e0ed802f05ae013c126815101ae115c06b87ad005e0b5c93d804e81af076c01782d7009e093406b81518d8e30ca06bc02f05ae013c70285dd0f7e46242ee82d7009e38143df829d02a2035c29d814302de3bf20a8c29d035a035e32f802f82a2035c01781db05ae013c20a89d682a300bc0a881c918ba0a740ed8a5b06860b2416b804f079a46fc405826f152d072601781db006e071e14e84d082a300bc0ed875905ae013c0178037053a17240ed85e31186406452d83c50246329c09c875f02a212a2017c0d705ae013c20a802f13ae035c017829d05ae013c20a81c919b612640e341c9805e035c0c682d7009e0a7420a81c78b92178c4618a5b0586296c5368a8d150a0e6431c8c7c831b16bc54d40bf8f66301a017c0d7005e02fc3d982d7009e0a7420a8cdb23ee04043d68879031a301c6049437078a07220c6c1610f66105460382f517d102fe01787b301ae0b5c02784150b8a063405f8561092e302205fc2d7009e035c017818d082a04fc3d984150afa506c2e58c07210a02fa0c6c29d01ae0b5c027841510f200be0ff802f031a0b5c027820b19b6079423281c683cb0b5c027802f03fe082c8fb83b70b96178c50e82730246233c3af80c3027221cc9a9823703ca1b34300420b887a502c28a846515bd07fe017818d0416336ca1b8fbb03fd082e0c685c5005e0f140c682d7009e3eec62381230ebe04e40a88be883ff47dc08b90fb078a0b5c02781231172311c09c80c30ebe4d4c0108be903cb0f3410f832e805f0a740f28cdb0676172414e818d05ae013c2f188cf10e62cac5888a1d07321d7c356802e83cb063414e8b2b155e103c2e4829d05ae013c2f188cf10e628741f2875f005f00bc592418d81ae0b5c20a804e831349040c440d7853a035c0c681db0416117c2e3841b1546) (ReplayFast.packedGroup 6 0x169405b80c914e6020c37b825b24f24fdc5d5814b078a172c0cd8083017e13fc8f288b90246311c8538ba30d4605243b287610071032604193f7023501be064806f167d03260378b17010627049f9892280df023c0378bb2817f0f142e5819b010616bc27f8c471172429c8f28765018a0532037c08f01c6020c037865f016e02fc06485b3039903262e580830bca231440680c9039b19a456540bf8106172c03c85e5118a20340648acb0b96052c1e2807900662e8c1d485c30106429c36b88b9018612142eb82a7096e08ac05f40c98106000c0a58d9525ee2972037c08f01c606dc0e68a73091e06cc11e8083078a052c2e5819b0bca311c45c90a71186231406480c50db240744df853d10be120c0378aca839b06dc04183c5011e052c071848f0b96066c03c85e5188e22e485388c3118a032406286d9203a26fc29e885f090601bc565815714e501be406839f1c62105c03741b781061f620d9c0830ea2000a071c1b31752169405b808307fa230c80e89bf078a16c445c90a7188e196c0ed87610a7a29cc0cd80830b62172c1fe88c323ca11fc80e89bf0292406c0a584b304b600e45d18acb0ca62e6a01cc0c50192020c1fe88c50b620f142e5819b072e42ac0e38033082e038c07291dd11de1f143f2824b082207bc3f182db007100ce1cb80328367020c1618da1184106c61db8b5914fe097c04f41978106186456c418f81ae2f1a0bacaaf040a2cfa0acc08301fe000a0abc0832012000a00fc80d003d04d607d8134827f0af415b8a6a82275004a1b87510b8902be0418003002a29fa047c4590107020c9bc80af011e21e2041d37908ae4de405783a5005e07240899379010605642d880af074a172c0ab85e1027e230c80e81690365044e9bc808302b216c4057811281074de43d6808302ea1f7409f417581064de405783a5005e07240abd379015e0e9401785cb03fa15f411b8575031e07940cb4083a6f202bc2e5814b145a40744618083027e402435c857c81074de405783a50106052c017817506e2442c2be41138aae052a057c0af26f2115a07fc0ff0226197408e800f03d903fe1f481e706fe0ebc0db80ff07c504762ed811d022619740f18592817f04a40de40af815e1eb49bc81b10af6055c9bc80bf015e1eb42c386990dde41ac8f0891510f2056435785cb06260c8c05288c3027e407432f93a7036736940c74157815e1eb40ab85750363275c0ed869923c1063e3d98be882b31ecc6024157815e063c3d9815702b215f42e2865f036230142098780836302bc3d687dc82b34eb4057415781324de42be813f25fe203446285c5081d02be9bc81d302ae02bc9bc89d703b6056417b857c82b302bc1fc865e82af1ecc057865f0b8e4de43d68157075e41c405f94370aae178443c88c3203222bc1f4933717d21da49a38d13004e1b5c09c869906c6083c3938c6d022609d40db4157a6f202bc32f85c70afa17140ab81591809055e9bc85c50afa02bc32f85c707ba02bc363865f1402026c20981b0815f4de405781d281db0ccc1f640afa6f204fc3d980ed048e0ab405781a126f20b5c3d689d703b6170c2e48157017e50dc27784850aae21e42ed81cd0d5e1af436181b30b0e1a5c2b480b708822fa409793c7069a1e620d9c10b073a0c8c0d988c5118e026c41e88a7100a42dc1368263080a0b9c28f41cda6f2275c0ed848509de17242e187ad228e466ca13809b016202ac0d985870ad2106405b81f308822fa41e7822d069a277a0d9c32325de14820abc3c30b92076c15681a10ae6161c03e8ab710f213bc2ed831522d64654061842d0ac203bc05b87e90fde211445788c9222e17843cf858127dd03b63d9937902ae3014a0080a5138e21e499b8be90aea15ac05f82c10b92091c156839d016e178446188c51192406441e87ef268e09ac076828f04320c720abc0af26f2055c14c887882af0ab49bc87ad033628b41e088190dae1e7c1c684ef228e075c01340afa6f204fc9bc857d048e0ab41ce937902ae0f0c3d985b325ca02841b48825101620440d986af203a2104516826b05be275c43c80af03b613bc2ed83cf069a07348108e8105c63afa0abd379027e4de42be8247055a0e741e187b326f216cc972882510160b0480e8845145a21e45f48363079e055c15f92fc882722d4207c5c70bc10f762d983dc878328b406683c10a59102e032816c87f3171c5ca43ed872e4d42057c9d717d204fc2be80af0582091c0cc88131b290f965f48c07106e2a320cbc3bd032d0f766288c0684b30ddc12c433f82860cfa082c105072a17a21d2c7b3178d0e56083810b15c50e365d187fd17d10cf60178a7e865f41ac52d426586820992191c5af0bc10c56277841c861f0e7c94242f9876e0f62166c5cd08e9043e2ed810e82770ea409d42b98836014214ec14b171d096e12d800281af05dc06b404f85ae013a041c2d70105093e056824e8063123c01841db82ee076a070c2ab01c1043e0d18470809b11a421340338f6a0be2016c0330099000e2ba800316fe000c15c810f005a16bc08d88a11699043e00182b9053a2afc1cf810e85730ae4001c02d24f20c3c001802d059a309c6d088a117550c3e0018085166d0b360018085166e172c97b8afc84330b9c1729016800715ec001410f8b5e043c1874003805a49e42b58315005a)) (q (ReplayFast.packedGroup 6 0xe601c815700f2004c041800300c2007ca01808501930ee40418c470ed22c92042c0c90026020c0018061049a0ebc58e81a10109032603c801f0026020c00180612806095c59283b90026020c062d0a70dae4e9a042c11f0682478c012869280f3004c041800300c201e4595403982ae007c04180390b62406c5f8801301064ea400140398336007c2e380130106000c12683af0506406c0e688a7010a1bdc06480d912b6287413985e500721b5c32d87610186031446182a5203a0dfc4df853d10be1a8c0a686e511de2ef44fa811f06b63e9c3f282ff0566103431e40398106007c80d819b0b8e096c009828312b6287413985e50cb61d84461901d17e226fc0a4853d00721a8c42f40d98192020c0018013003e1bec12940c98106000c009807b010b007c041901b0006004c064808517f600cc1658bbc8193007c041901b0006004c0428bfb1896094a042c01f078a020c2e380130006093409685dd079a179445c90a71186030c36b9381043e08842bd825480f70ebc0d080d50dde09341e687f71232088443f81b504f101e604186fb0005013e1cb8a5e806b175c8a680db0249007e041865f0005004e03d804f0026068c0418035003e076c04280b709e209842e4883300f1021600f803501b101e601a807b159500d601a804f0bb6068c04180c903b613bc2e18079062a043a01ac04f00f6068c04185c9003e076c01a811309e2021432f8ac925ee2d1a042c04f003e00d403d8084822701ec027801304c2044c462880d1b2a2b2a089c0830bc9036603d804f010b004c04189cb159500d600f81db090a05dc018804f0bb601ec00981a3010617740938079023602dc08687bf010a19ec6d685230a4e14947dc8ed31f8a00d417482eb10ee3ec47cc9025044a08cc1188fa11f8219b472d4085809e01ec0688b9a80f3013c00f81db024e172403d8013010601e45d183b90c61007e03d8a73009e01ec2e480c9010a197c2ba801e810b020c0428a5d25ee293200fc0c900f609842e4804f010617944619019193e007c99b8b9a803f01ec0278013149a007c53840338b920ee401940c980f6013c0ac8a7280f701ec0ed804f0026068c04185db0192049c09b84ef01b214142df84f1062a02dc973827d1396030c08986c7013a10fc0a240d9819201ec09b804f03b6049ca0d85db0786172400980830bc6429c70a88c50dae1d7c40688a725ce09f46ca80c301b204ec32f80b706de05160418aed157e01f4156871e8277506c041810d15be14ec57e810b25be1ee42a1834926d504de04185e700f6076c02780c9024e004c46188c5203220344e08268819301ec064804f0026020c2f38123918a233c40688731b2a12f457340e389de176c0d19195088a0492064c0830bce01ec0ed85c3009e176c1e185c90026020c46188cf203221cc3d484bd0dae038c06484ef021f4b9c25b810f0162107c85b4113a552107c09140e38b920f0c04188c320321ea436b804f00f6076c2ed81a301c60bdc97380d9024a044c05b412584fa170c24284b70456110c2d581290a12163a089c5c90786020c46190190f521b5c03d81db009e176c13e842d25ce030c00988cf10e612f437086e30f4e231445388af108a04343b09437140a301c5b7810b137a4b7c12382ad028a1d14148814f0c0d038e4619019009e004c03d88cf10e612f4064c9c1181901ee064804f02260f2c07180130346020c2ed81250f7204ec09b84b300f61414277831509c901ee3dc895700f6299209dc0c90b92013c00981370276197c04192f714d904ee00f8a9a826f03240718a52824b032407184990c59046e041811a8193013c0648112824304dc52941138226048404182b10b92038c1e1824482432a34089c0e30106013c00981210276020c001865f009e176c00981a3022613bc3638ae7003e301c18a81248227020c00181130ee104ee04183c30b92013c009813b072e0ac423e413b8106013c0098ae70966301209bd365153504962a5933b024712dc087401f8106007a071c04f01c6056409382b91312037c05b8083152e2a8c1fe882702a9038e02780130106038c090c397026d038e0ac8a8c81bf32fc09d401f803e4d92064c083197a000a047c083155e272c59d406f89e23022027c08f162e01bc02780c9011e020c5578a5b105a2c72037c083000604b432f80c9011e01bc2ba83c30b8e020c55781ff118640641058793024a2caa064c08f0192020c0d0812101be1624037808f0192020c0a5808f0192048c0418b11165639cc5a240df811e032409080df016e023c19d85c300de0f0c04181a1214e1b5c07140df80de023c064808301be052e1d48a5b0516140206fc08f0192048c2e48083160a0cec06f8b2a8247402409040c9811e01bc04180030cbe0f0c06481b311c6500c59582b1188e002c3b48b1d18ba2c92064c083000640240418003075e04b432f83c30b92166c59b81ff166a13fc461901904160d3c3c98b2b056242ac005836b163a217c08f8beb23c61d043aa86ab02a20a6c2038491165e1c6403b827e811f048c064808f0296020c5658a730b66135c6ca40c98aea03220e6c5cb2341048e06480830342023c2ba8123036e29ca091c0b7023713c42d240c980de03240478bab091e1bdc05f80b70b96020c85485d70955038e24285d7096e4f6c2fc40c983b6) (q (ReplayFast.packedGroup 6 0x2adc60a844f1d65007e001801f0af22ec200fc00b072e15e40018b3d0b9e000c57c87ad1795002e00592790af2000c0058c2d167a2ec436f80cd0396194c5fc401b907a060a00ac0031815004e0018af88017000c2bc8c0a8007004c8358003005e004c1a9801f003616cc0058031002a032459540158106000c00a8169002500c6001802f003e020c00a801306a6406c018861917d100c61fd839104c9002e001802f00260d4c005801f0b8e00c40198b2516560efc0ba40338106000c017801306a600c400d801f20362fec10682528063004c0418003002a09340178353075617743df8d451a8e1a4a00dc00b00362abc0418003002a004c017801f0016406c01886c71936099456f40318106000c017801f20360054009800b00460fec56f401b80162abc0418003002a00bc00983530016177400f901b0f7e462456f40038b92000c00d800b01060452001c00b003600c401980130aa2197c001808314fe17ec103828b0d8e2c745de8c9b00c100c601880030066006c04180350072076c03786190936088c583406f80362f1a01cca770936297a001c0130106000c37d8083000600d6019801b0016004c5e38197120e2c72019c01b0026020c01885b3006a17245ef92f716b2312c01940358062006c5ef820d178d00ce8358b1c8063006c0058ad88037020c01a801b0aea172401885b30bc623144068d950b92020c2d985e31186406454292f7193e197c5364031806a006c2ba800b0106294c56f828b0131006e018801b006616cc04185c90bc623144068d950692004c97b905314d900ce018800b0026020c01985e711864064009808301ba08546fd8657054500ce8cc8aae8037006c018c013010600e401985b300de0ee418f8031143901be2d985c90106178c462880d1b2a2a32019c0390016020c037803307e21262037c00b15cd00e62ba8034806f1ba427140358016020ca0d80370b92178c46188c52032203401c803526ca06b201cc00b006e2b7c57e800b2836020c2e485e3119e21cc22988c32032327c00f80390cbe0efc62382c1118e2014462884b101a048455f810b066a0e740c4826305da01dc57681e906be0b1201cc00b0246293a01bc00b2836020c2e485e3118a203401b8d950242002ca0d80830026000c00d80390106002ca0d85c90bc62314406826f006f00dc05b800b283600cc0098ae723324f7c55740378016506c019803715f901860d183cd049a0e9c82c8393016602b416781e10cc2008201bc53b006e002ca0d80830b92178c462880d118622bc80c901d002613fc0908ae70412023c02bc2a1244237ea01bc00b2836004c0418003006e00e61dc80c4806f020c001800b00260d1c57340358cbe007c04185b30bc623144068d9526ca4bdc533403387720e5c0098083143a071c018d0a70ebe0cc436b846c8037020c00983470005002e03080330016035c58e800b02ee00d4018801303b6006c01980d7010610040d084f1036202da01ac031003600cc00580d703b606840418bc7075213c495982fc8063004c00581db0036100401980d7010600dc0188b1b060a2c1a018c00b01ae00cc5ec80130016076c00d86f702ee00c41418083017e00d201bc00b0066035c58e801b0016076c009808300720ea401b8034807300cc0c7800a8037006c019800b01ae076c0d08083163a06dc2788bda803700cc00581db01ae004c041803920122c745ec8b590b5e006a01cc0330016035c5e38b1d036e00e45ed40338106002c1f88032806b02dc0d086ef006900de00986f702ee00c41418083017e4acc1594033806600da01cc0830d42175c00581db090a170c041807f096e111411583d4806f002c0ed81a1010600dc037800b006e076c00985c90106043401c8be8806f004c00581db006e05dc02b83e5235e2caa02bc013006e17240418c072152230c23b8001165500de00581db0342020c02b803717d20a2c2c440578016076c0d08083006e162401b85c90016076c0098083007306dc2f38b2b118622bc1e685c3090a03742ed81d526a604e40b1815d010e04a40df9081042a0d341bb84fd052e0c9a01bc0610b92002c0ed85c30342020c2ee87bf286e2cac6a385e5040e3de44618545016d00ce4508012801700e40178a7f0106002c2e4803300722a14229825710e2219c05b803703421794278818c801700e4546800b12fa004a027c3c924e100ce0278033077200e4041842b14d9013e009807b001700e4041800b00ae0cf454282570cbe013a02bc079015e00e400580570026172403c8a8d079206840418a6d150a0e7404280b701be296c278818d0bca0c5c4614085801600e404181550bcd015e02b845e80f3002c32f80392012015e2e48083057205542f2400b807200cc005804f827e2a8c0418039005e0ee4391804e806700e45468013065e4664009400ba01200e40178013057200cc4ad85fb0dae002c9d3813e806700e45468349006600e4009832f0572020c2e485e5118640642d280130bba0f1445c92c500ae030c36b821f044215cc12a403380720ae40178079151a17ec0198aa280f300e415c80830b9217944618013079a0d2403c83490572020c2f288c90fde004c2ae8aa3153629b43f382bb014a0c4c0788a9300ee0aba03cc0390026020c126840920f2296a027d215009e0f7a030d06b0025) (ReplayFast.packedGroup 6 0xc206cc00d0062168428580d9075e02f40df81e3054e07b206cc56b0136000c00c803106ca15a401c807d00f2005406c80ef018615242cc40d98fde21bc1dc8271003502f61d793ca813702a401885d9034612142e184ef01b21eb406f85ab017a142404d914681bf00c42e18485015200342ec85a30f36420405580b101d219fc0c240bd81521bac37384ef0062170c24285d9034608ac05e85aa81b302a427780310b8612142ec81a3096e038c11585ab0dce1bac05ec509013a014c0cb81848153037c018400d80620d94022810f066215a405483d107620e142b580190ac20fcc080803106ca046c0018039001a01e4037400d81520f3c00c856b021e03641e8800d20d2110c2b083f30ad245cc1bf818f0a121db405e411b8bb2068c24285c309de0bd4190406f802a01bc1ae410f81b202a41e883cf001a41a42b580190ac20fcc2b4823a81bf0d9402240d980620d9406c400d80620d94006804481b71e0c2af400d8d3215ac00c85610ad202a41ba80310bb2037c0e780db112e003206dc3f322e61f1c06d40df82be125484980db894600e2054c5690152012c01e803106ca176424e85550072128c06cc699008902a62b580190ac2001c05440bd8f1e1cfa04dc6c308660272018c11d017a047c00c810f0062006c2b580c9020e026c24283a70bb2068c06c93af071e42349af40d98796176424e815f0869026e0878031074e026c0ea80dd049a057c0b2824f275e008204dc0310796043c04582b512ae0212018d06b0062066c00a40318ad60064018809b0036032400a83b9018100c62b59301021e02f400c80d90026047c36380c9002a280401883b902e903662b5930120d602f400c81a30f5a049c06f80db053a046c06b84f1076a0cdc4b880d8824f02f408f839f0f5a41ac2b581a309e2032408980150116041c0c6410f821e028403f410f80fe02f408f810f0dee004c3d682bb0ad6068c27880c90226321c4058811108a1fbc29080390322030c06e81110115043e2b580c907420064093813100262f7c3d681070356203443581f9021d04c600c91af0036022c15691af0742066408381ab10162034422886b02620f2c04582470786216c929811518b6059c1a282be82634c0408a80ed0029049e05e811e819f028c0528abe817b02f42b585d9003e4c042478003022a0474042839f0f02028c408880d0fde21ac0988015265e030c06e9395011502f600c801b0ad6123c0018127023a06641cf894f0146202c06780bd2602045400a807f05820cd409f83bf10b60d7c12e40cf824e033c00a41278ad6123c001906b2602049c08e80a30182066e158808a832f10842a6418d8b6e06320c7c1f50471063646f84b483132d4c0a541839dee05e4763417587360f64435880d2636044a0b4c46f02822cca0acc2eb17bd03061cd80c082af2f7c0858afa82ab0ee41f0412386660b0418785b7109a0c24076410f810a1eec60640f1845a4e1401040c581e2048c087810d0189054e4b8803902a315bc608412b8af200e2041cb8900fe2e0c2e68083157e502c0958b110c0a2d343d883b9057a19541ef8b7b01ba18a4434412b8b9a18145a687b1203611945b2408397061ec4041807f25a629b466d8b7f09fe0b345b282f308ca2c42041c07f02a204ac0414151a5a62e0c5368b4d18d205444918b11103e4faa0a8c3ad08ce2e0c5bf8b4d16ca1b7c2a7414f8f760bc2098c3b3066e04c209fc10720ae04fa0a6c0f71c6e05fc75c414b999630dc0bc8cea829300f401d91ee828b0f3c11691fa827f0b04083939882770ac41cd819901420a1400d413786ee43ca028c777023d000e0018050825f000c52c412d80064f12093c0031731049600190648247000c5344121800628fa08fc003183d04760018b008237000c5dc411580062fe2089c0031849043e0018b8081ff000c61440f380062cb2078c00316a9037e0018bd081b7000c53e40d980062f5a06bc003178903260018aa0818b000c5b140bf80062de2059c00315c902be0018af0815b000c56b409980062e7a049c0031749023e0348446810f49e493b86fb197a021c042408b80062ec2043c0030f5a2ec40018da1167902160018c2c810716f46b1408180062cf203fc003170d01ee253922c80f3000c47f406f80064f92035c95500d5018600581c8808b000c28840398006305201ac003175d00ce00180cd176100c600193908017002c9698018801715e40018bdd006232b400540318006002c00a851100522fe425d93e080530d3c0a9821500520e1a017c7b107720802005c5790016007e00c801b80062f7200cc0030101002e2bc8003176215e400582990006002c00d80ff170e307c052933717f20ccc3b48363003e0474639801902720eea00fc00307a6144434c8363266e2fe4199801f226a43d402280470af608fc60a906911cd007e15891b1027221d200dc0031816238c1e58307184a4b2c61687ad01fe2e1c47d8299183d002e00f92ab00062ec400592ab003d002e001800b076a007c1cb8b3d0562066c2e780cd1796371407987ad1032207480e8bf9107a211c43483d906621a640178b87048e4f4c14a801b05b21b5c052826d0116307a017c00304261a6417b8c1f005e1afc362812f0f3215d42bd8093184a1a2460a402f80061a6406693330e4e4e4c27984c91d6a)))) (q (q (ReplayFast.packedGroup 6 0x53c2b78808813f027c5e6809b005e2bb401c936502a1027e04f8b2f182204ac54980a117da00e42c5881b0fa612b42b28c12814300e43dd88ea813f15bc01c409b8142027c5e680391016407404d8209029e2cba04fc80b203a035c04f80a10412304a050c12b1525027e0958a93165e027c01c80d7016e305c3dd8cd30186202c427884505c22fb493283a720d62dd40888ba6813f027c27b8038813f00e45f6856f02562a4c19a802f15da0e7c608830b0137035c6094093a73e4ec2017c02f00ce0d94079809b010a004c3d68da11142024a04dd37300cd00be0338643013e00e4017809b25562ff204fc03924d2305c04dc03901361eec033409b805e2ffc04f837507020f241f780b30142026c13c8233017e1c1c3818f36817f3d043828f8281671bdc09e80b31f1a3d0437f87971f0502ce3cb836681433e2479c87090f2e3dea04fd06700cf2ffc017c02f203a21a4017881d108e206440680a1165e019c5ba83b900721b340598ba7019a0a542b7879f013e30445768061152615944ff80b6805f0284597802f182e00e460c831b174d028601c806716ea0ee40608c9301422fb419b8579152502860178c1700ce2dd401c80c1017e2bb404f88111082202c4229019014206641dc8c9306621edc15b9041079e499c0008a93174e09c43a48247179a1abc42d8623016e13d42e691470dae0a4a05fc06716ea0ee464982b7007201845498271066e02fc5e640c1807200bc60b87b700ce2dd4435880d013e4ac4576409f8072321c0a84067805e00e404f8c17179a07dc1ac86991bd2090c03381d11961027e01c8579072e0ee404f8b2f15260ce40598ba705624c5a059c02f182e0c6c01c409f805e0ee404f87ad182e2a4c0598aed01da303c05180c10562241c5d340ed807213e41a840b3a56200e204fc0391526027c576846b17da095c29c409f87720ce40a9402f805e027c57680ed10d62034434901901660e6c3d884b70072174c2428b2f03461aec5d3860518d215fc05b81af211a15ac6088109152503b61cd87b1077240e2059c7b1016621a463d40b38f6220fc01c409f805e1ec41dc803900c20af454980ed165e02cc6d08bed174e20fc9d48869013e2dd2076c0390f620a02017c0ed15da303c01c806100060af43d8802f165e03bc5f683cf05e6119c7fd8bcd075e030c19c8b75014a1fc2077ca170f620ee47fe886910de40643ea906b174e1b7c0ef87a50e1a1c2c3b38763053d03b63d883b90caa303a06bc565007102fe1798bec817b033c568408381ee13ac0a6403380660f4c37b80828067066c00f83b704e221a480e80330d19020e01b80ee805f0edc15e802f0006018457687b1246500be1db82bd0ba21ec46d080b30caa2e9c5f68aed005e2f341cb83390f46055409c875f18ed00be0d086f702c20d0c0e1802f010502ce2e8816a815b02cc06b839b015902ce1cb839f01650076042801d019249e400c801b022a0054030811d017a022c15880ed10d620349b280be817b006400a8061023a04541d980bd0036241c03f8123017f15d408940bd8032006c08a808126e6005425d856b01fd02be06780af017d0076085801d022a00540408019003604141608337010a1da408682e1123e19043d688510dae0ac415b880d011601fc1e8891518ce093409280bd023e482c08e410f801a0202085c01d21da1eb408a80810032006c0868105801a03fa00ec01d21da03be00e8085022a0ef40a0801500320cdc00d83970b16206480e880d10d2324c17c807f0562022c077811f241604741d781050202042c1f185c1022504162e887d681df174420086f1023a00e4083807d211d007607781150f5a005400c801d003503be3dc808481d306641cb80a10509038e08380a11d7a154c73f40db9de605e476140d982d211bc5f740c78b7612142894037802a011401480c90032006c19c83cd042a0d3479782b700fe4e9c63380c7006d00a60148044817b0f441d7868504ce06d2057c0a5014202ba054c105072a2b3204dcc0f0d6a2dd2037cbdf020e055a018cfcb1fa21134730400da0d615ac2b4803106ca00642ec809b0006036405e85c1007201bc05484db039e15ac2b480bd003200c41b2809b0006170401c806f075e003439b40a980620ebc2c880a9001a176439b86e70abe1e143ba8559018e17fc28640bd81520364375856b0136000c2b4800d00620d9400c85d90346158401c806f075e02f40df84250dda038c07480db0b5614240f981b50d2210ea06dc6e70b42134c26180db0abe10dc3c2855921b6019c06340e9806200341d781bf0dda176407485a109a61dec2af40e9806200341d781bf0346158405480190bb203a49e383810d8a192c13c40e3806200341d781bf070a169c07440d98ad6026c0018569001a00c41b280190bb2038c06c85a3070a169c01c908101d2158403740e9801a00c42ec80bd0dda19fc0f840e38032006c04d80310b820d942b580030ad200e407180df0672022c08982b102160d2c13840e380620d9400a40df87720f0c04c406f802a0ee403740d9801a00c406c80df01c606e2037c01b002a01e419c806f0216044a071c09b034617642d5848d01c6011c2b5856927b200c400683ff091640841f184d506ee00e402e84a281c7003401880bb01d206fc1bb837525a207c206fc00d0e62) (ReplayFast.packedGroup 6 0xdd41bc80670132022c040907910164d940894067823a0114043806b010232fc03380b680ef011409c836120a20f9c1e4808b010201ae05487470109019e0cc801f010a070400cc019135601fa027c77f0025006e1d488e300cd006600d8080801b011400c801f001a02dc0548081021a006e00e81148033006c00680b70152406c08a400d801a020402280190037013c1e38349023a05dc00d404f8ca6011200cc045003205dc0278561021d013e04280a91b422284045400b8ca601e41b2808d0016024c035812f02de006403e80770752027407280e7009e1eb405484f30d363a7c73c80a50e5d013e06282bb055a0214027808a813b0d9403c808d00160272052c211019902760b7812f1dd901ae9b9807906ca020403c8085015202340058093016e173c0a1806b0186071440f8923193e347c96286d7022a4e9c045406b811a002c049807d06be01dc162802526ee07ec0d0809d079241d406a806b01d9027603c808d0016024c05b814306ca29141e3816f18be022a046c0790ad615a403e80c880f301e40a780d680f315dc03e406b80d60b4c101406b8d0a085c0104067a0be474444b80ab01f243f4010815b0015018627f83a280af36448ba405380fa38fa028c7971c8100de77b811b1de1007600e933726e60d941a48093023a0f3c00dc0850032006c1f383a700fe0aec071401d80a20054835801d00fe0aac045401da0d6037c01b8053000600540288045003a1584090807f011603fc08f83990b9a01841ef93ed00ae21a408e87650ec2406466d87a90d320d3400d86e1014a0ce403586b70fca236c21c8f4880c3011400e856101fe1734028807f20d6022c12380150732014c08f80df006e000c1e787ad00c2336c34c834d00ce006c64980a501c221a4435886f00d6406441e87ef0d5e1acc2448079027e1eac37e819f0eca1d8406580f280f31b5c39284f300fa03aa030c07f048e047c08e80a7003d014e02291af002a014401b8045003a15841e781a301be02dc00c807902e61a6403083df10d621b4402808d023a15cc25b801b0192015c19c807d0ebe05ac0298139069a15cc2df832b06520964230821b059e04a40df85310359014e1a685730b7e014c19582590436436c26c4053869a15cc2df852b02c6125486d8089037e107c01f837700a61b0c986408d80fe04ec0454061808a014403f80df002a00dc00c8067192621ac03c87ad003a068c00d808b01d2047403085db09de075c18a872480cf006c19c80c880c31a641a685c10a561e643ab852f0a66014c1bb82cf037e02c409480ab02c60182029c3cf1aa60c9c194821d02ba014c04e8129090d018697080f080a3011400e83cf00a21b1c2ed890109de1274069854b0459014600a801d0c6e00dc0228003003a0f3c2ed890701a2037c08e8107003e127402883390272203c406880510d605ac0c0827109e6039c03340378aea007600e80370089015e2e683b9201a4a7a01bd337001a007404980b702260d94042811d003e0e7c2e680a9263213fc4059019115e31a402b808a803b0fdc000c0190036005400e80c9067200dc01c834d00020ac479740018002022a00ec6f7003a0064089801b069e06c406f801900c204740cc80ad005216dc9b2880b101e203445781dd115221ac34c801507be0f643d6856b016e13fc04585cd10be17dc3a087450e860b742bd879910b61d7c04682490a8204f40858356836342cc01bc01903620204089801b023a1bdc9b2880b203a306400e8037011506c600a8061010200cc06441af8f2a3e94780853f0efe3eba0cbce3f032e3cc20d6ce531caa046c72b4107820e04720d5c5bb2339066e7f08ff302363faa0cbc1231e6506567e58e61024e3f520c8c09b1ea9063e3cb8502831b39447af81231ed9061e0928e46830b392c7b3812502463df47ac856f26dd05960b28e468147108c324817700fa19dc916864d058e04cc716912301462b620bcc375212905d67a28f4302363d22083c107003d05ae03e818682d31ce43cc410f8192006c0898115023a0cd41cf830b263203fc405901d0b16043a095cf611eaa046c7b7409381ae0322033cec501263a1a01ac2e51dc900a601a8029010a0aec0334035a4f200a601480350dee007400a82b1025500a60148015057a0072005c00b016d059e7f28fef024639ba0b2cf6f024e3d520b0c241048601d490e815582aa390c724811b1c89057e7ad8f6902363dfa09bc03b007e04da0a9c32d02a50266835808a806b00d404282b50131055e71b853f1c8905560aa8f5702463d8a0aac125024e3d4a0a9c075065505461fa8c08829f002c2b380b6828319c438b413fa0322114149885a827b16e404d83da8263046c7f1412b8052022a017c455005d049e228802e824b113c0174123889a00ba08dc44b005d0446218802e821710bc01740f1879e03c2084c711230104162ad819481ef0b5c12840f383b207aa01ec5bd123600f446040a981520212077c56f0bde17ac91240ed849a0e9c1e4839280fb01f401740d78c86000a066c09f09b61cb205ec1bb017903067b985a91e6900c6018802e817f124c6108f711ede1c1479a405f805e017c7af40b38c8a4312054c7ad0dee004a050c1770151027e23d8437005d026e203802e80cf021c03f40398dee0072017c0670072027c04d802f15da)) (q (ReplayFast.packedGroup 6 0x7c11783271e2e011c09b8035017a39da023c0450006003404c82c70256124c3c88699021203040374041808a000c006807d1c8d007e3c1878d031e0aa41148178802b03fc7864011806a3f5a000c06d001a0234022809900020134008801500fe007a01cc4df1df9007e001867701050056003806b014203d421484250c1a127c02d40118002003404c80d5008a003400080a10022010430f4011801a026400a400181320114046800d00da004401c8001010a007c08b921d00e2011c02089d9010e028c24e805907a203140149113047d01c604c8045011a00340088001003a045c214842500b2032c02e808509420db41e89107018900e6042801d243a012c29b87c708524a343068039244612c201cc05d233a02fc1ba8aab015a04ca000c011010a007c00680990001007e00680990f22025485140018002010400ad21d048500069468425028a0244000401181320034038808708521834066801d00da023402280150efe029404b80110112032c08b800d0132021c9b7803920520114046806d003a0334214860d012e26d400880670942043400f801b187609641924097810e019c460850f0961005600a8070810f011c02580a880e301c40438045001a026404b804b0162028a04bc071010e0462038c045011a02dc00681170132487408787910efe029408e80f502de413421487ed047e182c3398071012d04760138ef50a7e3d8208dd1370185043e02281190082012c0874119801a0264058842481df139c0a1801280db01b40228951001a026490e808d034605bc1bd838905f633ac6658d0909d2346202ac0b719d60154692406d834a068c0068099243a0234022806d01ea102c0b6936f0a8d01b602289510b3e0e0c2cb8389022e02ac0068099234a0ca43bf806d023201ec0a580ef1a8901b6002806d0186109208bc08d0132003403a845d243a045c46b823e822f003404c921d011a117403a800526de08fa08ac069236e01d411d41139d823b0c0918e32813b001c5a9809c81cf039c77140a3800650d40518ec4821f02c4082410d808e128421489990c1a016a082c0030127024c72341038a6a04143cc40e781ce3b7a057ccd722621a0408180af0806017400e84d4807300e47fb410b9c723c3c0938f0a820f0b2403a8a1324a103fe0928f0e81fb3fe47f881251ce103de29f8e6881e708d418040f1a2721cb204ac05d00f5024e762817f1e8d0136003806b0142485c0258531094e127c02680e10c1a025407d80930a1d03be001808109cd035631f807f0845025602580fb1182025204ec06b00e60274075817701a903b63c8801881d7022c26080e0818f00a4063804708521834304819d0a1d027603580a12262130403f80e100060274201403980723fba074c09b00c1039e0928e3481cb100c07040e39d8e3b0c08d8ec081c316ac003c37d000d037e0c4800281a7034c77140d79fea04c47f6403d8bfa436c004803c81ab03f426584c71219034e76f811b1db100b628b802c806b0b4401a400183560002068c185000100f601e8000819f03bc00040c7818e0002066c37300010246048800081971f0400040c98c220002062c30d0001030e239800080b3016400040bf851a0002058c633000102be64a8000815b492400040aba05e0002054c91b0001029e83f8000814b17b400040a18bd6000204ec571000102662b780008127159c000408d8aca0002045c5d30001021e3db8000810b1754000408189f2000203fc4ed000101ee2fa800080f317cc00040778be20002035c5ef0001019e2de800080bb16ec00040458af20002021c3110c5500e60928e6e80532a440004025897202fa003c001007200a400385790ade04cc00684b70be600941c7838507d6010c27c80030c4209dc6668045058d010e09984e7199a02843d8806e807300042bc800d0be60e1401c83eb008612da01cc0010af2003427c80390005013e27a8000808b033c63540298002001c2f98025070a0e2c95b8303000215e42b78d910aee12dc9e880290087139c01cc07d187100a600085f30b2a44aa003c0010be60e1400392d3096e00cc95b92b100024b4c2ca83e3022e159401c8577096e06f4021802902a100e6000859d070a119c24e923902e100a625b801300fa00a48268c388067000406b8032800f00042b780010aee001a014c14319d9001e000859507c6053c1f98007004a0e3c2b28029088e13d4276862f04f237b2014c0010b2a06f403d83e3029e0fcc9e8802902a900ce00184f909cd00a63ce838b0b46017200fc5ab0a4e04d200ec001096e1eb4266401ba506000200cd12900010056332800080272cac3d88b3e801b15dc000400b8ede4eaa000c00b26e6002c00680010192002c04080330029000600585750001003600e80388017003406480450026002c1b0801925321dfc12c4019809e01141b080130ad615ec3c8857502c2004c2b580b70f1215ec005804506c200a400f8193022a0c6411380751e223b440d7400b808a0d840438029003e0064368812d003604740058e590292062c07b401b808a021c09686d1035202bc47b40198272011400f82d70152021400d811d00ce01ac3a38563016e007c0cc8045010e0064042406b8ac602dc0358099010101ae02280a90116406c8cc811480cf007c16b80450036047409c80a900ee) (q (ReplayFast.packedGroup 6 0x5e00980010f2e00340078007013200ec00b800d008a046a00cc0d705d6034a00bc6770255004e003800f00021e5c0068f61030e3dba007c003000e00043cb800d011a011404c801d00260594340800f018e25440a5401388ba01a486d8024801f05040574003808a000c02e8009800e00043ca8018800f0264046800d014201ac003800900fe003c00b80450026006c07580fb004602e426582ee801f0034035800701320114046801300fe0284004801b01d6132ca03800f0042008c05c82ee80471cc405d80a88043023404c800d00d6001c0228001014200248cf401b834e06840d280df1b220082004c04f098201fc0048005280e111c07086090c26503401186ce802701ac04785fd0c2a0024333850f01d5001e0008797001a0114003801102aa2544026401180020034022809906b20042003c0010f0a009c3ca878f0f2e00340468099000e004c1ac8231016e00e400d802b010219dc0af80e30e6600b429f8036805b3c540168f52805700bc29f8f631d863da40158f14805f3bdc75c8ef91dd200ae384815880370b547764013800e00043c280270f2a1e5c006808d008a02dc01c81570066036c0928182800f00043cb800d011a011404c800702aa004c03580a113b205bc21484250346183424f80e480270d34000400780020034046834d00550006003807f000e00043c880b080230fcc8ba4001801a0234000801120da027a008c01100d2001c03180c28023011400690db000e017400090b6801701a486d80a6800f0004006808d008a000c005802f0022001c03580770062010419680692272009c7bc879f1ee5001e003802f0022002c0228003015600340468099007e00f4021801b002500f600180b7028e050c0348153007a132c8d88b3701b202d40748aa8802700fc01780110016011400180830026010e68c817d186d00fe01f877f003100fe076803f001a00bc000804500060044020c19502fa391a01fc00d011a002c03a802f0656001c00880450006000404c8041007e0362020c08f0c2a022c0d181cf09aa191c89b403f816e050c0c88b36806b03bc0a84007800e0072017c00b001a011404e8035003a00ba01ac00d008a002c04e909d00020594006808d00160504022809d213a01dc4b28609226202648bd87990eba46ac46a8289020e0f3c59c402f801a002c04580992262100c0228b5309aa16ac246802f001a01140469187209900be00680450016027484e808d00e601d4001823f012603e402480208023002c0228003001a023404c8011236e235c0188035005e06846c8814c806b001c67f4031801a023400588d7236e011404c806700d63644082402f80221e44045807b0037002c006808d11ae003c8db878d008a000c04c8083098203ac6c883f3019e1cf41d6927d1bd9004600580450006000400680110216020c6758013800e01ac0508079011a026426080eb019e03ec95f81688023002c006808d008a0452005c00b00263bd40228003011a00fc00d8031002202dc04c8143166e018455740118062006c01a87830016011400180010132010401780111aca04ca020c08d016d00c60468031001a0264611809b183900c60208011806a003400080450006004c3c180110062059c0be80f6802300d40228003028e006c3c68013001a026411a805701e63c5c0088bbc8083011400181430016141c006809900822cda00dc0350f22004c0228003001a023404c80c9016e050c59b801b0083026c59a401b806a1e4400980c9008a000c04680b70286002c59a80010f06023405b8791019202640a18b37028e00342da801b164900be017853f1f9205ec76b402f9f9e05ec76d401b89fe19f419582590036146c455888f045e00c40b3817d0a7e00ba00dc101003500fe04680b7008a002c01f80ab0006051c042860317d100fe0228003015600fc0a18b2a807f02ac0468c08806b004c000801f801a04aa009c04f0156023405b8079001601140018001001a007c0a1803502aa05d402f817b01c64f4403191b1002500d604680b7008a000c00f8147009e002c04c878d0f060154013853f1e8a05ec0be8ec31c8a00fc11793d11eca0cac1f9806323622fec11a80d916e21f8200fc07900160004055800d01323bc47798eef1dfa048c01b8e370f06009c1178eed1dd60cac1eb80428017011404680350002003400f800b02aa1e0c0138079031a010426284c3226600143cf80d08083007c02780350002003400581550f1a03e4003806b0142011400180ab011a026402081a101c2033c39e804707e624340b686c901ba19ec029404799de480c1d68de5119630d48994041803e013c01a8001001a002c0aa878d01f201ac05080ab011a011404c8d91026624340b6897f19de037433d8196807f001c046863b0c361b2c35480ce806b00d4022800d0002000c00f800b02aa1e3404680b7022605fc7268e451c8604443c180270e660ba43a689090f9e240c8128045000605fc3fd86631c7608a471e4035801a000400f800b02aa3d0c7a2812300a1002e006808d008a413400480f5230a068c00584c5000e01ac0508079011a026408180e080170234022800d209a03d40d18009230a00ac1e7806b01420264117800b098a039200fc04500020034046804100ca4134015849521b600fc07a83cf01523d1c095878d0f06) (ReplayFast.packedGroup 3 0x1808d001a001400380010f2e1e54004816500d203c2004c0010f2e0064002c003000e00043ca93330132003425780088007001c0008797001a02340228099001e000c002928d02ca023c005862e800b003404680010f2a001422380b10c5d000e0078003000e00043ca8797001a0264008809f251a12bc043807b010a001c00680010f2e027c02580e701321e5407e808d008a03d4009803506aa0d2419f82868027005471c4011801e001c0008797001a0264059812a801f003c009801700210066003801e80230004006823104f60d6400880070f1e1e5c04c8f17005219dc0cd80190b05)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34712 : (runProg 6 (evenMask 217) (s34712,get4 s34712 0) p34712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h40 h62 h63 h80 h84 h88 h103 h108 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z925 84),Z4535,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5718,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),(R Z6606 u40 40),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3642,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1147 u88 88),Z4991,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1880 45),(R Z6072 u40 40),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6935 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z459,Z3841,Z459,Z459⟩,⟨Z1357,(R (R Z5185 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2107,Z6272,Z2107,Z2107⟩,⟨Z2849,(R Z7332 u88 88),Z2849,Z2849⟩⟩,⟨⟨(R Z586 u16 16),Z4211,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1490 93),Z5494,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6436,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3085 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,Z4600,Z980,Z980⟩,⟨Z1757,(R (R Z5812 u62 62) u126 126),Z1757,Z1757⟩,⟨(R u113 Z2518 113),Z6680,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3679,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1196 u88 88),(R (R Z5049 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z6120,Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,Z3884,Z498,Z498⟩,⟨Z1394,Z5249,Z1394,Z1394⟩,⟨(R Z2162 u44 44),(R (R Z6312 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2880,(R (R Z7410 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4326,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5538,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R Z6478 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 Z3219 63),(R Z7577 u88 88),(R u63 Z3219 63),(R u63 Z3219 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4702 u62 62) u126 126),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u103 Z1798 103),Z5980,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2552 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3756,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1255 29),Z5104,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2004 103),Z6156,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2770,(R (R Z7192 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z518,Z4107,Z518,Z518⟩,⟨Z1442,Z5418,Z1442,Z1442⟩,⟨(R Z2210 u44 44),(R (R Z6342 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2946,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z724,Z4386,Z724,Z724⟩,⟨(R u29 Z1567 29),Z5599,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6524,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3317,(R Z7677 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1102,Z4954,Z1102,Z1102⟩,⟨Z1851,Z6026,Z1851,Z1851⟩,⟨(R u49 Z2589 49),(R Z6831 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3800,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1316,Z5139,Z1316,Z1316⟩,⟨(R u103 Z2025 103),Z6200,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u63 Z2802 63),Z7264,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z554,Z4152,Z554,Z554⟩,⟨(R u124 Z1458 124),Z5447,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6392,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u63 Z3011 63),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4462 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1631 u16 16),Z5653,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6566,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3359,(R Z7743 u40 40),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R (R Z4547 u62 62) u126 126),Z934,Z934⟩,⟨Z1726,(R (R Z5741 u62 62) u126 126),Z1726,Z1726⟩,⟨(R u113 Z2506 113),(R Z6614 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3651,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1155,Z5005,Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z6088,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6940 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z472,Z3849,Z472,Z472⟩,⟨Z1362,Z5211,Z1362,Z1362⟩,⟨(R u109 Z2121 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2858,Z7352,Z2858,Z2858⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4228,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1494 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),(R Z6450 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7482 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1019 84),(R (R Z4615 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1762,(R (R Z5855 u62 62) u126 126),Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6704,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3710,Z281,Z281⟩,⟨Z1200,Z5061,Z1200,Z1200⟩,⟨Z1964,Z6128,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,Z4051,Z503,Z503⟩,⟨Z1409,Z5264,Z1409,Z1409⟩,⟨Z2171,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2171,Z2171⟩,⟨(R Z2889 u88 88),(R (R Z7420 u16 16) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z671,Z4336,Z671,Z671⟩,⟨(R u93 Z1529 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2326 109),(R Z6486 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u63 (R Z3235 u61 61) 63),(R Z7638 u88 88),(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1057 29),(R (R Z4716 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,Z5992,Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3761,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1281 93),Z5109,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2009 103),(R (R Z6173 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2779,(R (R Z7199 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z525,(R (R Z4116 u62 62) u126 126),Z525,Z525⟩,⟨(R u124 Z1446 124),Z5426,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2217 108),(R Z6354 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7438 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z748 u16 16),Z4400,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),Z5610,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6538 u40 40),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3321,Z7688,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z4961,Z1114,Z1114⟩,⟨(R u108 Z1855 108),(R (R Z6042 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2603 113),(R Z6848 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3813,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1323,Z5150,Z1323,Z1323⟩,⟨(R u103 Z2029 103),Z6228,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2817,(R (R Z7293 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z558,Z4175,Z558,Z558⟩,⟨(R u29 Z1470 29),Z5457,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6408,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u63 Z3018 63),(R (R Z7458 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z883,Z4471,Z883,Z883⟩,⟨(R Z1654 u88 88),(R (R Z5661 u62 62) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z6578,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3392,(R Z7770 u40 40),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z959 u20 20),Z4564,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1731,(R (R Z5772 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R Z6622 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3660,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1169,Z5017,Z1169,Z1169⟩,⟨Z1931,Z6098,Z1931,Z1931⟩,⟨(R u124 Z2665 124),(R (R Z6944 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z480,Z3861,Z480,Z480⟩,⟨Z1369,(R (R Z5220 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2136,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2136,Z2136⟩,⟨Z2867,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4246 u62 62) u126 126),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1498 93),Z5517,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),(R Z6458 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7487 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1029 84),(R (R Z4667 u62 62) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1774,Z5954,Z1774,Z1774⟩,⟨(R u49 Z2528 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3718,Z291,Z291⟩,⟨(R u8 Z1209 8),Z5088,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1968,Z6136,Z1968,Z1968⟩,⟨Z2737,(R (R Z7081 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z507,Z4071,Z507,Z507⟩,⟨Z1413,Z5278,Z1413,Z1413⟩,⟨(R u108 Z2177 108),(R (R Z6328 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2893,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4363 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,(R (R Z5579 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z6496,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u63 Z3273 63),(R Z7642 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z4911,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,(R Z6000 u40 40),Z1834,Z1834⟩,⟨Z2575,(R (R Z6792 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z340,Z3765,Z340,Z340⟩,⟨(R u93 Z1293 93),Z5118,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2013 103),Z6180,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2784 u126 126),(R Z7235 u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z539,Z4132,Z539,Z539⟩,⟨(R u84 Z1450 84),Z5434,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2222 108),Z6364,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7443 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4414 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),Z5620,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6550,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3330,(R Z7697 u40 40),Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1119,Z4972,Z1119,Z1119⟩,⟨(R u108 Z1859 108),(R Z6054 u88 88),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2613 113),(R Z6862 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3821,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1347,Z5160,Z1347,Z1347⟩,⟨(R u103 Z2061 103),Z6244,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2829 103),(R (R Z7297 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z562,Z4194,Z562,Z562⟩,⟨(R u29 Z1477 29),Z5464,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2281 108),Z6416,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3033 124),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4487,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5678 u62 62) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u108 Z2473 108),Z6586,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3397,(R Z7775 u40 40),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z969 84),(R (R Z4582 u62 62) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1750,Z5797,Z1750,Z1750⟩,⟨(R u113 Z2514 113),Z6660,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3670,Z244,Z244⟩,⟨Z1190,Z5038,Z1190,Z1190⟩,⟨(R Z1947 u40 40),(R (R Z6110 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z6977 u88 88),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z492,Z3880,Z492,Z492⟩,⟨Z1380,Z5238,Z1380,Z1380⟩,⟨(R Z2157 u44 44),(R (R Z6306 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2872,(R (R Z7406 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4316,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z5527,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),(R Z6470 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3100 124),(R Z7511 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z61,Z3519,Z61,Z61⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4686 u62 62) u126 126),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1789,(R (R Z5972 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R Z6771 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3733,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1216,Z5093,Z1216,Z1216⟩,⟨Z1973,Z6148,Z1973,Z1973⟩,⟨(R Z2756 u62 62),(R (R Z7173 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,⟨Z1425,Z5298,Z1425,Z1425⟩,⟨Z2187,(R (R Z6336 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u113 Z2927 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4378,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5593,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2338 45),(R Z6504 u40 40),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3308 124),(R Z7651 u88 88),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3582,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,Z4932,Z1091,Z1091⟩,⟨(R u108 Z1846 108),Z6014,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2579 49),(R Z6824 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3793,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1309,(R (R Z5125 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u103 Z2021 103),Z6192,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 Z2789 63),(R Z7249 u40 40),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z545,Z4143,Z545,Z545⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5441 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2230,Z6380,Z2230,Z2230⟩,⟨(R u124 Z2987 124),(R (R Z7449 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1627 u16 16),(R (R Z5636 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),Z6558,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3339,(R Z7733 u40 40),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3633,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1143 u88 88),Z4981,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u108 Z1864 108),Z6062,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2617 113),(R Z6924 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3826,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5173,Z1353,Z1353⟩,⟨Z2070,Z6256,Z2070,Z2070⟩,⟨Z2841,(R (R Z7304 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z567,Z4203,Z567,Z567⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6428,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 Z3080 124),(R (R (R Z7467 u16 16) u40 40) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4507 u62 62) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5700 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6596,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,(R Z7807 u40 40),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3433,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z4538,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5721,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2499 49),(R Z6608 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3644,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1148,Z4997,Z1148,Z1148⟩,⟨(R Z1894 u39 39),Z6078,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2651 u20 20),(R (R Z6936 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z460,Z3842,Z460,Z460⟩,⟨Z1358,(R (R Z5188 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z6280,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2851,(R (R Z7335 u40 40) u88 88),Z2851,Z2851⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4216,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1491 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z6440,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7478 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z988,Z4607,Z988,Z988⟩,⟨Z1759,(R (R Z5841 u62 62) u126 126),Z1759,Z1759⟩,⟨(R u113 Z2519 113),Z6688,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3699,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1197 u88 88),(R (R Z5052 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1961,(R Z6122 u88 88),Z1961,Z1961⟩,⟨(R u49 Z2693 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z499,Z3885,Z499,Z499⟩,⟨Z1406,Z5253,Z1406,Z1406⟩,⟨(R u108 Z2164 108),(R (R Z6313 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2883,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4328,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1526 u62 62),(R (R Z5540 u62 62) u126 126),(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u109 Z2323 109),(R Z6480 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R Z3232 u61 61) 63),(R Z7608 u40 40),(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4703 u62 62) u126 126),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u103 Z1808 103),(R Z5982 u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨(R u29 Z1260 29),Z5105,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2006 103),Z6160,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2772,(R (R Z7193 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,⟨(R u124 Z1443 124),Z5420,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2211 u44 44),(R (R Z6344 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2956,(R (R Z7434 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R Z745 u16 16),Z4388,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5601,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2364 109),Z6528,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3318,(R Z7679 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,Z4955,Z1107,Z1107⟩,⟨(R u108 Z1852 108),Z6030,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2590 49),Z6833,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3801,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1318,Z5141,Z1318,Z1318⟩,⟨(R u103 Z2026 103),(R Z6202 u40 40),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u63 Z2805 63),(R Z7266 u40 40),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z555,Z4155,Z555,Z555⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5449,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u108 Z2272 108),Z6398,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3012 63),(R (R Z7455 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4463 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1632 u16 16),Z5654,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6568,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3361,(R Z7745 u40 40),Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R (R Z4548 u62 62) u126 126),Z936,Z936⟩,⟨Z1727,(R (R Z5745 u62 62) u126 126),Z1727,Z1727⟩,⟨(R u113 Z2507 113),(R Z6616 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3652,Z194,Z194⟩,⟨Z1158,Z5008,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6090,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2659 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z475,Z3852,Z475,Z475⟩,⟨Z1363,Z5213,Z1363,Z1363⟩,⟨(R u109 Z2122 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2864 u40 40),(R Z7354 u40 40),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z593,Z4232,Z593,Z593⟩,⟨(R u93 Z1495 93),Z5509,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2308 45),(R Z6452 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3091 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1023 84),(R (R Z4616 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1763,(R (R Z5858 u62 62) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6712,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3712,Z282,Z282⟩,⟨Z1203,Z5062,Z1203,Z1203⟩,⟨Z1965,Z6130,Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z504,Z4062,Z504,Z504⟩,⟨Z1410,(R (R Z5266 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u108 Z2174 108),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2890 u88 88),(R (R Z7421 u16 16) u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z692 u16 16),Z4354,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),(R Z6488 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7639 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1065,Z4906,Z1065,Z1065⟩,⟨Z1821,Z5994,Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3762,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u93 Z1286 93),(R (R Z5113 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2010 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2781 u126 126),(R (R Z7200 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z530,Z4123,Z530,Z530⟩,⟨(R u84 Z1447 84),Z5427,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2218 108),(R Z6356 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7439 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z750,Z4406,Z750,Z750⟩,⟨(R u93 Z1582 93),Z5613,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),(R Z6540 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,(R Z7689 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1116,Z4962,Z1116,Z1116⟩,⟨Z1856,(R (R Z6044 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z6850,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3816,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1327,Z5153,Z1327,Z1327⟩,⟨(R u103 Z2057 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2819 103),(R (R Z7294 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z559,(R (R Z4182 u62 62) u126 126),Z559,Z559⟩,⟨(R u29 Z1471 29),Z5459,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6410,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R Z3023 u60 60),(R (R Z7459 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z900,Z4472,Z900,Z900⟩,⟨(R Z1655 u80 80),Z5668,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2466 108),Z6580,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3393,(R Z7771 u40 40),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z960 u20 20),Z4568,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1735,(R (R Z5777 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R Z6624 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3663,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1170,(R (R Z5019 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1943,Z6102,Z1943,Z1943⟩,⟨(R u84 Z2667 84),(R (R Z6945 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,⟨Z1370,Z5224,Z1370,Z1370⟩,⟨Z2144,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2144,Z2144⟩,⟨Z2868,(R (R Z7400 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4247 u62 62) u126 126),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1499 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R Z6460 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3096 124),(R (R Z7488 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1030 84),(R (R Z4668 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1786 u39 39),Z5958,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3719,Z292,Z292⟩,⟨Z1210,Z5090,Z1210,Z1210⟩,⟨Z1969,(R Z6138 u40 40),Z1969,Z1969⟩,⟨Z2744,(R Z7109 u88 88),Z2744,Z2744⟩⟩,⟨⟨Z508,Z4074,Z508,Z508⟩,⟨Z1414,Z5279,Z1414,Z1414⟩,⟨(R u108 Z2178 108),(R (R Z6330 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u49 Z2895 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z696,(R (R Z4364 u62 62) u126 126),Z696,Z696⟩,⟨(R u29 Z1554 29),(R (R Z5582 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z6498,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u63 Z3274 63),(R Z7643 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R (R Z4919 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6006,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2576 49),(R Z6819 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3767,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),Z5120,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2015 103),Z6182,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2785 u126 126),(R Z7237 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z541,Z4134,Z541,Z541⟩,⟨Z1451,Z5436,Z1451,Z1451⟩,⟨(R u108 Z2223 108),Z6366,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z2975 124),(R (R Z7444 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4415 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R (R Z5623 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6552,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3333,Z7699,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1121,(R (R Z4977 u62 62) u126 126),Z1121,Z1121⟩,⟨(R u108 Z1861 108),Z6057,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2614 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z5161,Z1348,Z1348⟩,⟨(R u103 Z2062 103),(R Z6246 u88 88),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2832 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z563,Z4198,Z563,Z563⟩,⟨(R (R u29 Z1483 29) u61 61),Z5469,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6418 u40 40),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3034 124),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4488,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1659,(R (R Z5691 u62 62) u126 126),Z1659,Z1659⟩,⟨(R u108 Z2478 108),Z6588,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3399,(R Z7803 u40 40),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3463,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z970 84),(R (R Z4583 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1754,(R (R Z5800 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2515 113),Z6668,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3671,Z247,Z247⟩,⟨Z1191,(R (R Z5040 u62 62) u126 126),Z1191,Z1191⟩,⟨(R Z1948 u40 40),(R (R Z6112 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u84 Z2673 84),(R Z6993 u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,⟨Z1381,Z5240,Z1381,Z1381⟩,⟨(R Z2158 u44 44),(R (R Z6308 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2874,(R (R Z7407 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),(R Z6472 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7567 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4687 u62 62) u126 126),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1791 u39 39),Z5974,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3735,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u8 Z1217 8),Z5095,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1974,Z6150,Z1974,Z1974⟩,⟨Z2757,(R Z7180 u40 40),Z2757,Z2757⟩⟩,⟨⟨Z513,Z4084,Z513,Z513⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5301 u62 62) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2189,(R (R Z6338 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4380,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z5594,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z6512,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3309 124),(R Z7654 u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,(R (R Z4935 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1847,Z6018,Z1847,Z1847⟩,⟨(R u49 Z2586 49),(R Z6828 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3794,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1310,Z5131,Z1310,Z1310⟩,⟨(R u103 Z2022 103),Z6194,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2791,Z7255,Z2791,Z2791⟩⟩,⟨⟨Z547,Z4144,Z547,Z547⟩,⟨(R u124 Z1455 124),Z5443,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2231,Z6382,Z2231,Z2231⟩,⟨(R u124 Z2988 124),(R (R Z7450 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4428,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1628,(R (R Z5641 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6560,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3351,Z7735,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3635,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1144 u88 88),Z4985,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1867,Z6064,Z1867,Z1867⟩,⟨Z2626,(R (R Z6932 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z3827,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,Z5174,Z1354,Z1354⟩,⟨(R Z2082 u72 72),Z6260,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2844,(R (R Z7305 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z568,Z4207,Z568,Z568⟩,⟨(R u93 Z1487 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6430,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7474 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4508 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5703 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),Z6598,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,(R (R Z4545 u62 62) u126 126),Z927,Z927⟩,⟨Z1712,(R (R Z5723 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2502 49),(R Z6610 u40 40),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3647,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1149,(R (R Z5000 u62 62) u126 126),Z1149,Z1149⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6082,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6937 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z465,Z3843,Z465,Z465⟩,⟨Z1359,Z5208,Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z6284,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2853,(R Z7341 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4219,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1492 93),Z5499,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z6444,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7479 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),(R (R Z4613 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1760,(R (R Z5845 u62 62) u126 126),Z1760,Z1760⟩,⟨(R u113 Z2521 113),Z6696,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3707,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1198 u88 88),Z5058,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1962,(R Z6124 u88 88),Z1962,Z1962⟩,⟨(R Z2705 u61 61),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,⟨Z1407,(R (R Z5256 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u108 Z2165 108),(R (R Z6314 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2887,(R (R Z7412 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4332,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z5546,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),(R Z6482 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u63 (R Z3233 u61 61) 63),(R Z7634 u88 88),(R u63 (R Z3233 u61 61) 63),(R u63 (R Z3233 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R (R Z4704 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u103 Z1809 103),Z5986,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2554 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3759,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u29 Z1266 29),Z5106,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2007 103),Z6164,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2773,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z521,(R (R Z4114 u62 62) u126 126),Z521,Z521⟩,⟨(R u84 Z1444 84),Z5422,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2212 u44 44),(R (R Z6346 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2966,(R (R Z7435 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨(R Z746 u16 16),Z4396,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5603,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2381 u126 126),Z6534,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3319,(R Z7686 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,Z4957,Z1108,Z1108⟩,⟨(R u108 Z1853 108),Z6034,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2591 49),(R Z6840 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3810,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1321,Z5143,Z1321,Z1321⟩,⟨(R u103 Z2027 103),Z6210,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2810 u39 39),(R Z7269 u40 40),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z556,Z4156,Z556,Z556⟩,⟨(R u29 Z1468 29),(R (R Z5452 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6402 u88 88),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u63 Z3016 63),(R (R Z7456 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4464 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,Z5656,Z1639,Z1639⟩,⟨(R (R Z2459 u16 16) u40 40),(R Z6570 u40 40),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3368,(R Z7746 u40 40),Z3368,Z3368⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z957 u20 20),Z4555,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1729,(R (R Z5748 u62 62) u126 126),Z1729,Z1729⟩,⟨(R u113 Z2508 113),(R Z6618 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3654,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1165,(R (R Z5010 u62 62) u126 126),Z1165,Z1165⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6092,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2660,(R (R Z6942 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z476,Z3854,Z476,Z476⟩,⟨Z1364,Z5215,Z1364,Z1364⟩,⟨(R u109 Z2128 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2865 u40 40),(R Z7362 u40 40),(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨(R u108 Z595 108),Z4239,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1496 93),Z5514,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6454 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7485 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1024 84),Z4652,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1765,(R (R Z5864 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3715,Z283,Z283⟩,⟨(R u8 Z1204 8),Z5064,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1966,Z6132,Z1966,Z1966⟩,⟨Z2731,(R (R Z7079 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z505,Z4068,Z505,Z505⟩,⟨Z1411,Z5272,Z1411,Z1411⟩,⟨(R u108 Z2175 108),(R (R Z6325 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2891 u88 88),(R (R Z7422 u16 16) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z693 u16 16),Z4356,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,(R Z6492 u88 88),Z2329,Z2329⟩,⟨Z3264,(R Z7640 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4907,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3763,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1287 93),Z5116,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2011 103),(R (R Z6176 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2782 u126 126),(R (R Z7201 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z531,Z4124,Z531,Z531⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5429 u62 62) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u108 Z2219 108),Z6358,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2970 u60 60),(R (R Z7441 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4408,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6546,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3327,Z7691,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1117,(R (R Z4964 u62 62) u126 126),Z1117,Z1117⟩,⟨Z1857,Z6046,Z1857,Z1857⟩,⟨(R u113 Z2605 113),(R Z6857 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3818,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1328,(R (R Z5155 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u103 Z2058 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2820,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z560,(R (R Z4183 u62 62) u126 126),Z560,Z560⟩,⟨(R u29 Z1473 29),Z5460,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2279 108),Z6412,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 Z3028 124),(R (R Z7460 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z901,Z4475,Z901,Z901⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5670 u62 62) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u108 Z2467 108),Z6582,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3394,(R Z7773 u40 40),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z967 84),Z4576,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1736,(R (R Z5781 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6654,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,Z5022,Z1172,Z1172⟩,⟨(R Z1945 u40 40),Z6106,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6971 u88 88),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z488,Z3868,Z488,Z488⟩,⟨Z1374,Z5230,Z1374,Z1374⟩,⟨Z2153,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2153,Z2153⟩,⟨Z2869,(R (R Z7402 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4248 u62 62) u126 126),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1500,Z5522,Z1500,Z1500⟩,⟨(R u109 Z2316 109),(R (R Z6462 u40 40) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z7501 u88 88),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),Z4679,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1787 u39 39),Z5962,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),(R Z6756 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3722,Z293,Z293⟩,⟨(R u8 Z1211 8),Z5091,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1971,(R Z6140 u40 40),Z1971,Z1971⟩,⟨Z2750,(R Z7112 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z509,Z4075,Z509,Z509⟩,⟨Z1416,(R (R Z5283 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2180,(R (R Z6332 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u49 Z2907 49),(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z714,Z4370,Z714,Z714⟩,⟨(R u29 Z1555 29),Z5588,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z6500,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3284,(R (R Z7644 u40 40) u88 88),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z4922,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1842 u44 44),Z6008,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2577 49),(R Z6820 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3773,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1304,Z5121,Z1304,Z1304⟩,⟨(R u103 Z2016 103),Z6184,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2786 u126 126),(R Z7240 u40 40),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z543,Z4136,Z543,Z543⟩,⟨(R u124 Z1452 124),Z5438,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2224 108),Z6368,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z2976 124),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z776,(R (R Z4416 u62 62) u126 126),Z776,Z776⟩,⟨Z1617,Z5632,Z1617,Z1617⟩,⟨(R u109 Z2412 109),Z6554,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3335,(R Z7706 u40 40),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,Z4979,Z1140,Z1140⟩,⟨(R u108 Z1862 108),Z6058,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2615 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3824,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1350,(R (R Z5163 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u103 Z2064 103),(R Z6248 u88 88),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2835 u127 127),(R (R (R Z7299 u16 16) u40 40) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z564,Z4200,Z564,Z564⟩,⟨(R u93 Z1484 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6420 u40 40),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3035 124),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4505 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5693,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2485 u80 80),Z6592,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3401,(R Z7805 u40 40),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z971 84),(R (R Z4584 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1755,(R (R Z5805 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z6674,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3672,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1193,Z5042,Z1193,Z1193⟩,⟨(R Z1950 u40 40),Z6114,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7053 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z496,Z3882,Z496,Z496⟩,⟨Z1382,(R (R Z5245 u62 62) u126 126),Z1382,Z1382⟩,⟨(R Z2159 u44 44),(R (R Z6309 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2877,(R (R Z7408 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4319,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1505 29),Z5536,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),(R Z6474 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7570 u40 40) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4688 u62 62) u126 126),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u103 Z1796 103),Z5976,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3737,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u8 Z1221 8),Z5097,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1975,Z6152,Z1975,Z1975⟩,⟨Z2763,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z515,Z4087,Z515,Z515⟩,⟨Z1440,(R (R Z5305 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2205,(R (R Z6340 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u113 Z2939 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4382,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),Z6516,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3310,(R (R Z7663 u40 40) u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1096,Z4952,Z1096,Z1096⟩,⟨Z1848,Z6022,Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z6829,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3797,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1311,Z5132,Z1311,Z1311⟩,⟨(R u103 Z2023 103),Z6196,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u63 Z2792 63),Z7256,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z550,Z4148,Z550,Z550⟩,⟨(R u84 Z1456 84),Z5444,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2235,Z6384,Z2235,Z2235⟩,⟨(R Z2997 u126 126),(R (R Z7451 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4431,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1629 u16 16),(R (R Z5645 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2435,Z6562,Z2435,Z2435⟩,⟨Z3352,Z7740,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3639,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1145 u88 88),Z4986,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1871,Z6066,Z1871,Z1871⟩,⟨Z2628,(R (R Z6933 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),Z3829,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R (R Z5176 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2083,(R Z6262 u40 40),Z2083,Z2083⟩,⟨Z2845,(R (R Z7306 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z573,Z4208,Z573,Z573⟩,⟨(R u93 Z1488 93),Z5489,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2290 108),Z6432,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z3083 124),(R (R Z7475 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u84 Z923 84),Z4516,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5713,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2495 49),Z6600,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z929,(R (R Z4546 u62 62) u126 126),Z929,Z929⟩,⟨Z1723,(R (R Z5736 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u49 Z2505 49),(R Z6612 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3649,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1154,Z5003,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z6086,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R (R Z6938 u16 16) u40 40) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z471,Z3847,Z471,Z471⟩,⟨Z1360,Z5209,Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z6288,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2855,(R Z7345 u40 40),Z2855,Z2855⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4227,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1493 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),Z6448,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3089 124),(R (R Z7481 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1018 84),(R (R Z4614 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1761,(R (R Z5848 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6700,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3708,Z267,Z267⟩,⟨(R Z1199 u88 88),Z5059,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1963,Z6126,Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z3950,Z502,Z502⟩,⟨Z1408,Z5259,Z1408,Z1408⟩,⟨(R u108 Z2166 108),(R (R Z6316 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2888 u88 88),(R (R Z7419 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4334,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),(R Z6484 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u63 (R Z3234 u61 61) 63),(R Z7637 u88 88),(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R (R Z4714 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z5990,Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3760,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u29 Z1267 29),Z5108,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2008 103),Z6172,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2776,(R (R Z7196 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z522,(R (R Z4115 u62 62) u126 126),Z522,Z522⟩,⟨Z1445,Z5425,Z1445,Z1445⟩,⟨Z2215,(R (R Z6348 u16 16) u80 80),Z2215,Z2215⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R (R Z7436 u16 16) u40 40) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z747 u16 16),Z4398,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),Z6536,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,(R Z7687 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,Z4959,Z1111,Z1111⟩,⟨Z1854,Z6038,Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z6842,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3811,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1322,(R (R Z5146 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u103 Z2028 103),Z6218,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2816 103),Z7282,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z557,Z4164,Z557,Z557⟩,⟨(R u29 Z1469 29),Z5455,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2275 108),(R Z6404 u88 88),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3017 63),(R (R Z7457 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5659,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z6572 u40 40),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3390,(R Z7747 u40 40),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z958 u20 20),Z4563,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1730,(R (R Z5759 u62 62) u126 126),Z1730,Z1730⟩,⟨(R u113 Z2509 113),(R Z6620 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z218,Z3656,Z218,Z218⟩,⟨Z1167,Z5014,Z1167,Z1167⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6943 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z478,Z3857,Z478,Z478⟩,⟨Z1368,Z5218,Z1368,Z1368⟩,⟨Z2133,(R (R Z6300 u16 16) u80 80),Z2133,Z2133⟩,⟨(R Z2866 u40 40),(R Z7371 u40 40),(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R u108 Z600 108),Z4240,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1497 93),Z5516,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),(R Z6456 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7486 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1025 84),Z4659,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1773,Z5902,Z1773,Z1773⟩,⟨(R u49 Z2527 49),Z6732,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z290,Z3716,Z290,Z290⟩,⟨Z1205,(R (R Z5071 u62 62) u126 126),Z1205,Z1205⟩,⟨Z1967,Z6134,Z1967,Z1967⟩,⟨Z2734,(R (R Z7080 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z506,Z4070,Z506,Z506⟩,⟨Z1412,(R (R Z5275 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u108 Z2176 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2892 u88 88),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4362 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),Z5577,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z6494,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 Z3272 63),(R Z7641 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z4910,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,(R Z5998 u40 40),Z1828,Z1828⟩,⟨Z2574,(R (R Z6791 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z326 u39 39),Z3764,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1292 93),Z5117,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2012 103),Z6178,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2783,(R Z7233 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z536,Z4130,Z536,Z536⟩,⟨(R u124 Z1449 124),Z5431,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2220 108),Z6362,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2971 u62 62),(R (R Z7442 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4413 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),Z5618,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),Z6548,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3328,Z7695,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1118,Z4968,Z1118,Z1118⟩,⟨(R u108 Z1858 108),Z6050,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2612 113),(R Z6861 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3820,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1341,Z5158,Z1341,Z1341⟩,⟨(R u103 Z2059 103),Z6238,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2823 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z561,(R (R Z4184 u62 62) u126 126),Z561,Z561⟩,⟨(R u29 Z1475 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6414,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3029 124),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z903,Z4476,Z903,Z903⟩,⟨(R (R Z1657 u80 80) u88 88),Z5674,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u108 Z2472 108),Z6584,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3395,(R Z7774 u40 40),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z968 84),(R (R Z4581 u62 62) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1737,(R (R Z5784 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z6656,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3668,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,(R (R Z5027 u62 62) u126 126),Z1186,Z1186⟩,⟨(R Z1946 u40 40),Z6108,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u124 Z2671 124),(R (R Z6974 u40 40) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,⟨Z1376,(R (R Z5233 u62 62) u126 126),Z1376,Z1376⟩,⟨Z2156,(R (R Z6305 u16 16) u80 80),Z2156,Z2156⟩,⟨Z2871,(R (R (R Z7403 u16 16) u40 40) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R Z612 u80 80),Z4314,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),Z5523,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R (R Z6464 u40 40) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7507 u88 88),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1035 84),Z4680,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1788 u39 39),(R (R Z5970 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3724,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1215 8),Z5092,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1972,Z6146,Z1972,Z1972⟩,⟨Z2753,(R Z7148 u40 40),Z2753,Z2753⟩⟩,⟨⟨Z511,Z4078,Z511,Z511⟩,⟨Z1419,(R (R Z5296 u62 62) u126 126),Z1419,Z1419⟩,⟨Z2182,(R (R Z6334 u16 16) u80 80),Z2182,Z2182⟩,⟨(R Z2916 u61 61),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z718 u80 80),Z4376,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),Z5592,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),(R Z6502 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3307 124),(R Z7646 u88 88),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3581,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),Z4924,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1845,Z6010,Z1845,Z1845⟩,⟨(R u49 Z2578 49),(R Z6823 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z343,Z3774,Z343,Z343⟩,⟨Z1307,Z5122,Z1307,Z1307⟩,⟨(R u103 Z2019 103),(R Z6186 u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2787,Z7248,Z2787,Z2787⟩⟩,⟨⟨Z544,Z4140,Z544,Z544⟩,⟨(R u84 Z1453 84),Z5439,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2225 108),Z6378,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z2986 124),(R (R Z7447 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z830,Z4422,Z830,Z830⟩,⟨Z1624,Z5633,Z1624,Z1624⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6556,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3337,(R Z7709 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨(R Z1142 u88 88),Z4980,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1863,Z6060,Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R Z6909 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z429,Z3825,Z429,Z429⟩,⟨Z1351,Z5172,Z1351,Z1351⟩,⟨Z2068,Z6252,Z2068,Z2068⟩,⟨Z2840,(R (R Z7301 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z565,Z4202,Z565,Z565⟩,⟨(R u93 Z1485 93),Z5474,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6426,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R Z3051 u127 127),(R (R (R Z7466 u16 16) u40 40) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4506 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5696 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6594,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3403,(R Z7806 u40 40),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z4595,Z979,Z979⟩,⟨Z1756,(R (R Z5809 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2517 113),Z6676,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3675,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R Z1195 u88 88),(R (R Z5045 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1951,Z6118,Z1951,Z1951⟩,⟨Z2681,(R Z7060 u40 40),Z2681,Z2681⟩⟩,⟨⟨Z497,Z3883,Z497,Z497⟩,⟨Z1383,Z5247,Z1383,Z1383⟩,⟨(R Z2160 u44 44),(R (R Z6310 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2878,(R (R Z7409 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4322,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1506 29),Z5537,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),(R Z6476 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u63 Z3216 63),(R Z7576 u88 88),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1039 84),(R (R Z4701 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u103 Z1797 103),Z5978,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2551 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3741,Z298,Z298⟩,⟨Z1254,(R (R Z5100 u62 62) u126 126),Z1254,Z1254⟩,⟨Z1976,Z6154,Z1976,Z1976⟩,⟨Z2764,(R (R Z7191 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z517,Z4106,Z517,Z517⟩,⟨(R u84 Z1441 84),(R (R Z5308 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2209,(R (R Z6341 u16 16) u80 80),Z2209,Z2209⟩,⟨Z2942,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z722,Z4384,Z722,Z722⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5598,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2360 109),Z6520,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7666 u40 40) u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1101,Z4953,Z1101,Z1101⟩,⟨(R u108 Z1849 108),Z6024,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2588 49),Z6830,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3799,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1315,(R (R Z5136 u62 62) u126 126),Z1315,Z1315⟩,⟨(R u103 Z2024 103),Z6198,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u63 Z2796 63),(R Z7257 u40 40),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5445,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2241,Z6386,Z2241,Z2241⟩,⟨Z2999,(R (R Z7452 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4442,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1630 u16 16),(R (R Z5648 u62 62) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2456 u40 40) u44 44),Z6564,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3357,(R Z7742 u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3641,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1146,(R (R Z4989 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u45 Z1879 45),(R Z6070 u40 40),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2649 u60 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,⟨Z1356,(R (R Z5181 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u45 Z2084 45),(R Z6264 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2847,(R Z7320 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z579,Z4210,Z579,Z579⟩,⟨(R u93 Z1489 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6434,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7476 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u84 Z924 84),Z4528,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5715 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6605 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34712 ok34712)
