import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s21555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144024269602144328) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 85221547114508) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 8781541969884674048014) (lf 128107132035209) (lf 128107132035209)) (lf 17114783959)) (node (node (lf 40134926016521) (lf 1008898686111252510) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140480991253) (lf 1130534359494672422) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976533143) (lf 91270471270436) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 44531361882121) (lf 9371909852132142661672) (lf 44531361882121) (lf 44531361882121)) (node (lf 516157) (lf 138004279394392) (lf 516157) (lf 516157)) (node (lf 16443547845) (lf 13154058308) (lf 16443547845) (lf 16443547845)) (lf 3473729)) (node (node (lf 157234323775510) (lf 138553498976310) (lf 157234323775510) (lf 157234323775510)) (node (lf 17248559293) (lf 1153049057083326472) (lf 17248559293) (lf 17248559293)) (node (lf 130307497500845) (lf 1108013059601662040) (lf 130307497500845) (lf 130307497500845)) (lf 774708756708950046))) (node (node (node (lf 1335435) (lf 918821195066097680) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 1130494775867523092) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 134150351650836) (lf 114912724033677) (lf 114912724033677)) (lf 17249001657)) (node (node (lf 13490266249) (lf 7896026205547059920926) (lf 13490266249) (lf 13490266249)) (node (lf 9002857885867424759956) (lf 16846274670) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 135250937036836) (lf 1826971) (lf 1826971)) (lf 3277077)) (node (node (lf 10134659219) (lf 138552156717100) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 76974940848136) (lf 2056371) (lf 2056371)) (node (lf 15638257863) (lf 135253889826896) (lf 15638257863) (lf 15638257863)) (lf 3457359)) (node (node (lf 1351843) (lf 123159531028552) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 114358605185036) (lf 125908377215173) (lf 125908377215173)) (lf 16040960233) (lf 864783498371137576))) (node (node (node (lf 10000343173) (lf 7896017190651223769104) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674276) (lf 10403102742) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085556937) (lf 738672808166719510) (lf 123709085556937) (lf 123709085556937)) (lf 139104664527037)) (node (node (lf 95117487743109) (lf 138553498779678) (lf 95117487743109) (lf 95117487743109)) (node (lf 135802102669479) (lf 1130537659237564472) (lf 135802102669479) (lf 135802102669479)) (node (lf 17248821457) (lf 108862791794726) (lf 17248821457) (lf 17248821457)) (lf 3260709)) (node (node (lf 12282159251) (lf 1135017068937674798) (lf 12282159251) (lf 12282159251)) (node (lf 16980091061) (lf 8560027915313891016712) (lf 16980091061) (lf 16980091061)) (node (lf 15638257833) (lf 1107986671322464312) (lf 15638257833) (lf 15638257833)) (lf 3195245)) (node (node (lf 8412526037914533249156) (lf 138553499238486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 6051207674188580175886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986913395) (lf 112161730093100))) (node (node (node (lf 2617434119) (lf 116561923932176) (lf 2617434119) (lf 2617434119)) (node (lf 855780147877691534) (lf 891802896575283236) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319301) (lf 17181098006) (lf 134704470319301) (lf 134704470319301)) (lf 17249067261)) (node (node (lf 2080497675) (lf 1008905283852206120) (lf 2080497675) (lf 2080497675)) (node (lf 35737953542185) (lf 1130517868967493702) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315726437) (lf 936839987864404006) (lf 7315726437) (lf 7315726437)) (lf 3375413)) (node (node (lf 10134659209) (lf 1008916279773954100) (lf 10134659209) (lf 10134659209)) (node (lf 17114341567) (lf 7674728314962298044424) (lf 17114341567) (lf 17114341567)) (node (lf 9224444023324234301610) (lf 8781587036667273412678) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539327)) (node (node (lf 8486322021408760414342) (lf 1044920334828765192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745221) (lf 7674593210272011567118) (lf 57730333745221) (lf 57730333745221)) (lf 16980549813) (lf 1144014371850010678)))) (node (node (node (node (lf 548871) (lf 117661972586582) (lf 548871) (lf 548871)) (node (lf 101716168319113) (lf 1130538755796418572) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044949476249747592) (lf 1044913185855569934) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16577650871)) (node (node (lf 9740205152082650513412) (lf 954857689606094878) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 16845930564) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 8560036937906308562980) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293443)) (node (node (lf 79724190736521) (lf 918833291573231660) (lf 79724190736521) (lf 79724190736521)) (node (lf 1414164371881738282) (lf 138005084799064) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 7449944167) (lf 134153572876356) (lf 7449944167) (lf 7449944167)) (lf 3178821)) (node (node (lf 14966579343) (lf 9371846814931498893376) (lf 14966579343) (lf 14966579343)) (node (lf 1614019) (lf 81373255860236) (lf 1614019) (lf 1614019)) (lf 8523735147) (lf 900806791725080606))) (node (node (node (lf 1089541) (lf 6715371526736136437776) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 1130504671472320532) (lf 15771984011) (lf 15771984011)) (node (lf 936861435992506508) (lf 7305793440084505690132) (lf 936861435992506508) (lf 936861435992506508)) (lf 16443580601)) (node (node (lf 9597722763) (lf 954868684722536478) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 16846340214) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 828752497295687716) (lf 2056395) (lf 2056395)) (lf 3326231)) (node (node (lf 1243022085866012676) (lf 1144037462198173740) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9224227824150015983770) (lf 8559919828922833928200) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040911015) (lf 16509747288) (lf 16040911015) (lf 16040911015)) (lf 3277145)) (node (node (lf 1351717) (lf 9371909869724328706120) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 135249326424076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040927441) (lf 112163273637928))) (node (node (node (lf 11074117765) (lf 954863186224791568) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 1130511268676403222) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206729) (lf 6789149499130388987926) (lf 15101206729) (lf 15101206729)) (lf 1153060609606910140)) (node (node (lf 774698310208405636) (lf 7084324435803647606824) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015642742935) (lf 936856485035114564) (lf 105015642742935) (lf 105015642742935)) (node (lf 106994141370981130044981282) (lf 130853024677926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559)) (node (node (lf 14429708439) (lf 138553498910766) (lf 14429708439) (lf 14429708439)) (node (lf 4362592311) (lf 7305658325498614562824) (lf 4362592311) (lf 4362592311)) (node (lf 15638241481) (lf 7674737355146901635140) (lf 15638241481) (lf 15638241481)) (lf 3195253)) (node (node (lf 88859811084653856798556166) (lf 1130485978969063432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 9076473702282449567758) (lf 48933166964805) (lf 48933166964805)) (lf 16577880243) (lf 116559910821934))) (node (node (node (lf 10134560903) (lf 963886878154211344) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 1130537657895387172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112082825364) (lf 7305793441184017317910) (lf 117112082825364) (lf 117112082825364)) (lf 17249067201)) (node (node (lf 96217938911371) (lf 1008911880922071080) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 1130531063107223622) (lf 12416639157) (lf 12416639157)) (node (lf 7852630117) (lf 9003056034351061729318) (lf 7852630117) (lf 7852630117)) (lf 3424567)) (node (node (lf 12416376969) (lf 123158993993780) (lf 12416376969) (lf 12416376969)) (node (lf 12819226783) (lf 7674737322161552801800) (lf 12819226783) (lf 12819226783)) (node (lf 15906726093) (lf 1098987168514900038) (lf 15906726093) (lf 15906726093)) (lf 819744752043212816)) (node (node (lf 22542605918217) (lf 1130537656016338952) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 101164599672846) (lf 48933703852041) (lf 48933703852041)) (lf 139104664461525) (lf 116561117995072)))) (node (node (node (node (lf 1204357) (lf 16913170595) (lf 1204357) (lf 1204357)) (node (lf 1044936279962468516) (lf 10403037198) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772246155) (lf 8559964871516177481748) (lf 15772246155) (lf 15772246155)) (lf 140204310323415)) (node (node (lf 11342520455) (lf 7895990176750040891422) (lf 11342520455) (lf 11342520455)) (node (lf 134702322573477) (lf 16846028880) (lf 134702322573477) (lf 134702322573477)) (node (lf 189121973370952) (lf 107763145932836) (lf 189121973370952) (lf 189121973370952)) (lf 3178761)) (node (node (lf 14026940559) (lf 1008911881190506540) (lf 14026940559) (lf 14026940559)) (node (lf 1548443) (lf 1130533264412213352) (lf 1548443) (lf 1548443)) (node (lf 7986864231) (lf 13288276038) (lf 7986864231) (lf 7986864231)) (lf 3342661)) (node (node (lf 1843359) (lf 138552156880960) (lf 1843359) (lf 1843359)) (node (lf 1613893) (lf 675616915825278988) (lf 1613893) (lf 1613893)) (lf 17114718443) (lf 116559172583454))) (node (node (node (lf 4630585349) (lf 7379472327789397770256) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 1130531059751780372) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449747527) (lf 8560181044298291658772) (lf 7449747527) (lf 7449747527)) (lf 140753999134904)) (node (node (lf 13624500363) (lf 1135017067863932958) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508519) (lf 1130511270958104632) (lf 65424767508519) (lf 65424767508519)) (node (lf 17114603743) (lf 8560181053094384680996) (lf 17114603743) (lf 17114603743)) (lf 3359007)) (node (node (lf 14295670933) (lf 918834391219093550) (lf 14295670933) (lf 14295670933)) (node (lf 532541) (lf 666607517547266056) (lf 532541) (lf 532541)) (node (lf 1908841) (lf 135255768875116) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 99517413531813) (lf 16913170636) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 7674737324360576057356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17248919761) (lf 123156577935400))) (node (node (node (lf 13221798021) (lf 954868683783012368) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 1130531059885998102) (lf 61026049777679) (lf 61026049777679)) (node (lf 1008921229187940496) (lf 101165136543766) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 210015244632126)) (node (node (lf 918828891648401540) (lf 7379481348182792060968) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653869361651925158) (lf 1044942876092203076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 7674674288259443916838) (lf 1876163) (lf 1876163)) (lf 3457321)) (node (node (lf 100615985488019) (lf 7896026217641687826484) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 101164197019656) (lf 4228309039) (lf 4228309039)) (node (lf 1908905) (lf 936856480538820676) (lf 1908905) (lf 1908905)) (lf 3187075)) (node (node (lf 127005338443943) (lf 16845438984) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874311) (lf 7305649321597894688782) (lf 57729796874311) (lf 57729796874311)) (lf 1675403390463279156) (lf 116560313475124))) (node (node (node (lf 11208351879) (lf 9371909838938003128336) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 828753601303609382) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 8560181045397803286550) (lf 1761367) (lf 1761367)) (lf 17249050849)) (node (node (lf 783705509597364358) (lf 1135017068535021608) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1515703) (lf 1130538759688732742) (lf 1515703) (lf 1515703)) (node (lf 7852564517) (lf 114361557975096) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 1515657) (lf 7379562420672666271798) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 9076689871766028861448) (lf 1581121) (lf 1581121)) (node (lf 16980484325) (lf 9076843028238220197958) (lf 16980484325) (lf 16980484325)) (lf 112159850258448)) (node (node (lf 57727112241161) (lf 1130484879725854732) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 9530179598) (lf 128106595147973) (lf 128106595147973)) (lf 69826975260727) (lf 1144019869408149568)))) (node (node (node (node (lf 1204359) (lf 16913268803) (lf 1204359) (lf 1204359)) (node (lf 1044936279962452104) (lf 140747891392526) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886871749) (lf 7305658332095684329492) (lf 130305886871749) (lf 130305886871749)) (lf 17249001717)) (node (node (lf 13490004101) (lf 954862087652671518) (lf 13490004101) (lf 13490004101)) (node (lf 103915996881045) (lf 16846225512) (lf 103915996881045) (lf 103915996881045)) (node (lf 23086178376) (lf 127554355527716) (lf 23086178376) (lf 23086178376)) (lf 3326217)) (node (node (lf 14026940553) (lf 1135017068803457068) (lf 14026940553) (lf 14026940553)) (node (lf 1564827) (lf 140754334580840) (lf 1564827) (lf 1564827)) (node (lf 7986798631) (lf 135253218738246) (lf 7986798631) (lf 7986798631)) (lf 3293511)) (node (node (lf 123158188507280) (lf 1144037463540351040) (lf 123158188507280) (lf 123158188507280)) (node (lf 11953940559313576148996) (lf 91268860657676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 17114718383) (lf 138549068849182))) (node (node (node (lf 2483200005) (lf 7895990169053459496976) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 1130538756333289492) (lf 130304812884133) (lf 130304812884133)) (node (lf 183623811121166) (lf 90170020102166) (lf 183623811121166) (lf 183623811121166)) (lf 2072827)) (node (node (lf 3020005387) (lf 138552156602398) (lf 3020005387) (lf 3020005387)) (node (lf 93694038668630720082395158) (lf 101165472350264) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 17114587295) (lf 9003056033251550101540) (lf 17114587295) (lf 17114587295)) (lf 3490079)) (node (node (lf 47832447049751) (lf 1008911881324724270) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559221) (lf 6125057697579801018376) (lf 12953559221) (lf 12953559221)) (node (lf 13282128667113555558440) (lf 8560181064089500958776) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211625)) (node (node (lf 125906229502117) (lf 123159665344598) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 6051198666989325418510) (lf 127008023060679) (lf 127008023060679)) (lf 130857723298000) (lf 810742501865848876))) (node (node (node (lf 1543577607) (lf 954873081829589008) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971431) (lf 747687708499165220) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 10067050518) (lf 16309215443) (lf 16309215443)) (lf 9445881521099733975230)) (node (node (lf 17043571204103) (lf 7379508369780556333096) (lf 17043571204103) (lf 17043571204103)) (node (lf 1515577) (lf 1130538759554515012) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 882796792335859750) (lf 1990891) (lf 1990891)) (lf 3408175)) (node (node (lf 118209782210711) (lf 1135012671293751348) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 9127526408) (lf 8523341871) (lf 8523341871)) (node (lf 16040960235) (lf 140750642413636) (lf 16040960235) (lf 16040960235)) (lf 3383707)) (node (node (lf 127005875364007) (lf 1130512367248523272) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 9076536752677232869390) (lf 57729259986953) (lf 57729259986953)) (lf 139104664576213) (lf 900827140072210486))) (node (node (node (lf 13356032135) (lf 6641584558137745408030) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 91269867700262) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 1044917583902081046) (lf 65426780905495) (lf 65426780905495)) (lf 141304224555201)) (node (node (lf 1187857) (lf 1144026466813460520) (lf 1187857) (lf 1187857)) (node (lf 12953526441) (lf 138002668650576) (lf 12953526441) (lf 12953526441)) (node (lf 15638241445) (lf 135252279214136) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 1269899) (lf 116561924243510) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 1044909887320686600) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980484269) (lf 140751447720016) (lf 16980484269) (lf 16980484269)) (lf 138549405024272)) (node (node (lf 57728185999369) (lf 16845471756) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 828740402667782158) (lf 128106595147913) (lf 128106595147913)) (lf 17114783987) (lf 116561655914568))))) (node (node (node (node (node (lf 155653) (lf 14228750403) (lf 155653) (lf 155653)) (node (lf 101716168335497) (lf 137998105247756) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044949476249747652) (lf 9076689875064563744782) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 17114783927)) (node (node (lf 9740061023700435124228) (lf 6420241643651337650206) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339638464533) (lf 12349300792) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 6789149506826970382372) (lf 135804653068439) (lf 135804653068439)) (lf 3219847)) (node (node (lf 1225023080250851340) (lf 138553498861608) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 499755) (lf 138004547862616) (lf 499755) (lf 499755)) (node (lf 16443547813) (lf 127556503011396) (lf 16443547813) (lf 16443547813)) (lf 3506497)) (node (node (lf 157234323775502) (lf 1144037462869262390) (lf 157234323775502) (lf 157234323775502)) (node (lf 1153027620231151800) (lf 78074720927756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104127393965) (lf 140753058463832) (lf 139104127393965) (lf 139104127393965)) (lf 810737553727979550))) (node (node (node (lf 1597579) (lf 7895918111459421437968) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 10403086356) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 7305739396888977145876) (lf 130306155323533) (lf 130306155323533)) (lf 16577798329)) (node (node (lf 7379454313395251101828) (lf 1008906382692761630) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 9002839869819446395028) (lf 16375832692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 17181212708) (lf 1728715) (lf 1728715)) (lf 3162391)) (node (node (lf 14161436819) (lf 963886880033259564) (lf 14161436819) (lf 14161436819)) (node (lf 1400987) (lf 6789032397843495747592) (lf 1400987) (lf 1400987)) (node (lf 15638257831) (lf 17181573200) (lf 15638257831) (lf 15638257831)) (lf 3539279)) (node (node (lf 1368227) (lf 138552693817416) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 9395961868) (lf 117111478853765) (lf 117111478853765)) (lf 17248936173) (lf 900812295390167080))) (node (node (node (lf 11074084997) (lf 1135006071807967248) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 16845553686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432137) (lf 8560027923010472411158) (lf 14027432137) (lf 14027432137)) (lf 1153060609606975724)) (node (node (lf 112709673787525) (lf 1144037461258649630) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802102669463) (lf 1130538758749208632) (lf 135802102669463) (lf 135802102669463)) (node (lf 140752589668560) (lf 114360350015526) (lf 140752589668560) (lf 140752589668560)) (lf 3309861)) (node (node (lf 14429642899) (lf 116561924177966) (lf 14429642899) (lf 14429642899)) (node (lf 16980091053) (lf 1153011673687425032) (lf 16980091053) (lf 16980091053)) (node (lf 15638257865) (lf 140749837107256) (lf 15638257865) (lf 15638257865)) (lf 3162479)) (node (node (lf 8412526040113556504708) (lf 139654889996414) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 82472901722126) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577896691) (lf 112163273670700))) (node (node (node (lf 4764917767) (lf 963882480107700240) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260774) (lf 1130512369127571492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 7305739397988488773654) (lf 117112149942421) (lf 117112149942421)) (lf 141304359002337)) (node (node (lf 3154370575) (lf 1135006073418580008) (lf 3154370575) (lf 3154370575)) (node (lf 1405154423445291048) (lf 108862053744710) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 7852597349) (lf 8560226090190170095654) (lf 7852597349) (lf 7852597349)) (lf 3391797)) (node (node (lf 12416376981) (lf 1135017069340327988) (lf 12416376981) (lf 12416376981)) (node (lf 12819292335) (lf 882780299661443080) (lf 12819292335) (lf 12819292335)) (node (lf 1941613) (lf 1153035867104346182) (lf 1941613) (lf 1941613)) (lf 92369916026920)) (node (node (lf 8486322024707295297670) (lf 1130531058946473992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 747675609374965774) (lf 48933166948361) (lf 48933166948361)) (lf 16443547861) (lf 112163072270400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117661972848726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 140747891376140) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249731208) (lf 1107963581578280974) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 140204310421719)) (node (node (lf 9740205152083120300038) (lf 1008900885134540830) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93091568025198314593337380) (lf 13288824902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 9002758795676143108132) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3350935)) (node (node (lf 9731956877) (lf 1008905284120641580) (lf 9731956877) (lf 9731956877)) (node (lf 1564861) (lf 138005219033176) (lf 1564861) (lf 1564861)) (node (lf 7986815079) (lf 135253084520516) (lf 7986815079) (lf 7986815079)) (lf 3195205)) (node (node (lf 8191210140077751713934) (lf 116561924325440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 82472767504396) (lf 1630403) (lf 1630403)) (lf 69826438324271) (lf 900827138461597726))) (node (node (node (lf 872488965) (lf 7379454313390888255504) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 1130511268542185492) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 882786896731209748) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17248886969)) (node (node (lf 13624254603) (lf 1008911880250982430) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 2097307) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 8560118002699601379364) (lf 1663131) (lf 1663131)) (lf 3375389)) (node (node (lf 12147925139) (lf 7379508373079091216430) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 78074452492296) (lf 1548349) (lf 1548349)) (node (lf 16577781959) (lf 2097240) (lf 16577781959) (lf 16577781959)) (lf 3293529)) (node (node (lf 29140078370853) (lf 138553499123784) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 17181016076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17248936145) (lf 116559508168744))) (node (node (node (lf 13221601413) (lf 7896026197850478526480) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1130512368188047382) (lf 1433647) (lf 1433647)) (node (lf 123709085524113) (lf 7305658333195195957270) (lf 123709085524113) (lf 123709085524113)) (lf 1139548161054703804)) (node (node (lf 918813498284261508) (lf 7379472340983537303592) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802505322663) (lf 1130517868833275972) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892581) (lf 135251071254566) (lf 1892581) (lf 1892581)) (lf 3260711)) (node (node (lf 12282159239) (lf 1144037462332391470) (lf 12282159239) (lf 12282159239)) (node (lf 4362592303) (lf 747672310840082440) (lf 4362592303) (lf 4362592303)) (node (lf 15638241481) (lf 891820484265033796) (lf 15638241481) (lf 15638241481)) (lf 3162487)) (node (node (lf 88859811120682653817520134) (lf 1130493675550572552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 90169483231246) (lf 57729259987013) (lf 57729259987013)) (lf 16309182643) (lf 819754099167117364))) (node (node (node (lf 11208302727) (lf 123159530569744) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 1130538757407031332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134154714497172) (lf 8560172038198548529174) (lf 134154714497172) (lf 134154714497172)) (lf 17249067233)) (node (node (lf 96217938911367) (lf 918844286421237800) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953526455) (lf 1071965573368102982) (lf 12953526455) (lf 12953526455)) (node (lf 7315693637) (lf 1153049059096592422) (lf 7315693637) (lf 7315693637)) (lf 3178809)) (node (node (lf 1220745) (lf 138552156782644) (lf 1220745) (lf 1220745)) (node (lf 17114325167) (lf 891787498916200456) (lf 17114325167) (lf 17114325167)) (node (lf 15906726061) (lf 140750776631366) (lf 15906726061) (lf 15906726061)) (lf 864780748316999696)) (node (node (lf 57727112241189) (lf 1130538755527983112) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 107761669537806) (lf 57729796874249) (lf 57729796874249)) (lf 139104664330421) (lf 123158390112320)))) (node (node (node (node (lf 1335429) (lf 139652205142142) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 16845488142) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1053954476615417994) (lf 90169885884436) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 140204310323383)) (node (node (lf 13490004103) (lf 1008901984646184990) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447589) (lf 1269848) (lf 103916265447589) (lf 103916265447589)) (node (lf 23086178390) (lf 108862657576996) (lf 23086178390) (lf 23086178390)) (lf 3211529)) (node (node (lf 9731940489) (lf 1135012670756880428) (lf 9731940489) (lf 9731940489)) (node (lf 2056381) (lf 1130534363923857512) (lf 2056381) (lf 2056381)) (node (lf 7449927751) (lf 127556637229126) (lf 7449927751) (lf 7449927751)) (lf 3162439)) (node (node (lf 1581201) (lf 123159530963008) (lf 1581201) (lf 1581201)) (node (lf 1459221259681833026) (lf 8559964867118130970636) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 16040943791) (lf 116558836293662))) (node (node (node (lf 1409392645) (lf 7895981161854204739600) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 1130533258775068692) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436399631) (lf 1153030366190682132) (lf 5436399631) (lf 5436399631)) (lf 135256306679992)) (node (node (lf 7453250302387237781643) (lf 9371846796239801221150) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 891813891691561016) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101321375) (lf 9076689887159191650340) (lf 15101321375) (lf 15101321375)) (lf 3408159)) (node (node (lf 117110136283269) (lf 7896026214343152943150) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074925) (lf 8559955857719852957704) (lf 4094074925) (lf 4094074925)) (node (lf 1621353597059760200) (lf 17181818990) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3162467)) (node (node (lf 99517145063557) (lf 123159665279062) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 891789697939456012) (lf 1630279) (lf 1630279)) (lf 17248886993) (lf 138549740724264))) (node (node (node (lf 7231862348606289805445) (lf 7896071233846752313360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11142112669538808283150) (lf 1071941933532561430) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430150867) (lf 107762206408726) (lf 14430150867) (lf 14430150867)) (lf 1720444884563640382)) (node (node (lf 1171471) (lf 918829992769863720) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 1130531062973005892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 828753596807315494) (lf 1925351) (lf 1925351)) (lf 3375405)) (node (node (lf 118208171532435) (lf 1008906384169156660) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 107761266884616) (lf 4228309023) (lf 4228309023)) (node (lf 15638012073) (lf 8560226106682844512324) (lf 15638012073) (lf 15638012073)) (lf 3219847)) (node (node (lf 100616656707719) (lf 1130504670667014152) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453641) (lf 738668410120208398) (lf 44535120453641) (lf 44535120453641)) (lf 16980549875) (lf 963869287243235380))) (node (node (node (lf 13355835527) (lf 138553498664976) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 1130511269750145062) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 9002902903167637831702) (lf 65426915254343) (lf 65426915254343)) (lf 17249050817)) (node (node (lf 783713206245908618) (lf 9371846801737359360040) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12953526453) (lf 140750777180230) (lf 12953526453) (lf 12953526453)) (node (lf 6778560549) (lf 12348751928) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 101165137297544) (lf 1008911881861595190) (lf 101165137297544) (lf 101165137297544)) (node (lf 1441187619047702584) (lf 1153030365385375752) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676941) (lf 1153049061244076102) (lf 15906676941) (lf 15906676941)) (lf 112163273441296)) (node (node (lf 31338833158153) (lf 738675560435449868) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 127552879132686) (lf 110514274869385) (lf 110514274869385)) (lf 69826975162423) (lf 1144019866924638272)))) (node (node (node (node (lf 1335431) (lf 16913268931) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 140754333843470) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 747678907909849108) (lf 112713566560397) (lf 112713566560397)) (lf 16577896681)) (node (node (lf 11342585993) (lf 1008905283181117470) (lf 11342585993) (lf 11342585993)) (node (lf 134702322458773) (lf 15838961772) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 129753378816036) (lf 1827027) (lf 1827027)) (lf 3375377)) (node (node (lf 936828446616682632) (lf 116561924161580) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2056383) (lf 1130537662727225452) (lf 2056383) (lf 2056383)) (node (lf 6912794663) (lf 17181491270) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 1335331) (lf 116561924390984) (lf 1335331) (lf 1335331)) (node (lf 1459221259480481796) (lf 101164465455116) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 140203773485231) (lf 774711505823563816))) (node (node (node (lf 4630683653) (lf 1135002773273034768) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 140754333892628) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504262754050555918) (lf 6789140491931134230550) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 2089211)) (node (node (lf 3020038157) (lf 138552693473310) (lf 3020038157) (lf 3020038157)) (node (lf 93696104730989123407855654) (lf 138001058037816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1144037465621446814) (lf 1153049058962374692) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3522847)) (node (node (lf 10256632915856606773254) (lf 954873083842854958) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 90169080578056) (lf 12953559213) (lf 12953559213)) (node (lf 1621353597059530792) (lf 9002902921859335503928) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3260777)) (node (node (lf 6641602578041397330052) (lf 16913268948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789314) (lf 7305577264003856629774) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 140753462198480) (lf 819749701120606252))) (node (node (node (lf 2617319431) (lf 7896107262643771342864) (lf 2617319431) (lf 2617319431)) (node (lf 105015105872015) (lf 11007123492) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 127553416003606) (lf 14430134419) (lf 14430134419)) (lf 9445881521099197104318)) (node (node (lf 25840603766799) (lf 918833291304796200) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737953558581) (lf 140750642962500) (lf 35737953558581) (lf 35737953558581)) (node (lf 1597603) (lf 891803991590617126) (lf 1597603) (lf 1597603)) (lf 3457327)) (node (node (lf 118209782145159) (lf 918844287226544180) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341855) (lf 127552476479496) (lf 8523341855) (lf 8523341855)) (node (lf 15906726091) (lf 1153049061109858372) (lf 15906726091) (lf 15906726091)) (lf 3441023)) (node (node (lf 6715398561535624495238) (lf 1130517864806744072) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852101) (lf 91268994875406) (lf 48933703852101) (lf 48933703852101)) (lf 134706483601589) (lf 116560447692854))) (node (node (node (lf 1122313) (lf 6715371534432717832222) (lf 1122313) (lf 1122313)) (node (lf 16308920467) (lf 137999850078246) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 1107967979624792086) (lf 135804116164807) (lf 135804116164807)) (lf 2105569)) (node (node (lf 9346855575561) (lf 963886879764824104) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526441) (lf 1130531063778312272) (lf 12953526441) (lf 12953526441)) (node (lf 16443613413) (lf 17181376568) (lf 16443613413) (lf 16443613413)) (lf 3375425)) (node (node (lf 156134677839884) (lf 123158994010166) (lf 156134677839884) (lf 156134677839884)) (node (lf 175926223028280) (lf 1107960283043397640) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906480301) (lf 8781695128555888640080) (lf 15906480301) (lf 15906480301)) (lf 138548129325072)) (node (node (lf 10920724715757726105608) (lf 828747552983023628) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128107132035269) (lf 7674737325460087685134) (lf 128107132035269) (lf 128107132035269)) (lf 16577880279) (lf 963880284506996808))))) (node (node (node (node (node (lf 155655) (lf 15034056771) (lf 155655) (lf 155655)) (node (lf 128105521160359) (lf 1130531059214909452) (lf 128105521160359) (lf 128105521160359)) (node (lf 936859236700815496) (lf 936826793724870670) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577781975)) (node (node (lf 9740205138888510980100) (lf 7379472335485979164702) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 16845832248) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 7305658340891777351716) (lf 135804116066455) (lf 135804116066455)) (lf 3260675)) (node (node (lf 1225023080250851336) (lf 1144037461929738280) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516139) (lf 130852286480472) (lf 516139) (lf 516139)) (node (lf 15369543845) (lf 129755526299716) (lf 15369543845) (lf 15369543845)) (lf 3522881)) (node (node (lf 10671546511) (lf 1008916280579260480) (lf 10671546511) (lf 10671546511)) (node (lf 565315) (lf 1152999579327774732) (lf 565315) (lf 565315)) (lf 9298226494919463764140) (lf 819744752982736926))) (node (node (node (lf 1597587) (lf 1134993977179881488) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 16845537300) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 828743701202665492) (lf 130305886822541) (lf 130305886822541)) (lf 17248985321)) (node (node (lf 1138699) (lf 7379562407478526738462) (lf 1138699) (lf 1138699)) (node (lf 9002857884217955877012) (lf 16846323828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 7231952429390097743908) (lf 2056403) (lf 2056403)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 123159530799148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 7231754255613330292744) (lf 2056363) (lf 2056363)) (node (lf 16577847527) (lf 15570108504) (lf 16577847527) (lf 16577847527)) (lf 3178841)) (node (node (lf 1400995) (lf 1144030867007455304) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 127552744914956) (lf 125908377247941) (lf 125908377247941)) (lf 16040960209) (lf 900812289283219496))) (node (node (node (lf 13221568645) (lf 7379517363785671557136) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674252) (lf 828747553654112278) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206733) (lf 9076536757075279380502) (lf 15101206733) (lf 15101206733)) (lf 9445872513900345131196)) (node (node (lf 112711552868493) (lf 1144052854421438494) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617327796375) (lf 891820488761327684) (lf 100617327796375) (lf 100617327796375)) (node (lf 843877) (lf 11140792358) (lf 843877) (lf 843877)) (lf 3326245)) (node (node (lf 10671546503) (lf 123158993944622) (lf 10671546503) (lf 10671546503)) (node (lf 1135012671898681516) (lf 91268592222216) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15638257833) (lf 9003056044246666379320) (lf 15638257833) (lf 15638257833)) (lf 3285391)) (node (node (lf 1368103) (lf 1130480481410842632) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 7305586271203111387150) (lf 1646665) (lf 1646665)) (lf 16443662547) (lf 116559775817772))) (node (node (node (lf 4765048839) (lf 123158993698832) (lf 4765048839) (lf 4765048839)) (node (lf 1071952929991475342) (lf 137999715860516) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 828744800714293270) (lf 134704470204565) (lf 134704470204565)) (lf 2105599)) (node (node (lf 96216999387275) (lf 1008906383363850280) (lf 96216999387275) (lf 96216999387275)) (node (lf 1405158271937331240) (lf 138001997561926) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 7047258181) (lf 1044926379995103270) (lf 7047258181) (lf 7047258181)) (lf 3424565)) (node (node (lf 1237129) (lf 9371846808334429126708) (lf 1237129) (lf 1237129)) (node (lf 12819292319) (lf 8560172030501967134728) (lf 12819292319) (lf 12819292319)) (node (lf 1639370194860933164) (lf 1044943972181147718) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 756694357259911184)) (node (node (lf 1384489) (lf 1130533257969762312) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 8560036925811680657422) (lf 57729259970569) (lf 57729259970569)) (lf 16443547829) (lf 112163071483968)))) (node (node (node (node (lf 1106053) (lf 15034122307) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 747682759824424974) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 6051207677487115059220) (lf 15772262603) (lf 15772262603)) (lf 140204310421687)) (node (node (lf 9740205152083120300036) (lf 7084333437505344225310) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 101716973740197) (lf 16845946950) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108003719927611542) (lf 1153012775078117412) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3482023)) (node (node (lf 9731956873) (lf 1135006073687015468) (lf 9731956873) (lf 9731956873)) (node (lf 1548467) (lf 17181139032) (lf 1548467) (lf 1548467)) (node (lf 7047274567) (lf 17181474884) (lf 7047274567) (lf 7047274567)) (lf 3260741)) (node (node (lf 1302673) (lf 963882483328925760) (lf 1302673) (lf 1302673)) (node (lf 1663171) (lf 7231799293808627335180) (lf 1663171) (lf 1663171)) (lf 8523735087) (lf 112161126072350))) (node (node (node (lf 1409359877) (lf 918826692624318480) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1130512368053829652) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 8560172037099036901396) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140753999134952)) (node (node (lf 11476787339) (lf 918844285750149150) (lf 11476787339) (lf 11476787339)) (node (lf 65425170178103) (lf 2097403) (lf 65425170178103) (lf 65425170178103)) (node (lf 1126021966727823514) (lf 9002839860469435924516) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3391773)) (node (node (lf 14295408787) (lf 1008905284254859310) (lf 14295408787) (lf 14295408787)) (node (lf 4362575925) (lf 7231790284410349322248) (lf 4362575925) (lf 4362575925)) (node (lf 16577781927) (lf 129757942218856) (lf 16577781927) (lf 16577781927)) (lf 3342681)) (node (node (lf 88255274378863047984037892) (lf 1144037464077221960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 882782498684698636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17248919785) (lf 963862685005709347))) (node (node (node (lf 11074183301) (lf 1135007171319611408) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 85222218203158) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027399313) (lf 7674593214670058078230) (lf 14027399313) (lf 14027399313)) (lf 2089087)) (node (node (lf 918828891648401546) (lf 918828893258219560) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135801968320663) (lf 107762542116932) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 17181229094) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 14429642887) (lf 7379517383576880857140) (lf 14429642887) (lf 14429642887)) (node (lf 4362592287) (lf 8560036922513145774088) (lf 4362592287) (lf 4362592287)) (node (lf 15638241449) (lf 8560181070686570725444) (lf 15638241449) (lf 15638241449)) (lf 3277175)) (node (node (lf 100617059377319) (lf 1130494775062216712) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 6789140487533087719438) (lf 40136939708425) (lf 40136939708425)) (lf 9224480056519836713138) (lf 864790095440904244))) (node (node (node (lf 13355786375) (lf 1008923973939544080) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 11141341222) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 7674737329858134196246) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304358772929)) (node (node (lf 6420178585566483398790) (lf 954873083440201768) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639145) (lf 1130534361642156102) (lf 12416639145) (lf 12416639145)) (node (lf 7315693605) (lf 107764488110136) (lf 7315693605) (lf 7315693605)) (lf 3277113)) (node (node (lf 1515669) (lf 138553498959924) (lf 1515669) (lf 1515669)) (node (lf 17114325151) (lf 8560181037701221892104) (lf 17114325151) (lf 17114325151)) (node (lf 139104127639757) (lf 8781695123058330501190) (lf 139104127639757) (lf 139104127639757)) (lf 900827137522073616)) (node (node (lf 31338833174537) (lf 140747891343368) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745161) (lf 108861181181966) (lf 57730333745161) (lf 57730333745161)) (lf 9298262528114529304756) (lf 138551351337024)))) (node (node (node (node (lf 1597573) (lf 139652204838979) (lf 1597573) (lf 1597573)) (node (lf 8560118005452542083208) (lf 828747553117241358) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724082885) (lf 6789140490831622602772) (lf 114912724082885) (lf 114912724082885)) (lf 140204310192311)) (node (node (lf 9731907717) (lf 1135002774212558878) (lf 9731907717) (lf 9731907717)) (node (lf 101716973625493) (lf 2056280) (lf 101716973625493) (lf 101716973625493)) (node (lf 189121973370952) (lf 114360215797796) (lf 189121973370952) (lf 189121973370952)) (lf 3260681)) (node (node (lf 114908697043081) (lf 918844286689673260) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564851) (lf 1130537662458789992) (lf 1564851) (lf 1564851)) (node (lf 7449927719) (lf 129755660517446) (lf 7449927719) (lf 7449927719)) (lf 3211591)) (node (node (lf 1843345) (lf 1135024766727143488) (lf 1843345) (lf 1843345)) (node (lf 1459205866317692932) (lf 90169349013516) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 17114718439) (lf 963857187447791646))) (node (node (node (lf 2483134469) (lf 1008900884195016720) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 1130534358286712852) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7449747471) (lf 1044916484390453268) (lf 7449747471) (lf 7449747471)) (lf 140753999036600)) (node (node (lf 1155085) (lf 963882481047224350) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 1130512370469748792) (lf 65424633258007) (lf 65424633258007)) (node (lf 17114587351) (lf 1044925280483475492) (lf 17114587351) (lf 17114587351)) (lf 3440927)) (node (node (lf 954862087049461892) (lf 1008906383766503470) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499765) (lf 7305586267904576503816) (lf 499765) (lf 499765)) (node (lf 1621353597059760168) (lf 7305793459875714990136) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3195235)) (node (node (lf 125906229469349) (lf 16913268940) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839069255) (lf 936825694213242892) (lf 5839069255) (lf 5839069255)) (lf 1153052362330144976) (lf 783720904101576748))) (node (node (node (lf 1105927) (lf 1135012668877832208) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 1130537656955863062) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309199059) (lf 108861718052886) (lf 16309199059) (lf 16309199059)) (lf 9445881521099734106334)) (node (node (lf 17043571204107) (lf 1008901985317273640) (lf 17043571204107) (lf 17043571204107)) (node (lf 9076626847213796245654) (lf 1130534361507938372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990887) (lf 8560118003799113007142) (lf 1990887) (lf 1990887)) (lf 3391789)) (node (node (lf 118209782145171) (lf 7379562419573154644020) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 108860778528776) (lf 8523341879) (lf 8523341879)) (node (lf 15638012073) (lf 1153035866970128452) (lf 15638012073) (lf 15638012073)) (lf 3416479)) (node (node (lf 127005875314855) (lf 882790748243132424) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745223) (lf 8560027918612425900046) (lf 57730333745223) (lf 57730333745223)) (lf 16443662549) (lf 138550546030644))) (node (node (node (lf 11208417415) (lf 1144052853481914384) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 891803996086911014) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 936831191771381782) (lf 48934106488855) (lf 48934106488855)) (lf 17249050849)) (node (node (lf 783713206245908614) (lf 123158993895464) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416622761) (lf 140754334302278) (lf 12416622761) (lf 12416622761)) (node (lf 15906709733) (lf 127555697705016) (lf 15906709733) (lf 15906709733)) (lf 3440955)) (node (node (lf 1302683) (lf 9371810780636921724982) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 936823495189987336) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676909) (lf 1044949469739286608) (lf 15906676909) (lf 15906676909)) (lf 116559172468752)) (node (node (lf 57728185999397) (lf 1130494775330652172) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 135249460641806) (lf 128107132035271) (lf 128107132035271)) (lf 69826975031351) (lf 112163608395843)))) (node (node (node (node (lf 1597575) (lf 6715326490739862650896) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 1130485979774369812) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871693) (lf 8560036929110215540756) (lf 130305886871693) (lf 130305886871693)) (lf 16577896633)) (node (node (lf 13490069641) (lf 7379517371482252951582) (lf 13490069641) (lf 13490069641)) (node (lf 6936804533563976614036) (lf 16846258284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 130852890460196) (lf 1827019) (lf 1827019)) (lf 3457297)) (node (node (lf 1204243) (lf 963882481986748460) (lf 1204243) (lf 1204243)) (node (lf 1466539) (lf 1130537662861443182) (lf 1466539) (lf 1466539)) (node (lf 16040927463) (lf 13959364688) (lf 16040927463) (lf 16040927463)) (lf 3359055)) (node (node (lf 303139) (lf 138552156946504) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 107761535320076) (lf 117111747322053) (lf 117111747322053)) (lf 140203773452463) (lf 810740302842593320))) (node (node (node (lf 4630814725) (lf 918833289694183440) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884109) (lf 1130493676490096662) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 7231862349700968775702) (lf 1712209) (lf 1712209)) (lf 2056435)) (node (node (lf 95117487743115) (lf 1135024764445442078) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104730989123407855638) (lf 1130531062167699512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101321425) (lf 101166210285606) (lf 15101321425) (lf 15101321425)) (lf 3178789)) (node (node (lf 10256777044238822162438) (lf 7896107279136445759534) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980123837) (lf 6789140484234552836104) (lf 16980123837) (lf 16980123837)) (node (lf 1621353596925313064) (lf 8560226100085774745656) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3309929)) (node (node (lf 8412526040113757855906) (lf 139653010849918) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963880284776317062) (lf 666610816082149390) (lf 963880284776317062) (lf 963880284776317062)) (lf 140753462165712) (lf 864785697394393132))) (node (node (node (lf 4764803079) (lf 1135017066924408848) (lf 4764803079) (lf 4764803079)) (node (lf 131404458746023) (lf 16845668388) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 130851950936086) (lf 16309182611) (lf 16309182611)) (lf 9408965512754617893054)) (node (node (lf 2080514063) (lf 954862088323760168) (lf 2080514063) (lf 2080514063)) (node (lf 31339772813353) (lf 140754334285892) (lf 31339772813353) (lf 31339772813353)) (node (lf 8929278100447367282850) (lf 8560181054193896308774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506479)) (node (node (lf 7896026205551422750854) (lf 954873084245508148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 17180983304) (lf 12953575607) (lf 12953575607)) (node (lf 16040943819) (lf 936857580050448454) (lf 16040943819) (lf 16040943819)) (lf 3473791)) (node (node (lf 8486322024707362447522) (lf 85221278679048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 7231871352502177021966) (lf 57729796874309) (lf 57729796874309)) (lf 16980549861) (lf 963870386754863158))) (node (node (node (lf 22541129293831) (lf 7379454321087469649950) (lf 22541129293831) (lf 22541129293831)) (node (lf 8929043885775664726162) (lf 1130531060959739942) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 140747555405846) (lf 118211661586583) (lf 118211661586583)) (lf 2105537)) (node (node (lf 44531361898509) (lf 123159530766376) (lf 44531361898509) (lf 44531361898509)) (node (lf 1581241) (lf 1130537660848177232) (lf 1581241) (lf 1581241)) (node (lf 15906676933) (lf 108864805060676) (lf 15906676933) (lf 15906676933)) (lf 3408193)) (node (node (lf 1302559) (lf 123159530881078) (lf 1302559) (lf 1302559)) (node (lf 175926223011896) (lf 140746615881736) (lf 175926223011896) (lf 175926223011896)) (node (lf 139104127590605) (lf 1153056758496673872) (lf 139104127590605) (lf 139104127590605)) (lf 1143993478645571600)) (node (node (lf 101716168335525) (lf 1130504670935449612) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455598217) (lf 891790797451083790) (lf 114912455598217) (lf 114912455598217)) (lf 16577880247) (lf 138551887462467))))) (node (node (node (node (node (lf 286727) (lf 139651667968067) (lf 286727) (lf 286727)) (node (lf 128104447402121) (lf 1071941932861472780) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044945627757707400) (lf 8560226076996030562318) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577781943)) (node (node (lf 79791760605864921497911300) (lf 918828892587130910) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325255864341) (lf 13154607172) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 747687704002871332) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391)) (node (node (lf 1225023080250834952) (lf 7379508371979579588652) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 417835) (lf 138004682096728) (lf 417835) (lf 417835)) (node (lf 1892455) (lf 130855037943876) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 12819095695) (lf 1135017070145634368) (lf 12819095695) (lf 12819095695)) (node (lf 581699) (lf 5534689831825006821388) (lf 581699) (lf 581699)) (lf 1957999) (lf 864780749256523806))) (node (node (node (lf 7158066364012550996100) (lf 6641584550441164013584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 828747553519894548) (lf 15772016811) (lf 15772016811)) (node (lf 1062963875027697860) (lf 8560117993903508357140) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17248985273)) (node (node (lf 1006739467) (lf 918839887703572510) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 16510050422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 7305739405685070168100) (lf 1728667) (lf 1728667)) (lf 3293463)) (node (node (lf 1220629) (lf 138553498894380) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 630578720528236552) (lf 2056347) (lf 2056347)) (node (lf 16040911047) (lf 15972810840) (lf 16040911047) (lf 16040911047)) (lf 3211609)) (node (node (lf 1466531) (lf 1135024767264014408) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 129751768203276) (lf 117111747289221) (lf 117111747289221)) (lf 17248936169) (lf 900827139132686376))) (node (node (node (lf 10000375941) (lf 918834389205827600) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 1130504671606538262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 91269531746326) (lf 14027432081) (lf 14027432081)) (lf 1153060609606975676)) (node (node (lf 112711552835717) (lf 6641602578033813061672) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418983) (lf 1130512371275055172) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 127554489745446) (lf 942181) (lf 942181)) (lf 3162407)) (node (node (lf 12282224791) (lf 123159530815534) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 6789149491433807593480) (lf 1564735) (lf 1564735)) (node (lf 1908965) (lf 1153049060304551992) (lf 1908965) (lf 1908965)) (lf 3482023)) (node (node (lf 30239724216359) (lf 1130484879457419272) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 675618015336906766) (lf 44535120453701) (lf 44535120453701)) (lf 16577880275) (lf 864786796906020910))) (node (node (node (lf 9597689991) (lf 138552156487696) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260750) (lf 1130534359360454692) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134154714497220) (lf 8560117995003019984918) (lf 134154714497220) (lf 134154714497220)) (lf 17249067233)) (node (node (lf 96216999387271) (lf 7379562412976084877352) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639157) (lf 1044943975603830854) (lf 12416639157) (lf 12416639157)) (node (lf 7047258149) (lf 140748629147686) (lf 7047258149) (lf 7047258149)) (lf 3359031)) (node (node (lf 1515671) (lf 116561924227124) (lf 1515671) (lf 1515671)) (node (lf 17114325175) (lf 1153029265873731592) (lf 17114325175) (lf 17114325175)) (node (lf 16980484331) (lf 1071965570348023878) (lf 16980484331) (lf 16980484331)) (lf 810737552788455440)) (node (node (lf 31338833174565) (lf 1130534357481406472) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333810761) (lf 8781397854696597929998) (lf 57730333810761) (lf 57730333810761)) (lf 16443416757) (lf 116561118781504)))) (node (node (node (node (lf 1138821) (lf 15034122435) (lf 1138821) (lf 1138821)) (node (lf 828755251310133384) (lf 1130494775464869902) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758980235) (lf 6124994653782087483412) (lf 13758980235) (lf 13758980235)) (lf 135805995245751)) (node (node (lf 9731907719) (lf 7379481342685233922078) (lf 9731907719) (lf 9731907719)) (node (lf 99517816152213) (lf 13959913552) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553853078) (lf 101166076067876) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3547567)) (node (node (lf 114908697059465) (lf 7379562415175108132908) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548459) (lf 17181925464) (lf 1548459) (lf 1548459)) (node (lf 7047274535) (lf 114362497499206) (lf 7047274535) (lf 7047274535)) (lf 3293509)) (node (node (lf 1581215) (lf 123158994092096) (lf 1581215) (lf 1581215)) (node (lf 1728707) (lf 7674521151578461880332) (lf 1728707) (lf 1728707)) (lf 13503584176538450182190) (lf 112160789782558))) (node (node (node (lf 2483101701) (lf 1134999474738102288) (lf 2483101701) (lf 2483101701)) (node (lf 11068316684945203691532) (lf 137998642118676) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062963875027648652) (lf 891794095985967124) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1153056760913526968)) (node (node (lf 13624270987) (lf 954873082769113118) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 882806692436803640) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101321431) (lf 891802892078989348) (lf 15101321431) (lf 15101321431)) (lf 3473693)) (node (node (lf 14295408773) (lf 7084369475098456277038) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 7305577260705321746440) (lf 4362575917) (lf 4362575917)) (node (lf 15503777959) (lf 17181769832) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 15034122444) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 8560172032700990390284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906709713) (lf 963877533915988008))) (node (node (node (lf 13221666949) (lf 918839886764048400) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810447) (lf 137998776336406) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206673) (lf 747680007421476886) (lf 15101206673) (lf 15101206673)) (lf 210015244697662)) (node (node (lf 918828891447050372) (lf 1008900885805629480) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010591510958326464662) (lf 138001863344196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 7305739406784581795878) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 14429905047) (lf 954863188640710708) (lf 14429905047) (lf 14429905047)) (node (lf 8523358271) (lf 1153012773199069192) (lf 8523358271) (lf 8523358271)) (node (lf 1908937) (lf 1153030369411907652) (lf 1908937) (lf 1908937)) (lf 3449251)) (node (node (lf 96218610196615) (lf 10402988040) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852103) (lf 7231862345302922264590) (lf 48933703852103) (lf 48933703852103)) (lf 2007157) (lf 112162266964020))) (node (node (node (lf 10134610055) (lf 1135024763505917968) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 16845684774) (lf 3691421747) (lf 3691421747)) (node (lf 134154714382484) (lf 891795195497594902) (lf 134154714382484) (lf 134154714382484)) (lf 2105597)) (node (node (lf 711647915559436422) (lf 7896107275837910876200) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12416639145) (lf 1130537660177088582) (lf 12416639145) (lf 12416639145)) (node (lf 7852564549) (lf 108863999754296) (lf 7852564549) (lf 7852564549)) (lf 3326265)) (node (node (lf 12416360585) (lf 1144037462735044660) (lf 12416360585) (lf 12416360585)) (node (lf 9371810785588483047582) (lf 9002902895471056437256) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 130307900154029) (lf 9003056051943247773766) (lf 130307900154029) (lf 130307900154029)) (lf 112161125957648)) (node (node (lf 57728185999399) (lf 140754333794312) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 114358739402766) (lf 114912455614661) (lf 114912455614661)) (lf 2023543) (lf 138551350550592)))) (node (node (node (node (lf 1138823) (lf 16913268899) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468488) (lf 1130531059349127182) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306155323595) (lf 8560027921910960783380) (lf 130306155323595) (lf 130306155323595)) (lf 9372058511608756486326)) (node (node (lf 11342520453) (lf 9371729702649489375262) (lf 11342520453) (lf 11342520453)) (node (lf 134702591025317) (lf 15570526312) (lf 134702591025317) (lf 134702591025317)) (node (lf 189121973370952) (lf 11006574628) (lf 189121973370952) (lf 189121973370952)) (lf 3293449)) (node (node (lf 14026940557) (lf 1008916279237083180) (lf 14026940557) (lf 14026940557)) (node (lf 1564843) (lf 1130538761970434152) (lf 1564843) (lf 1564843)) (node (lf 7986798663) (lf 130855172161606) (lf 7986798663) (lf 7986798663)) (lf 3260743)) (node (node (lf 1843393) (lf 138553499058240) (lf 1843393) (lf 1843393)) (node (lf 11953940559313576148996) (lf 6789140486433576091660) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040911023) (lf 138549405138974))) (node (node (node (lf 4630618117) (lf 918829991159250960) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 1130537656821645332) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449665551) (lf 140747421188116) (lf 7449665551) (lf 7449665551)) (lf 140753864818872)) (node (node (lf 1140957195) (lf 123158993813534) (lf 1140957195) (lf 1140957195)) (node (lf 65424633159703) (lf 936849887965347896) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038111) (lf 1107975676206186532) (lf 14967038111) (lf 14967038111)) (lf 3473695)) (node (node (lf 1237015) (lf 7379562416274619760686) (lf 1237015) (lf 1237015)) (node (lf 499757) (lf 675614716802023432) (lf 499757) (lf 499757)) (node (lf 13282128667113555558440) (lf 891813887195267128) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178857)) (node (node (lf 99517413499013) (lf 139653010784382) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 1044912086343942156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 140753462198504) (lf 878297596391964716))) (node (node (node (lf 1006706695) (lf 918844284810625040) (lf 1006706695) (lf 1006706695)) (node (lf 96218744414351) (lf 1130538756467507222) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 114359276273686) (lf 14295916691) (lf 14295916691)) (lf 9445881521099734106302)) (node (node (lf 1140973579) (lf 6715425583125804515368) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651826838) (lf 1130537660042870852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 9002839861568947552294) (lf 1892515) (lf 1892515)) (lf 3457325)) (node (node (lf 100615985488007) (lf 1008911881727377460) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 114358336749576) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 1044942872669519940) (lf 7449976939) (lf 7449976939)) (lf 3359103)) (node (node (lf 100617059360903) (lf 1130511267736879112) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 8781388847497343172622) (lf 48933166964745) (lf 48933166964745)) (lf 16443662517) (lf 864791194952532022))) (node (node (node (lf 13355901063) (lf 6420223629252828135454) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 1130512369261789222) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1153035863883120662) (lf 65426915254295) (lf 65426915254295)) (lf 17249050817)) (node (node (lf 783713206178758790) (lf 138552156684328) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515701) (lf 114359611883600) (lf 1515701) (lf 1515701)) (node (lf 15638241477) (lf 129754720993336) (lf 15638241477) (lf 15638241477)) (lf 3506491)) (node (node (lf 1269907) (lf 1008916279908171830) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 8560226073697495678984) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980484301) (lf 1071971067906162768) (lf 16980484301) (lf 16980484301)) (lf 116557896769552)) (node (node (lf 57727112224777) (lf 10403020812) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 17181032462) (lf 114912455614601) (lf 114912455614601)) (lf 13798700558169410289718) (lf 112163609403464)))) (node (node (node (node (lf 1204363) (lf 7379409277394614468624) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1130493676355878932) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 108861583835156) (lf 130306155323589) (lf 130306155323589)) (lf 17249001705)) (node (node (lf 110512261177481) (lf 954863187164315678) (lf 110512261177481) (lf 110512261177481)) (node (lf 9002857885867424759972) (lf 15973179502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 134151425392676) (lf 2056415) (lf 2056415)) (lf 3195157)) (node (node (lf 1543675923) (lf 123158993928236) (lf 1543675923) (lf 1543675923)) (node (lf 1466523) (lf 1130538762373087342) (lf 1466523) (lf 1466523)) (node (lf 16577798375) (lf 127557308317776) (lf 16577798375) (lf 16577798375)) (lf 3408207)) (node (node (lf 319523) (lf 963886881912307784) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 108861046964236) (lf 125907840344261) (lf 125907840344261)) (lf 1144045712696983726) (lf 819747502097350696))) (node (node (node (lf 9463472261) (lf 954862086713147408) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 1130494776001740822) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436416017) (lf 7305649325995941199894) (lf 5436416017) (lf 5436416017)) (lf 2056427)) (node (node (lf 112709673787531) (lf 9371909846634584522782) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107859607) (lf 1130533261190987832) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821471) (lf 107763280150566) (lf 17248821471) (lf 17248821471)) (lf 3195173)) (node (node (lf 10671546515) (lf 1008916279371300910) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 7305649318299359805448) (lf 12685058221) (lf 12685058221)) (node (lf 1908967) (lf 1044936275599753272) (lf 1908967) (lf 1908967)) (lf 3342697)) (node (node (lf 8412490009117514285188) (lf 139654889898110) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 8559955861018387841038) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140753327947984) (lf 900827139401121836))) (node (node (node (lf 2617368583) (lf 9371846788543219826704) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 1130504672546062372) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 135249997512726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17249067261)) (node (node (lf 3154255887) (lf 7896017203845363302440) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558569) (lf 936857584546742342) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876069) (lf 9002902911963730853926) (lf 1876069) (lf 1876069)) (lf 3522863)) (node (node (lf 1237141) (lf 7896107282434980642868) (lf 1237141) (lf 1237141)) (node (lf 12953575599) (lf 8560117987306438590472) (lf 12953575599) (lf 12953575599)) (node (lf 16040943787) (lf 8560226107782356140102) (lf 16040943787) (lf 16040943787)) (lf 3506559)) (node (node (lf 8486285992611741450374) (lf 137997836812296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 7305658328797149446158) (lf 44535120437257) (lf 44535120437257)) (lf 16980549845) (lf 963877534855512118))) (node (node (node (lf 40133315338247) (lf 918826693563842590) (lf 40133315338247) (lf 40133315338247)) (node (lf 1482805) (lf 1071947981182058534) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 9076843001849941131286) (lf 135804653068487) (lf 135804653068487)) (lf 3187075)) (node (node (lf 44531361898505) (lf 138552693555240) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515689) (lf 127553751547992) (lf 1515689) (lf 1515689)) (node (lf 15906676901) (lf 114362363281476) (lf 15906676901) (lf 15906676901)) (lf 3440961)) (node (node (lf 1288063580368977934) (lf 138552693669942) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17248559295) (lf 9076842994153359736840) (lf 17248559295) (lf 17248559295)) (node (lf 139104127590573) (lf 1071984262045827160) (lf 139104127590573) (lf 139104127590573)) (lf 756694358199435294)) (node (node (lf 92919941079177) (lf 891797947766325260) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 8560181040999756775438) (lf 128106595131529) (lf 128106595131529)) (lf 17114783975) (lf 138551888470088))))))
set_option maxRecDepth 524288 in
private def p21555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1542888dcb082a22945f044158552372c07c88a517ba283c50683bd87de0e2c41883bd0996134c240847d095a1054209800f07591446288817f0202016c66180f900b6015c02a8bdb871632fc5368bdb14de0fbc0c28d2118020ef2288c10101f2015c2888c5b17dd2f9e002800117cd1a7e3a9869e98b706142978a8f15220e2c02a8c4d87863484600c48108fa12b2288c17f00fa01fc28847438a7206bc35f87388a23015429780570a222fac399c3ef1061163e28280510759144602a852f04960e2c12f888910620f0c1f784851a0e340c68585111a0a16c468645118a22002400384e10aae14e439b867f0e661d0c26485f10b1d1c3e397870e9787149c1e1417f82fe0aa4080805900b6017402a8bc3180231b46e58c4c9803040402e8d0f020201fc07c805b00ae01546e58be119c20614076801f02ba2f7e2388dba978705fc154805900ba2f0c62a82a902fe2f0c02c805b00aa372c6234bc381f22f0c4528bde97cf04a46da84948d7f1d4c35f4bdf80fa01fc02d805d00ae01545ef81a303c614a42918c01082e2ffa5e1c0551b960e2c03e807f01f2016c02b80550012000444488a517c62f94272841707322f9c38585270d060f0c3938471092922960c280f291130fd4362c52110611a2e34586c4816705e4059441780120004630417f8552105c444817f01f20644228807d00fe016402d805d00ae01540048001114a31546238bc307ea097c62d8c5d18c313942848db09113040403f839100b6017403d8055001200046878cc30716068c2978d1d10620f0c0f0840b08e2080464a84f30fd712546db839882ff105c03e807f01f2016402d805d00ae01540bf84511186130425e8d1b00aa0e2c1de88310a421faa0bfc0f902fe01644448199098231826e4c73b112f1d1439448898552017444b84c1097a346c03e807f01f2016c02b805507160fd43f5815d0786007c29780ef17b51fae07c8471090a11f402a8dcd121e1fac25688891a4302bc077490f9b76349220bc10100b2016c02e805700aa105c4878d209b8f0e2c1de4d21914a315a487c05900b6017402b80550886230c452c18502922fb46e78bda882f02ec20b483187160efa20bc17f020202d444b807f01f20e4402d805d00ae01546e484171a1e0ab4661441780aa017402d805900ae0e446e488c31b9a130425e8831121e087c20b88a51b49230e62a838b1185243e02d805d00aa346c1c583bf077a14bc23e8a6f0959229602e805506160c4c6cc8d1b077e149c29782629063243c1988830912f05fc445c0f903310ab61c5889682ff063c05a807f02020ab405d805d00b20aa402d80551bae05fc6e3833b043e08fc45281a1111505fe690817e9baf016c02e80551a1e330c1c5852f078611c46dd8d1c82ff015c02e8059032e05fa3f5c7eb155137366d58a109b8f065c48f4d21867615ec6d2488b85f2059c690417f9116229c0bf4db3803e0572690cc550e42311a5fac58704cd229e21c868d0d6d22961af833b1b4a16c41c1488997ea1fae2858db2855b040403e807f00b2016c02e805700aa1fac1568353069222244528dc7114e0e7445448899bae37341c488891187315462388978a5e0efa444c18502920ef45f648838a5a07822e4c1a303c50ab605d835306a20d541a3818f055a225c441887706761722156c0bb031e02d41a9834906aa0d1c6e388c30c76222419d821f1b4a08fc0d082ad10fe172617c8dd8855b13f41c483470ade107c5478d0f18ae330c194852f02ce137467885c9055a3482444c353110e22141ce88889bb319a41c148c3832e230a6e3ccfd18a60e2c0b38dc69b9b375c6ec81851b99376662b83ef18a9375e5f5818518a537365f783ef17d9371e67e8cbf18a633b429782ad0786121468547eb86a60d24080807f00ae01541c88dc70fd603e405a8191114a229c6e4c4411b922fbc20780ee8fd7371c07c81991b8e0d24080807f00b2016c02e805700aa1fac4c2898f1bae2f0c5f68bdb029237326ebc1850886315a6eac12d025e009a6e3c1971b8d374e10f82669b8f01f405d818f06a60d241aa83471186220417c86691b8d37461c583c29b9f0e2c6e6c52f0785372e0d1852f03c5371e6e3818f1115372622084289b8f0cec1c14dc5831e265a461c8c3031e266238ec7590e391a863a286a09b6b36d434f4dc38c7219226e0c7530e151c8629781e08d1b1a3439046d58eaa1b526dfc70f0e5e1b0a6dec555081536ee0048001072a36e624a8db78e1636d63a987268caf18ec32b4db3801200042728db1872e36be29c8dad8e161d4c39c4dab82ea05e40774da9843e098a099c133074e11ba6d3c1a5034e0ca26d2c21f0489368e31c83430b06192a6d0c0670146003c0774d9186923642081c68d0d3a040a356c7550d59367e0d8833f047d367619789189b371bf4371c7550dc536661c6838f095920c641888851b1203744424d9784e2364a6cac0dd1b11364e10f833f0651364613782bc9b1f14041d740f58ea21b1a079c0f3002e03d23b0c6fb06e91c163b083750d1f1a3c38246df8d1e1b7a6c6c67f0e6613223aec2550eba1b6e3a386da824304840134d8b88a611aa6c4c34d06f2060c6c3c6fb0d631d6435847318ebe1ae639886b88eaf1d643ab437d86f20dee3ab87590df50c061be830106f536162b083230959) (ReplayFast.packedGroup 6 0x220a711c4150e291aa6354813c9beb068c6fa4399870a13941cc4e218062022270fc17d033138561c38e149c3b067c0e54e03833e143c7014e1b81f6021a0f1c07503460b340f14e1989c631b2709c1a31c25385e01680889c2b11d41db472183460b043904e13857e1c826fcc0731ba137d62968df49a1f01e46e74c4d989a1a6223fc47f1bf112161c58077090a0f023a9c0611a1d1d063a987409c23007c07b46f18eb21bc4184454d8a9a1372707c11f1c1b00ec0944e0588ea0e1c0f6851b1c0a0abc6f543bf871614841fc83be9c17068c3904e098c120b52385c0650e151aa635486f90e59381e304848c875f0e241d74e059bca0eda3a8c03b023e0e6409e87090d471d443514e03855e072a6fdc389009637ea385c5171bca022e0cf808a8acb1c2c3a987270931155e2ab85649c03047c09e4dff830a03ba6f2cde50e3137f60c28bde9bf710941d6441b883612b26fcc47b095937de12580f097bb1d4c38588c28e6b17e426e42cb80ba145a163c2c705960ca2264c7530e6a13220f0c1a303c102360cf805b011714645ee4001811600040464df5858207826f9c38500620e626f8c6ad0d652b06560870a9bdf00c44614ded833e146415b81ca9bd7067c28d81ca9bd303c40c680f6840b148c1024517870e145c23983b69bcf1c64397873d0a651cfe39f86ce9b630abc14386c71b61379639786cc9bc712742134de18a4a185c6efc4d90b3d230e1c284ef0731123e1c583f311851236246849b091d0ab603c82ac9bbb114c2454ddb8b86140426e4dc99b9204f26c7c3891b1d375e0238c009b9b0adc6d8473f8df21cfc29a4dc98d4a1c5a6ddc51708f20eda6dacc6d00ba1cf404486978e5e1a5a16bc52b00da0f0216ac2d5062a0b5a399c19d0e6536c60cf8d149a2f067c15881ef039628dc29d4d158a1e01840e543bb87160eea687c19f023e0abc0e5813d1a0f1b2c352c7450d490a9e03983be85470a9c18682a29a0b1cc40c0472180f21c824acc959121b0cb4197890c99c3180c0764cc9834201240dd487781ba037c43b46d78e8e1b5a636c50d0a71318628281c298bb118c2564c5b8152032262bc363059d313637c873e835b067401a822d0359307e0d181e38a5a078a3adc2bd0eb61ba63a786e8980302a40654beb82f2032a5f0c4550b991d2638a87530e912f7e05480ee97bb0ac40e54bdb834614a426e4bc381ea1a42560c7530d2528de07a87368e271c4c3a88690941f0fac1e889d8921f2b041418a36918701141d7488989ba18f42e384ac872f0e141cb47eb8ea21c4a3a5c19d0359171631e85c48e870e1427283dd072d17162e284ac8e670a0c2738039035d1bae27283e10a711b1e17186c70ea21baa376c149096e062a068c4b906da196a066c0cd001e0342343c39d08511a0e1ab80e3030519b62a784430b7d17662f485d909b9192631d8361096219b432c8525067a19242ac867e8d0312c431d866d06c2196a33fc6390c8e19242e184fb09b9131e0d080430a060a5c10481c08907013c1d54461803e006425b80ee882b002c3418680877b01dc1de43c38c7617e432c849b0b99002600480010fd50ef61c584850a560f0a1c0c36b08290a4627b83a8840b068c15f820503c101fe27381ac800f001c02c807f00ba31520bfc2f10c6903b61b3865680ff001c080805918ae016c03f800700b2311a03fc52f0716001c02c805b00ba015446183c307de314c003805900fe2f7c62c4007820201741de8d0f077a016c02e8007198101f623084ac800f0ef402e805717da01741de8007151a2a2c02a80f9030a01f445280ef04b6007c0ae82c5065203e407681990982346a076c3811a3501f6056825701d9001e23883bd02fe01f403f80f900ba057c0b3814f1a2236ec67e88a504b6095c12f8185034601540778d21001e001c291855103c1001e02e8d1719de307c5468a8b0346015468980071926141424181e1037e07042968d93052218ca241c5051a2e344c2848cef151a2a2c23881a303a21d0c25684bd0906346439986eb0dda19fc343874b0e7617dc26385388e870e2422c845309ba1d0c1d844178bce18ca1dec3bd0716040403e807f01f2016c02b8055198633145ed8889198e105c6dd8cc908e22f0a1dec3bd0202015c5f7852f01f201540c28a8f15220e2c62647298d0e1ca424a465d8716053c1e144158c7619721dec05700aa10545098a11121e0ef45f5490f80ae1054297807f071601541e18bdf17e11056297838b01f2015c02a81851a42373441883c307de120423e8415151212b2399c2e506e20662288c7450dd9105602a852f07160f0c07c88a504be11c402a888900fa01fc48784171b76349a0bfc10100b201740bf841518aa016462b805900b6311c02c80550a5e1ccc62944158202017420a8d0f00b6017420a85111981241e1c481a100a2009a288c41501f2017402b8511114a2fb2288c41500ba015c2888bec800f0a0c003451184be095c2884743883e1582003c0070002142427387428a23017420a816719de057c60f817f19fa0e2468b8a8d030a068c154807d00fe03e405a805501de3484007801f02ba14441fd84f70a460eb41d781e1083e114c23582011a2a1584649824309ba0a0c11685db120d1446238805d1a22344c284853b1b92125220ac17f0552040407c805b00ae)) (q (ReplayFast.packedGroup 6 0x3b9e0eb8c568ad715d42b584dc9d9f0d3c32740c186863b3a05ec0c101793b961708374817b02f40134edf8bbe3b7a771c49d08553b86251842a9dbf0d0c33886469dbb04c42354edb8dd21ad276cc50107593b5e29481dc9dab16641b5826300e2099a769c45702493b460f48cc69d9f19d47634ecd88a61222765c1c705753b2603880269d8f15e46e14ec58af603141224ec38a560eea760c58d0ca13afe22984669d7b17d43274ebb84de1bc275cc52303b93ade2958e329d6b140c0de4eb3882612b2758c46b08ce3abe0278dba9d5b01340dd4eab826e17bc1694ea9839a0982753c4f903793a9603b8dc68e27016c1eb851b01121c4c1db4ea3807636e41cb4ea189f2010c0df475987f21d62090c06f02413a7e28d81c89c2306140378e1102b93a763618697000f001c0444e9b8152042c0784ac180e638b21ccc02d1c2e2b041cc4bc180e22f0274cc50f0dd53a5e01683e3072d3a5637d83789d270fac29b4e858a0a3a12748c00d0381395e28280511cad3a3e026850305360702746c04b07553a2e2408dd09d13141402883b09c3700ac02b8e1a9d0f07f47094007800e0002742c051075d1b0636081ae9bfb042c6fe4e8384a22f52740c3ef0e8937fe0378dfe9cff13dc1fd87449c4b013c712474580961d126ffc1111bfd39661008e589cfb11c46e84e7b852a070273bc2851ced39e603b86c49cdb14847364bc38a2a00ac07d8bc29cef13c40d74e7582620a82739c40d0ac139c613882d28d831b040944e6f8a2a016c07f8bc384a2021c5e181c89cdb0fd41534e6b8a5e077a734cdaf072d399e03082af1c39399628181c09cc7132c4184e61867e369272fc1430249397601e84f3072e0a0c388868b035d396e23a83cf076d396629184f91caf07840ef81c11b2e06fa723c5050381388e18b82449bef14140df4d8589ca39321dfc06d077d1ca670a84750e51311608f80a7006631061c38e231c29303602181ba97b301b43624bd78d7e1ce429a46c18d421b025eac50f03e207225e9c05b03e2385a5e8c51b00ca03d46fb81c8979f15ec2dc4bcd8a5217225e0c25f1b092ee6620847518891d4639c8dc10e8514f6606806b1c8e14f46e78bd08a7b391c606853d078a02845e9875117ae144c0b28bc100c611d470a87170d4a01ac0b5817117722f3470082a9056607842968bd88ea32f4c050838700d60f1429481e1055205ac0b28bb91782018c23a8e010d4a1c5c70a84c50a1a1d445ea83ff179d38560318e14987711d461d4e4f88ea059461c4e479c8e393c6494e55844e13722fbc4770bed394e39c85329ca311941d84e4f981a01ac6e74cb3996630fa726c6f91c9736b42994c0d981a2f2a724c61f19453036723853d192a05c40b28c0d07f2324a606c4331902364402f83c5192e324c1f98c0d1931391e2198c949c8b225c38b4e438a2e11cc3944e0389c214ca394c7290e2d30f62938dd0982b018470145658aca1be2606c53b0e6e03d40b5850f182a380c61e824918193056655850f1829390627185389c7f00dc3a14e3d992e11dc6504e3b808a32de27b83ac988b11e465b4c41988211cc6224ca58156032a60acca5182a32ac1248ca89c73081c03580a29b2336446474cb388ea11dc659453d8a7a2f2a71bc2f105a914f670c8c950866324a29dc53d098a14ea718c7370a6538962328d8e9c3301b46e3475980da1d62531c40f016529865308a630959381627285369bb718dc2e186349b7713f41d64db5893611aa6c8cc9903de32026c2c52903bd345e350800a878314bc1e047598a420f023aac50f1a2d1d3e1ec8db48117143c045474d80ca38123a3c63f1b091d161c48e248e5f0f5470c472b8712376a340c3871b7501fe0ce807e8c93192434041af833a06ba1c9c38507250e561c2839487370e141cd470785b636421dbc387076d07260cf81c88df30f8471846bb8e0e1aea377c6f90ddd1a6637c86988d131cbc34447198e5e1caa37bc72f0e311a9e39786a68da31d1c368469d8e8e1a72372c74f0dc91a163aa86848dcf1d6437346f58e8a1d32184c6f706111bce37a83088d0b1bcc184400b8d0a002a344c689001537ae29383ba98c301946f542d787160b5a165c3d705950a9e1c582a697c3068463044ed8c7a2f820d6c4ed03591bb60ba86ec8e6707d439944838712120a148c389052104960bb81248b9b18f42e646558c76195232cc63b0cb1196e31d865a83bf068c0ef41dd83460772209c38d0825070e0d081c2838306840e041bd834206f20dfc1a1037d076e0d181da87570e241d543b187120ec22b0c63f0ac1191e31c86468c8b18e432246438c72190a1e0c38b078109f60d3827c88bf0e3c22f41bb834206ea0c5c1750315192e31c864a875b0e241d643a987120ea2441c075110512162958484840b01d410240d18c7603426e5c0791b95163e1c4858e9c4b10841d648a588a6121a09fc13f004d043608688a484930f8471241cb8a1e067c51b81ca8487090c18782489c6b18243194d1587e620c2683c061033e38046838d1487330f841cc4e3380da20c2718c03b073138be0368e2d8a4e20c26fdc4fd1bf5365e1b18d969c5701ac1018df48d9f1be43674e0383de380a714c4b50701389e2ac84dc9c4b00ec3758dad073136c60f78db0811707bc0458a37946e14e2441c1a3059a) (q (ReplayFast.packedGroup 6 0xcc41a686830d621d82450c2f30705224608880f28253345c094471388ea1c4a3e1c51b0ea502de01a832309420c6425389f7016e284407d89cf00d201ac0368a4104c22a2c549848908ea05c43a647b781be22423a6ca6d14820c6418f817515060b3c15788a101b624ca05bc05500ce01cc038806f139e2a2c5368a410056067c28d8a9307ae1d3454180b702da310408f8a228f6b122c70c479b8f6a1e6c1e583e115c51ed65628ad107aa2b323cdc79b15cd1e8e27e804507fa1ed23cdc3c915fd1d8e0bb81790712011401343a38cbe191a161c9ff0862281a15fc5d30b990a6e017802b13e5066e026829a81071a4c04140078056001a07bc05d076d02e62ac8bda806b03dc4fb83a3152e2a4c05c8a83006a273c01581f907da001c34986971b821afc39e819b07120e2c5438a8b0a1a1baa0cdc19b150e13944618e990dd61fdc5518a6d0a0e142455384fb0b86068c7138a9e833705dc0bc89070f6e296c01384e7034614e42878a6c806b0e8c54b8a9301722a0c4fb80f703360afc0d081a314b629b4108803509ce07d428787a30a721ce439b8dc105860e5c54583f3150d0afe1d18a97152602e454180f703360afc0bb8179004e0e241c58a87151613940b581651446290423a8ea2857f01140218041150e296c51181f51cb9066e1f08dcf1e4102e63e183a3152e03dc54982bf1e42059c520817702f205c40b689cf1446016408f80b9004e0e241c58a8b080e11d43fd40b993ee273c0158a9706460c440d0819b034608fc52d8a6d042607ac5e9879b0ec602e23e1c9f707462a5c07b8a93057e3c840b38a41064605dc18884a102f23c5401381a10336068c11f8a5b14da00d40f5806102e205b44e782131446001c3cd8763023e02e634980b908290afe54983a3152e27dc25084a700521f045558a6d12122a9c15f8a4109161f0c1e283d507822a2a3e1c4770f86248c0b889ce92471f040bb817903ee296c483804d150e288c6dc8e968f871f043e187f6857f2a9c0bb84a1094e05d40b482bf02ba273c24383ed1c2607940038c4d0fed24260148e2b139e0fb44918a871212059c5204f21878a0f841f38a87151e3a7627e87b495572aac1f683e1139e373e0228a8695572aac28787c113ee14dc3e1c0290e721cf46e086970f86001c4e74aab83d607c452d8043139d248e6fa81e5000e1a4c6e088c30c3a2a8a484c05907da1f040148051009e296c51181f71c2e1a4c34b86bf0e7a06bc1448aa30fee187455347f78a1614e23e1c04500822a1c37c8a228f8313942738a8700a2296a3dbc051009e296c3998a228f6b107c1d6478180ba07cc04444ab83da0222161c1a314da019428d81a114b605dc0ba80f50fd6385428b83b714822a9c238815d05860aa454181e718c10ee621b8a10874706b407b42058562235a0d6c5ad155503de1918311048a03dc54d89f707722a1c02289cf152606b41e283d707da1ed20d6c045139e2a4c0288a5b045a00a425084a7035a07940fb81f303d20e8c54b8a8314da37d41028aa70916290423b8922835b3a740d643a3808a273c0288a5b009e129c1d1846b119607dc0f98a970c522a0a1dcc9f7153603dc01484ab094e0e44275842d0f0208b452d8043009a273c5118a9308d20f8c74b871113361a6405d8007010a079402e805b00b22a2c5368a411b9e0ee40a781e08f6b1edc54b478189560e4421680f706220c8c12287b5009a0e4425387808f6b12ac1c8842d13ee2a6c07b802906220c8c12287b500a605b44e78a5b09d62a0c0f981ad119a1b0c10c870f072e0f141e687b78d8a2a2a3daca5b0082288c3da828302e22a0a3dac311063e1ed2000c3c500011ed6484817105391e06234891a8ee71dcc56f83e915c51dce1e983d715ed135e02c8e0089a3148c0ef40f789a2135c1888323048a12ac0bb831902f205d454d89f7153e296c3b9822d085a0e2401381a304c629b43da825101ee284226bc31106460914255817702f205d454d89f709a2296c1168773085610b41c480270346135c3c08a6d0f6e079479081ad15161af428d806501ea072412580f701c628423dbc1a314da1e6c0f585a9152d1dce52d822d0f8113464fb8a9b06220c8c12284ab02ee05e40d0890709a2009c2168a8703ca0e2c275803715161f0c05d87731e4a1fdc1cb809f0e22273c34c87b69e4b0f2c1e68a97041a273a268c17702f206fc0d084d1004d3c8e1a683768f8305dc0bc87c10f86009a790c83107e60fc410947b780ba021a3dac17702f21edc3da80269e3f14bc03c8e569e3b073417682169e3704c417a81729e330bfc2a88173009a086278bc5690ae6137278ac38f07161222789c4fd09f6119a0acc4b70c12056424546ff8dd21bfa788c63f0abb1574256429b85363c1a787c22504cd3c362b8856709b93c2e20584050a42374211ac4a3093a122a118c235060608c2784c55b08253bb604d8eec89b313642f64f078a06070a782c6010aa218d2781c36b04d3180425a865884cb09a418b82649e0319ac2cc836b0cb509562c682548dc31b9c370475d8b1a1d743294eff8a5a077277ec45b02493bee19e8dc29df301c40ed4ef786b61942372c6e505152fd60698bf49de33bc412a4ef589fe06f2779c6030cb13bc635c86dc9ddf19942cc8ce09ddb0bfc2a882189dd719c4774c5e10c8d) (ReplayFast.packedGroup 6 0x193c0c085ef026e122a520c36b0b3a07446d4464f86b6193a51bc341026217ac1504a27839a315a511c4b106ce196250ac4450985280e1978372933f09cc4cf4a018b3219940684129940628042564033814e00cc0944a1186c63aa225cc4b906da1962506c49b13ff179c76e49fb828e0d9416749f78bc219124e7c31d061a06c4120499f84c6099c0548ec8918715ec122485b88e62f1a425c6010c61160e2c18dc290170dac2cc86568e6b17fc39a430986da12e406886590b2a1cd2155c349043a0dcc18482ab04a51f7e024823b03851f7620c84ac8f8313ec05c474f806213943a7479b8216375a3b2c05b17a91d462728e4b1bdd1d2e1fb8a528e27013c728470f87fe2f62349ce151bca399a345c06b0a5a395a250c6970e7a14ea03fc17702f201fa1dcc289035d072651b81c887331db406e878a83970abc0e5429b8bbe191a02ac0550536273a18fc31f15c62b7c1ed8ac4863f0c7c56683cf15910c7e1e483c715ed0a6e50a8a8315360c7c1e28399006a2fac1dc842505350e66049831f95361284253831f006a02dc036806909120e6454b8a8b14822a4c345847510b51a2e3cd87a3151e0f441f38ae287330c7c01a8a9b0b4201b41cc431f95060c7c54d442382ca122a1dcc1790476032214dca5b150e00f414d439995162a7c03383b8863f05e4064857b01950a6e18f8a9b02f20324115823b14b613cc1cb8dbf0e9506b61fd8e9c80ab2a6c0d68a9b053601541e28dfb1095015602a8a9680ff0684024802680ab0a6c02a800d0096011c18f8a87144601fc508805707322a4a03fc10b02ea2f7a02ac70f0d160e2c14d831f153627cc03f84230e260154349808680ab05dc0bc805500b6009c0d08a588e270a6c387807f08461a2c1c589f300f60c7c0d482130eca021c02b875088472a6c0bc80f901921c4c6df84228ea31d44043476595361a4e3498dc108451d460bb817900aa016c0138a0d02161d9203fc68b071627cc387829b063e05e40678beb045603e43a8807f0d861a5c043805b00ae042c5064751953605e4067823b14b51c3e14d870f15351a2e14d831f153605e4545805d0a1a1a2c38780870d261a5c6e086bf0e7a1c4c21180cf0f8214da211c423084a2a3c3a18a868e270c7c54d822b047601fc52d470f82f21c4a345ca9b02f203e434580290062032c2128a868d1703e418f8a9b02f21c3c0658aab01921094547822b04762a1c3a18a5b0e221a2c03f470f81f20c7c02580490f822a1c52d8751019a08ac03f86c30e1e0e5a3a8c04b150e143418f8a9b08462a3c3a88e048e2700a4018802f150e296c212823b019d0a6e01a87dd00e229b43ee829b0fbe00d4037831f151629043898a928fbb0a6c3ee8a8a8fbf00ac4fb47dd94221f7454d429b8fbe00d403c880b00e6003418f8a9b0b4a145414d8a6c8a2b0fbc74e429b953e0a6c01a8055016e14543668697010e212e4ff8a968a2b14540e482511421202e01a807300f2015418f8a9b0fbe16944048a9f150e29b45088a9713ee0f945e1480987de1d8a3efc03500e601e403b801b063e2a6c5368a11152e27dc5208a8f0a1e00ac1f58e6f1c362a7c34986910d2e15642938dc101ea1cf471f8dcd150e2a9c3958e4115451d8e20f858e863f2a6c0f281ad063e230c3b1874d006a01e40d6831f118607943b1874d006a01c45458a110fbb10dc2198a9f0b4a2a3a3b1ca9703ee296a18fc31f139d1d3602484ff047606fa18fc16502d61d8c541817103ca1284253899f0e9a0ffc1fc8489063e2a2c52084a708d22a4c0bc817700d6068c013847510150c7e25084a7091205c418c831f059e290440482af15262a2c23a809302ee05e43ee87df004d2026253846902ee05e453c880914e91d360f281711506267c50a8e390146019c0368a6d14821284253848902e20c7c18c82cf06460abc1308a931516284423a874d1095267e4fd899f1c7201ac0898034933f29c44cf8a158226023c01a49fb957229140bb84a1094e05e41ff83f908d21224559880988ea202c4048093004d267e5228061033e2ae451384a1094e028c033806d142a122455984750a36267c3d18dfb156e27ec1e78c44933f2ae42538469155e0f244cf47638ec62a0e006803f00691d8e54b817103ca1d8c53681ef15051d8e0bb8179034601ac3b18027006a0e2c0898aab15cf100c0514aab88462faa360c4f105121b0253fc323062205e406580cd00920902529c115140f00fc05149f382ee05e40d18079004d24ce2458dd091230a542354085878a0212415c4e103e214da3b0c5331b5a38fa161c82b0ec20c8c18c8175006a01c4131889110561d8401a807100e6019c4e7806f13e62a3c161802b12662bac5298a7f0e262c124f9c1ad118524ce5478431151520ae4158035001a1d842d7817513e60664224844502e224ca4f9c82b006a00343b085af0232111c2268933939e36ec54b83230632099c50889ff02ea27cc4998923118527fe1f283ed159927ce46880e310f924ce54f84371515248e03c8e6a921337d4245482b8ec228445478435153d1dce0ba81988ec31d842d185a5094205d42618199006a023c08d4761816e00d42d085a500ce01cc03889cf118610243b988e70ec220aa461ca6d03e22a5a3b0c5a10b4a0b6401a8175011e273c08d807301ce10243b9887d11a2)))) (q (q (ReplayFast.packedGroup 6 0x12c11f42f383720bca55bc4590bf6175c6e7464b86b6192a559c271059d2abe5958b8302022fba51bc9d1150a07e454c4a0b96562c8407e8b5693db2a1453781ed13a108ce1198b4e933f28644f680fb141524d61ad8a8702723412147c28f065119362c6865285e719344cb82f30c9a265c19f893506ba2a8a49ac9351182267c3268997067e28dc555c35f154719f41c1464b843e09846d480d30b0e192c0c14a37929206fc06d867d199a3be45fb49b780d607824cfc64d132e19f40d8864d132e0cfc1c183151de20a7249ac64d1b8924a65d18b5901f62fc23b9c3c50a711b6e10c82110daf01ac60f46af80d62f32326c3710265192e3988ef68be7180c25c45f18aea2a8a182c5f10be6363471840759dfe372c0ed8075091908ce5a181eb170106d613881451b2e18f40da41b7824e06da0dfcec9130104ce17b81bf046604cc2cd8331069e0de418286fc8b370d0420bc66f1db90c1635683311c363a5a0dfc133037315e433789f6836f02d40bd41b584e2365c1b1863f155d04ce7788305036a06dc1b1827105ee206c40b89b51376179c23782a3054211ac09983a5037e0c3c22a81cd156d06d618281b704660d3c3268ef10b3606e4185830f05ee06d42a8881b102e26ec2f3846b082e114c22a864a8373249c17b83310372086c2cd82f7036a154440d88171376179c150846b0c660c5413a84530c97185c54d81d104c5166e17b89bb0bce38a2182c233069e06dc78a8948854b179c09882a2837302ec0dc822f03520c1415141b98da61bc41368305054106de17b881b102e03e419f81b9054a0bdc11980f9036e15ec4da41b79302087c19f881b102e19341208da5036206dc48182df0ee62a1474a819913820da42fa8d9319f209d44cf83038a4a185a152c33f05ee206c40b80f9054a06e613881b8854b3bc41988233069e0de44da87010da2260417b857b1376179c55982a5060626ac0408902860b179c4dd430385460a940d489031d920b7c0fd423384660c0c7908929065e0d042f082f70176166c37e864b130609c4150829f1c3606a435786d7045e0c141bc464b85ee178479089290b361bf41978dac8b3702ec19783410d5a1b5470d8aaa860708cc79089b6846708cc17b80f913860dac18182710c060b4c1d1c14703310e062a78408860726041a4823313860cc41818e6f124e02ec40d881705ee1ab436a8e1b136a26ec2f38a0d08de11ac151850508aa06a4118822f0ac6086c2cd873507010c0e11989c301f22f8433289c284670bdc1198271060617841a08a37074626f2181c9c312920d9c301834b05a60b440a381c51182036c72a86b70d621b6c37d825306060de2119c9351cd617841a08f25129626dc494821d01760cc41bc86fd0daa192c2b18232936f17846d189b69e4b39ac790c5e106820e8a735c935138625247358f14836b17940da82a29e2b249c10e80bb06620bdc1bc86fd0d5a1b544dd8e1b045e179c74e4e6b9de2199417b8e6b1036205c07c80d103310c262bd824281a303442c883089de304c44dd4ed59be22baa74bc6d5068226bc48f85eb01762aaa70dc127026205ec05d89249557192c15185631555367e70d86fa97c3087c74b85991d323b546cf8be09dbb15dc6e14ec99206071c4a44ebd869a2baa755ce0b09193aa637d86b115d5267e18a831d133d3a863278eab03013a7e2a885b69d3b06a41514e99843e3a620dcc1450372066274cc36b0b32202c62b852d1b513a5e2cc80d097eb3bdc5fa81829d2b2a140cc83691cae37bc37641b982ea0d940a382d30c0e18fc1118328828b0cfc0dc85e5053d04fe0a2813e9d07019c0514e6f8dfa0de2735c1b90bca0a8a733c66519c1040e08186b69cb704e4183c3731b0e0602126c307049a0aea72bc17704e6364a6f7c0eb1bdd2fa65f48ef91979395606d83570305394636b86ae9c83028420441df80ea077a71dc6b11d2938ae1ce842e9c530a8c713ca7108dd367e5ef8d9e9c371ac43414dfb838e0b7c65e439f873e2f0a622c31d061e0c8c6224df7863a0c3c14f4def81d2009a6ebc12b004d373e13a85cc9b7f0a7c1508dbb809a06fa6d6c34906f1369e3008e289a2f15242df46138d060d5c778460d8c26183262bc26317d6099a622cda71caa0ca2451c34d0692228a620c04918b524d61a5893497d701c40f04935869224d25f0c36b1ba52f6613a832897ab036c0c14bd38652369c11184dc9127037c06e8892978f06e412145c78b8e13725e1c40b080601b46e84b05873a109a575c0dd03050a36146832887030e042ce84dc8c1b183426e4ae3844639ca2cdc59b1ce52b7e2cc85b68d1f1a3c1bc4ac5844615824e7c13903010a9619f81b1139e0a9255bca9b04c52ace1ce846e955f137430381d905a12aae0d482308c0f17f430384dc954f2a6c2db4aa3867e06e454fc21f04812a6e2c9859709b91d461f687508d27146c349468b83fe1a2a415c50f105512ae02d84aa8f030f5c3c0456587c21592278c4e30fed0ee627883b8952f0fb45e94a9380c6396a547c05b1d052a2e01d8396950f0d5475e49f7868227da3a5c06d0e952a0e0328e9e94f30f8c6f74a758a4e3a2a340c0630d011f7e27f87de8e27140438949f3871627ca538c0511bed29b61068ea094b30ffc71d43c180f20f02529c05117c129161ad86b10eae) (q (ReplayFast.packedGroup 6 0x1e863d08d59078e35e23d0c3b3079e3e8a3cfc40d08551e763cf87a105b61e727d2c1e71999125623a84949f4735541e48d629f4306444584f9f96a60f245aa4f9d895e3b327cdc4671f33126c2614a079f16281a7cbcde3098519e633c86469f2b0bf433e8dac9dab3b541804f938aee3e127acc33d0cee3b72339c6731eb13e461b586569f1f14841dd4f858cde1b622b6c56d1ce53c567c283e507b233f2748c1dd03b6132c7484a75837606f400684cb03c11e060178780866f0cc419b457f868615fa176c2ed1e290ee601c83b88dbb01dc53a4323864601542b1831104890aae36e82aa9e33025c78c492f86aa24ba7a0c1771e812d8e5b183dd16f1389e14f8cc59c4a0a72128cbf104a23312703c14f1c0d244e09885e71c4e0a9219bc33712250a9617b82a49cbf005c00680ce825704ac72f4f8d8a020ec27c5c017001a03227c4c52f09b93e1e11485609f0b340c1e68d129f072d6c5a983cb16a93e0602d8754851b2d0c1468a9913a23dfe0f88a6e9efb0f946a84f7b80960eba72fc45b1cbd330e5ab81ed19853de627b83ae9b1b361c6c64d4198ca350415b8cd29eef15c42bb83b09eeb0cc47914c838342320a061c0c3004d397e1398e5e9baf3c4c2c244fd89fa16e25e9c33f17a5349e0238dd69907068c1074b419aba35d41ec8b74967b13f41d440418082375a149c06d0086028a146c29305192ce65a08b5f167a07ac0fb8b3896bf2d040fc81ef16712cf659e81f119052d065a08b5f03ce07cc59c4b5f99aa07a45af4b41995632240f68b40998f349c65e8cc703f22d12693cd2716b607bc5a84d2783e207b467a4ab384e604ac092407180de01c4559425184a2349a7b9c34905753b2e1a88eca9ed70bc404d85451ed537c66f889ce9ee3006400681349d2b175474a4f6f94e23bd4664ccc9085d3db62ec8646948b114c5224f6185c23d827b5c1d5042d3da627f81c29ecf0cb46c44e9d9d3a239447082db11d13cf679e896c9ccb39940e084ff0c890a0600782809ecb05c45a14f63801e003407745c79b32171c256457f8afe17743224f618356323a610c28505063082590cb99164207c45d24f5f85ea06cc04b820e857b09bc1a982bc9ebb06ac4744f5b89f617b278ac1411e291d6e09c875a9e6707c46664ead82e218d25eac35917a911b675a8ef51992294c756846c86bb0d747994f35867a0d7479a4f59867a0a6a7abc25119993d56196832f1215289e13b8a268e8f3c443a34f518bf63d427a9cb5916b60f545aa4f518c0a3c5a444c52b11111a1610e83330d09377e26a8dde944f0bbc5134f4f866236522c1c3430b053d3623a8cee9e97361c6df4f4985fe154410b4f478c02377275dc3511d753d16754837687070bf41c14f438af239bc322464b839a0d8c325428b84de0a2a382c34f0e093d0631e827b06512fd6358875717e93cfe19883789b3709bc16d8d9a9e7b0b6c4c04f3b866a0de279cc1a10346084279bc6090c693cd63398f3385d60e0a798c0f103153cbe01f80ca9dab3b5437d4f2d8aee190a383c5f50e0d3ca625b8ddc93070d241a789828de71ac43ab88a11dee034c79446e58dca1bca795cf290ca53be61088ef9042d3ca62c3826a8afb15f4793c5dd0c853c9629084dc93f7177c31b46d98bbe190a140c00d01e108be140822e84db284418e8a2684ab1b6412a4253843a0d2c1298685038a09b44fd45f38cca17ca790c2db13053c5613b8a269dff0d2c5014ef980863c1a3adc3550bea1d6c5434ef386b62baa778c1d704c13b9e27c81c09db709e42ea84ec9dab1ac44504ea181763a82768c35b1da93b26304814f1c12248c2464e2b888638aa760c5e30c6d3a860d58b9b1992323a5fac35b17e9273e1a989ce9c8f014472342bd82720af476d81809b370dcc6cd828a9d3b3a744a982e112e53a7616e82df12ad3a5e1af83829d2b178c26e4e6f848a09040248e649cd7008400980ca9ca30124023829c9bb3376437d42f38aa60862099c2f3067219bc099833906823b744c74e31831236646f74e29804600540644e1b86b60602450c35b03050bce179835f06720d0433b88a088db10b4251846c9b7f0d241b9433985ee0ce26d1c58701a609925ecc39d08d11c16382865084c706940d18262954733dc647822d17350ce619c8aa295570d542fa865282af10f42dc415182ae0544013433986722aac179464f86a62baa15ac3550c9e0ad40c04aaf8c7a2f62505ca0b155e03ec07f8ba085e70bdc1794d9388b612b26c6c32f06f1307e1ad86b10eae3a82449c3671de51b4e14f84ff1b7d0dfe3af865285e736346c9837f1b46386c1a0866105e60cdc05d821d0da6307c136827111261bc270dcd8d0682364c3234da386fe368a6ecc7570c9d37162a982168da70cdc35586d302f637141174c1f866e0a7c15081a9024e307a6e7c3591d81307e60f817a9b8b049c74e4dad8a9e18da6d1c1331271364e6c6837f0bd604cc4c942f385e604cc4884d8d86fe2a8e099899684ab0d6406f825491270d441ac898286ff063c19c8aa301f203cc449837f17ed34162a885be983f39441174b4d83ea331a5a3c3611bb12ce65a38b3903ea2d325f0c5950cad2f36252846896872d0c64c8ed116b52d0e5a181f103ee32020a5c14b1dcd2d3e5ae8ccd03d2328a5a1cb3b03d62d12595c3b11d12) (ReplayFast.packedGroup 6 0x1b260f78a848013002456b86c902ca28fc0f78a468d93143454a80330d9205a40b78e4d14391b260b48a4880132a54286800900661ca2004ca9515ae1b24019872f02d2295c52484730012390a397cad70d92082431946c98a1a2a54019800711061b2470a8a428d9314340198de68d8f03d431f863d0c761e9c47984dd0a5a14945398ad50b1a2a0a21bc8f308922412045c065011508360268e7a811b07b404642098b662ab2019c3c50066082421b858f0419155e00384a908521d3421344378aae1b1c3648e7f086d1b262ab80070d8e1d3410480330952109c2d987b48d8f001c25486c714e210a42d7842c8d8f0c9418988c28aaf155c104803313c62ba41eb8a4a8aaf0824019855707b23eaa2abcfb513b114d650789db07b22b82104c033000e010c1048ee71c8e14d47db8ae88a6b00cc00382091c8e010c7738557079614d22abcfb715a510de21b8a91079e2a5221bc03315190826019820915190e1641480dd10f508261c2827f00d201ac21b83d5041229ec52782af03de1b1a104c033078a12947db82091d0a131c4484437870a019c2ab8a990a3a2a8421b8a128aaf0e1400e863f0c7a06847d684dd09f22b4c29ac3c916010e160038043078a028c08c83c5000e010c0518033064a0c4c02f8a711d8a163a02fc05f070a2b941e38af8870b0f6c1e48ae080bf2b1c56583cf159d00ce1e2803300be001c021806d05260e2c19284a903420e143a5810f0166009c29a812b1c3114d60038325062606ec0e084ff04890e1608a8a9104170f9c54a4033806604560ff8a98806700cc1e283eb07da045410581f1070a0ab4539438583421414115c68114dd082e5678fad0a4e2c1c7d685070a6a001c538822b0e721d042ab8a9110122c0a08ac03307660f1456780071c8e3a142f3872e80bf00cc4eb8505000e0f1453881ff13c60c94189820b13b62024020c745048900ce01983e1152900ce0ff83c51f62278c0368e63000e07fc7d889e3078a01b402182930716068434081c114fa00cc57d83db160100ce0cf827f070a0c94254810f022a285c50280b300be009c020811d006628c20ffc1a109f23c92003c00703fe0f141568772840316ac57a41ff83fe2a343648fbd000e08040f281a10d02140c54c87d980622a9429d8bdd0e711b2654481ff000e0684364477383fe2a323a1c0310e851b262828a8d0d0318fc31e838b1f1115062d589ee83ff07fc4e8800704022a640f283d90a76001c2a08fad0a5a07540e8863f0c7a14141c48bdb07b2143439b87eb01ee11c45548aa10d0210dc5218e11142515067dd8a88884318f431d852d059a185a003ca6f03fe001c4e8429593b6082e1f389de800f082c36481e5000e0f64278400784161b2400380f50e6e1b3434b854103ca0a542108aa48d93001c07a87370d9a1a5c3648dc10416143c2a081e50ee61f6414a879b8ff21e6a3b9c7730fb31f645448a9514f22a923ecc62715ba13941f28df28ee710f43b982950e5d1dce14a850f0ee61f641f78a8c8ee71dcc3b147d98a0a0c9418984a51d0a1d1423582450fb11fe62718aa48f373a4c54840078416001c1f68a948e5f13842718b1b15fa2024577400783ca082c00384f18a1e016c7028a88800f082c2a081e50c7e12a4193849f03420e2428280070e5e222455484f1154a189c556472f800e2a342108aa509420a52210c72f15290a56282863d0c720a5c2f68465144a2a5c54a40079f5a1cdc3f580071542149c2928a8d15520b2c54a40078eca092c5478a13000e0a5454840078e7a1a5c39b850f00b6108407c879b000e27e23cdc7eb0a0a3a040548a95151a38545e8806f14851086043802b005a27e451284210f350a5639e86970e721d0402d829514a608ac3fc8087005627e43ef8a9d09c2155a3fcc0f9020227e40548431151a01cc0784295852a385c512420b8a82082c54c47d9852a294a2aac621163115060ff82170a82155237bc4c115f115560d084f91e4a3ef454281ff0c7e18f47d684dd0aaa2b1c018820d03ca1bdc30f8af48def29dc578808d0d9a1a5c2554555893e0c6c31d8321094a1bdc1e687f905a22aa42aa88010fb217d424387fa8ff31bdc1e684a50c36155423387f88def1bdc56c861f15b91bde53981e5011a1b3437b82cb159d3ef60ff89d09e4b18fc31e838b1e4927c6015802d13e13eee0f2874e9c0b381439e86971c413ee61f68a7a9f6b0f544ef4e2187ca38827d8c3e316013eae1f68ae494972c041ec89de8f6b2bd456e83cd13dd083610689df15ca0f34567420d841a275c1eb8ac6841b0f241f189d883ff3ec41e28fb503fe3adc7dc8a8c84132aec1ea8ab483ff05947da8fb1041207fc10681e50f6a3eac1e28fb71f722b947428ab514ee292c57884770ea628b423286328f6b05947d883c5093e12943da4fb987aa2a527dbcfb707960f545674fb795ca0f845634fb5841a2a627d8c20d1f622a627d9c16514a13ec67d8820903fe29bc07a8a85182a05945214fb1841a079439b853b15313ebe2938aa09f5b18fc31e81a10712141426e44e989d20e4a7d5c50d0a1e29da56bc4e509c62b5a33cc33d0cf13ea62278445019a16ac5d54fa78a02362a775c50f0a71072628781c886ff0d64341858d0d720dfa630c3411dd51b1e3638c608f431e846b18d4f07b635aa7d1c28511b9))) (q (ReplayFast.packedGroup 6 0x123c1004067951a2aa42398a9480670024282802b091e08ac54a80090a0a00ac2478fad0a4a019c0038e4704fe00cc04584c7151a2a14537828d1551022e55284e3151a29bc55480650b82145c3a485d080cf00ac004806707fe2a62033c11500ce00240038e4714e200cc2c78e8501162a34098827f06260c84150857b041228cc2778b0281170024742802b000e141425284c7039100ae015813f00562a340d080090a0a1a0453780091f5a001c72389d103421414340853102ae042424f83890c7e12a41938889024a0a5c033843d0a0e00cc02d808b010e1a5c39e879a824b274401580091f5a04942978a8c824b00ac092813f822a2a32092c02b151a00242828389006618fc2548327093e06844448a8514de016c3aa8aa880570ecc21e80091f5a14141c4863f0c7a00ac2918bdb0812001c0048a71087a2f3c2c7402b80123eb40158a990a3a1252015c9d10a62002403380071c8e00cc02e815709420424043802b02dd04260338007020205ba045c531001214140198007005a022c3a68d3114661d541068abe811700242828033000e00ac4f8820d0495019e0ff89d1000e00245388563064a0c4c1228109151a001c0048a710ac60c9418982450116001c0048e4700a20e2419084a50342019a084c007001229c41f98293018a163a033c067021202a45ef8907027e349c092428d83de1c2a0ffc56303fd092e50289f514123e044fe41ff887a00247d6824b03fe149c2dc424b80123eb41258007001201ec21e8fad1c8e00cc31c84090b7214a40ab88f084971474115caa1040310c454641c9841a11aa0abc07b064a0c9c18d828d146d00262aa815703fe002403d81c9087a102c1564157951207240ab8033001215540ff8a990e86370439c858882af002403d855503fe072421e840b039210f42ab8033000e23ac2aa81ff0012068454c8a9d03e213fc11540098012055c0ff8a8c82af15540ab8a9904022a741c5863f0c7a068427f8faf09b9080654480330a12139429987391b820e4a0abc38b006618fc31e81a102ae08041258ad31626149c26e8503162a13a438686a102ca05ac0b88a5114622af41438e0e84972a24125806d03421a0428180071c1614bc6e88e35000e127c2528e871211092e1c580330c7e18f40d08aa10a4e13742818a6f0a1e092c552420182ae0e2c0e4843d0aae00cc003863f0c7a06844f189e713ae149c26e850313d20804125ce030e723704274420193c6143c28589cd13d601e46fa8a37081623aa0abc1c90b0e158c0ab41c98aaa07fc54c8a910956072456a85ab15b907262558a910392002410084c50a82279a0e4c4ab15220724004820184022bb20e4c4ab15220c14270800709e218640e48b1d05822a04287824a8583382c1608b1f0a16092e3a88b06839318fc31d85270b3e092c2888f7f006629bc02d81c889e30e2c2558a91006618fc31e81a109e2141c26e85030a6201ec51b87d889e314c403d8a37060a13840198daf071618fc31e81a115422a542938a7909ba140c55244ab95220c142708531006614242a1855509e22a244e88a85146e00c434985371b821cf434b8a950ea21be42558aa5000e06842818e8f09f11a4e28484e10066394a278c5550a8613c230cc0070c7a18e439744f1806627442888a6f03e213c22c4c82b14dd15560048a8c8a87002454684c5800e1312288c007093e12942978e0b00f23a1c160893289f31a0451044c587ee04641494305953a16c45564009860a125400485a71559002654c8495098a0024045c433142500260038bc113f229bc024808b00120ecc00381f113a2019c0848ae6898b2a240198a990a1a13943b0449588622a82182c00915210826588861b1a6105be4fc874d1539022e00380090aae1ea401988eb076618fc31e81a1080613e42a184dc801300cc003863d0c722a54004816f0a1a12542818e8f179a17b413f82970412139437582490e7628a4288808b1472186451d408b87660e1c31f863d093e18ec25285ef08e6022c24387af12021eb45108bdb146a162418282e284131254281863d0c722a540038e8f179a17b414b816f0a1a00241d980330c7e127c25281a114562ac410484891492018c23a8e150d261ebc38b8a7309ba1a942968e0105662b62104c4950a062a540038e8f034200cc1048009145605941d9840713ae017470b86910fd61b1c1658ad8892b12942338009000e18e447f416f80122a5410483b30066001c24f84a515a612542338b1511da101c0b784c502c21224528847511f5131655e8b1506260c8451882a1050e237224ac20900122a541d98033000e3a3c5e688ed098a101a004ca95041200cc003863d0c72002439489e300ba12542818e8f179a17b414b81731c862af458b81ed110629f224ac2090e522b4c00489e300622a540198007162a29e4384870d0e221fac44b86990596125458b8a51110629f4255855515791ca654482090012001c31e8639146e1ca4397c5031d1e0a5c5e685ec8e532a54004850d154a1d444e84009800e00247478a89144a001c0198209152a002474784c50a1a3612262cad31462059452884750e52131475144ef88e62f9c7214009952a0824019800915a62c547d984ef08ea3a8c0b58a3082df13bc019816f14622a2c386889702d21254528400980122a54019850d0e51) (q (ReplayFast.packedGroup 6 0x139c54a803300ce0b2c264850d18da1cdc39e87eb0d2e3854084815f148d0426142878114aa05844f44067800e0c841898087053e00cc556867b12c100ae54a8033007e021c03384a109ce00ac5588ac703ea143463687390e6e1cf435f87eb0d2e1ccc70a8781145629240b089d68057139c0158ab50a1a04240fb89d30a66143439c87371b821fac37c8e151452058452341098a1a139c3a78c6d0492274c39b8a2902c21fac084402b83ea04a4015874f151900ae27389d918da1ce46e0802a825307d472e816b1449019e156802e806700fc0178a9507aa13e2017c03f0a62021c5568007064a0c4c190803309fa0854285820100ce081401781291396277c4f483e113ae140471285b10e8a0a744e389e5138a091c18d4129800e0c942548313093e0c8425283ed07ca29945848acf0a0238942d88745053a28bc581824702520c6e141822d118d081655d83ed13a5019e7dc89cc805f001c19083130b9e0a7c298821500660c6c01789cb13be0a141ea820513b2121416789c9055e235a017c00706420c4c2e7829f00660fb41ec8a6515ca00bc1e08e7700ce1af424280f5182a293a285c087007e00cc298800709fa085431c88f089fb05945568087007e13f433d831b06420b3c003853104220c4c0b5829d1d3a2a1227fc50f0ea513f633e8aac87832aec1428b0885972bbc1428ab480cf0c8418d82d1157629ec0338b0a840b27ac00389cb13a60c6c19089cd05a2019e0f38204807f2a6401f8aad010e13f431284a500ce13dc2338a950782274454483e312b9019e31e863f0596187c27e831b0642019c0d182d10cfa068c54289ed0f39019e00a863d0c7e0b2c30f84fd0c4a127c2528f2509ba121c29183c100ce27b446f42cb802a320c16544fd800e0c4c1908625053d0f060038a8514ba0a14552403f9532021c556816502d60f0401f81131c72187c27e8625099113f6252849f0916001c1908313053a2a1454a831b06420b3c5218aa9056611dc4a843c1955a16b41e044c9800e132452f8a69050e287a264c90f050a0a2451443c189520c941898007047e2ab431c83c1124216cc21543c1800e29744fc822d15390b2e2a2854c8417001c53582831471021e043820a852b01741eb8e428463143c5eb4087810e08c455684c914de0a5431084a1078207dc5548a9507da1fdc39b87eb059613e61568a8c899312840ce83c1000e18ec0e2850f03d605c44e882130c4e18845528aa9152a17041f687a511e614e439c8737099203d42d587650b162a82250c00714b90f0600384e714b9058e3ab8dce810f2ab4118808702c50a560b889d0841708c454c42038d0a1bf20b1ca991522082c54c800714ba139c53781eb0a1e189c3108539154a2aa439c87370d7e03d41dc8dcd144a058c5214201852a0fac1f68af8810f08c41008a9909f22a4454a8a13010e0f042198a8c810f0f9c0038a5d03ca080c4e8802f0942021a100c23115222a841008aa11532142427f81a30d020f040f2850b09fa2a22285c00714ba139c01e8e68878301e41e0849f094a384c48444ff855a05c429a8afb13c60f4c57444f98c7e18ec29484f184be167a118c62b155905e608b80cc80e300541b1821f04e2365c72b81790646394401380711de105be18e830f0539030e0d5823080ff005405f80c2806b005403f8034802b00540b744ef9b9e1cc434144e9865a3b9226dc4b10ca90456272811483ff0cc40ff44c586ce196a25fcbf71eae34ca255c23303d207dc67543939b220e4c0f38b4c892b19f4247c54f0c6905a60b4848c8733153c2de4393997a07ac67a438f83562e521c6cb6716e60f2c5c0438b86823ba21c4c007064a0c4c120436d869a3cfa18fc2db065a3d2c4e7430586960de2160c36d04d10a5e1a185790c890a4e1a18ec682af0874071861280bf15e454f40258a9e16fa00ec2df1b7d005600e854f0029008e258866309850076149801580be0a5c00a801d0582055a00ec01d02ea00941cc401580be0a5c00a84c11432008a012c1170069008e00a84c11436055a00ac4db004a007400a8023022203c46d580ef1c620b0631c87fe852f017c3ff80c10cea130c25981950f161efc00e80230eda03bc71480dd01762e12149c38b07121124201428d8bda18da09fc13f1a21092e257848880bf017c0b7c80f02de206a115cd1307c233f2106c4af098508261e58d00839334041e68d1082df177c1c4838f08cd017e0b7838b0712017c0e4831f087a130410683c915e5017e0b7838b0712017c21e84c104120f2457a41c987160e341c4838f03921e8425e84ac82df0e2c1c68389071e05bc21e87a1097e017c18f84ac841b2bdc2608b0c84131bdc587416f841213040b74209871235545658ac9039107fe1a78376839312fc6cc416f87122b6c56e8157897a366209fcd2908f2316208ace3f07ba392a043c05701fe0fac043408b9e2a3e0a020c4691db211aa015c03d072d0026028800713e63c7a003c02b1522010400380091c8e022c2f38114824b18142434041801214140038a71064a0c4c3b180408117001c0048505094a022c106846b0249022e004808b024b3a1408ac4431d11042670a8a468117001c0048e4706260c8473a402b8056001c0048e47094a27fa019c6c914dd00ae0048505006618fc1c4863d17b62a8400485050056) (ReplayFast.packedGroup 6 0x1bea026ca71009a11ba350c5bd0ab216fa349c6710c8503ae07580e9004e0544513468b8aa2010e10b804304211a0616482c50651191603c86448cff047c36046698bfa09e416941b7893a126c34381b717b1198e261816d1b6913b62ef866f1f0a15c42b386470c5a0c3429f84ed010d197e2a38ec08cb3047c159813c8cab391c217454d8cca399c17886030b22165421086308787197c2a685df078518861968620839701840e5401b8cf6006a264c67b099106b633a81ac8c93001c3454645800e3962189c6610625054e25b815289f30cec74b431b862e0c6a20ec66709f102ae20e80aa8c4f15bc571462587ee38ba155c703055518861a48d9a839707bc0e541b585d206d2126c351049918661ac875c864b0bc479b431b864a0c6a068c66501a1184e25a85290cb1162613c85cc86c30d8433482688a23198c2884309818a0c222abc5891e45068e137875a80bf0d0c02f41a1834606845a781710aad18460b684688c1b2e545cc81e71735117e22f8eb287273d941c9460b8b4a0992009cc610025181e5a481eb16d917ae1788ec886ef0b7c1bb456d85e215b2152c2a5102d17663338268854b004c0d082a51021162e258858a8ba312c478045898df61ac43ab85888b3b19ec50a458b8cd628522c4c8a11b463bda0d3c2ff034d142e2d98d4283ff37640ff45078b12142c2838c508a170adc2858cbc8b1333e42858c5e8aaf068c0d08ca31f4a33ea1ccc44316090c066478b5103d232f2167c4af1489032625784531b161874245402185b60c02009c1970042065400987ed0ef206443cb834d1d523cea010c0130fa9006e2248398802719c40c8801b032a004c0d6878c803719c40ca801300360b3a009c013004203242c18e6a859f19c40d6876e834f154479c401b8322155c00d82cf034d0d1e1a68ea8859f0d341968f44835b285422285771dc5069e0cb87e31f261f9a0d2cbb9196632ba00dc5570ce2006c0d2830b05361e420d2c19705b21e1c16d82e10f0a1dfc0d381a3059e0594641401b8aae006c011867109f2065c16c858903031b642d789fa80370d1c0ca8557018206040cb81a3034a006c2c5835b0b3a1ef43eb8335017606b435586b10eae386c4508bd50566034c79587c68b3b162c19682db0f7602ec76881ad85b2004c2c4817b024e06b22c5c7f105b61f8200dc013004203240c082d90ce2068c00d81a7059e0b440af8165035a320c2c5861b0c8616bc0778a0a8b170b640d181a116be1eaa0c0c19705b2068c00981a70ed60b6c1a68769059e04dc0af8181035a162a1a3c197032a155c338830b05360d1c2c5858909f20d8c409877517aa1f222c5c6b10df63cec3f345898fce0b6c3ed456d829e38222abc7d10aae0b6433881a30026069c14d81ad06160cac1a181270f7206440ca815f0f061d9c28a82cf01761f4c3e58df102f515ae2ef8d8a8aaf19c40cb87cd0aae1ee42c187ce835b19c436c85df08de18dc23581ad1f31155e0c881950f061d9c1a68ea91405155625a8f468a9b17fc2fc82051f09150e16d82bc8627159c189865b093a370c187856086270c2c6e140ed862603b205cc26701720982131c26704c60c82065c017001a032a2a0c1311b1514e61a68e3b1ca914de21f83b5087514d6113856c8a6717fc2ce8f9082a7116c0a9848a8a53184430580868a3b03cc5c14517896a195228ac4af09861b642ef8d8b1d7e3b3402785148a2312c432c80f70cb5142e15982af1995141e62f82b1188d026604c8093004d1396272805b03e238846268eea802b02a4023801489fb17ac6c540f78a4a370c2ac80f689f3180c51144e780e6371a26fc5590a4e021a26ec5c500fa17b2264c54f0c590f0e14d8f85061a0c2c1e186570b2a08120bfc60302fd12a633d85510b79049625788a4824312bc22981248157156c0558412802b005409044a5802a2f4a24fc0151ed9108600a8e9482a300540a843c1802a3d42190c0151bdd0c6e00a8c4481a3005406841b5802a06d2189c0150c190b2e00a87348173005405c429f802a1f0214ec0150ad50a1600a8a9a849300545534247802a181a105c0151ba9081600a8f0c8403005478b40bd802a02f20d7c01517b504a600a85d88213005432440f7802a19fa043c01509b9009e00a802680cf20c42698412807f12d43008654806701b468a402f808a0eaa015c02b007e021c542800703ea2972015c02f055a005454a802b006600bc0d1803f0a62021c003863f095218f424f84a500ce29842868109025206bc29684dd0e56137c2648c6d0e6e1fac70a80f7147a05844e541af802a12942548007093e298408481a30c7e18f431d848711de26a4319850117b6137453381d10b1a24f2094c02f152a019c25284a9000e127c5308109010e00fc01580330a620c4c19081290bde121c4af8cc50c6504a60178067000e021c0158033034618fc1898639064229ac296872b053e258a084c00708e211cc23a8a6b084228f2033c015010e00fc017802b0066068c003863f0c7a0c4c24f863b0642129427380670a02389426e829d0a0e14b429c84870e721afc08488d912ca257c0d781d5007225342fa8a3882130054043802f006618f431f81a30056019c28084dd0c723894252849f0a5a121c54a8109025211cc4d34129956a0a0c516410984162b0a033c087007e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fda0d6c287129d03660f784fe81ab2d5407d8b9e816f036406a841480a7057c0b280530359015602a80b70ac629fa30ac92300ea053c30a406980d201b4766476d8c1e021a2c4c4590c1e16220e0c4cd03811dae6618cf08ed3100c20480451f191d9e64a876703ea079c67147679a7a07ac66844879cf2121a3b2c49d08590a366ed828c8ec73d042b7476187da0f845b045178842145a3aec0dd01be22323aac57b0c4e16dc29f80868aab16f42dd853f0539145e30086650c5a153c28b415988a6056228bc453096a18042aa86650eaa145a3adc48b0eab121c0a68e2c8d133ca430286888ea719bc2c1475190623dc40b9474f8bd6154419245ed8bda18b20bbc1771b251d360b3863484f716cc663415b84f63bf20aac15b02aa009a2c0ce07055a15b22b7c5810ade021a385c14509490a3e003828e8de702cc11a84110e611bae1a78359125d1b061b486c08d7f1164245461f8c3e12321c6c6bf07191a2622984210e620e9423341ad829a06b233ac5791b4908fe10f823e8a3b16646d341ad8286009a0c1c7410cee012e3a086eb030619d42bb84450afa3e4c0d68f97009619b41d741838e9a147409487410dd603044c68183123a1c2c45a451d82521d0437580c10d1203342e8874d0de614723a6c1910dd71d044d98f9313711af633783430af20a5c2bf85d30d790e66715839903423e2c375474b8c4e021a342c2cb1f2108be36a832d0696087411786848e93047c09e800b8d4a002a32bca410b320dac2a8866515be195c2fc829c8e8714b430b41cf839e02447a447419382065c4ca81290e823d3c45e474183222702379c0dd0f6d1a2605d891c8ca319ec68245f18aa218ba0c1c34f069a22fa005c183001510560c186888713060c20a426388921b22063c36902ea15ec19f821f0be239845578389018e0a1472b82628207040c450452b880614ac5e14441898235621adc26f1d9504a643681290e810ad6142826682530ad44298331069a0d6c43783430252194422088391b3e0de2328c2b51c3d0d6e15a8853106604a40be835b107217440cc435b869a363434142b590de04a4084886c825321c409484ef107106ee1ad86b10eae0ad4378404d83763ad402641298e862104438835b066a21b43a4885306f21bec434886f06b61d5c32885870cea218c2bb8edd0a6a11142da830b061e04a429186f28e93065c436474390da21bc1a086751dba218a3a0c1911045196e22c80868583199416044b98cca12e2309c1b11dd917a625a830b0622196c78886128abb12d422986390c86370c2f4830b0622184c2ae865a8c6319bc31886350b76174c29f8204825304a432147398c06224c24d873719c216542c882051e4e021a39bc279057d1cd627685710ace1cc630285fb010d054611281508307060c402880d1f262062397c3311cb50c4e2c883128e57153c31a83c10cd919fe1ce867e8e53165401f471185fa1252363c3ff1ac9060e0cb81830fd2060c3f281831f261fba35dc20b004e0e9c2344183832a060a21cc5bb084f174c14243878096363a0c1c711087219ec35d84450b3a127425981830aee3e4c2be84270359060e3bd8439070e1ff41a6843f03050e1e21c83870f121e5421f8d631af23b0c75286c68d771dc421c87f503221e3c21f86ba8e2312bc0c8867b0b3a1dc43c784c3087a1aea213cf7b084d1a3e34787228e1b0eec6e384cb001a0eb2384c3ad1d7d144633583bb1d861442381c6750986126c2ef8f851f363abc23546c79afa11dc63b418383061e6235dc34d03051a1e1d583a9001a398a0c1c0dd030514462ca84da88970c64188851088830dac2884439832a112421c81910f321e3c33a84c30b06126c24e84af0d0e1e4a21cc4490d8e10e422080230e05110636386bb004610f4220844b0e1203743b84709869a060e1c388a703051aee1a686bb08721b1c4038675142a15dc24e8b0510291aee21c8387087a112c3be80dd114e2baa21cc6c70cea0e1c35d843d0882112c21c87708d771b1c38485830d7603e426184af093a126c1ad81970d0e1f143f4870b9b1a2baa343c39d17b21a1c0b58f8b1e151c2636388030bbe198c6d646bb832a1b1c261849d0ee215dc58287768873037421c87230d762282381c1970fe5185630a848c86db1bec1b646f7813a05ca375c40f04151b26258866709851b1e0ca81970ef63d3c3f746c18642062a35fc6bf1ab60f346b946bf87ca0f646a746bd843e0a1474f8e6e8cff153c221840a883f107c59e45f796ba07b466645c18cce136a075c5c10bed004e00980ea89db004c27643c380260f0a309c0130c251536009854c802b004c00a40ed802603b204cc0130131137e00984de8a53004c29440f7802603da288c0130a2101c6009807080ff004c03f45c78026171a24fc013093d1086009842082a3004c0a843c180260f02190c0130641034600980d0836b004c0da42cb80260b2a14ec01305390a1600982848493004c12442478026091a105c0130415081600982048403004c10040bd802602f2094c013025104260098108810f004c04340278026009a2e6c0611bd90a9618686410b99004e009866f054906861cc84a317b1055e2c681568027068400944ab807219fa0d3c4af1ba1004e0d387b300261ec2119c4ab046632340f88cba8d5712bc2ce416382c6) (q (ReplayFast.packedGroup 6 0x27044e189b511821cd41788175097600d20bac20312da240c18482111ec2249a01ac4471dda001c0a08f6b03a609d401a820108aa05d239ac96d1e7a068c4c046e18bbe3ac436c43878aee3cb46f183871dc517c60b8863688731b847b94341868210e439a85f107be355a39ac3eb1ef91c0e4888f5d12ad1be66dc86f88dd71bec27446db958a021a1a3c96d13020d1c2ff429f92720a7c45546d785fe154432d8ef91bb61e2235dc66502a1196e17f8786851b153c0bf828c81130f1404441d38122074c7a44619843a1862327cdd107010e9e2e783a681270e7433f854f0886024c5e78c3d0805180e0a38e368bf33d640cc4599904a037c44a446f81ba11ba2c8c64f1d7a25d21e0c2fb0aa218dc31a8ddb0bc60f0412445338502316c3cf41e38c6e18d477c86db0dae078c0cd8172896f0bc4123863488df038c41d4383884a298a1b5c33b0705054617f8551073e05441b5880b0b3214cc74f81cf0bf208046e8846f08a2028425b439f8c0218d21b3c03f0b221ca425a854f0a8e196c35d42798c5a3ad41c9417f8996110c1cf40ed9cce164407682f10c060d9c777817f036a151c13c45ff865a36fa2a2cce519b20f945a5446988d211ac2ea8544854b126c152446f9dde1d8423782270aa217fa1d0c3a117851b061878c568cdb111c2bd8d0506110cce2bb866f0cd9029e6d6809d06661c4c3c04083814e020a35dc6010eb600fa344cf930e051a1619687768cab15cc32a421186121baa076c4d301d9048e091821089eb0d0c7a144b78ed60862199c54f0e6909de19981ab04ed0a2e7058b4284ef0b741454141828209da237c5990ec219943cb84f50d09034606886650cbd0e9e235846f08ae0e9c360412f82be04bc09686c082eb12b420786ba829305240ba8453096e1a242b4840d0e8d1e6e210863686f72a1c1bd80208f33136472f8db3019d0bb604d8f1a82970bd413881cd05da052c7af802701ca089450847978b3219942dd4781889a1e023cac3610331166e138859a8f2702ec443479192fe2a1c4df40bf844a039420780bf01651e1670589b70a5a12322a2c2850f0907460e88545042d1e3e6bc8c7708ea358a1e9c3d31ac91e365bd8b3708f22daa27fc4ff1a391dc6697877116b91e2e5ae8f331a5d1e263a186348c2f089453144cf899e132c30b40959ce6021a047c095011d1e1e2a886368f0b16ec2de853f04011e0e6c383768f03153c04e84090c6a1dee1de81728eeb02a401345cb8a8e18b213ec66504f90c9e33282710c060d9c0da427d85ee1ca4425803f0b221dd20dcc1b9064d08462e5827c808708440218f68873f15241cf46558886345a2fec5fd1db50c2622380c50af6195418447618cca16642de4735889a102a375c4471edd1b9677a8ea70b6d190e17881728b370d8c60f434188720d0226cc011001a057221cc4390ec217c221cc3db07ce0fa45b2442f96ee2d041ea8b6886832d8c5ba42d1809e0eb214dc4fb09b21612149c525010d080e101866f0525080e101859b040619bc1a0829b135d0a7e27789988407080c14f8f9312490a7e48f8203840625a421c8315125a25bc0ab877a8407063410184ed0bde3e4c33782d10e6a064c4c788b71366150c4bd4203831a0ccc33781930f0626bc2bb84470872190c2e7829f0dd6341474e820312e624e4474826f043a06ac3724203928e080c4be429f935e19bc2bb8439088e1e0c0c9829f13260bc44a384470f023d842174783935e26f418ac66f0aee190c2e98edd061615f418982cb17c2021a15fc2690e520c5418582bf1b851e065298cc88eff0394787427784ee04b476942bf8ace15c41028731057d10e63378577088e15f421c8642885f055c440427580fe10bc21583a7081e009a117c6ad045e05ea05cc315063a09d405c477d8136154478e43278cde0c9a3bdc18d11351de604d8f488bc31784341477785b60a2a047c08f004d020e1c480828da7114c3bb468b9e4225ba2ffc599101617fc62b426d84da273a32bc5470aea16fa1bbc34b06ed139e27383ba849f17d42a141bb9daa093c0dd420386960b6c13782031dfd18be2608d3c8be3354c6ba83e316ed139e2738527055a09922e0c6671e05165630085c081db132c2ca80ec8bc3361c77f42ef86762d1a14fc55105de16f42df86a10ae2091c31785d3053e3be2193c3410bc227dc17482710ae2159c36982470be10b4616886d884db1ae43af8aaa82a319942cc86571cce3a62009c2ef039a1a2c0098a1102a209b2168c4ed0ae2159c12341b58c6a0b4c16885510a7e077a038c1b5064e01c23bbcf130ab91ce62a3831a857f116415f472f826e3aaa073c0e501ce009a24ac2ef039a027c6e2407185d201c2175c60905d612521a9c575178d0a661a9872e851f0a6414746c787e61b1a39bc67b1b59145633885148ceb0d0c33a46bd83721af2394c6650e5119862fe87368c8b198439c432f93e61912037c06f1bf9015607c805484a70cbc12944dd8a021372155c32f05550c1e1a6830680e30cfc03845178cca00fc39485910a2d1cd639a8f848eeb2adc2f28086882310447c34773866a25623b5ca53080d13961f284e484f709ec3b5427984f2021a2fbc5f719f501d62f580748ee307dc651476f986a07bc60d4469874a11a227fcbf101fe2d6220ac1dd1dae148c2db428781ba) (ReplayFast.packedGroup 6 0x6f44c185d3137a03441428535010e14fc2da843d088623f407c80a706e61c04368869d0df61b9c4be89a10102041408380d30dda09ac02581c50a5a17d40fd8d31057608b4137890a81a33a7447e894712fa071c20a83930c5232f204dcf931eb2264a048c093011e026c04880da814f3d5419a8956812303e417f85510cde034409584431e5a173c7ac8753082e0c2c1c58091001a025c0978215014e1722097c00d05021bb46e381a914a6022c310409185fe154433780d11e5a174c3a98417061e15f41c585771e0e04bc739808701220854053c52d0c69024620b830f0aee19bc1c582ff0aa21d4c0688f2d01f2029c0958f07025e39cc2be8443075e10f47ac831506960cac185807b0122059431a85ef0e62012c09b80b5020e1a6c34e87570e02251c0a4848f133105261b9864d0d1504de21687650ca504be77c86af043104ae337841706160c542be87530aee16ec31a8de10dda14cc39840db811e03e404985f9013503462bb866f0aa215f479685d3049102fe07c81688137026c04940a785fe15444fd409b85fe19bc2a889fb135d024e04780930136063c04d833912da0bfc4c089971e7a0cb4053894900421bec3ab86e7136a26ec0a480d113823aec4e185f5049a2aaa053c33901f2265c4c0809b12da1aec4e189b5137605241bd89c0813703e446081990aa20bfc33e809b1292029c1b08635138617bc1bf40a781360ce433e855105fe26ec36985e30c6a376c0f189b505de0c0c3aa409b8cfa0ce417f80f902a213e436b89bb0cfa0f044da40939302023c481833912da0b74049809b0cfa0bf41af836b1d42249a04dc9810136230419c896d05ba0d1c4cb409b867225b416e826f14020da44e18355031e265c196801d0df61bf43ab86e70de21b8c4dd821b136a05244e085f515561c1c7b98587026e07146d4826b124e062413b812f074d024e0478903129206fc049809b031e230204dc903129206fc04982fd13020ce44b682dd01b62fa2049c98106a20ce44b682dd04de265c196801d06b626ec37d86e7057204dc04983471181024e2f78f29138217d425c89c2811f023c1cc8873130219944e1809b1dda024c0d9818d11820c1449a81cf138204ac01380bf1369024e1cc887301363bb40d4855105fe023c33289c307a6265c4c08f3d12da265c04981ff1eea17bc37e86330dc6173c342409b8732023c33283d310e6265c4c0890305be270c04d8949138626044cb8349066206341ba88c10df606ec382409b932e260448182df031a2304198829903fe0c1c2ab89c10bde1cba047c39907a621cc4c083eb0556026c0c6890305ee265c16f855d136a270405f844702561cac678808f19e626ac1f48b5081370aac17a809b039e1de477681d1036610bc22680a70e56193a217c55113560ab432d808b0bce363a155c997031a0aac46043059292184c0ab8926855726044a4830512061a0c07186b90556184c493430586620c121f5c39907a621cc1f589c1130225b44cb8f3d085e10e423489b484c3087c08881170c160844130446d8cae0a142aa446982ea111c0b689bb08a611a221cc26f05fe1de477685510cb607140d486350b9e17bc21c8684885f265c79e8949085e249c0c685e1118110be33689b487d70e641e9899710e611c401a43d38732064c4394399840621941018f9310d505a63b4891e813b02747198168860b1e0c341422f865a08ba0b1c163060908be05d822e835710bc1f583d30e8e2daa061ccf7193607d46964093831a2302009c0f9033203e4099896d132e051c500801305e2270c481834f05c213a437e89bb0daa056402589b50126249c23680bb0356030c5cb863d0ac63e2c1cc8dc68127024c6288cf309ce3d323b4c0bb10c9149605d88568993153c22485270a4a1da426447098e123afc0278d8a86b30d646148c3107c230ba1acc359186a0f24616435987aa0d623b5cbb7175a0f2c5d942099a4a08246884359879630aa1a5c34b12720d644cc434b869e0d2c4a547618a7e151c15e462192c2261431089768eb72e945c48ba3093e2e7237fc98f128a37ec4bd437789060eac022817286b70cb41bb86ff06b50c26257830883e307c466e81e9196107c60fb81f119091d1e1f583d116f10fae21783d307ce0f3c5b643d387d60fa41e9442f885e2d041f683d71abd1cd6239847518fd15ae66b81eb0d690d5e451893906ae22aa28ac51502be15aa0e4c1c91f3e2d620e4c1c907c60f5c67e471d9ea61c7468883ed1a251c761eb83d91a491be6493820310691b4e17e86368ce311142df4653881e3cc2247c71d0eae0d642c680df0a6e194c4c285ef091d17a619880bb045e25b22aec3310692396c46045299272071c4b944db87fe01141d7449f87c21be2225c4530c7212bc225855d0da612b42ad85e90a52127c26d8527114918fe31e863f0ce207ac63384751a711ba60fa81ef19151ad66748cb903ce3512338cccf08ea312231fcd3f03d6334a31ecca91876329a301c28506370c6c13344bb832a265a184c67109850af631e863f010d0a7e05d88cc84eb091c30142118616388a0e9c035031a0a7a01ac195040600d44e0818d1182074c1a68665040625b479e8981057a09bc09c89cf0bde1ad440586e9057207143bc81be83a715344dd40ed8cca03b201ac195040626ec0ca8203031a))) (q (ReplayFast.packedGroup 6 0x65401182fd0096064400d866f0032042417f80bf02f2030427686e1009a11543a18392803319bc02a804900460bf417f819502f2030406680d102e2006c00c84ed1d861c7200cc639012a0d0404584bd07761354269801881a30c441618dc2812b0ea459e812a804705e402a80490cde06540c8802302a2154404a80d10b5e03dc20a80f3097e250a04ac179012a01540248195018203340a88547032e006c0c88c6100460c24344804b075218c42f78181037606a20c0cba117460f6c5ce417980360154024866f1f2611141c38a14812b0154024801b032e054404a8195018203340b481790d12266a0bcc01b0a7e015402483bb032a012c2d786930c362e8c5cf84731751025602a8049003619bc0848c6102a215440608ea7032a064425783090b3a16bc0bc80f702d21054306809482a301540248197003619bc0ca81910182318401189fb1bb618dc31a85dd031611141d481b5030212140b2808b02a2012c39885670b6d0546238874309b23c1c0a841818cde015402486350c6e17740da801b13f6062c22283a9097a03040bc843d0bde376c0cb8195032231840dc804b1d861d0c0c0817300f60124060899b06b2066c0d9876b037705244b388490a8621420d9c1b3027225e20cdc1a91042041c34e87011152227c0108898830305ac0cd808b042a06020dcc01b00aa01243378c6100461cc430285671b860c3c2b084a3091238cc3a841b586260b2a0d9c1b318d60f2463841b38aca0f5463441a98f2620820c5c66f004616f20c0c105017e18fc16e82df12a9054610a8b39017d006e02a80490046006a0a4c0bb123504de09b814907da0f8c616414996660f845964137986a2cc41f28c2a8033371c00b801908bd03de02a80230cde16bc29f85511b860c2c36040d18cde060205fc10511ce23cc46c824f10f9025621b88ad1196055c468405580aa159c2b8866f096e025402a866f0b5e14fc1028f990cc1025679a8203033206e402a8579040615dc17885670ae20d940a382750cd208140ea8ef5017d015633781b900463cd42dd85b70a9e154402a8ea701a2025410180be812b14fc2a380230cde3cb476e85d3061e0252068c0230cde16dc29f85470b761a4c6e185d30c52186c186830b061e021c16981b504ce10446ff40bf819a02fc04740558cde03042c18136804719bc0118203009219140dc80550a7e154479a80f701a21af427a855f0b3d03de02a8023009219bc7968edd0c52054430d830d061606d2068c08f1d4e033405fc0bf12d22e54178870317360b8447a405580460124337818b0ae2159c25b4023832a06a42b385770ae2034402a866f061203042c381b30d1237ac1d480f70046054426184b301e60522011c1ab098612cc01183090cf218b40258247020a269413688ac81ef06a4068866f01ee19042f840f781a219bc07b8eac836706a42bb81b30376177c2e984c9040906ee0b88736836706a42b880d100aa19bc1848409081630f426f800d0ba6376c3318f76835303440c5c0550cde16fa068c0550cde130c25983090182153c2a885a10d1237ac3498dc3070e18a40a8861b061a0c2c14881b51dae0654079814902ca03420a4c0cd0392282c42b40d18a0e25e202ac5a500aa0124222844f018211247d481690cde370c188830b0db205242ee83a902a227dc2d480d11bd60ab42938ac11c5a189425782bf0b3e003403b8f1103163c1c23d821304f223e446988cd02ae21fa02ac1490bba05442d2866f0db216a402a8445089e03042248fa9075205a4068874f1bd505a6292891481a30344115820880ab191479a814902a2169433786d90b52161c10180550ea60ccc178808f0c6a17bc3048ec302d206a406f89468353023c02583b50a6e2fb438f8723124a03cc36f894704a6264a0b4c93f122e26b406f861880ab080c0a485dd08a20f142d2808f00aa3cd433789f70b520bc419284b70c6a157c0d483a302d106a6337863909ea0d0c05082c71e9105a6025808f017e03345d28ba717362e2c5d184e1039611d45cc8d0f173d05262d2866f0d2601241788dad029105462ee8426829319bc7968693026f080c228412f8b1619ac4ce810998c210740828191032a04bc2e8892b111e042449b831f0096112c49d412f82120c541e1898b062a31844ad81950322042420e8105025e207c42c831f0a2a012a097c41d020a0b6c2ff86fd032a0644084822f025e0c7c15f804a825f22bc76f8884820b04140978971032e25da097c845025e3d3c44e412f832225da095c5dd0d2504160ca897681b70eb47d383aa81a730540f7873e81a30ecc10483c907aa340a053c0350331026e19e835c812319f404840938266023a048c33b06ba0122047c86b10ca3e4c439407380e630f2024c093011e024404d8133014e012433b84f5062e0daa02fc3350662255a024c091013623d4048808f0126026c09980f9014e15e402482430cea3a4437f85790686091411182431c8e19d407c866f0afe0a5c7328281098e18a42e98a0b0b6e021c2288527080d012674e85790686032c024805f0482076c1108f2f168619bc14b8629060101261a180490cde3992053c13301f223d44b480cd017e247c1c78c0d1d4e29d4590409b811e024c048809b1eb2222a04dc5771eb204cc74e809b1f2619bc3a984170afa0c54796830b061e) (q (ReplayFast.packedGroup 6 0x4240558dcb004e0ec4059855b010e374420985890c1e02c42ed8235026a070a059c0b30959009e6e880b9010e10340bb802704520e0c20840b98b12183c2e28235081e0552057c52f0172007c0478109055a0fbc26180ab015d02e600f808f055a0fbc00485590ca102ce2298dd0815f19ac2cf40ab8152007c0038051055a0fbc004852f0066073405780e701561564059808f0212168c26140b38a0a01441d8818d02361f7c11d82ed0262161427e8798815714140288007055a0fbc00f80a9015e039c1d8800903fa14bc01980b302361f7c11d80b901560fbc2978033023606341d881cd0f323c6a055c3ef023627cc05580cf0efe0c2c0668c5d00fa0a82066c4811e3502ce0038051055a0fbc00f80a9015e039c059823b019902ce00f8051000e0ab41f780a9015e039c297807901d2374411280b30ab6128c0288505076203c40af86f281e3108423540e9803e023c084850500a2001c4f982ad07de02a405780e7076201e401384571e1212b2073c52f006601e421284190236185c04780f1004d02be073850500a20cbc15680a9015e097412c852f00f203a415a8ab71ba103a612e825900120734054801f000e01444f980790a0a070c11b8329024603a404780bd1e820ad2074c9f30212065420d8ca50959039e1568009003e02a41f7852f0066046c328808e815f0fbc2dc40a980a20ab41f7832f01d2097c2dc852f1bf202a4744800901d2095c12d801f000e01444f981fd0a0a14bc01980e7020a126c057812b038608e43b1412b84e60a3c77e41058832001c25684590ade294c147817281e33744084817681d303c40548e8901d215ec7448a530a5e2adc10040f18a5e37e2074c505055a02a474480e907de14bc6fc8dcb0a5e01e474d8ee11dc610ac245840d0ed903a66e5852f00f21972073c47d09021f72054c0a908c6001c028801f01d204b4057c9f300f2009c07380af011e042425640e980f2001c02889f30152119400481fd065e37a429780791ba202bc23f8632815300240fe852f006605cc003805113e614bc03c81850152041407840a9801207f402882ad0a5e01e40548dcb01ce050c6e840a98dee053c6fc401f800e01444f982ad07de00240fe85050a5e00cc03c80f90152282c00f83b101d204ac6e58141004e02bc0978051003e14141d8852f00660ab41f780a9020a282a09ac2390d0104be256818901e504ae4f9852f00f204140978173025a082c19080af18ba0424095412f82be0614078412b81220662078c46b1d1603c2082c4531bf103a600f850500a20ec400389f30a5e00cc15683ef001202a450580f900f2294c78d8133030a042407480f19a4201f2074c5411bf102b612d82c91b95007e003850500a227cc2978033055a0fbc0548a0b01f201e400f8a530266042405684ad1ba210342078d21010e009c0788187030a056c12b828e815b001c15683ef0a5e00cc054801f14a604cc0848a0b094602b40bb8df8815b007c52980510a5e00cc15683ef0152282c00481fd00f2009c0568187030a03a46e88dcb08f639c2056c05113e614bc01982ad07de02a45058079004e02b400f8a53001207f407c8105051e096c0794105941605cc23e8df8803f001c02889f3055a0e74282852f00660fbc00481fd0152282c0d8812b003e02bc09a81050af63b82082c52f020a12b42408172825714bc01983ef141603e403c8027020a03bc078815304be189c398410587de37e450540a981f201444f9852f00f2141400381050152009c0958c41025e106c2308dd0825f116c22e80730e9504ae07c8c00820b0024028852f00660ab41f784ff065e04ac1e281e500f20412095cbf316b603fc68f41098a5e01e40d341058a761cec44b8e7d092d03de1a0840b003503461018092818f080c49340c1876a006a04dc5531c81025600d838d0b1e1dc2045c5e50bae180a026c4090356006a00ec08b0037007400d8019130d008e2bd84451f2d007633e81971356026c024401b803604bc04a401b8036008c35886fb0032034445880c712320d3c50182d9003a055c4a0401d803200744788551012a19ec4ce84450ce212a42b98ddb0509008e00c80d111620304026401d803202547d080c10032217406389191b3a0d3c75e81570d62250437d8a0309d2007416c802312c5031e00c80f7018e22c41988539128204244b180c1012a0dc40388105126a012c257859d1339031e00c899d021200644b180c70662058c4a041098032042406888b08213006407b832d069e14e44a0821f021204141b1864b17ea1bac47841098032030404a8371063e008402586fb059e268a07bc0c100322172068c191012903060ca8095803226aa02ac0190bd90136779885c804704142cd836c803726b40c8801b131226b445981950662365442f401b832e26b200cc66f00aa012401180190a7e188c31486930c8e16bc10282a5098500660118179003601540248195018205c40b680cd003211c428a8095009a04dc04582ad017e052443040bf817e03445d783e31651034624f83ed164902fe5938bb7175a13942a2404d80aa012400d81790032145404a8471032a0304066802302da05a43ad401980aa01240ca817901820334011816702da0bf400d8191009600640828169009a0254456813917262e345c88565170d013602a804918c2) (ReplayFast.packedGroup 6 0x5464782b3026a006c64a8c911cfe39b45ca8bcb01f60ab4640820f05aa07b4472844f1051005601b8b3b192e00540748c99026a06aa00ac16d182600dc59d802d00e6324c64b801507e2056c6484015806e2cec0b68c13005a01cc64980051872016464c80151c7a014c0698088802b00dc59d816d182600b40398c93000a30e402c8c9702a61c9439686a30d32135c00a808880a707940da4015855207941454005806e2cec08a8c97006e2cec0868c910036017464c83f5192a01dc0188005172a040400a81490109005625081b103ca00dc59d80571796017464c852100b632045f58a5b00ee134412b86810656043464b8c9100360fd464a8005172a040400a80e500a6343a00ac18500ee00546908428802b023c41081971b12213a002c1b103ca325c01b8b3b021a324400d805d19320fd464a8031036605443938dc10d3e29e40aa8c9f09d6326c037852100ee00dc59d8031192e006c2508a5b010a001402b805b17963204056801517d61344609810b058a095c706808f065209fc0cb8641047a0d120d9cc97006e2cec0868c910396006a0d8cc97006e2cec0868c9100ee006c02e8c9907ea32540d88b951e1611c40a9872d0d320004037c0ff00dd06c600d81010002052634a889702a611c4785410d80ba326401b8b3b192e043401b8b3b00ba32641f881158366324a086c12f1cf2324a02ec0371676325c298805d03ca2d0c0fc8883191e328470982951925017608a873d021a017208ac0371676325c0a480e8821b00dc59d802d0371017638c8697006e2cec64b80e9021a32040a9808908e2343c02e8c92821b00dc59d8c9701d2016c04440d38d2e1cf40a44073806e06cc59d403781a600dc1f98c9307fe32642868073192e045461c81530e4a1fac086411581a600dc1f98c9307fe3264286807302c2325464b81c3152504360398161192a034c0a78433086201945e58c9d1902097c0864037992201cc0698c97006e2e5408a8c930362070c0b08c95192e2a4c61c843300df01bc5e541b181a6058464881150806324c64a851b1902081c0d884331795045606983f91932325c0b58565182500de6488c9701a601cc01b811502a5056e0a881159b6e056a039c16108e214f464a80d3192e06ec64983f907e601cc64c8c91193a1594284811518262e5400a8c390a5638f20ddce4f192d05860698c9708020fdc1fe8c99192632442b28c13038e325c069840119320ff464883f7192614342b28c1302c230e40a980630375071e64b847502c230e2069cc9701a6324c0968c99024606ae0d58c9481a738cc0e48c95192e14842978c99190205040b28c9118721e8c64d84e101a6071a0e4cc97013a039c648870f1931071e0b88c8e836b1c845a141b3992e04bc64b81b5038e07940d984751872220c64081ed0391071e64b81c702be017464b8c13005a02240e5c695112e05420e4c167191d071e61c8475036506e60af8c12836706cc648805d00f6325c0dc83fb037e32620dccca30766325c02681b903871c5c44b8152837f14340dec153037739140a741b9829e144c2d38c9c836b325c14a8ca083670ecc03d8391080e06ac20241b18a26146c64e8bc1190106ae2d98ca283532c8c0fa8b28834f18dc31a81810b79066e00c88ba831708446e9418982da197a0c3c019019d060e2c98597050a10842e541818b860a4a0bccbb1176a11d45c741779a06344c0828d2482d334040968cfc82c733040828cbe82b70f141ca4155878a0e5a0a9c3c5092105461e28498829f0f141db4149878a14ea00dc3e30035050e1f2801a82830f8400d40818102006a09fc43f003504e61ef801a826f0f7400d413587d2006a098c3d9003504be1eb801a825b0f5400d412b87a2006a091c3cf0035046e1e6801a82130f2c00d41058792006a078c3c7003503a61f6801a81cf0f9c00d40339de6164200fc033003d034e28780d281a30fb424c40cf89762152066c4f709b5031e63080d0818b0af425240bf857a171a05ec4f705a102e602586730e8102c600d81c905221c7202ac46f0b3100fe01f85950cce12d426185a9007e199c300863502ce02c400d827d0a2e00fc30086670c6a05b431684b50986176418c8317061617042ca841d08e218ec15f807f091a08d426e80551eb6372c3128e2d0d56113c7a48503026e032c7378b43017e02ce14f882c8163098c01f409d87b6006a01fc2c10f2a1474058851704fa180439486650cda02cc1b3803f04d20e7c316830b062e027473785750b4a2cac07b40b1816202ce17f86651e0902c6101894904fa080c059890d0bd6185406380b912a623840e380b0817308741b0818d0bd60d5c13e8e9d06ea1bec1018ebb130102ce1b085eb0c2a23a429480b18cca3332057cddd08a6121a055c18300963bec3a040a985e20bfc0f0407f8bf61afa028c13f08ea11cc62f40338e6a31e423c8d80804f315409f84771a31007e6388d6508ee35c2004c5370035001e028850500f214bc156803307de02a40558dcb003e046c00383b10012050405e40098156372c529850500a2001c1d8852f003e002403c865d05d9001e003805113e60ab41f780a90a5e00cc00f811b00f20cbc062807f084a294c2dc802708b63742013c41b0dba2aca00fc52f0a0a014419789f3000e0ab41f7801f015e16e403c80a9011e)))) (q (q (ReplayFast.packedGroup 6 0x23c0a589131375010e00983991386012400488c100e213bc4a44013815a19f405c8091026603e4054801301ba01dc039855105f61aec09f86a10b7a16fc5f7859709e2010a03bc0a901ba02b400980b5012204cc07c8083027e2fbc7b18da118b62d5c03b80810176233a05ac18f015902a602482a9016a02a205cc0190172012415480a8817302b433e817d01f203cc14340b59e6a02b2048c0910159009603c8024815b03e40cc800980120122054c8c100122602053c45b0495027e2298201053a3c4c6eb82bd0ab611fa04ac5490b5a169c20880be800f001c10c40938b0201e4703856d05d617ac33d80a1001236f4003809f033102366958d0d00362d72045c0fb0dd21ad2042c0e90036356a02bc05716f900160028d2a80f734e40668d3480eb0064433405f8cf6154422280518d42069a009c021002610f404780851eb202444e1892701ba02ec0814021804201362e880ec80430144009803f009601e4060802101ba03b4288817d01e62fb2010c0ed096219ac0268587098a004c2228051109e20dc42386830d621bec010883d018e219a026c43d00f2004c0768445106e013434186b70d1a10ec060803f025101460cb80ec809b038c41b4013889e03b4101801301f2017c026805080bf113c02440519386249c4a4808d02ae2302026c44f04061df4481844f00f2111c009805f0b020bc4273891f0116013403a80510b620224017858f1d1a030c00081f3045a06a2028cd0d005e014203ac0790b6601ea026c08b089e01e4223819300be160417884e706c60e444c982e1012616cc026807512d1024e03c858109ce0e44044408b889e01e4223801300be160417884e7123e024c0458cfb19de16cc0848cf48127107c2c78e8d1545022e1788cec80f70a4468640758a7e16a4009810f14da099c0458df680bf046402f80750b56165c2c982f10f3501d602f811106c61dfc132826703ae0764113820b0c8602a421082cd0c65017e08883630b52099413381d90bfa1ce2029c33f064609142db831d0a7e0312009c44f01da004a028c095055a1e2a009c44f0026111c21e81170232063402f8053015a014403a82f70bed01d617b827a80a30cfc03c82ad00ea0b9c1388051003a09c419185af0a461d8410881df0cd21c2a03ac35300f2076c75c800d075a0072029c11700f60464088844700f20984156805280bf113c048805f04c2074c2b6804880bf01ec08c8111022e113c0488013088e01e4156805300ea074a029c0790316014c2d7805e80f7063408c8117089e004c2d285ab0b5201ec19f83531cc209146ef8223015a06bc3c5407b80f2111c08b85a50486163c00980ff055a38b42938261001a07042cf40138232004c22380790aa23bb402fc58f0039004e08c8079055a3d22004c009031e029a004c18f031a004c0868101031a024c0ac805f011e02e400c834b00f602d44e18997129226d42bd8e2b0b1a037c347800880f70d2c0868101031a024c02f808f028e00644cb89b50af60de437e87010d5a1a740bd81270c86068403d813f020d0436086818d011e024c00c89c3124e265c4a4821d0bd20952086c18d0025042e1a7837d1d9d03160a280c4820300644dd4013811e006400940ff8b52046400e40ed81da012207dc56b195901462c78e26804f014401340f598420582075cd0d1a36041469540e5855e31f2068cced19de0414679409f813e0bca00bc2d118ba132c06880171061034e265854b0741034626683a5082500b60168d011a3a04e45ac40ad9102241427788d4814f029c2a68992814f00fc2f98eef014e0ba4193408d831a023a026cd0d1a36046c5ae403d809a130401e808d025e04c46c1408d96e635cc0748d6a811305dc0b4810902823442041c67d003201e42a780831f2a1c442de86a10caa0602042c07908a1020e03c854f0cfa0bf47ca85bf0d42069c32f829a80f311242218019136901de33e8baa80e702842a982f90432294c3888f95080e3c1c1de8f1880df0a7436d405d80ba01bc23b847917f901be42d8bc480bb300c60584751791016e73685a904c9016631b8d8b017a3afa02bcb8102822d9a029c23f0616374a023c04700a6301c0918bfe80a7039c0968bfa808f30145fe812b181100f65be8b81025a2dca018c14d1f39005600a8f8f08e200542908001106200340188f79008e2d4c01e84f309261c9c6e0839a808f1484418800d1ef20ab473c801b0c46314c65f8d0b03d20adc28c85cd0d961bd407586291a1100c6314816d1b1500b60168135013a2d4a016cb57003633fa00ac015025e18ac5ae40158c56346a002cb5d026a348a001c11f00b203ec0414001806e2cec0028c39002a323c016821900020aa41578c811c160452000c03716760054647802d193207e464b80e9000a30e402c800101121a4434a80f5112e30540a98c8108e211d46878c92800300dc59d8015191e00b464c8c9701d2001461c8059000600c4648804708ea324c1f78c9501a2016407481f90e4a1cb435186990dde04ec00082e505c603fc7b340478d52054a016c015191e00dc59d80051872016464b8e49194238f414a82b3192600b40a983f107ea1c943968c91192a03d435186990062023432c813d010a3204609811d020203fc03c8b951796011c3ba402d992e00dc59d80051872392465082951926) (q (ReplayFast.packedGroup 6 0x3b4032843502f1019607e80bb0ece2322031c045005e32dc1d685e302e2020431b40618c0e2cfa02bcb31166604b4597401b80ae018457f801b15a1018607481431599015e4f089dd0282275200bc70d011e005c06d800f001a20c403384cb075201f43844017802e120a021c04316e204b45bf4043825e03a46b8403d80ae02146c181431ab100d601a8d031a4a006c5ad403b8012386201cc13f00e900de04e80a68047020405c855100461274214800b8226281a004c03700c2002c004803b006e0594041808900d2038c066804502d616047428d8f0f0a321466f8c4b19ba30640fa84aa8017002401d803702ca020c044806901c60334022817102d601c42388043001601b47418e851b1e0a8c01c812d17ca322414181008073313c6728be3190e047c0ce803905061ccc0fa86c3104e02dc43c400b9836303c60e8063037e04b2004c03b006e0594041808900d2038c066817102d611c401e800919a630946328d371a7e1e1408f80630a1a0aa4061400982ca020c044803700d2002401e8099014a00ec06f84a701c60334246839102e205ac238806500f633546138c670c921e1408f806319560aa4700819d0072002a032c1650106022401b8069007605c403280d1199d01960b2803d02e211c46288063037d00f601d803702ca020c044806901c603340b885810f0a334c667812d19a900ee0b28083011200dc03480e3019a05c401d803d00de0194091812d018a351a032c03d007611c428d8065037901be01e851b00ca00ec23881bd007a00ec01b81650106022403480e3019a01140b8816b00e211c42c0812d1d063a146c782a300de3044621828303ce2372037c2a3038a0abc03781e7011606b460b406f855e1f0c414887b01ba2efa01ec03702ca020c044806901c60334022817102d601c4238803d00da16047418e851b1e0a8c0378095186232c46b781e70955025615781ef1a0e20a443d80dd177501be6388c3f18e607bc7d1406d80c200da01ec1650106022401b806901c601141c8817102d6308c631807b00c23a146c78ca71a7607ac255403b8106022401b806902ca05c40b5803b007a34da034c04500da0fcc051403d808a023c238803d014601a403680cd1b1e31bc6178d651b6235a201ec3f30d8e31bc06c8c2e807700dc022816502e20ecc07180cd007600f4030c3fd01e100f663c83b301c6363c0958c75007a18da01dc03702ca0ecc07180cd0a3601940e28045011205ac038808308e200ec1578061029e16047418e85012a1f0c03781e7196902563b783851779018615781c50e2e1c6c35286cf027a387408f876e807705c4679403782ca05c401b809501e200f403080e10076035c0848c7d055e142c69f40d7807605c40b280370086018407080e701ca0abc5278a4d01ae31ba072c03b02e2059401b804300c203840738abb1572035c69b403b81c20184078803d012a00dc0b2817102d611c41fb80090132029401d8c6f055e34da01dc19f00ca146c0a7871501ca3094632803b023e0e22070c0f1007a010c01b8ce680c303c401e8043006e339c078803d006e05940308c7c81af03cc23f4061833e03c401e8043012a00dc0b5808902e201c4041847100c203e42c08c37023e03d409e86a70d9a03ec6d080ff01ae038440e40ff97f2305460440fb809216a46d0826504a224c207cc061033e03c404a803702ca05c40b5847107ee10040048099014a03d46128c2f186a146c0a78de5182903d601d874881cf350415782b118f5010e0b280890f0a039c021858081cf059404480d19c0e1e12061cdc9029d025601b8d0080df07bc3e1403780de00dc04a80f1007a05c475b8634812b0efc01b406f806e010e1fb80f0806f00dc02180790805010e0b28009006e026406f84a709461234047851f08020254021403782ca037c22c84a3091a05ac0448171011e16043c280c30a3e187c02185af0b5200642a3861b0e6201bc2b08a6d02de00dc06880f502c6079c47140c3818600f404ec09d01ce03e204ec0fb024602746a640fb81f6354a061c08f0086030c07f81411ae5025e06180ff186635cc2b28d6a81130324050809702e205ac06d80f1007a154431a8eb7011104060cd80dd107d03ce25180f281ff04240828d828187353c061812d1ab503ee0828d5e81f3029c09681411a9103ce0478eb708450146040863709f60142003c007042d03c60478081008503b607680f11aee04b46b040f181ce04ac6b340ed9afe35b40918d7a814f029c6a88d4b0256355a053c0a71aba04246ba40a781e204dc6b24009814e002202fc05f0011038e7ce80088047008c00440318062002206fc24b001103263558008818f3e6400440c58c5e0022061c441001102fe36480088173167400440b58b160022056c20d001102a6064800881270494004409182420022047c4af0011020e0ca8008810319ec004407789660022039c197001101c60c880088093111400440438986002201ec4c1001100d601a8d0102862d6201ac0e902822d4a00ec4070039004e01e80088003000418081e703e62d12004c01301da0022009c01307a5002602482f10026023c0048399097600d402480431206004c0478581092a024c3a7404380260e6404784bb001207940ba89b48013004c1cc89c30092002446080430df2055c4a480130732) (ReplayFast.packedGroup 5 0x4c00280030092002c65b800f01060a44038800d01de163c0088a59017a00247c78551002e05742fe82f10002220c00a401782e6188c0134013800a000c024800b196e003c0418071001a03bc73f8a5900123e3c06080d517d9002e0018009000a3e3c2d980ea80070024040800b000618d476180128007002c040803d05e20bfc0058009000a020c00c8741010201242c7870d000618b400d83ad0996133c038804d00420774060801710fd006e316858f05fe0bdc006804f1bea030400b801d003603a46b48caf185e336c27182310771006e59f805700362dba00ecc31196235bc00dc28911b5005e0f8806080071c342c780830c3a38942808745075a01c40148f6309b2017400f81a5000604c4096878c8007067400f801716d630bc5d98c6f03ee000a00bc04301d211dc59a400b82e2020400280490c6e002c0228ed8801700140048e19010205ac04b400580120204002800b02e2005c01b82d70c69005e04080050106002c004875900460594039804b00721e3a002c081000900562a3853f0aa202040ef82c903060c6a004c03b011e020400c802b08a6002400b801508ce184400e801b0baa178c31a87310c0a3c4404f85b6802f03240478547015e186c384401580760204064802b002e163c0478015106218143a68ddc802f114c006804103120eb200ac02b0012005400c80c90076160404180e3012200c40b3801703c22ce4417402b819200ec015802f0522004c01d80c90d0e00ae004803b01020232000c00110590056040803b002a00240af802b1cf200b422980930c3611aa016c0c9007602c2015c1670c6a0ef400940178102154431a83bd003a163c10c4015801200540b980810076005c32d85511c4a00d200bc0c9005a005c015402d802a05cc0478081019200ec6ee80591c4a186c01e402b802a01cc0388173011e01fc064803f007616040418377006a151c01680b10b5214fc04086c51c160a9c0658f7100b600ac1b78052805736ec000887701662e0a00ac0c902da02a400b80710029005e01d80f1167a16bc01a401580760bfc17b808f00fe02040648083002e188c29f8547015a08d424682a71062021c2d480cb12522b143728014802f00ec04080c9007a00ac041816d002602a406d80171d1a3d8c4cf403b80f203c2005c073010201140b8800b019a363c31b400b82e2020c031803b0192012c05c804502ca0e94506805f1d06028c723806b004e05c402f816b0102031c23585d50172283404180c9009601dc00c80bf0bde186c023800b00aa231406e887480ab020400c808300aa11b43b9810a801705c403b8081030e1d7423682850016))) (q (ReplayFast.packedGroup 3 0x5fc05c80b5001601e42a78019000e001403985690af612dc19b80330d661ae4356875f036e1e42005c0710002002c2a78079001a01440b8867f0335003600c80710002002c05c849d00f22c1445d400b80e2006445c4007801201cc041804a800b020c00280010aa601e405080f700060bfc003400580ea001400080b5003201cc43a80cf066202042a782f70c6a17bc0854005800201c405a8019001201e40398005073a209443a80cf105e210c17081a3109a02042a780d3096e134c5e140058002006400480790102153c14681710702102c6878e47046620ba001c00100f2026a000c0050106002400185af0156) (q (ReplayFast.packedGroup 1 0x16004801900e62644004801911ee001c0028019000201e404080c7001600241a68aeb0d621bec27489b113fe25aa004c0010102009400080090102) (ReplayFast.packedGroup 0 0x10a9e020403c8009000a0284001865b05fe03dc31a87130ef5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21555 : (runProg 6 (evenMask 217) (s21555,get4 s21555 0) p21555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h46 h60 h64 h76 h80 h88 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s21555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4588,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,(R Z6074 u108 108),Z1019,Z1019⟩,⟨Z1863,Z7141,Z1863,Z1863⟩,(R u124 Z3031 124)⟩,⟨⟨Z160,(R Z5203 u48 48),Z160,Z160⟩,⟨Z1315,Z6436,Z1315,Z1315⟩,⟨Z2233,(R (R Z7489 u24 24) u88 88),Z2233,Z2233⟩,Z3319⟩,⟨⟨Z366,Z5407,Z366,Z366⟩,⟨(R u29 Z1468 29),(R Z6632 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2556 113),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3617⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z5700 u48 48) u62 62),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u80 Z1648 80),(R Z6873 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2779,(R Z7821 u108 108),Z2779,Z2779⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4775 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z6184,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1963,(R (R Z7235 u24 24) u88 88),Z1963,Z1963⟩,(R u124 Z3085 124)⟩,⟨⟨(R u76 Z187 76),Z5252,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1356,(R (R Z6480 u24 24) u88 88),Z1356,Z1356⟩,⟨(R u109 Z2321 109),(R (R Z7510 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3417⟩,⟨⟨(R u65 Z434 65),(R (R Z5479 u38 38) u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2604 113),(R (R Z7665 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5769 u42 42) u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,(R (R Z6974 u24 24) u88 88),Z1752,Z1752⟩,(R u120 Z2867 120),Z4270⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),(R (R Z6246 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2067,(R Z7313 u108 108),Z2067,Z2067⟩,Z3202⟩,⟨⟨Z285,(R (R Z5305 u48 48) u62 62),Z285,Z285⟩,⟨Z1395,Z6524,Z1395,Z1395⟩,⟨(R u80 Z2481 80),(R (R Z7569 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3493⟩,⟨⟨(R u76 Z541 76),(R Z5549 u62 62),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1533 93),Z6800,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u120 Z2661 120),(R Z7716 u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3811⟩,⟨⟨Z933,(R (R Z5855 u48 48) u62 62),Z933,Z933⟩,⟨Z1815,Z7054,Z1815,Z1815⟩,(R u49 Z2895 49),(R Z4334 u38 38)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4869 u38 38) u42 42),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),Z6366,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2170,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2170,Z2170⟩,(R u120 Z3292 120)⟩,⟨⟨(R u39 Z315 39),(R Z5347 u48 48),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1424,Z6572,Z1424,Z1424⟩,⟨(R u49 Z2523 49),(R Z7605 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3563⟩,⟨⟨(R u76 Z593 76),(R Z5612 u48 48),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1583 93),Z6840,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2731,Z7772,Z2731,Z2731⟩,Z3886⟩,⟨⟨Z986,Z6006,Z986,Z986⟩,⟨Z1832,Z7099,Z1832,Z1832⟩,(R u124 Z2985 124),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4650 u42 42),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1029,Z6096,Z1029,Z1029⟩,⟨(R Z1869 u108 108),(R Z7152 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z165 u12 12),(R Z5215 u42 42),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1327,(R (R Z6456 u24 24) u88 88),Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z7495,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3325⟩,⟨⟨Z380,(R Z5434 u38 38),Z380,Z380⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z6644 u108 108),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2576 49),(R (R Z7649 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3632⟩,⟨⟨(R u80 Z759 80),Z5716,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6905 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u39 Z2801 39),Z4215⟩⟩,⟨⟨⟨Z35,Z4787,Z35,Z35⟩,⟨(R u93 Z1088 93),Z6192,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1972 u110 110),Z7248,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z221 65),(R Z5261 u42 42),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,(R (R Z6488 u24 24) u88 88),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R Z7515 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3430⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z5502 u48 48),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u93 Z1499 93),Z6725,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3729⟩,⟨⟨Z883,Z5778,Z883,Z883⟩,⟨Z1759,(R (R Z6980 u24 24) u88 88),Z1759,Z1759⟩,(R u120 Z2872 120),(R Z4280 u38 38)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4842 u42 42),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),Z6256,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2073 120),Z7321,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z294 u78 78),Z5316,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1403,Z6538,Z1403,Z1403⟩,⟨(R u49 Z2505 49),(R (R Z7574 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩,⟨⟨(R u76 Z545 76),(R (R Z5579 u48 48) u62 62),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1554 29),Z6809,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u120 Z2666 120),Z7733,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3843⟩,⟨⟨Z959,Z5968,Z959,Z959⟩,⟨Z1820,Z7066,Z1820,Z1820⟩,(R u113 Z2934 113),(R Z4394 u42 42)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4883 u42 42),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),Z6392,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2184 u108 108) u110 110),Z7353,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,(R u124 Z3297 124)⟩,⟨⟨Z340,(R Z5368 u48 48),Z340,Z340⟩,⟨(R u124 Z1443 124),Z6580,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2527 49),Z7620,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3575⟩,⟨⟨(R u76 Z599 76),(R (R Z5620 u38 38) u48 48),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1593 93),Z6848,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u120 Z2763 120),(R Z7779 u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z4002⟩,⟨⟨Z992,Z6020,Z992,Z992⟩,⟨Z1836,(R (R Z7107 u24 24) u88 88),Z1836,Z1836⟩,Z2989,(R Z4527 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4666 u42 42) u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u88 88),(R (R Z6122 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1917 109),Z7182,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3042⟩,⟨⟨(R u76 Z175 76),Z5229,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1342,(R (R Z6464 u24 24) u88 88),Z1342,Z1342⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R Z7502 u24 24) u88 88),(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,Z3351⟩,⟨⟨(R u80 Z388 80),(R Z5459 u48 48),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1487 93),Z6656,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7653 u24 24) u88 88) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3641⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5723 u38 38) u62 62),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1712,(R Z6925 u108 108),Z1712,Z1712⟩,(R u120 Z2815 120),(R Z4226 u42 42)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4803,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1118 u24 24),Z6212,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z1983 39),Z7259,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u65 Z239 65),(R Z5275 u62 62),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,Z6496,Z1369,Z1369⟩,⟨(R u109 Z2411 109),Z7533,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3460⟩,⟨⟨(R u76 Z501 76),(R Z5523 u38 38),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6757 u108 108),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2628,(R (R Z7680 u24 24) u88 88),Z2628,Z2628⟩,Z3763⟩,⟨⟨Z920,(R (R (R Z5800 u38 38) u42 42) u62 62),Z920,Z920⟩,⟨Z1763,Z7001,Z1763,Z1763⟩,(R u120 Z2880 120),(R Z4294 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4852 u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,Z6272,Z1167,Z1167⟩,⟨(R Z2078 u103 103),(R (R Z7332 u24 24) u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z299 u78 78),Z5330,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1408,Z6546,Z1408,Z1408⟩,⟨(R u113 Z2509 113),Z7580,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3512⟩,⟨⟨Z550,Z5592,Z550,Z550⟩,⟨(R u29 Z1564 29),(R (R Z6818 u24 24) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z7741 u108 108),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3866⟩,⟨⟨Z969,(R (R Z5984 u24 24) u88 88),Z969,Z969⟩,⟨Z1824,Z7086,Z1824,Z1824⟩,(R (R Z2970 u42 42) u60 60),(R Z4442 u42 42)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4893,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),Z6406,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z7364,Z2189,Z2189⟩,(R u124 Z3302 124)⟩,⟨⟨(R Z349 u103 103),(R Z5380 u62 62),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z6596,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u49 Z2531 49),(R (R Z7635 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5653,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1606,Z6854,Z1606,Z1606⟩,⟨(R u120 Z2771 120),Z7785,(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R Z4015 u38 38)⟩,⟨⟨Z999,Z6036,Z999,Z999⟩,⟨Z1847,(R (R (R Z7111 u24 24) u88 88) u108 108),Z1847,Z1847⟩,Z3012,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4703 u48 48) u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),(R Z6166 u64 64),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1956,Z7218,Z1956,Z1956⟩,(R u124 Z3079 124)⟩,⟨⟨(R u76 Z182 76),(R Z5240 u42 42),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1350,(R (R Z6472 u24 24) u88 88),Z1350,Z1350⟩,⟨(R (R (R (R Z2268 u12 12) u42 42) u48 48) u60 60),(R (R Z7506 u24 24) u88 88),(R (R (R (R Z2268 u12 12) u42 42) u48 48) u60 60),(R (R (R (R Z2268 u12 12) u42 42) u48 48) u60 60)⟩,Z3359⟩,⟨⟨(R u80 Z397 80),(R Z5471 u62 62),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1491 93),(R Z6672 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2590 49),(R (R Z7658 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z5746 u48 48),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1736 u42 42),(R (R Z6959 u24 24) u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u120 Z2822 120),(R Z4247 u62 62)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4820,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,Z6228,Z1139,Z1139⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R Z7308 u24 24) u88 88),(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u14 Z255 14),(R (R Z5283 u38 38) u62 62),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1381,(R Z6506 u108 108),Z1381,Z1381⟩,⟨(R u109 Z2424 109),Z7554,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3465⟩,⟨⟨Z531,(R Z5537 u48 48),Z531,Z531⟩,⟨(R u93 Z1527 93),Z6793,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2652 u60 60),Z7699,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3794⟩,⟨⟨Z927,(R (R Z5838 u42 42) u48 48),Z927,Z927⟩,⟨Z1799,Z7039,Z1799,Z1799⟩,(R u120 (R Z2889 u88 88) 120),Z4318⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4861 u42 42),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1187,Z6350,Z1187,Z1187⟩,⟨(R u109 Z2121 109),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3260⟩,⟨⟨Z305,Z5342,Z305,Z305⟩,⟨Z1413,Z6564,Z1413,Z1413⟩,⟨(R u113 Z2515 113),(R Z7590 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3538⟩,⟨⟨Z557,(R Z5606 u62 62),Z557,Z557⟩,⟨(R u29 Z1568 29),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2708 113),(R (R Z7753 u64 64) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3881⟩,⟨⟨Z980,Z5996,Z980,Z980⟩,⟨Z1828,Z7093,Z1828,Z1828⟩,Z2978,Z4476⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5195,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R Z6422 u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R Z7377 u108 108),Z2209,Z2209⟩,Z3306⟩,⟨⟨Z353,(R Z5389 u38 38),Z353,Z353⟩,⟨(R u76 Z1456 76),(R Z6604 u108 108),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u113 Z2552 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5673 u38 38) u42 42),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6863 u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u120 Z2775 120),(R (R Z7802 u64 64) u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R Z4042 u62 62)⟩,⟨⟨Z1009,(R (R Z6056 u24 24) u88 88),Z1009,Z1009⟩,⟨Z1854,(R Z7121 u108 108),Z1854,Z1854⟩,(R u124 Z3026 124),(R Z4564 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4595 u38 38) u42 42),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z6076 u108 108),Z1023,Z1023⟩,⟨(R Z1865 u108 108),Z7143,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z162 u12 12),Z5208,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1321,(R (R Z6450 u24 24) u88 88),Z1321,Z1321⟩,⟨Z2234,Z7490,Z2234,Z2234⟩,Z3320⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5410 u48 48) u62 62),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),(R Z6636 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2557 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3618⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5701 u48 48),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R Z1654 u88 88),(R (R Z6889 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2780,(R (R Z7822 u64 64) u108 108),Z2780,Z2780⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R (R Z6186 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1966,Z7239,Z1966,Z1966⟩,(R u124 Z3087 124)⟩,⟨⟨Z190,(R Z5253 u48 48),Z190,Z190⟩,⟨Z1357,(R (R Z6482 u24 24) u88 88),Z1357,Z1357⟩,⟨(R u109 Z2322 109),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3422⟩,⟨⟨(R u65 Z452 65),(R Z5488 u42 42),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1496 93),Z6720,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2605 113),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5772 u42 42) u62 62),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,(R (R (R Z6975 u24 24) u88 88) u108 108),Z1753,Z1753⟩,(R u120 Z2868 120),Z4274⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4836 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),(R (R Z6248 u24 24) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2068 120),Z7314,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3205 u110 110)⟩,⟨⟨Z286,(R Z5306 u48 48),Z286,Z286⟩,⟨Z1396,Z6528,Z1396,Z1396⟩,⟨(R (R Z2482 u108 108) u110 110),(R (R Z7570 u24 24) u88 88),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,Z3495⟩,⟨⟨(R u76 Z542 76),(R (R Z5552 u38 38) u42 42),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1535 93),(R Z6805 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u124 Z2662 124),(R (R Z7717 u64 64) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3818⟩,⟨⟨Z934,(R (R Z5868 u48 48) u62 62),Z934,Z934⟩,⟨(R Z1817 u103 103),(R (R Z7056 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2921 113),(R Z4336 u38 38)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4870 u38 38),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),Z6368,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2171,Z7344,Z2171,Z2171⟩,Z3293⟩,⟨⟨(R u39 Z320 39),(R Z5350 u62 62),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z6574 u108 108),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u49 Z2524 49),Z7606,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564⟩,⟨⟨(R u76 Z594 76),(R Z5615 u62 62),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1590 93),(R Z6841 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2734,(R Z7775 u64 64),Z2734,Z2734⟩,Z3911⟩,⟨⟨Z988,Z6008,Z988,Z988⟩,⟨Z1833,(R Z7100 u108 108),Z1833,Z1833⟩,(R u124 Z2986 124),(R Z4518 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4652 u42 42),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,(R Z6098 u64 64),Z1030,Z1030⟩,⟨(R Z1870 u108 108),(R Z7156 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3037⟩,⟨⟨(R Z166 u12 12),(R Z5217 u48 48),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1329,(R (R Z6458 u24 24) u88 88),Z1329,Z1329⟩,⟨(R Z2238 u108 108),Z7498,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3328⟩,⟨⟨(R u80 Z381 80),(R Z5438 u48 48),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1484 93),(R Z6648 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2577 49),(R (R Z7650 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3633⟩,⟨⟨Z776,(R (R Z5718 u38 38) u42 42),Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6920 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2802,Z4216⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z6196,Z1095,Z1095⟩,⟨(R Z1974 u110 110),(R Z7250 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u65 Z227 65),(R Z5263 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1362,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1362,Z1362⟩,⟨(R u109 Z2326 109),Z7516,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3451⟩,⟨⟨(R u76 Z488 76),Z5511,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1500,(R (R Z6736 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u113 Z2615 113),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3730⟩,⟨⟨Z894,(R (R Z5781 u48 48) u62 62),Z894,Z894⟩,⟨Z1760,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1760,Z1760⟩,(R u120 Z2874 120),(R Z4286 u42 42)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4843,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z6260,Z1148,Z1148⟩,⟨Z2074,Z7323,Z2074,Z2074⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z295 u78 78),Z5317,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1404,Z6540,Z1404,Z1404⟩,⟨(R u113 Z2506 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3503⟩,⟨⟨(R u76 Z546 76),(R Z5580 u48 48),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1555 29),(R Z6811 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2668 124),(R Z7734 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3850⟩,⟨⟨Z960,Z5976,Z960,Z960⟩,⟨Z1821,(R (R Z7083 u24 24) u88 88),Z1821,Z1821⟩,(R u113 Z2939 113),Z4422⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4884 u42 42) u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,Z6396,Z1200,Z1200⟩,⟨(R (R Z2185 u108 108) u110 110),Z7356,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,(R u120 Z3298 120)⟩,⟨⟨Z343,(R Z5373 u38 38),Z343,Z343⟩,⟨(R u124 Z1446 124),Z6586,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2528 49),(R Z7622 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3581⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5623 u38 38) u62 62),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1594 93),(R Z6849 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 Z2764 120),(R (R Z7781 u64 64) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4006⟩,⟨⟨Z993,Z6024,Z993,Z993⟩,⟨Z1837,(R (R Z7108 u24 24) u88 88),Z1837,Z1837⟩,Z2991,(R Z4536 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4670 u42 42),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u88 88),(R (R Z6124 u24 24) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z7203 u24 24) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3043⟩,⟨⟨(R u76 Z176 76),(R Z5230 u48 48),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1344,(R (R (R Z6466 u24 24) u88 88) u108 108),Z1344,Z1344⟩,⟨(R (R (R (R Z2265 u12 12) u42 42) u48 48) u60 60),(R (R Z7503 u24 24) u88 88),(R (R (R (R Z2265 u12 12) u42 42) u48 48) u60 60),(R (R (R (R Z2265 u12 12) u42 42) u48 48) u60 60)⟩,Z3352⟩,⟨⟨(R u80 Z390 80),(R Z5462 u62 62),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1488 93),Z6660,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2587 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3642⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5733 u42 42) u48 48),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6926,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u120 Z2817 120),(R Z4227 u42 42)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4807,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1119 u24 24),Z6216,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1984 39),(R Z7264 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z244,Z5276,Z244,Z244⟩,⟨Z1370,Z6498,Z1370,Z1370⟩,⟨(R u109 Z2412 109),Z7537,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3462⟩,⟨⟨Z505,Z5526,Z505,Z505⟩,⟨(R u29 Z1505 29),Z6758,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7684 u24 24) u64 64) u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3765⟩,⟨⟨Z923,(R (R Z5802 u38 38) u48 48),Z923,Z923⟩,⟨Z1765,(R Z7002 u108 108),Z1765,Z1765⟩,(R u120 Z2883 120),(R Z4306 u62 62)⟩⟩,⟨⟨⟨Z87,Z4853,Z87,Z87⟩,⟨(R Z1169 u24 24),Z6278,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2110 109),(R (R Z7333 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z300,(R Z5331 u38 38),Z300,Z300⟩,⟨Z1409,Z6548,Z1409,Z1409⟩,⟨(R u113 Z2511 113),(R Z7581 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3527⟩,⟨⟨Z551,(R Z5593 u48 48),Z551,Z551⟩,⟨(R u29 Z1565 29),(R (R Z6819 u24 24) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u120 Z2673 120),Z7742,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3868⟩,⟨⟨Z970,Z5988,Z970,Z970⟩,⟨Z1825,(R Z7088 u108 108),Z1825,Z1825⟩,(R u124 Z2973 124),Z4446⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4896 u48 48) u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z6412,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z7367,Z2197,Z2197⟩,(R u124 Z3303 124)⟩,⟨⟨(R Z350 u103 103),Z5381,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u76 Z1451 76),(R Z6598 u64 64),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u49 Z2532 49),(R (R (R Z7636 u24 24) u88 88) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5658 u48 48),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6855 u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u120 Z2772 120),(R Z7786 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R Z4016 u38 38)⟩,⟨⟨Z1003,Z6046,Z1003,Z1003⟩,⟨Z1848,(R (R Z7112 u24 24) u88 88),Z1848,Z1848⟩,Z3017,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4704 u48 48) u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R Z6168 u64 64),Z1042,Z1042⟩,⟨Z1957,(R Z7220 u108 108),Z1957,Z1957⟩,(R u124 Z3080 124)⟩,⟨⟨(R u76 Z184 76),(R Z5242 u48 48),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1353,(R (R Z6474 u24 24) u88 88),Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R (R Z7507 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3392⟩,⟨⟨(R Z402 u88 88),(R (R Z5474 u38 38) u42 42),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1492 93),Z6680,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2591 49),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩,⟨⟨Z830,(R (R Z5754 u38 38) u42 42),Z830,Z830⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6971 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2828,Z4254⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4824 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R Z6232 u64 64),Z1140,Z1140⟩,⟨(R (R u39 Z2002 39) u47 47),Z7309,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u14 Z261 14),(R (R Z5296 u42 42) u62 62),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1382,(R Z6508 u108 108),Z1382,Z1382⟩,⟨(R Z2433 u103 103),(R Z7556 u64 64),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3467⟩,⟨⟨(R Z533 u12 12),(R Z5544 u42 42),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1528 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2653 u56 56) u60 60),Z7702,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3797⟩,⟨⟨Z930,(R (R (R Z5845 u42 42) u48 48) u62 62),Z930,Z930⟩,⟨(R Z1812 u103 103),Z7044,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 (R Z2890 u88 88) 120),Z4322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4862,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1191,(R (R Z6354 u24 24) u88 88),Z1191,Z1191⟩,⟨(R u109 Z2122 109),(R (R Z7337 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3261⟩,⟨⟨Z308,(R Z5343 u38 38),Z308,Z308⟩,⟨Z1414,(R Z6566 u64 64),Z1414,Z1414⟩,⟨(R u113 Z2520 113),(R Z7598 u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3540⟩,⟨⟨Z558,(R Z5608 u38 38),Z558,Z558⟩,⟨(R u29 Z1569 29),(R (R Z6823 u24 24) u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2713 113),(R Z7758 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3883⟩,⟨⟨Z983,Z6000,Z983,Z983⟩,⟨Z1829,(R (R Z7095 u24 24) u88 88),Z1829,Z1829⟩,Z2982,(R Z4486 u42 42)⟩⟩,⟨⟨⟨Z141,Z5196,Z141,Z141⟩,⟨(R u93 Z1299 93),(R Z6424 u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,(R Z7381 u108 108),Z2229,Z2229⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z354,(R Z5397 u42 42),Z354,Z354⟩,⟨(R u124 Z1457 124),Z6608,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2553 113),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3614⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5675 u38 38) u48 48),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6867 u108 108),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u120 Z2776 120),Z7804,(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R Z4043 u62 62)⟩,⟨⟨(R Z1010 u24 24),Z6058,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1856,Z7137,Z1856,Z1856⟩,(R u124 Z3028 124),Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4603 u38 38) u48 48),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1024,Z6080,Z1024,Z1024⟩,⟨(R Z1866 u108 108),(R Z7145 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z163 u12 12),Z5212,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1322,(R (R Z6452 u24 24) u88 88),Z1322,Z1322⟩,⟨Z2235,Z7492,Z2235,Z2235⟩,Z3323⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5411 u48 48),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R Z6638 u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2558 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3619⟩,⟨⟨(R u80 Z755 80),(R Z5712 u48 48),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6900 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2785,Z4206⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4782 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R (R Z6188 u24 24) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,(R Z7241 u108 108),Z1969,Z1969⟩,(R u124 Z3089 124)⟩,⟨⟨Z194,Z5258,Z194,Z194⟩,⟨Z1358,(R (R Z6484 u24 24) u88 88),Z1358,Z1358⟩,⟨(R u109 Z2323 109),Z7512,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3427⟩,⟨⟨Z455,(R (R Z5489 u42 42) u48 48),Z455,Z455⟩,⟨(R u93 Z1497 93),Z6721,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2612 113),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3725⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5773 u42 42),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R (R Z6976 u24 24) u88 88),Z1755,Z1755⟩,(R u120 Z2869 120),Z4275⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),Z6250,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 Z2070 120),Z7318,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3206⟩,⟨⟨Z289,(R Z5312 u62 62),Z289,Z289⟩,⟨Z1400,Z6534,Z1400,Z1400⟩,⟨(R u49 Z2490 49),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3496⟩,⟨⟨(R u76 Z543 76),(R (R Z5554 u38 38) u48 48),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1552 u78 78),(R (R Z6806 u24 24) u88 88),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u124 Z2663 124),Z7720,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3823⟩,⟨⟨Z936,Z5956,Z936,Z936⟩,⟨Z1818,Z7059,Z1818,Z1818⟩,(R u113 Z2927 113),(R Z4343 u42 42)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4871 u38 38) u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),(R Z6376 u108 108),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2182,(R Z7346 u108 108),Z2182,Z2182⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z329,(R Z5358 u48 48),Z329,Z329⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z6576 u108 108),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u49 Z2525 49),(R Z7612 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5616,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1591 93),Z6842,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z7776 u108 108),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,Z3986⟩,⟨⟨Z989,Z6012,Z989,Z989⟩,⟨Z1834,Z7101,Z1834,Z1834⟩,(R u124 Z2987 124),(R Z4519 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4655 u42 42) u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,Z6118,Z1031,Z1031⟩,⟨(R u109 Z1905 109),Z7174,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3038⟩,⟨⟨(R Z167 u12 12),Z5224,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1335,(R (R Z6460 u24 24) u88 88),Z1335,Z1335⟩,⟨(R Z2239 u108 108),(R Z7500 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3335⟩,⟨⟨(R u80 Z384 80),(R Z5441 u62 62),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1485 93),(R (R Z6650 u64 64) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3637⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z5719 u38 38),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6922,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u39 Z2807 39),(R Z4218 u38 38)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4790 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z6200,Z1114,Z1114⟩,⟨(R Z1975 u110 110),Z7251,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u65 Z232 65),(R Z5268 u38 38),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1367,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1367,Z1367⟩,⟨(R (R u109 Z2328 109) u110 110),Z7519,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3452⟩,⟨⟨(R u76 Z489 76),(R Z5516 u48 48),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1501 29),Z6754,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2616 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3732⟩,⟨⟨Z906,(R Z5782 u48 48),Z906,Z906⟩,⟨Z1761,(R Z6994 u108 108),Z1761,Z1761⟩,(R u120 Z2877 120),Z4289⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4847 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,(R Z6266 u108 108),Z1161,Z1161⟩,⟨(R u120 Z2075 120),Z7324,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3211⟩,⟨⟨(R Z297 u78 78),(R Z5318 u38 38),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1406,(R Z6542 u108 108),Z1406,Z1406⟩,⟨(R u113 Z2507 113),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩,⟨⟨(R u76 Z547 76),Z5588,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1556 29),Z6812,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u124 Z2669 124),Z7735,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3855⟩,⟨⟨Z967,Z5980,Z967,Z967⟩,⟨Z1822,Z7084,Z1822,Z1822⟩,Z2942,Z4426⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4889 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,(R (R Z6402 u24 24) u88 88),Z1254,Z1254⟩,⟨(R Z2187 u110 110),Z7362,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3300⟩,⟨⟨Z347,(R Z5375 u42 42),Z347,Z347⟩,⟨(R u76 Z1447 76),Z6588,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u49 Z2529 49),(R (R Z7633 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3585⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5645 u48 48) u62 62),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1595 93),Z6850,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2768,Z7783,Z2768,Z2768⟩,Z4012⟩,⟨⟨Z997,(R Z6026 u64 64),Z997,Z997⟩,⟨Z1838,(R (R Z7109 u24 24) u88 88),Z1838,Z1838⟩,Z2997,(R Z4546 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4671 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1039,Z6126,Z1039,Z1039⟩,⟨Z1951,Z7204,Z1951,Z1951⟩,Z3044⟩,⟨⟨(R u76 Z178 76),(R Z5233 u62 62),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1347,(R (R (R Z6468 u24 24) u88 88) u108 108),Z1347,Z1347⟩,⟨(R (R (R Z2266 u12 12) u42 42) u60 60),(R (R Z7504 u24 24) u88 88),(R (R (R Z2266 u12 12) u42 42) u60 60),(R (R (R Z2266 u12 12) u42 42) u60 60)⟩,Z3355⟩,⟨⟨Z392,(R Z5464 u38 38),Z392,Z392⟩,⟨(R u93 Z1489 93),Z6664,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2588 49),(R (R Z7655 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3644⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5741 u62 62),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z6947 u24 24) u88 88),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u120 Z2818 120),Z4231⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4808 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1121 u24 24),Z6220,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1987 39),(R Z7272 u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z247,(R Z5279 u38 38),Z247,Z247⟩,⟨Z1376,Z6500,Z1376,Z1376⟩,⟨(R u109 Z2420 109),(R Z7546 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3463⟩,⟨⟨(R Z510 u78 78),(R Z5527 u48 48),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6770,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2650 u56 56) u60 60),Z7688,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3767⟩,⟨⟨Z924,(R (R (R Z5809 u38 38) u48 48) u62 62),Z924,Z924⟩,⟨(R u39 Z1770 39),(R Z7009 u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u120 Z2887 120),Z4314⟩⟩,⟨⟨⟨Z88,(R Z4857 u62 62),Z88,Z88⟩,⟨(R Z1172 u24 24),Z6284,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2115 109),(R (R Z7334 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3258⟩,⟨⟨Z302,(R Z5335 u48 48),Z302,Z302⟩,⟨Z1410,Z6556,Z1410,Z1410⟩,⟨(R u113 Z2512 113),Z7582,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3528⟩,⟨⟨Z554,Z5598,Z554,Z554⟩,⟨(R u29 Z1566 29),(R (R Z6820 u24 24) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2674 124),(R Z7747 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3875⟩,⟨⟨Z971,Z5990,Z971,Z971⟩,⟨Z1826,Z7089,Z1826,Z1826⟩,(R u124 Z2975 124),(R Z4462 u62 62)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4903 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),Z6414,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,(R Z7370 u108 108),Z2198,Z2198⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z351 u103 103),(R (R Z5385 u38 38) u48 48),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u76 Z1453 76),(R Z6600 u64 64),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u113 Z2549 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3593⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5662,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6856 u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u120 Z2773 120),(R Z7797 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R Z4022 u42 42)⟩,⟨⟨Z1004,Z6052,Z1004,Z1004⟩,⟨Z1850,(R (R Z7116 u24 24) u88 88),Z1850,Z1850⟩,Z3018,(R Z4555 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4772,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),Z6172,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1960,Z7221,Z1960,Z1960⟩,(R u124 Z3082 124)⟩,⟨⟨(R u76 Z185 76),Z5248,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1354,(R (R Z6476 u24 24) u88 88),Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R (R Z7508 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3395⟩,⟨⟨Z406,(R Z5475 u38 38),Z406,Z406⟩,⟨(R u93 Z1493 93),Z6692,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2602 113),(R (R (R Z7660 u24 24) u88 88) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5759 u38 38) u62 62),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,(R (R Z6972 u24 24) u88 88),Z1749,Z1749⟩,Z2831,Z4262⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4829 u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,Z6240,Z1141,Z1141⟩,⟨Z2030,Z7310,Z2030,Z2030⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z276,(R Z5301 u62 62),Z276,Z276⟩,⟨Z1383,Z6512,Z1383,Z1383⟩,⟨(R u80 Z2470 80),(R (R Z7567 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3488⟩,⟨⟨(R Z536 u12 12),Z5545,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1530 93),Z6795,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2654 u56 56) u60 60),Z7706,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3799⟩,⟨⟨Z931,(R (R Z5846 u42 42) u48 48),Z931,Z931⟩,⟨(R Z1813 u103 103),(R Z7046 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 (R Z2891 u88 88) 120),Z4326⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4866 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1192,(R (R Z6356 u24 24) u88 88),Z1192,Z1192⟩,⟨(R u109 Z2128 109),(R (R Z7339 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3263⟩,⟨⟨(R u39 Z309 39),(R Z5345 u42 42),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1415,(R Z6568 u64 64),Z1415,Z1415⟩,⟨(R u113 Z2521 113),Z7599,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3542⟩,⟨⟨Z564,(R Z5610 u42 42),Z564,Z564⟩,⟨(R u93 Z1580 93),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2719 113),(R Z7769 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3884⟩,⟨⟨Z984,(R Z6002 u108 108),Z984,Z984⟩,⟨Z1830,Z7097,Z1830,Z1830⟩,(R u124 Z2983 124),Z4490⟩⟩,⟨⟨⟨Z147,Z5198,Z147,Z147⟩,⟨Z1304,Z6428,Z1304,Z1304⟩,⟨Z2230,(R (R Z7382 u64 64) u108 108),Z2230,Z2230⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z357,(R (R Z5398 u42 42) u48 48),Z357,Z357⟩,⟨(R u124 (R u76 Z1458 76) 124),Z6620,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u113 Z2554 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3615⟩,⟨⟨Z724,(R (R Z5688 u42 42) u48 48),Z724,Z724⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6868 u64 64) u108 108),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2777,(R Z7817 u64 64),Z2777,Z2777⟩,Z4047⟩,⟨⟨Z1017,Z6060,Z1017,Z1017⟩,⟨Z1857,(R Z7138 u108 108),Z1857,Z1857⟩,(R u124 Z3029 124),(R Z4583 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4619 u38 38),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1025,Z6086,Z1025,Z1025⟩,⟨(R Z1868 u108 108),Z7146,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z3034 124)⟩,⟨⟨Z164,(R Z5213 u38 38),Z164,Z164⟩,⟨Z1323,(R (R Z6454 u24 24) u88 88),Z1323,Z1323⟩,⟨(R Z2236 u108 108),(R Z7494 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3324⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5433,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),(R Z6640 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2575,(R (R Z7648 u24 24) u88 88),Z2575,Z2575⟩,Z3620⟩,⟨⟨(R u80 Z758 80),(R Z5715 u62 62),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6901,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2787,Z4210⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4786,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z6190,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1971 u110 110),Z7242,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u1 Z195 1),(R Z5259 u38 38),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,(R (R Z6486 u24 24) u88 88),Z1359,Z1359⟩,⟨(R u109 Z2324 109),Z7513,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3428⟩,⟨⟨Z459,(R (R Z5501 u48 48) u62 62),Z459,Z459⟩,⟨(R u93 Z1498 93),(R Z6724 u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2613 113),(R (R (R Z7669 u24 24) u88 88) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5777 u62 62),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R (R Z6977 u24 24) u88 88),Z1756,Z1756⟩,(R u120 Z2871 120),Z4276⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4840 u38 38),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,Z6252,Z1146,Z1146⟩,⟨(R u120 Z2072 120),(R (R Z7320 u24 24) u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3207 u110 110)⟩,⟨⟨Z292,Z5314,Z292,Z292⟩,⟨Z1401,Z6536,Z1401,Z1401⟩,⟨(R u49 Z2492 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3498⟩,⟨⟨(R u76 Z544 76),(R (R Z5567 u42 42) u48 48),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1553,Z6807,Z1553,Z1553⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z7722 u64 64),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3830⟩,⟨⟨Z941,Z5964,Z941,Z941⟩,⟨Z1819,(R Z7061 u108 108),Z1819,Z1819⟩,(R u113 Z2933 113),Z4378⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4874 u38 38) u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),Z6388,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7347,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,(R u124 Z3296 124)⟩,⟨⟨Z332,Z5363,Z332,Z332⟩,⟨(R u76 Z1442 76),Z6578,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2526 49),(R (R Z7617 u64 64) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3572⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5618 u38 38) u42 42),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1592 93),(R Z6847 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 Z2762 120),(R Z7778 u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3998⟩,⟨⟨Z991,Z6016,Z991,Z991⟩,⟨Z1835,Z7103,Z1835,Z1835⟩,(R u124 Z2988 124),(R Z4526 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4656 u42 42) u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1036 u88 88),Z6120,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1906 109),Z7175,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3041⟩,⟨⟨(R u76 Z172 76),Z5225,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1341,(R (R Z6462 u24 24) u88 88),Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R (R Z7501 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3339⟩,⟨⟨Z386,Z5454,Z386,Z386⟩,⟨(R u93 Z1486 93),(R (R Z6652 u64 64) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2579 49),(R (R Z7652 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5720 u38 38) u48 48),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6924,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2809 u56 56),(R Z4219 u38 38)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4797 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1116 u24 24),(R Z6208 u108 108),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1976 u110 110),(R Z7258 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u65 Z233 65),(R Z5270 u42 42),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1368,Z6494,Z1368,Z1368⟩,⟨(R u109 Z2409 109),(R Z7532 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3455⟩,⟨⟨(R u76 Z500 76),Z5521,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1502 29),Z6755,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2617 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩,⟨⟨Z907,(R (R (R Z5797 u38 38) u42 42) u48 48),Z907,Z907⟩,⟨Z1762,Z6995,Z1762,Z1762⟩,(R u120 Z2878 120),Z4292⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4850 u38 38),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1164,(R Z6268 u108 108),Z1164,Z1164⟩,⟨(R u120 Z2076 120),(R Z7325 u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z298 u78 78),(R Z5322 u48 48),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1407,(R Z6544 u108 108),Z1407,Z1407⟩,⟨(R u113 Z2508 113),Z7579,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩,⟨⟨(R u76 Z548 76),(R Z5591 u42 42),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1557 29),(R Z6817 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7740 u64 64),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,Z3861⟩,⟨⟨Z968,(R (R Z5982 u24 24) u88 88),Z968,Z968⟩,⟨Z1823,Z7085,Z1823,Z1823⟩,Z2946,(R Z4434 u38 38)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4892 u62 62),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),(R (R Z6404 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7363 u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R Z348 u103 103),Z5376,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u124 Z1448 124),Z6592,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2530 49),(R (R Z7634 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3587⟩,⟨⟨(R u76 Z605 76),(R Z5646 u48 48),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1604,Z6853,Z1604,Z1604⟩,⟨Z2770,Z7784,Z2770,Z2770⟩,(R Z4014 u38 38)⟩,⟨⟨Z998,(R Z6028 u64 64),Z998,Z998⟩,⟨Z1845,(R (R Z7110 u24 24) u88 88),Z1845,Z1845⟩,Z2999,(R Z4547 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4702 u48 48) u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1040 u88 88),Z6148,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1953,Z7209,Z1953,Z1953⟩,Z3051⟩,⟨⟨(R u76 Z181 76),Z5234,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1348,(R (R Z6470 u24 24) u88 88),Z1348,Z1348⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z7505 u24 24) u88 88) u108 108),(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,Z3357⟩,⟨⟨(R u80 Z394 80),(R Z5468 u48 48),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1490 93),Z6668,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2589 49),(R (R Z7656 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3647⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5745 u48 48) u62 62),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1735 u38 38),Z6948,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u120 Z2820 120),(R Z4246 u62 62)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4817 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1138,Z6224,Z1138,Z1138⟩,⟨(R u39 Z1996 39),(R (R Z7277 u64 64) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u14 Z249 14),(R (R Z5280 u38 38) u48 48),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1380,Z6502,Z1380,Z1380⟩,⟨(R u109 Z2421 109),(R Z7550 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3464⟩,⟨⟨Z512,Z5532,Z512,Z512⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6772 u108 108),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2651 u56 56),(R Z7698 u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3793⟩,⟨⟨Z926,(R (R Z5810 u38 38) u48 48),Z926,Z926⟩,⟨Z1789,(R Z7016 u108 108),Z1789,Z1789⟩,(R u120 (R Z2888 u88 88) 120),Z4316⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4859 u38 38),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1186,Z6288,Z1186,Z1186⟩,⟨(R u109 Z2116 109),(R (R Z7335 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3259⟩,⟨⟨(R u39 Z304 39),Z5340,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1411,Z6560,Z1411,Z1411⟩,⟨(R u113 Z2514 113),Z7585,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3531⟩,⟨⟨Z555,(R Z5603 u48 48),Z555,Z555⟩,⟨(R u29 Z1567 29),(R (R Z6821 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2682 49),(R Z7748 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3880⟩,⟨⟨Z979,Z5992,Z979,Z979⟩,⟨Z1827,Z7091,Z1827,Z1827⟩,(R u124 Z2976 124),Z4470⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5194,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z6416,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,(R Z7376 u64 64),Z2199,Z2199⟩,(R u120 Z3305 120)⟩,⟨⟨(R Z352 u103 103),(R (R Z5388 u38 38) u62 62),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z6602 u108 108),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u113 Z2551 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3595⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5667 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6857,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u120 Z2774 120),(R Z7799 u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩,(R Z4023 u42 42)⟩,⟨⟨Z1005,(R (R Z6054 u24 24) u88 88),Z1005,Z1005⟩,⟨Z1851,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1851,Z1851⟩,(R Z3023 u60 60),(R Z4556 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z6180,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1962,(R (R Z7229 u24 24) u88 88),Z1962,Z1962⟩,(R u124 Z3083 124)⟩,⟨⟨Z186,(R Z5251 u42 42),Z186,Z186⟩,⟨Z1355,(R (R Z6478 u24 24) u88 88),Z1355,Z1355⟩,⟨(R u109 Z2320 109),(R (R Z7509 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3413⟩,⟨⟨(R u1 Z408 1),(R (R Z5476 u38 38) u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),Z6696,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2603 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5768 u42 42),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,(R (R Z6973 u24 24) u88 88),Z1750,Z1750⟩,(R Z2839 u103 103),Z4266⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4831 u42 42),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z6244,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2037 39),Z7311,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z277,Z5302,Z277,Z277⟩,⟨Z1394,Z6516,Z1394,Z1394⟩,⟨(R u80 Z2471 80),(R (R Z7568 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3489⟩,⟨⟨(R u76 Z539 76),(R Z5546 u48 48),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1531 93),Z6797,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7712 u108 108),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3800⟩,⟨⟨Z932,(R (R Z5852 u42 42) u62 62),Z932,Z932⟩,⟨(R Z1814 u103 103),Z7047,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 (R Z2892 u88 88) 120),Z4332⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4867,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,Z6360,Z1193,Z1193⟩,⟨Z2133,(R (R Z7341 u24 24) u88 88),Z2133,Z2133⟩,(R u124 Z3291 124)⟩,⟨⟨(R u39 Z310 39),Z5346,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1418,Z6570,Z1418,Z1418⟩,⟨Z2522,Z7602,Z2522,Z2522⟩,Z3543⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5611,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1581 93),Z6833,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2720 113),Z7770,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3885⟩,⟨⟨Z985,(R Z6004 u108 108),Z985,Z985⟩,⟨Z1831,Z7098,Z1831,Z1831⟩,(R u124 Z2984 124),Z4492⟩⟩,⟨⟨⟨Z148,(R Z5199 u38 38),Z148,Z148⟩,⟨Z1307,Z6434,Z1307,Z1307⟩,⟨Z2232,Z7386,Z2232,Z2232⟩,Z3318⟩,⟨⟨Z360,(R (R Z5401 u42 42) u62 62),Z360,Z360⟩,⟨(R u124 (R u76 Z1459 76) 124),(R Z6630 u108 108),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u113 Z2555 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3616⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5691 u42 42) u62 62),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u80 Z1642 80),Z6872,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2778,(R Z7819 u108 108),Z2778,Z2778⟩,Z4190⟩,⟨⟨Z1018,Z6066,Z1018,Z1018⟩,⟨Z1860,Z7139,Z1860,Z1860⟩,(R u124 Z3030 124),(R Z4584 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21555 ok21555)
