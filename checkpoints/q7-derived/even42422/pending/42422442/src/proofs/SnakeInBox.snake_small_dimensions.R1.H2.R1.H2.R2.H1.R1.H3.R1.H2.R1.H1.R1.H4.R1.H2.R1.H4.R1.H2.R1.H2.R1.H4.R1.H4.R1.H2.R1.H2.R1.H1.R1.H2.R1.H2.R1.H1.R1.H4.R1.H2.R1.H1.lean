import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s38121 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506477) (lf 1062950674377408544) (lf 155653)) (node (lf 99517145063557) (lf 954875276826345539) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 7895990184446622285868) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1071941932995690510) (lf 1843297) (lf 1843297))) (node (node (lf 1188989884648439812) (lf 3408225) (lf 936849889374437424) (lf 1188989884648439812)) (node (lf 1417261) (lf 1008898685977493532) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 7527172397661583638574) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 140750642249755) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035244966473235529736) (lf 1008895937198424092) (lf 1062977069367787624) (lf 10035244966473235529736)) (node (lf 1450033) (lf 783718704742776862) (lf 1450033) (lf 1450033)) (node (lf 61028197556295) (lf 918834384776822838) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 1153051256106614792) (lf 16443662515) (lf 16443662515))) (node (node (lf 1515671) (lf 13087637548) (lf 1515671) (lf 1515671)) (node (lf 135802505339063) (lf 9298167906335885885470) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430150857) (lf 15033172046) (lf 14430150857) (lf 14430150857)) (node (lf 140753999085790) (lf 1071971070053826574) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1597587) (lf 3473723) (lf 140750776483872) (lf 1597587)) (node (lf 100617059377319) (lf 1597518) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806208975238779568176) (lf 8264961094718503436332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 96767425511456) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3195245) (lf 9076861030542101807152) (lf 1155085)) (node (lf 130304007577771) (lf 783712102304301084) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 8265105211006091182126) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 630578716770140168) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29139004465157) (lf 864777994370547742) (lf 1153056760375722092) (lf 29139004465157)) (node (lf 12282405043) (lf 7895981169550786134046) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 7896107289032050409536) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 936838891842076684) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127537679366701088780) (lf 864790088998453300) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35737953558581) (lf 954858789789138990) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007711) (lf 698136016694919176) (lf 1007711) (lf 1007711)) (node (lf 3326211) (lf 936845489448812564) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 1108019656671526944) (lf 13221568645)) (node (lf 101716705222823) (lf 1135024764781297750) (lf 101716705222823) (lf 101716705222823)) (node (lf 1614019) (lf 112161729380396) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 17180131355) (lf 1990851) (lf 1990851))) (node (node (lf 918820095354028164) (lf 3506553) (lf 1098992670636671032) (lf 918820095354028164)) (node (lf 61026184060943) (lf 7822239228152575868956) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053954476615417994) (lf 105565196386356) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 59930564993069) (lf 1062924286098145288) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117108525670533) (lf 1008913529518686238) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987297813) (lf 7822230222052832739358) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916741) (lf 116561118134336) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 9003074034455920082956) (lf 16577650871) (lf 16577650871))) (node (node (lf 105014031999119) (lf 1135006070465912884) (lf 105014031999119) (lf 105014031999119)) (node (lf 516157) (lf 1135007172930797622) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1107970729612066824) (lf 6510321741) (lf 6510321741)) (node (lf 3178773) (lf 936849887629606934) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 9076861023945032040484) (lf 2617434119)) (node (lf 8560118009301034123428) (lf 7084261378811794538524) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412670170696942895236) (lf 8264952088618760306734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 828759092217905179) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206178758790) (lf 878296495806578716) (lf 8707908145663846449220) (lf 783713206178758790)) (node (lf 131403519221927) (lf 112160655638556) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871693) (lf 116560312827956) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598572) (lf 1153022668803866632) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12282224791) (lf 878297596391964716) (lf 12282224791) (lf 12282224791)) (node (lf 1098977826827436180) (lf 7822338308443889827870) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12617996332616565440534) (lf 13690847308) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852565098911132447113276) (lf 7305649321597894688782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 1008911876090232867) (lf 303139) (lf 303139)) (node (lf 104465551409306) (lf 1376334) (lf 104465551409306) (lf 104465551409306)) (node (lf 16980353229) (lf 1071941932861472780) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 114360349671456) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 140749836845088) (lf 1138821)) (node (lf 125906229436549) (lf 1008918479804039244) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 7084360466799689891884) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348640) (lf 882790749048438804) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 13490004101) (lf 3514795) (lf 936856486444302384) (lf 13490004101)) (node (lf 33538393350181) (lf 6641602571436743295004) (lf 33538393350181) (lf 33538393350181)) (node (lf 1477220814650114056) (lf 7822338317239982850094) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577798375) (lf 1071965573368102982) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 13087506460) (lf 1071986467645800556) (lf 1204243)) (node (lf 4362477613) (lf 92369580572702) (lf 4362477613) (lf 4362477613)) (node (lf 12322848423038629232654) (lf 954863182198456374) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1108019665060905138) (lf 7231790286609372577804) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 101165137297544) (lf 864786796906020910) (lf 101165137297544) (lf 101165137297544)) (node (lf 100617327796375) (lf 864785697729937452) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761481) (lf 117661971955796) (lf 1761481) (lf 1761481)) (node (lf 135255903944894) (lf 9003074035555431710734) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 134154378182688) (lf 1409359877)) (node (lf 127005875314855) (lf 1008922875703066708) (lf 127005875314855) (lf 127005875314855)) (node (lf 11806208974138999439392) (lf 7527136367765052981292) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1892581) (lf 107756703186971) (lf 1892581) (lf 1892581))) (node (node (lf 3020136461) (lf 3244399) (lf 1153056756349190192) (lf 3020136461)) (node (lf 97318390243469) (lf 95667980976156) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 138550143057966) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 639585916024897544) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10537312403) (lf 918821190502998046) (lf 10537312403) (lf 10537312403)) (node (lf 16308953267) (lf 6715398556030482104350) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 7822338327135587500096) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 936849886958518284) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 86321998758028) (lf 98961281540148) (lf 86321998758028) (lf 86321998758028)) (node (lf 1405158271937331252) (lf 819754099502661684) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827037) (lf 74775045341192) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 9076861015148939018260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 936845490522554404) (lf 11074183301)) (node (lf 128105521160359) (lf 15033720928) (lf 128105521160359) (lf 128105521160359)) (node (lf 1613893) (lf 7896161321232462676012) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 882795697320525860) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828892453707908) (lf 3375485) (lf 9076861034940148318264) (lf 918828892453707908)) (node (lf 61027123585063) (lf 9297978754052024352796) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551710733) (lf 109963242962996) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 936838891573641224) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 1134993975838007326) (lf 1237015) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 9297969747952281223198) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443482325) (lf 123158187999296) (lf 16443482325) (lf 16443482325)) (node (lf 7986815033) (lf 936831195394785294) (lf 7986815033) (lf 7986815033))) (node (node (lf 999903581552459918) (lf 954863182198366262) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516147) (lf 1008911880922333248) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 698140415009931276) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 1107999867609726998) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 9002803832771928522790) (lf 10134560903)) (node (lf 8560118009301034107016) (lf 7895918118056491204636) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 56630687948871) (lf 819750794927980590) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547845) (lf 891809493645049904) (lf 16443547845) (lf 16443547845))) (node (node (lf 95668115988614) (lf 878300893853155356) (lf 1044949476047650886) (lf 95668115988614)) (node (lf 96218744414351) (lf 10469621788) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960662733) (lf 9298122882434240004148) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 936857583271591944) (lf 1957999) (lf 1957999))) (node (node (lf 14429905047) (lf 878301994438541356) (lf 14429905047) (lf 14429905047)) (node (lf 31339772698647) (lf 954849988058923038) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 116561923440716) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153060609204256988) (lf 936845489046159374) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1351843) (lf 12885426211) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 14228455508) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 698140415144149006) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 882802288551657504) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1098986069003108384) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1135019264605519939) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564855) (lf 7896017206044386557996) (lf 1564855) (lf 1564855)) (node (lf 17248821471) (lf 1071941933398343700) (lf 17248821471) (lf 17248821471))) (node (node (lf 1006739467) (lf 3309923) (lf 8560181059691454447664) (lf 1006739467)) (node (lf 59926403915789) (lf 774704903049543708) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 963865983540903982) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 130855843618926) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 1108016364176457838) (lf 12013707411)) (node (lf 106114751766697) (lf 1134999475678314526) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085556937) (lf 116560447045686) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566517) (lf 828739301008474124) (lf 8389566517) (lf 8389566517))) (node (node (lf 221195) (lf 1008901984982138926) (lf 221195) (lf 221195)) (node (lf 135801968320663) (lf 954857690277511212) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159665344712) (lf 123159664394326) (lf 123159665344712) (lf 123159665344712)) (node (lf 141304224555201) (lf 738671705165398036) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 1071984262045827104) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 14227767363) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231119024) (lf 8265006130714777223212) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876131) (lf 108859906113568) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3539315) (lf 1153029269094957112) (lf 95118293049483)) (node (lf 792728653582860428) (lf 7527082315773431414812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15638012041) (lf 8264961099116549947444) (lf 15638012041) (lf 15638012041)) (node (lf 7449960491) (lf 936831194992132104) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108525670547) (lf 954852741804097566) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638579237) (lf 7822203200455068467230) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 9298077853035035983936) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986798679) (lf 8707754992490189996044) (lf 7986798679) (lf 7986798679))) (node (node (lf 990878240020267148) (lf 963869282075697204) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719529) (lf 1008905283852566580) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827019) (lf 828747552714588168) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 114359275880470) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3440973) (lf 936857585150640164) (lf 1105927)) (node (lf 128104984289445) (lf 1135030259721961539) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115943859833552900) (lf 8265105209906579554348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1044925281758674980) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154370575) (lf 3473789) (lf 8707755023276515573828) (lf 3154370575)) (node (lf 91277957880799342247591950) (lf 7822284264148849655836) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249124496039062568972) (lf 112162266251316) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127639757) (lf 7305703361494888349704) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10256632915856606773254) (lf 95668787241006) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134702322573461) (lf 7527136360068471586846) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443416725) (lf 13422411848) (lf 16443416725) (lf 16443416725)) (node (lf 206716105719864) (lf 828740400520101902) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 53328528793629) (lf 12214362166) (lf 53328528793629) (lf 53328528793629)) (node (lf 417835) (lf 954873083440300104) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 792718755963994124) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 882795691481792544) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 1153029267886997542) (lf 11208351879)) (node (lf 7181017131) (lf 774711505353801756) (lf 7181017131) (lf 7181017131)) (node (lf 98531217821735768159698950) (lf 9297978763947629002798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1071953478740197424) (lf 1892455) (lf 1892455))) (node (node (lf 3288457229) (lf 918841536836894748) (lf 1107999870830952518) (lf 3288457229)) (node (lf 131403384938639) (lf 9298113862040845713436) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 7379562420672666271798) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 1062963870396416008) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532423) (lf 900814494413422636) (lf 118208171532423) (lf 118208171532423)) (node (lf 34638307581975) (lf 1134993975838097438) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038151) (lf 123158993305676) (lf 14967038151) (lf 14967038151)) (node (lf 139104597410012) (lf 936849887092736014) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1351717) (lf 1135012667535654947) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 15033761888) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 747682759824424974) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 1062946276330831904) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 1044943972181000224) (lf 1204363)) (node (lf 10847144912193109418018) (lf 123151745400899) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 1044920335768289302) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624254603) (lf 3260777) (lf 1071971072335527984) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 9297933718055750565916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 7896161322331974303790) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 1108015258624950299) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161436819) (lf 810737553727979550) (lf 1153051262549065832) (lf 14161436819)) (node (lf 105564995961000) (lf 7084324430306089467934) (lf 105564995961000) (lf 105564995961000)) (node (lf 15034097868) (lf 123157516910646) (lf 15034097868) (lf 15034097868)) (node (lf 139104664576213) (lf 1044912086343483404) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269899) (lf 13087653934) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 819750800967778350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 85221681618958) (lf 1007709) (lf 1007709)) (node (lf 3195139) (lf 1044916484389994516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 1108015258624950304) (lf 4630814725)) (node (lf 97318121824421) (lf 1135023662652096579) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 130852286480416) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093893) (lf 3375481) (lf 1153030368606601272) (lf 112710479093893)) (node (lf 1062946280693858444) (lf 8264952078723155656732) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7181295691) (lf 864790089736650804) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 882780298318970888) (lf 16040943819) (lf 16040943819))) (node (node (lf 12147925125) (lf 963877533244899358) (lf 12147925125) (lf 12147925125)) (node (lf 33538930286629) (lf 9297942726354516951070) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 12885540928) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 1071971069919608844) (lf 16577880279) (lf 16577880279))) (node (node (lf 86441664234464075638292494) (lf 12080930868) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12953526453) (lf 900819992307105846) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 1044920334828765192) (lf 1663131) (lf 1663131)) (node (lf 3457291) (lf 936838892513165334) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 1071971071530221604) (lf 4764803079)) (node (lf 128105521225897) (lf 756691609286066204) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111747289221) (lf 9298167914032467279916) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 891803996086911014) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789794823) (lf 734173611149213724) (lf 1071971073677705284) (lf 43432789794823)) (node (lf 97318524510351) (lf 9298023790048298139676) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323595) (lf 12080234548) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 7231952413996934955016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546515) (lf 123158389915744) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 8265006123018195828766) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 117661166649416) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020088513050675347548) (lf 1098956382188863502) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4362346525) (lf 954868685058244672) (lf 4362346525) (lf 4362346525)) (node (lf 1564827) (lf 13691584588) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 891797947766325260) (lf 15101304989) (lf 15101304989)) (node (lf 3359007) (lf 1107975676205760544) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 1098992669428711462) (lf 13356032135)) (node (lf 15772000427) (lf 918826693429919772) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 7896071250339426730030) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 891820488761327684) (lf 7047274535) (lf 7047274535))) (node (node (lf 2214699017) (lf 954848888547205148) (lf 9076861042636729712710) (lf 2214699017)) (node (lf 8781442908838841073806) (lf 123155772080156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 8265006136212335362102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913395) (lf 140751448113160) (lf 7986913395) (lf 7986913395))) (node (node (lf 12416376981) (lf 107213927071788) (lf 12416376981) (lf 12416376981)) (node (lf 93696104730989123407855638) (lf 9298113863140357341214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 14227767374) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248936159) (lf 936857583674245134) (lf 17248936159) (lf 17248936159))) (node (node (lf 88255274414894044026257412) (lf 109964249645128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 7379481350381815316524) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 891797947900542990) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 882806686598234144) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548871) (lf 3359023) (lf 1071957873766367264) (lf 548871)) (node (lf 125906229469349) (lf 954875284275494988) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 8264925065921484406828) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818524) (lf 1098956382659313678) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 11342520455) (lf 3440993) (lf 8781478938181588418608) (lf 11342520455)) (node (lf 26941055131685) (lf 11275567132) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 900815588220796974) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 140750642700356) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225005489071439884) (lf 1008913529384468508) (lf 1099005866386817128) (lf 1225005489071439884)) (node (lf 35737416622125) (lf 819747501761806366) (lf 35737416622125) (lf 35737416622125)) (node (lf 61029271330887) (lf 7822338321638029361206) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577880275) (lf 639588115048153100) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220745) (lf 1135001672419401772) (lf 1220745) (lf 1220745)) (node (lf 101717107859607) (lf 138549069316126) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761493) (lf 1135030259721961550) (lf 1761493) (lf 1761493)) (node (lf 140753999085758) (lf 1098992667818098702) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 127557308317728) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 138546787237955) (lf 96218610196615) (lf 96218610196615)) (node (lf 11806208975238779568160) (lf 100067101294636) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 827427) (lf 96765278027808) (lf 827427) (lf 827427))) (node (node (lf 1946263563) (lf 3244397) (lf 1153051258790969392) (lf 1946263563)) (node (lf 95119232770189) (lf 7822203199355556839452) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 117659421818926) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 6789032397843495747592) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801187861) (lf 878307491057238046) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 8264916051025648255006) (lf 12148170899) (lf 12148170899)) (node (lf 7718232147) (lf 8265042170506912530496) (lf 7718232147) (lf 7718232147)) (node (lf 1135041812513980628) (lf 936839991353720844) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663781805736280084) (lf 918833290969448500) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825655861) (lf 1008901985317683246) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 698139315229851656) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 1153018271562596372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 140753863868448) (lf 10000375941)) (node (lf 97318121824393) (lf 1135024762163740739) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 954857684640317484) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 17181138976) (lf 1990819) (lf 1990819))) (node (node (lf 918828891447050372) (lf 3539321) (lf 1107999869891428408) (lf 918828891447050372)) (node (lf 25841409253391) (lf 7896026204447548293148) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 9298023803242437673012) (lf 1679437) (lf 1679437)) (node (lf 59930162339885) (lf 1098953083653980168) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 117110136348821) (lf 10940039198) (lf 117110136348821) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 7896017198347805163550) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416787) (lf 9298113881832055013440) (lf 16443416787) (lf 16443416787)) (node (lf 1112522164304265398) (lf 9076861010750892507148) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 855771350710796430) (lf 864791194952532022) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499755) (lf 900825489865244736) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 140747891343368) (lf 8389402717) (lf 8389402717)) (node (lf 3195157) (lf 936856484699471894) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 1153055656032239652) (lf 4764917767)) (node (lf 8560081976655523119240) (lf 7526983236581629083676) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670172895966150788) (lf 98967723868206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 828759098861748272) (lf 16443613413) (lf 16443613413))) (node (node (lf 86871016292486) (lf 783715955829489692) (lf 1153049061109858372) (lf 86871016292486)) (node (lf 105015240155279) (lf 9298077833243826683932) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301381) (lf 9298113875234985246772) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 936856483759947784) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14429708439) (lf 810742495423397932) (lf 14429708439) (lf 14429708439)) (node (lf 1098979476296204436) (lf 8265060166213724373022) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12618104422856248672278) (lf 1135019264605536332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719085) (lf 936838891976294414) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 319523) (lf 1008911880586788928) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 138549740404814) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 1098963530625744908) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 1107976775717404704) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 891820483057057824) (lf 1204357)) (node (lf 8412526040113757855906) (lf 13691543628) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581247) (lf 7527082324569524437036) (lf 1581247) (lf 1581247)) (node (lf 193520556818464) (lf 114359612375060) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 13490266249) (lf 3539297) (lf 8560172052492199690288) (lf 13490266249)) (node (lf 26941055082509) (lf 6715389547731715719196) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 7896125293534955274286) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 140750776918086) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 1135014318951071772) (lf 1099008065410072684) (lf 1543675923)) (node (lf 97318524526761) (lf 954855490583167006) (lf 97318524526761) (lf 97318524526761)) (node (lf 12322920480632667160590) (lf 1008906378532208694) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007157) (lf 738667307118886924) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 918841538044854318) (lf 1269787) (lf 1269787)) (node (lf 135801968418983) (lf 900814494748966956) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843413) (lf 123159530176596) (lf 1843413) (lf 1843413)) (node (lf 17249050849) (lf 9076861011850404134926) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 135253889826848) (lf 2483101701)) (node (lf 100617059360903) (lf 1008922871206674499) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744817) (lf 864785691690139692) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 107762541953056) (lf 1925349) (lf 1925349))) (node (node (lf 5167620109) (lf 3285391) (lf 7305793459875714990136) (lf 5167620109)) (node (lf 130304007577765) (lf 9297942725255005323292) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 7379517383576880857140) (lf 15638077641) (lf 15638077641)) (node (lf 128108541313192) (lf 1152999579059339272) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 12147925139) (lf 89620801503262) (lf 12147925139) (lf 12147925139)) (node (lf 16308920467) (lf 7084333437505344225310) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 7896125303430559924288) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 9002839847275296391180) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 990878240020267148) (lf 954862087988478004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719541) (lf 864790095776448564) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 738675560167014408) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 747680004065984534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 1153018272636338212) (lf 13221666949)) (node (lf 128104447402121) (lf 15033172035) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 8265096202707324796972) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 891802896575283236) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 3391869) (lf 1153055657374416952) (lf 1171471)) (node (lf 61026049777679) (lf 7379562406379015110684) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9298059832039456702516) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845393964) (lf 936839991085285384) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 47832446984211) (lf 1135014319085289502) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973740197) (lf 7527091324072197799966) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832803989) (lf 9298167925027583557696) (lf 14832803989) (lf 14832803989)) (node (lf 7852597305) (lf 738668406630514702) (lf 7852597305) (lf 7852597305))) (node (node (lf 8191210140077751713934) (lf 963870381587324982) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516139) (lf 12886278208) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 85221546655756) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 9076861016248450646038) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 1153018272770555942) (lf 11208302727)) (node (lf 1400875) (lf 8264852999531353325596) (lf 1400875) (lf 1400875)) (node (lf 47834057990151) (lf 7822239238048180518958) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547813) (lf 114361021718576) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206178758790) (lf 819744752848519196) (lf 1062963874557165638) (lf 783713206178758790)) (node (lf 131403384971431) (lf 1134992876326469660) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323533) (lf 123157382692916) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030076637231) (lf 8707754990291166740488) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 100615985488019) (lf 864785690750451747) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508519) (lf 963857187447881758) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134471) (lf 9298113888429124780108) (lf 14430134471) (lf 14430134471)) (node (lf 140754468897004) (lf 9002803819577788989454) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 1135023665605214292) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 85221680873486) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 891809487940616224) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1107993268392067104) (lf 1204359)) (node (lf 1368103) (lf 1135019269370642508) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490641) (lf 85222217744406) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 80396297311661228071944203) (lf 3342691) (lf 1153030368069730352) (lf 80396297311661228071944203)) (node (lf 90671650296583557193433100) (lf 7822194192156302082076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399367) (lf 1008901980485697582) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 1062977065811017832) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 878296495940796446) (lf 140753461969006) (lf 14161191059)) (node (lf 864788446912544936) (lf 6420241643651337650206) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123159329734856) (lf 9298113876334496874550) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852564533) (lf 882782497342226444) (lf 7852564533) (lf 7852564533))) (node (node (lf 1286299) (lf 1008901980485607470) (lf 1286299) (lf 1286299)) (node (lf 7010591510958326464662) (lf 1008900885806055468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 9298167937122211463254) (lf 778333) (lf 778333)) (node (lf 141304157438144) (lf 792714901499150356) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 1108013059601661984) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 14228676692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441922744) (lf 105564659515436) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 13959913504) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093899) (lf 3252619) (lf 936857586492817464) (lf 112710479093899)) (node (lf 1062946280693907620) (lf 810733700068573212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560226109437932765320) (lf 100067638165556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 738665108095631368) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537312389) (lf 954849988058832926) (lf 10537312389) (lf 10537312389)) (node (lf 31339638579221) (lf 7895990176750040891422) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 954868679756595264) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 1153030365653811212) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302559) (lf 1008905283517022260) (lf 1302559) (lf 1302559)) (node (lf 12953526455) (lf 12080971828) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 882790748243132424) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 1044917583901622294) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1153030367264423972) (lf 1006706695)) (node (lf 128105521160357) (lf 16912769148) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747322053) (lf 117659287601196) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1062939682415673380) (lf 7315693605) (lf 7315693605))) (node (node (lf 5301854223) (lf 3506557) (lf 1153030369411907652) (lf 5301854223)) (node (lf 91277957943850287122169870) (lf 7896071240443822080028) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153036) (lf 9298077846437966217268) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639725) (lf 936845488643506184) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10256777031044682629126) (lf 107214062026798) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101716973625493) (lf 864777995108745246) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1135017065582280776) (lf 134704470204565) (lf 134704470204565)) (node (lf 1024123) (lf 891790796242812942) (lf 1024123) (lf 1024123))) (node (node (lf 4362346527) (lf 1135007169977540662) (lf 4362346527) (lf 4362346527)) (node (lf 94905178124558540946620442) (lf 13423149128) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 792710508485935116) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 891802890870751264) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 936857585284857894) (lf 13355835527)) (node (lf 3154468875) (lf 810740302372831260) (lf 3154468875) (lf 3154468875)) (node (lf 118210990497927) (lf 7527136368864564609070) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 1107982275759226928) (lf 7449944167) (lf 7449944167))) (node (node (lf 2214715401) (lf 89620667285532) (lf 140751448621126) (lf 2214715401)) (node (lf 131404458745999) (lf 8265105201110486532124) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 7527136373262611120182) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 1071971069651173384) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 918828892922937388) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 7896161313535881281566) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650887) (lf 9298167931624653324364) (lf 16577650887) (lf 16577650887)) (node (lf 17249001711) (lf 1153022669206519822) (lf 17249001711) (lf 17249001711))) (node (node (lf 10773348927599370608674) (lf 1135012670153392192) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8389107757) (lf 1135030262674980960) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 792718756098211854) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 1098975073886666784) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335435) (lf 3277113) (lf 1062958370958917664) (lf 1335435)) (node (lf 10847144907794593103878) (lf 123158389325902) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738356228145) (lf 7527091331768779194412) (lf 35738356228145) (lf 35738356228145)) (node (lf 17248821457) (lf 1062934734277804054) (lf 17248821457) (lf 17248821457))) (node (node (lf 11476787339) (lf 3309929) (lf 1098992670099800112) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 6715398554930970476572) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512009) (lf 8265096203806836424750) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266164902) (lf 1108015261108060268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 810734798842003486) (lf 9076870070726705397868) (lf 7748434236364146507923)) (node (lf 105564995944616) (lf 7527046288075924013086) (lf 105564995944616) (lf 105564995944616)) (node (lf 15034097864) (lf 9298167919530025418806) (lf 15034097864) (lf 15034097864)) (node (lf 139104664576181) (lf 1098955282677235724) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286173) (lf 1135014320159031342) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 900815594260594734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 96767426125872) (lf 761883) (lf 761883)) (node (lf 3219847) (lf 1098959680723746836) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 140753326932000) (lf 9463472261)) (node (lf 101716168335525) (lf 1135023667417153620) (lf 101716168335525) (lf 101716168335525)) (node (lf 581699) (lf 7822338316140471222316) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 134150821412896) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 3408249) (lf 1044949475108126776) (lf 112711552835717)) (node (lf 1433647) (lf 98966515908636) (lf 1433647) (lf 1433647)) (node (lf 5302214667) (lf 7822284277342989189172) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 891787497707929608) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408773) (lf 1008893184392323102) (lf 14295408773) (lf 14295408773)) (node (lf 31339638464533) (lf 7084360459103108497438) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879364) (lf 1135012667535769664) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880247) (lf 1098992667683880972) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572614550798358) (lf 12080144436) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 100066833055798) (lf 12416622761) (lf 12416622761)) (node (lf 999920077649821850) (lf 1062934733338279944) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3408145) (lf 936845489583030294) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543626759) (lf 3408207) (lf 1098992669294493732) (lf 1543626759)) (node (lf 128104984289417) (lf 6346391615862070296604) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172896167502018) (lf 138550008840236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 114360350629926) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863667727) (lf 878288799225069596) (lf 1098992671441977412) (lf 43433863667727)) (node (lf 131403519221931) (lf 109961632350236) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724082829) (lf 1135006070466002996) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 7305739390291907379208) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282159251) (lf 1376419) (lf 12282159251) (lf 12282159251)) (node (lf 828761849185206420) (lf 105563719991326) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232641372183) (lf 123158724870216) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050675347516) (lf 1107963581577822222) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509830173) (lf 954868679756505152) (lf 6509830173) (lf 6509830173)) (node (lf 1466539) (lf 116559507521614) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 114359612309516) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 140748494503968) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 1107999868683468838) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 92369446354972) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 8265006131814288850990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 114362363895876) (lf 7986864231) (lf 7986864231))) (node (node (lf 3288440841) (lf 954870333855924252) (lf 1153051260267364422) (lf 3288440841)) (node (lf 8781505959783715651726) (lf 9298167905236374257692) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 105565330604086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395719213236274) (lf 8707908112678497615880) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237141) (lf 954870334929666092) (lf 1237141) (lf 1237141)) (node (lf 101717107957927) (lf 8265105202209998159902) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1135023662652096590) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248936127) (lf 9002902898769591320590) (lf 17248936127) (lf 17248936127))) (node (node (lf 99517413531813) (lf 13423370312) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 7527055302971760164908) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 114359612325902) (lf 1827031) (lf 1827031)) (node (lf 3375405) (lf 891813885987192864) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 1098979471933243424) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1008918477656555596) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 95669054717996) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348640) (lf 747682760227078164) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 13490004103) (lf 3473761) (lf 1153022671488221232) (lf 13490004103)) (node (lf 24741897609229) (lf 1134999475544096796) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 109962840309806) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 114362498113606) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225005489071439880) (lf 10940022812) (lf 1108013065641574504) (lf 1225005489071439880)) (node (lf 3288719405) (lf 864783498035593246) (lf 3288719405) (lf 3288719405)) (node (lf 61028197523471) (lf 8265060179407863906358) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880243) (lf 936826797213990924) (lf 16577880243) (lf 16577880243))) (node (node (lf 1515669) (lf 1135014320024813612) (lf 1515669) (lf 1515669)) (node (lf 135802102669479) (lf 783720904437121068) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255881) (lf 16912449614) (lf 15101255881) (lf 15101255881)) (node (lf 140753998954686) (lf 140751448162318) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1089541) (lf 3522875) (lf 129756331606048) (lf 1089541)) (node (lf 127005338443943) (lf 963886879429279828) (lf 127005338443943) (lf 127005338443943)) (node (lf 11806208975238779502624) (lf 9297978762848117375020) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 843843) (lf 101165472088096) (lf 843843) (lf 843843))) (node (node (lf 5167489035) (lf 3309933) (lf 9076897059339120836656) (lf 5167489035)) (node (lf 130303739125925) (lf 7895990175650529263644) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012101) (lf 123156980039726) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542568) (lf 7305541231908302716936) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10182836931262867980292) (lf 900827138461597726) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16308936883) (lf 94568603549726) (lf 16308936883) (lf 16308936883)) (node (lf 5839151123) (lf 109964048269376) (lf 5839151123) (lf 5839151123)) (node (lf 1135041812513980596) (lf 936845488911941644) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 85837127663781805736280076) (lf 918833285130903604) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362543159) (lf 11678318638) (lf 4362543159) (lf 4362543159)) (node (lf 1007699) (lf 698140414741495816) (lf 1007699) (lf 1007699)) (node (lf 3449251) (lf 1153030366190682132) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 140753998102560) (lf 11074117765)) (node (lf 128104984289447) (lf 1135024766928781398) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663171) (lf 1008900880974069804) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 17180876832) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828892453707914) (lf 3187075) (lf 140751448506424) (lf 918828892453707914)) (node (lf 61026049810471) (lf 8264961085922410414108) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 900818886755680308) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 1107960283042938888) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283269) (lf 10603749406) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593337380) (lf 8264952079822667284510) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916693) (lf 8265105220901695832128) (lf 14295916693) (lf 14295916693)) (node (lf 7986913385) (lf 1153055654421626892) (lf 7986913385) (lf 7986913385))) (node (node (lf 999886538786652302) (lf 864791188510081078) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499739) (lf 105564391194688) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 698136016963354636) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 936857584211116054) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3539285) (lf 6789194543922755797030) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 711654508266242076) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 7379517380278345973806) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 828759096714264624) (lf 15906676933) (lf 15906676933))) (node (node (lf 95667109314694) (lf 878297595318222876) (lf 9076861041537218084932) (lf 95667109314694)) (node (lf 131404458762415) (lf 954848888547295260) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323589) (lf 8265105214304626065460) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 8707745983091911983112) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12282159239) (lf 878300894926897196) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 112160789856286) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 7896161338824648720460) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224719069) (lf 1153011674090078222) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 352291) (lf 1008911876090257472) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 963886879764824148) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 1107970729880502284) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 140748628738080) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 114362363183136) (lf 1335429)) (node (lf 8412490009117514285188) (lf 13690830915) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 810742496161595436) (lf 12819292335) (lf 12819292335)) (node (lf 193520556802080) (lf 1044920335634071572) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 900812293645844612) (lf 3162467) (lf 1153029268558086192) (lf 900812293645844612)) (node (lf 59926672416805) (lf 7084324429206577840156) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 8265060175009817395246) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 127557308735592) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 92369916772382) (lf 1108015264664830060) (lf 3422724115)) (node (lf 106114751783085) (lf 1008898686111711262) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879339945998) (lf 12214452278) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679221) (lf 747674506507845644) (lf 7852679221) (lf 7852679221))) (node (node (lf 237595) (lf 95668451000366) (lf 237595) (lf 237595)) (node (lf 135801968418967) (lf 918828893258481708) (lf 135801968418967) (lf 135801968418967)) (node (lf 1745097) (lf 9298167936022699835476) (lf 1745097) (lf 1745097)) (node (lf 17249050817) (lf 1153055654555844622) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 17181573152) (lf 4630585349)) (node (lf 127005875364007) (lf 1008922877850550356) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197695665) (lf 7822284272944942678060) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990885) (lf 108856349032475) (lf 1990885) (lf 1990885))) (node (node (lf 5167751181) (lf 3342703) (lf 936856486981173304) (lf 5167751181)) (node (lf 130304007577741) (lf 6715425576528734748700) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 7527091336166825705524) (lf 14027399305) (lf 14027399305)) (node (lf 128108407095464) (lf 666607513789169672) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14295408787) (lf 86866653634590) (lf 14295408787) (lf 14295408787)) (node (lf 8929043885775664726162) (lf 7527055295275178770462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 8265060184905422045248) (lf 16309215443) (lf 16309215443)) (node (lf 1135041811574325428) (lf 936856484028383244) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 120956816408724) (lf 954862082686738484) (lf 120956816408724) (lf 120956816408724)) (node (lf 101717107974313) (lf 900818892795478068) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 747682759421771784) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 792716001010778134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 936849888569131044) (lf 13221798021)) (node (lf 101716705222821) (lf 15033983072) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681079912863791333380) (lf 116559775957036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 114360216412196) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301723147) (lf 3416479) (lf 1153056756886061112) (lf 5301723147)) (node (lf 91276186993368266130636814) (lf 7527136358968959959068) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124504285601153092) (lf 7822338320538517733428) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016824868412175078228012) (lf 1153012773199069192) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 47830836371463) (lf 94569275613228) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702591025331) (lf 8264961087021922041886) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443416773) (lf 138551351017536) (lf 16443416773) (lf 16443416773)) (node (lf 1693418338862825528) (lf 747675606019473422) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 2214846493) (lf 1008906383028650038) (lf 2214846493) (lf 2214846493)) (node (lf 516123) (lf 1135012670488936512) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 738675560435449868) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 792723697592205344) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 936849888703348774) (lf 13355786375)) (node (lf 3154485291) (lf 86871887822876) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 8264961095818015064110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 1044931880975925296) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739465) (lf 864780749122306076) (lf 1071971073811923014) (lf 1006739465)) (node (lf 131403384971407) (lf 8265096193911231774748) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 9298167918430513791028) (lf 130306960629957) (lf 130306960629957)) (node (lf 1648378493627318318) (lf 1153030365385375752) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118208171532435) (lf 864785697394393132) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508503) (lf 1008893184392675358) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650899) (lf 8265105227498765598796) (lf 16577650899) (lf 16577650899)) (node (lf 140754468896988) (lf 1153018271159943182) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1400995) (lf 12885450816) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 1008923975550238806) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 78073580224526) (lf 6510338127) (lf 6510338127)) (node (lf 3326245) (lf 114361020842016) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 140750642249760) (lf 1335431)) (node (lf 56628540137479) (lf 117653516173379) (lf 56628540137479) (lf 56628540137479)) (node (lf 1564847) (lf 98967589650476) (lf 1564847) (lf 1564847)) (node (lf 15101305041) (lf 792718756635082774) (lf 15101305041) (lf 15101305041))) (node (node (lf 9597722763) (lf 3178857) (lf 1044949474571255856) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 8264916049926136627228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035271) (lf 11677581358) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 783715955963707422) (lf 140753864622196) (lf 12013723795)) (node (lf 97318457409704) (lf 6641602572536254922782) (lf 97318457409704) (lf 97318457409704)) (node (lf 123159329734856) (lf 8265105215404137693238) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852433461) (lf 891789696731185164) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302683) (lf 1008913530592428078) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925158) (lf 11544100908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 138552827412566) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 882786895388737556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 140753058463776) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 1135023662652096547) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441922736) (lf 9298023798844391161900) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990887) (lf 127553751547936) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835723) (lf 3277175) (lf 8560181064089500958776) (lf 112711552835723)) (node (lf 1062946280693907596) (lf 7822230220953321111580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1663051) (lf 9297978767246163886132) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 792708304429383688) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147990677) (lf 954870333990141982) (lf 12147990677) (lf 12147990677)) (node (lf 29140480991253) (lf 8264925058224903012382) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 963875879145553984) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 1044949472155336716) (lf 7986667575) (lf 7986667575))) (node (node (lf 18144022421519) (lf 1008905279020490804) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416639145) (lf 1135006073419169844) (lf 12416639145) (lf 12416639145)) (node (lf 1728715) (lf 891797947497889800) (lf 1728715) (lf 1728715)) (node (lf 3358987) (lf 1107967979624333334) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1543577607) (lf 3490125) (lf 1044949473765949476) (lf 1543577607)) (node (lf 128104447385737) (lf 16912449603) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907840344261) (lf 9298122878036193493036) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1071946881670430756) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301985295) (lf 3539325) (lf 1044949475913433156) (lf 5301985295)) (node (lf 91277957943850287122137102) (lf 8265006121918684200988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285601103884) (lf 954862082686828596) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307900154029) (lf 8560081958509419560968) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10256777044238822162438) (lf 112161461657676) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702591025317) (lf 7822284265248361283614) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 116561655005256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007731) (lf 114358739009550) (lf 1007731) (lf 1007731))) (node (node (lf 6509830175) (lf 918839882200670272) (lf 6509830175) (lf 6509830175)) (node (lf 1564851) (lf 1135017068535447624) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 828747552983023628) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 114360215437344) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 1153030367398641702) (lf 11208417415)) (node (lf 11745468587) (lf 819747501627588636) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 864786791201767470) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986815079) (lf 1062950677531951160) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288457225) (lf 85767142006812) (lf 8707908146763358076998) (lf 3288457225)) (node (lf 7010555477762724118670) (lf 117658213859356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 864791189248278582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877742) (lf 1098992667415445512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551422750854) (lf 918841537910636588) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93694038668630720082395158) (lf 8265096195010743402526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430036119) (lf 138552156323916) (lf 14430036119) (lf 14430036119)) (node (lf 17249001695) (lf 9002893891570336563214) (lf 17249001695) (lf 17249001695))) (node (node (lf 10773348923200854310916) (lf 1135012667535679552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389107741) (lf 16912810108) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 828747553117241358) (lf 6375989279) (lf 6375989279)) (node (lf 3260711) (lf 1107982273275625504) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 1098987168514752544) (lf 1597579)) (node (lf 10847144912192639614982) (lf 1335374) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35737953509409) (lf 7822239236948668891180) (lf 35737953509409) (lf 35737953509409)) (node (lf 1153045214564942032) (lf 90170355646496) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624270987) (lf 3342697) (lf 1107999869354557488) (lf 13624270987)) (node (lf 97318390292645) (lf 7084333436405832597532) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 116559910174766) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1108015258960576620) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 878300893987373086) (lf 9076897092324469669996) (lf 1220629)) (node (lf 1466419) (lf 774706002561171486) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 138550679928886) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461525) (lf 1107962482066194444) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 18143888187405) (lf 819754099167117364) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 918829992770109486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 129752774959212) (lf 778323) (lf 778323)) (node (lf 3260675) (lf 1107966880112705556) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 1108016358136594464) (lf 10000343173)) (node (lf 92919941079177) (lf 1008923975214694486) (lf 92919941079177) (lf 92919941079177)) (node (lf 614467) (lf 7896125292435443646508) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 135247849324571) (lf 1925315) (lf 1925315))) (node (node (lf 112711552966797) (lf 3424633) (lf 1062963873617641528) (lf 112711552966797)) (node (lf 26941189316623) (lf 9297969746852769595420) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 7896071253637961613364) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458493610) (lf 114358336356360) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14295670933) (lf 1008895937332641822) (lf 14295670933) (lf 14295670933)) (node (lf 64325255864357) (lf 7527082316872943042590) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544200348022960848916) (lf 7896161332227578953792) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577781975) (lf 140751448145932) (lf 16577781975) (lf 16577781975))) (node (node (lf 86441664369572614550798350) (lf 13087703092) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953526441) (lf 1008906383364194358) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 1071941932593037320) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 9002803823975835500566) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 1107999868549251108) (lf 2617368583)) (node (lf 128105521160329) (lf 6420178592157042720796) (lf 128105521160329) (lf 128105521160329)) (node (lf 7822338331541218279556) (lf 7379508373079091216430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 1062940781927301158) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 92369916755996) (lf 1107999870696734788) (lf 96217938911371)) (node (lf 105015240155303) (lf 7822338307344378200092) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886871749) (lf 7896161325630509187124) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 936849886690082824) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429642899) (lf 1597608) (lf 14429642899) (lf 14429642899)) (node (lf 1098979476296319140) (lf 9298023791147809767454) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426780905495) (lf 138551887888456) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675216444) (lf 140747018076174) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 53330676293661) (lf 963875884313002048) (lf 53330676293661) (lf 53330676293661)) (node (lf 1466523) (lf 117659019165774) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 1044920335097200652) (lf 16980353237) (lf 16980353237)) (node (lf 3440927) (lf 828753594659684384) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3318163) (lf 140751448358950) (lf 1122313)) (node (lf 15772016811) (lf 954855490448949276) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 105564793733166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 1062957274601717828) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288604685) (lf 963859940924637212) (lf 1153055658313941062) (lf 3288604685)) (node (lf 8781505959783715618958) (lf 138548935098396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 9298023804341949300790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1153049057083326472) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416376969) (lf 11544059948) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669491) (lf 117658348077086) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 1008923970718318670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577847519) (lf 1153030365788028942) (lf 16577847519) (lf 16577847519))) (node (node (lf 95119098552453) (lf 112155421147203) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 783720898397323308) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 1044920335231418382) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 114361557778464) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1106053) (lf 3457327) (lf 1107986671322202144) (lf 1106053)) (node (lf 125906229502117) (lf 1008918473160097859) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 9297942734051098345516) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348640) (lf 792718756500865044) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 11342520453) (lf 3490145) (lf 7305793455477668479024) (lf 11342520453)) (node (lf 59926403964965) (lf 6420241642551826022428) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 9298059828740921819182) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1062958374113345606) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225005489071423496) (lf 10469531676) (lf 140753059315816) (lf 1225005489071423496)) (node (lf 4362477615) (lf 900812295054622750) (lf 4362477615) (lf 4362477615)) (node (lf 12322920488879339946054) (lf 112162400469046) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16309182643) (lf 666609712812425228) (lf 16309182643) (lf 16309182643))) (node (node (lf 1515657) (lf 810743601377476654) (lf 1515657) (lf 1515657)) (node (lf 135802102669463) (lf 819749701456150572) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843415) (lf 8265105231896812109908) (lf 1843415) (lf 1843415)) (node (lf 140753462083774) (lf 1153049057485979662) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 872488965) (lf 3350935) (lf 130855843250208) (lf 872488965)) (node (lf 100616656707719) (lf 963886874261880899) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806208975238511067168) (lf 7379562415175108132908) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 106994141370981130044981282) (lf 101163324604448) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1946263557) (lf 3342701) (lf 1153055656837546032) (lf 1946263557)) (node (lf 130303739125901) (lf 8264925057125391384604) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495625) (lf 9298167915131978907694) (lf 13490495625) (lf 13490495625)) (node (lf 1049465172316979368) (lf 936825697433911304) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10182981059645083369476) (lf 918823944785068062) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388627) (lf 9297933719155262193694) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 9298059838636526469184) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513849524) (lf 1153018271025725452) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 121506572181645) (lf 918841538447507508) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543157) (lf 1135002774884286510) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 85221278220296) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3482023) (lf 1062963871201722388) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 936839992964333604) (lf 13221601413)) (node (lf 101716168335497) (lf 15033172003) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728707) (lf 1135001672419491884) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 792723704772952100) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 9003074058645175894072) (lf 7527046286980775231620)) (node (lf 34637770711055) (lf 100066027552796) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 7822320306140008218676) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 140746615422984) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7822230220957683957892) (lf 13087522846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337364) (lf 98966650126366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 117660629778496) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913337) (lf 675618011578810382) (lf 7986913337) (lf 7986913337))) (node (node (lf 999903581552459926) (lf 954863187500105782) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1007677) (lf 954868685393788992) (lf 1007677) (lf 1007677)) (node (lf 6241820749) (lf 698139315498287116) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 1153030366324899862) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 936845490656772134) (lf 9597689991)) (node (lf 8560118009301034123400) (lf 7822131141761518780444) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 47834058006599) (lf 7527091332868290822190) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 882802294390292528) (lf 15906676901) (lf 15906676901))) (node (node (lf 95668115988618) (lf 810737553593761820) (lf 1153051260133146692) (lf 95668115988618)) (node (lf 131403519221903) (lf 1008892084881047580) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 117659824472116) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 1153029265873731592) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14429642887) (lf 819749701120606252) (lf 14429642887) (lf 14429642887)) (node (lf 34638441930791) (lf 9298077834343338311710) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104422856248573974) (lf 8265096220299510841420) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224653533) (lf 1153012773601722382) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 417827) (lf 1008913531800387648) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 1008922876038611028) (lf 4362575901) (lf 4362575901)) (node (lf 9298167940976408625308) (lf 698139315632504846) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3227941) (lf 828759092217905184) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1044942872669356064) (lf 1597573)) (node (lf 8412526037914533249156) (lf 13691805772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 7822230229749414133804) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 1062934734143586324) (lf 15101321425) (lf 15101321425))) (node (node (lf 1138699) (lf 3195235) (lf 936857585955946544) (lf 1138699)) (node (lf 59926672416781) (lf 7527046286976412385308) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 112161863598126) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 129756331991148) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 107213659291678) (lf 140753327751276) (lf 10134659219)) (node (lf 106114751783081) (lf 11275583518) (lf 106114751783081) (lf 106114751783081)) (node (lf 12322920488879339913230) (lf 8265096208204882935862) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389566549) (lf 792710503452639244) (lf 8389566549) (lf 8389566549))) (node (node (lf 253979) (lf 107214061289518) (lf 253979) (lf 253979)) (node (lf 135802505322663) (lf 94569274916908) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843401) (lf 138552693194836) (lf 1843401) (lf 1843401)) (node (lf 17248821441) (lf 1153056754067488782) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 1062977062656868384) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 14228414548) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115624272048) (lf 7896071249239915102252) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876163) (lf 108862053597216) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3482023) (lf 8560172056890246201400) (lf 42334217805837)) (node (lf 130303739076749) (lf 7084360458003596869660) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 7896026217641687826484) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 675614713043927048) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 107212987547678) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 783713201815928862) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 112163071557696) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 936857583540027404) (lf 2023543) (lf 2023543))) (node (node (lf 120956816408716) (lf 963869287243235380) (lf 120956816408716) (lf 120956816408716)) (node (lf 12416639157) (lf 954862088324022324) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 792718755695558664) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 891795194289324054) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 936856485638996004) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 1135030262339436640) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115941660810297348) (lf 9298113870836938735660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301723143) (lf 3441021) (lf 936857587298123844) (lf 5301723143)) (node (lf 91277957943850287122169894) (lf 864776895597117468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249052438445024641036) (lf 8265060178308352278580) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429788191944442740780) (lf 7231916385199915925512) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 47832447049751) (lf 107213927809068) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322573477) (lf 100066161770526) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295802005) (lf 954873077803106376) (lf 14295802005) (lf 14295802005)) (node (lf 206716105818168) (lf 792711602964267022) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 35736342749213) (lf 12215148598) (lf 35736342749213) (lf 35736342749213)) (node (lf 1007679) (lf 109962437705800) (lf 1007679) (lf 1007679)) (node (lf 6241755165) (lf 747682759690207244) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 828752495148040224) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 936856485773213734) (lf 10134610055)) (node (lf 3020251147) (lf 9297870667660967264284) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 100067235512366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1062946279485440048) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2214715405) (lf 878307490923020316) (lf 1098992671576195142) (lf 2214715405)) (node (lf 105015105872015) (lf 116558702215196) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 138550545711156) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 1044949471886901256) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985488007) (lf 878307491996762156) (lf 100615985488007) (lf 100615985488007)) (node (lf 30239992635415) (lf 10603839518) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134423) (lf 117661435084876) (lf 14430134423) (lf 14430134423)) (node (lf 140754468831452) (lf 7305739393590442262542) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 1466531) (lf 13087801408) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 14362673238) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 738675560569667598) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 1044931877552914464) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 114362497417248) (lf 1597575)) (node (lf 10846928735012479320070) (lf 123156241842254) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1564831) (lf 9297969755648862617644) (lf 1564831) (lf 1564831)) (node (lf 17248821469) (lf 114359612391446) (lf 17248821469) (lf 17248821469))) (node (node (lf 11476770955) (lf 3211625) (lf 1062963873080770608) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 94568469331996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614601) (lf 1135002771931119662) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 1099008061853302892) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 878297595452440606) (lf 9076861061328427384936) (lf 14161207443)) (node (lf 105564995961004) (lf 6715389548831227346974) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027423944) (lf 117659958689846) (lf 14027423944) (lf 14027423944)) (node (lf 68727329169461) (lf 114358604791820) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 11678277678) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925142) (lf 1135001675372658732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 138553498501216) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 114359141662740) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 1099008059235991584) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1135023665269669972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441873584) (lf 7527172396562072010796) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892547) (lf 129752774836256) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049477) (lf 3342711) (lf 9002902921859335503928) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 7896017197248293535772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 7379562419573154644020) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 828737101985218568) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295474325) (lf 963857187447791646) (lf 14295474325) (lf 14295474325)) (node (lf 64324987412501) (lf 95668115193886) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 1008911876090347584) (lf 64327672045589) (lf 64327672045589)) (node (lf 13798700558169410289718) (lf 1062963870664851468) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 86440483642843358226989070) (lf 1008913530995081268) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 106115288703145) (lf 864791195288076342) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 114359612276744) (lf 1728667) (lf 1728667)) (node (lf 3391755) (lf 140747554947094) (lf 3391755) (lf 3391755)))) (node (node (node (lf 2617319431) (lf 3539277) (lf 1062963872275464228) (lf 2617319431)) (node (lf 101716705222793) (lf 16913031292) (lf 101716705222793) (lf 101716705222793)) (node (lf 125908377247941) (lf 123156845821996) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 792724804284579878) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794827) (lf 3383707) (lf 1062963874422947908) (lf 43432789794827)) (node (lf 97318524510375) (lf 105563585773596) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 1008905279020580916) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 1153018270757289992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777044239291965446) (lf 116559507521571) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134702591025301) (lf 7896071241543333707806) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 9298113886230101524552) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 1071934784021987342) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293663) (lf 918841539252813888) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564843) (lf 1008918477992099916) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 882790748511567884) (lf 16980386013) (lf 16980386013)) (node (lf 3522845) (lf 1098968476816801824) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 1062963872409681958) (lf 13355901063)) (node (lf 11611234443) (lf 864783497901375516) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 7822284274044454305838) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 1098979474550980664) (lf 7047274567) (lf 7047274567))) (node (node (lf 3288604687) (lf 954852741669879836) (lf 1153049061244076102) (lf 3288604687)) (node (lf 8781505959783715651750) (lf 9298122869240100470812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 7822284278442500816950) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1990771) (lf 1107999866670202888) (lf 1990771) (lf 1990771))) (node (node (lf 10134659209) (lf 94568939372588) (lf 10134659209) (lf 10134659209)) (node (lf 93696104730989123407855654) (lf 116558836432926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650839) (lf 963886874261880910) (lf 16577650839) (lf 16577650839)) (node (lf 17249001663) (lf 1153029266276384782) (lf 17249001663) (lf 17249001663))) (node (node (lf 10773348927598900822020) (lf 109962102161480) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564735) (lf 6715398563727063498796) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 882790748645785614) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 140749299908640) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1107994367903711264) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 639043) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 96716463925156082222497824) (lf 7896026213243641315372) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 843877) (lf 96760244731931) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 140751448440880) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 7527055294175667142684) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 9298113871936450363438) (lf 14027399365) (lf 14027399365)) (node (lf 1621353597059760200) (lf 140753327317100) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 29139004465171) (lf 864780749256523806) (lf 1153055660864077932) (lf 29139004465171)) (node (lf 3691421747) (lf 7822194193255813709854) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 7527172407557188288576) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 140746883858444) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85835946946058649289785356) (lf 864790095440904244) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1515577) (lf 95668786544686) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 698134917183275016) (lf 778315) (lf 778315)) (node (lf 3293443) (lf 936838892378947604) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 140753461166112) (lf 11074084997)) (node (lf 128104447402149) (lf 14362001475) (lf 128104447402149) (lf 128104447402149)) (node (lf 680003) (lf 8265060173910305767468) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 135248185573408) (lf 1925283) (lf 1925283))) (node (node (lf 774704907278172292) (lf 3449251) (lf 1071971072872398904) (lf 774704907278172292)) (node (lf 61026184060967) (lf 7084369465202851627036) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 8265006135112823734324) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1044909887320227848) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 1008893184392585246) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864341) (lf 810734799580200990) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 8265096213702441074752) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781943) (lf 8707908114877520871436) (lf 16577781943) (lf 16577781943))) (node (node (lf 86441664369572064459407374) (lf 1135006073083625524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495992488) (lf 12215189558) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321749) (lf 1098963530357309448) (lf 6510321749) (lf 6510321749)) (node (lf 3522833) (lf 1153018271696814102) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764852231) (lf 3375445) (lf 140751448342564) (lf 4764852231)) (node (lf 6789194545579406164104) (lf 6641539521041959993372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412634141899923931268) (lf 7896017207143898185774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1071947981182058534) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911367) (lf 107213659275292) (lf 140751448604740) (lf 96217938911367)) (node (lf 97318524477583) (lf 8265060165114212745244) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 8265096207105371308084) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 8560117987306438590472) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671546503) (lf 783720904101576748) (lf 10671546503) (lf 10671546503)) (node (lf 1098979476296319124) (lf 109961766567966) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104422856248672326) (lf 954875276826361932) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020088513050138345532) (lf 7231862345302922264590) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6510092321) (lf 963875879145463872) (lf 6510092321) (lf 6510092321)) (node (lf 1400987) (lf 123156577386574) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 1062934733606715404) (lf 14832803997) (lf 14832803997)) (node (lf 3473695) (lf 891803990382395424) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899020805) (lf 3375457) (lf 9076861025044543668262) (lf 4899020805)) (node (lf 8633859947400709554314) (lf 963862689703706652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 9298023799943902789678) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1071964473856475204) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288604681) (lf 963856087936163868) (lf 1153056757825585222) (lf 3288604681)) (node (lf 8781505959233624260750) (lf 774711505488019486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 109963377180726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 9076861008551869251592) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237129) (lf 11543273516) (lf 1237129) (lf 1237129)) (node (lf 105015777091751) (lf 123155906297886) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101255893) (lf 14362001486) (lf 15101255893) (lf 15101255893)) (node (lf 16577847487) (lf 1062963870799069198) (lf 16577847487) (lf 16577847487))) (node (node (lf 125905692598437) (lf 954875282128011340) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 7822203208151649861676) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 1062934733740933134) (lf 1826975) (lf 1826975)) (node (lf 3457325) (lf 1044936275599491104) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p38121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7c1ee87630f26102c22086630e161afc2a6872d09e610bc155831106b6012c230858915062fc45fa8bef0bd6076c92f44f386aa10b415842a58cc61d8c36f86e10ef21dcc3bd84f324aa0a94150917d07c21c0439187250a920c848b086450d22493c188858d177e160c5e98bef17c2119c92c5251800a1f8c4628794a48b235c40e42a58cc61d8c36f84f324aa1b8492883db04ea0a9437a8635248949861fd8420a4bf17448e285d10eb149761f38422a4b71cd445ec8cf0e9e1e963d288bca4b31cd4878444d88721132784c03100723c2292bc8c5108149562d785b909ed4946279877b0cc61d8c37092510561494e0f081f4a4a3198c1f08701069e1c92927c58b0f251e6e41c879b2493225c34f475b8ea61d6a921c0f901fe3c92279c7790cc61d8c36f86e1055a02ec15784e1016a13cc15392430b7648fc2a18722a4871dec0cb92490c6a19043218023248601ac033924ca487490c719524d85ea1bd23acc7530eb1492e3a983ef0eb549261ee92458e461c942a8924506b5491e34386a2a48b162c1dc8792a48739ac07f8db6a483455437a46ff85420f822a3c7630cc6137427687790b761bfc2a38722a47f1bfc2dd523d8676193c01a81f6a47709d404d80e0a4733c5c0788f54a46f1c843b65235896e1704267523382c617f40e540c98bfe105c3c340c5818a00240645231881e4512917c5fb0e821e12916c18f0806036c0de522b87f6480a914c71d0e321912913c3f30d8a1d7a912c3e90b8617ac0ef92238c121094910c887111220c290fc195038d486e2fb921a89ab09d418682fa89a313442cb84d4a43b16fc301521b8f1e48662058786a42f158c90ad1a70fb9484e2f0876ea4231db43b786fd0cc619128f6c04b08b93f7e3d78faf800a1e6c3cc4fab8d72130223ec07708f93d4e186842e88fb110c2bd869508f93d1e20a8788845f197c22d40e980aa015c02c805300a203e407d80e91ea63ebc7f58fdf05be07ac90590191e8e1a5c80f87491ff609041c1822e9e8f482c80c81eb242208dc7fd83910e92407a709c64f03e903a607d80f900aa015c0298051088647b47098f471f563eb416f869901d211f48df85fd081e071a8f6c0fb01f2015c029805123da3fb47aa8fe105be1a6490591bf2422408c1c88ffd0e9240aa908c1eb2421479e22191e6a42309041c18234a41f10443c1520d8ae611ea905c1eb0d1a09141195209872247ba903c32907c148161908394a4070fa42125201867e416a8f6c051088647b28ffc49323bd47f622081e9009a008a8fdc34f07c147e624791e8a3ef139428b51f5918e1f0a700ce010b7547ce3f28896a3e319b4026845e907b21f441e47e5918e1f928f7c6fd0e8547b62ba849308ed47ae24a91e98d16477a8f3c575092611ea3f6c5730e851e8e3d187ec813f066404f51e585ba0b5c1f051e3813a038a8f0c44308ed477e2218478a3bb1a6417b51d5888647523f0c1fd00451eae3f086090f56222a3ecc5ef0bea31120a0c1410fb1476e28487a70fbd476616f8264a3af08dc34986970f11475634c8478a3a71a5c11a51d183d608da0d7c5d9035d473e2f685c50a12182442cc8590283235c43f4131828204c401151cd825a04ec01151cb8e0a1d0a8e4c27505f506b62ef81aca38f110c23e51c5a35218228e1c3bd062210ba8e0c4430d3211f28d1c193234546fe0f58699046d46f66b8878f1a5d46ee0c981aea37335c43c58d74a36f235c42c51b5824e20ec3e2c8ab0f89228e45988a2a3671bf439151b19b2e1b7462b480f8f56203a8d7c8c7107146b634c8234a35721fc433c8d710cd21763e788808f4f1e9c42e47fd919a1ff28d4c8cb110121be444886ea33b06548ce51a78f4a21aa8d2c1932339468e2f181aea34320f443e87eaa25f178c897519f901a22fc3e8519d8bca06ba8cdc839118e225a8ccc1950332038a8cbc71107de1d728cac30f2305464e26c85baa32309d417b518f8d121a8a356c2750db607fc15946ab8d5618a4356518d8562462e1f081f1063a0d128c4c7a911a5461e05086bf22f54616465917187da45c28c1c3bd085d46061dc842ea2ff0f6c17f517d83da07bc1f0517b84ea0ad28bcc7ef118a20da8bbc309187145d625f85baa2e71b743b851478ea6451a8b8c7530ba21c443ae516f87f245228b6d151084545ae3d387bd020545a641587cf919a1f3a8b3d151084145960fd82b08393037c0e451639056202e466880aa2c3111422385baa2bf148429f515d8a42158a8adc0bb040a0ada8acc34b22a9455e190915584ea0f828a9c18d0ba2068a8a8c8cb1055453e09a8428a29b074c5af514b83f60c62632c3fb07f231928a4c31f06f1451e2e8875ca28b06540b081c6a287197435151418cd2118289fc7e3111b23143f740e781ce004407448338f5620ca3cbc797111a189a403c8af100d200e46b8802a27b043c011513b832a072289cc20104c9232e46688caa26f019c0715135905244ce46b87d8a2630edc217512f832602f40d747d587f60f9c0c68303084a02a441881a50f531ea43ea512d831a02a40d2912b82061f3c46687baa25317b430441ad832604dc0d651278c7618cc0ca81c702c605843a14429832606b2213c4290782109a892c18d0b8a0f9c0ee81a28c1b063c2f783fd0375182e30685930c15448e35e83df0b75) (ReplayFast.packedGroup 6 0x55c15d81b3253d4dd638283e0a6e7042c0aa537183664a22277c4ef00ae014c8238f6326d24d8a991cf2101f23f52340c2590d5513be3409051265e13bc82e9323208e4dc49b68fb8a6e31a0c0f1837326df4b4c10e536d8d16110c9b6532f8d16110c016932ea6db126496b536b9ec64da616f920aa65718dc31c80228d030164277905d2646411c9958fb925fa13bc82e80592646411c3408fd501e603e47b18f21012a02049b3c1e30f6221f43fb821b267f0aec072532b88760dcc972932526074c0c4235323a6c6482c16f888f9ec61bae0798fd489df4cac9b1868909de196c993904700ae1bac98f805701011bae3d787b30f62231c413887d111e21243fb86eb24fd4c4e278845e89df4c4c99544df89de137c2dd531d8cbe4cfa989d323208e015c82b931f01021ec4989887d06ca4c729b2c53920b54c8e991932ba0a24836221868909324832991c1eb20ae1a2402c936504664c8c98f8080a6470aec02c87b3104e212445692b1209203d47b182f126454ac6958932b20b219f493d5365848a4d8e824936181fe3f529afc2d90542026c13f535d8d1a1a929adc65520b54d6638083e0a6af0e2c1c783e0a6ab1a2c35248b7904e22da9a9c6890d494d460f58234a3f347e4827534f8d16123c32f86a8a69b154c1ab8728a69706047dc5349830a3e7a9a3c2bb0d16196c352825920920afc9949058a66f196c99b534583c6015c942c68325094d0e35986e2a68310541f0533f891e1a8a99ec38504694cee21c802d089d4ca635986f4a63b1fdc99246eb8d0a078c10d82bb08761baa98cc44126391bae34493190c761bdc31386eb26514ce632d868d266f092435252f7a5ee1b7a99ac6fd0ec61c8a999c7cf0fb54cc613e83e0a65f413c2478478a4e349c441c532d8d16110c24c8478a6574ac416f90590a0a3d8a98ec04b26394ca637a9058a64f0914352532583c61a1410e40d782a200140d9808f01ae03ac7b15323a0b21abc33e86eca63f00940168029263d4c8620b85ff0f094c7e7cf904f0a9e110432f931d894a1182989c68926254c6e15e821aa63310ec0f18685043a11bc1b285570e854c5e15d80eaa6271a140f1843b0f5e1ecc3d888c7104e21f444788490fee11bc10d855705764c4a98ac8472606086a989c7430c761bdc37a86270d5e4162988d059260f1dcc82f52b185c2482a7b4d2b11faa3da498380f3090a3d8c03990509ed34ac47b493079d924bc482d874b260d3da67ea805101e63d8c038807300de411c7b4930da61a2314987c8950d3d4c360f187ef04360aec073930b882e17fc90f52af83c64aba971c007002e19a42a68460a563014482792b11d9200b42438fd501e63d8c03880731ed241449719300a61302043d98827113a1a7a14fc29f07c14b260f1836902a24b2410e52b1a09e01b482880671ec601ac8238f6900a24ac2983c18720994c163a1868f24354c0e43e87f6a563078c24092b12603120434f52ff800e004432490570c9a0ab482784f101854bf67ea82e380523e7c087802d209e110497480251c9a03fc07990491ec6025401181ef03da0f840e082e3253d4bee15f821aa5f31b8497bc63b0e454bd619f8126a5e74a247b151d580f24752963d2e5258e0552978c6690a9a13ca8a0c44122814bbe02a815500020202976c37325a14bae326904ea5d300ac0138f20a5cf10ec2378153258f4b1c42252e58d02157423752e391364b8604092df90fa1ec21cdc69500da11ea1ccc39907aa0e6a96ec03b25394b6e32e86a8a47b078491e52d98e460c9437352d183c64b4296bc57508f54b560f1821b25a749cc04052d18cf2018410e52cf888611d2966c1e302160da410e92cb82aa4b263fa92c791561f22962c07308f14b0e100814506c546b603c91aca58315cc23a52bf8942197c35152bda576330c1f98c08a5770fa41f183e5182d1cb62d484110f091c9e1fe85ef24451b9e396862d0e4d1b96373862b0dc94ae6256861ca56f1d4c2e680ad244e1b1414c92b591a21ffe45787fea5671c4438a8d42a563225446292af8fde210410d80d524fd4ab63368210a557025405f52a98dfa1c921c0c38106fa0f82953c40d07254a960568adea523209c44e4f698cee19e483941f583c200c414881f49e0b4a4478280fd1ed14a8e0a1835ea5430254072529f812a038294ec09501854a6e8be83e10e0a0cb2922c3d3248a23220e3c5ff038d08de34b823689ab101c26a529981ca09dc04a82b6a52f0c4494ac40b08694a4e1888434904b0f4c41a8824902b22fc40a529181ee03bc792528f812a0302946c19903260302945c5290e114a2604a80e28a8f151c84a528783da09dc011528586d60872941c407085d4a0600a8644a4ff1a1493d527d8d261bd293dc43b08d949e621d806508dd49de19083e0a4eb07ac3498644a4e722343d6456f822e15bc2985271918e1eba937c5410b7549b634f821b111a2252935c7790b7549a607e8f3aa4cf039c03d526580260064071526384ea0bd292cc53b24ab233c431c8bf10c5151e84d8745213913ce22084a700821182152c6630ec61b7c15284f10dc244bc279878f0a8e1534391863524aa496437a525f894a1a8a92cc30b1c662a0c0ec8bcaa4ab15341ef8441056201342c7846089e713c489784f30a8d493e57c81cd16fd2f8634386a489e7)) (q (ReplayFast.packedGroup 6 0x3b2402c846f108a22ac3e48841118a1eb4423887d11360204977802d00520db48278f9f20ba153c94840d782ae1a74132904d1d92016498f904901ae01d49be88270f664bf602c92fca6ff0e443e3537d82ae21249bd9055a59a188e03a81eb072208da06bc1570d3a09948268ec900b2035c040802d00524ba48278f9f20aa4b3498f90490d2e188c3e3537b85be0b847b1936f20b14de698f904902ae4bfe97f8f688f8f055c3a587430dfa416a311ce4d04420e3c1c5829f02ae1d2c82d905f0dfa19a4391878d062d035e0ab869d04ca3b2402c843b1f721ecc413884925ca417434b889d209a19dc3a5905b0dfa1d0c1b282270442035c82a929081af3b2402c87b3104e21240ab8677087611b43d688c50f8e22743d788c70f323ee47cf80290216035c311869e870707ac1c152fda5fa020297dc1e325f54dc603b8476a6db1d2c82d536180ae4d840f59046a6cf169c435c86b117e21da9b0c05700aa411c7dc8383870646b29a9c67910714d3e03991c6a69b193499ec6730d3d4cbe3a2905ca6471bf4334934ca6271a5c99e47b78a1a024c42d88cd0f6d497e8f7925ea59b1d2482e529182ae1a7c3a586470c92416c989905ea4e300a4040525fa0b6192c34f46758cea1a7a905d2910f6548060149308a0ab055c242843b0a66153c905904f005a113c459d27101011bbe03b936c8a8b15142dd46eb8d161a8a2bdc44300ee15ec23d468180c24b3223cc68b08e3110c23c415788e24154345815708fe110c340847980da11e2340cec908e24d4c238815708fe47a482a447182ae11fc82a86811d924d3c82886eb0d023b2403590470d0a019c7b180691f72014421d9055209a12743fc882710921bbc343868920b24174282855d08e11bbe45986ef209122ce3408ec902ae11fc90090548ddf413482a86ef20ba4cbc45946ef8dd6014482886811d9201a47dc806b208e12743fc8827115a019c7b182bd0d0a4154459865b20ae4c4428286af0ddd22ce0ab847f0d464152340c6eb20a2055c23f90550906413c971931920b63e7c92f868d0d12411c82e8747209a1a04824888f1f7201bc07a8f629143231c45046eb8dd64c8c340d05502ae11fc34048a9916622a2991c15708fe41549a793228d930a3c32884cb0d914c8e824931fa6c23b22447c0590216223a965c01901d5223e1b9855d25964c92375d05102ae11fc82a86eb111e3b24900c25b0d55223e828815720aa120c82793192402223a98cc65f263148068289367208e41540ab8483209e197c826931f00ca11fc7cf925f0c721a2482e92850fe2231c3e193230882011c04a8461004614cc2a681092402049a92fd05124be41529b4c47f0d451bae9b393691d9205fc37553658bee1872375d36726d23b24823904d00ca41547dc849d0fe2231c3e1937126f2197482d865f209e4d9401b86eaa6e34d9c8238065209a3ee49b48ec90d0a4dc482e855d259a4de60c18f9ea6e3055c23f918f20a94da60ab847f20aa01f412f86aaa6cf41540ab847f26ce3b2412586aaa6cf4154346925fa4be055a997c65d265d4c662a79318a5eb1a34351481d91ae20741e9525f8906413c32f925e8dd7042c97a415782ae1bac0368ec926a701cc447531d8d164c72375c15720aa4dc49a986eaa6370b6c1f046eba0aa1bac0ab483983c64c6a375d3710302414437590471d924dc4028931f010206147cf931f1f721a1421d87af0f661ec4463882710fa20e442487f725ca11bc82e85570d124d9c992836523de1d0c82d862d0d5212949b4904ea6cb197c32e9365209d4d9e7dc843b0f66209c42492e520ba1a143d8887d0fee078c12c821b26ce4122375c0711ec61bac7645371a6e2021404186aaa6e34144764904d00a24dc403a806f208e3d8c98f868508764b5404082bb05961ecc3d89059104e21f434388490fee11bc94293250aae41741b293778dea18ec3a15371a63e41340288fb924e6411c038888ea6df19f4282927aa6d718ec37a52c78aba0db496353698caa14e422753639f3e413482d8363067e14e45d75273810249cc24ec3692649055e82a81571d92127482a81571d92061c9b15367857e4c429b1d0510962187c82686ab00c6092c12d90472092078c3428369043a1fd445587c903063f547cf80f701fa042c7b18f2126e2054224ec4430d16127423c535b83d646b29a9c4b1269f09743555347888211820d5c5df03554cde31586f4a65f1d1c82d5313a66a415a8fcc4b10d55187e0bf8fb889df23143e34157a0aa4c4c0ab84ef265e188c30f9337208e015c04087b110fa1fdc10d934720ae19448fc53378d1609249a7904f0ca24cdc82b5313a09a3f542778157265e03cc07f8f6320924dac9b48081208e1ec443e87f726264a147dc905d265e1a2c22186230c3e15ec23d848f209e195482d86fd0e860d941c8904700ae4dba989c6230c3e4ac61b4821ca55f11040239312a417153c2a8935b209d0b8e1ab85510e51055e828805909de191c9b1936724164ba49ae90471faa03cc1718f631f72055c9a9905ca4170164277861f01024abc3d99047104e482c42492b0a6cf13bc30f8245208e4c7c957c05901021eb446292af1ec64d9c04a9322a6d7015c029936b208d4a160f192848d931abc36441578d0a10ec0f183730aba4b94423884510fa22ac3fb87c9043e) (q (ReplayFast.packedGroup 6 0x451a22fc44108bd116e220845a838f01d40e3457b8d2a15ea1c5c1ed0715208e208922e903701e48df4475888247c21d4c5e122e50b8e273845e82fb0f6c1eb8394811f008c31b823280c70ea4828808f00ca411c03182e302fa11d4826447782b2008a1d4c2e300c6055e0348443093615d423b406390360b8c0ab806b1f72018c1d4905090370b8c0ab806b011e0ea634c849b23bd055e1d481568707169c1e9838310f5055e7dc9047209a055c030808f05c60e6c96647f9803202fa3f7c06d0f971a448ef439b8936110c2b9839a8f931acc36f447588ea055a3e3c665255d1e66206915687072224411408f811e060c171424780d6091c1c1461f904e1fe223ac74920ba1a5c2bb937e88c312fc27d43a9830e0b8a1c7c19d02490bbe0f182bf24d9023e1718187209a055c82882e3011e120482792f126d908de45b87ca811f0b8c047861e846b169c4358562838f07ac1c891d2811f41347cf905105c6042c177905d046e411c035808f038e414434b82351fa90bbe21d92c6846b07ac11a823306ca0b7c9bd8f63108a06d445587c902a1071e8268157209208dc82381eb05c63f5420e874920ba1a5c5e98235094e16341b2904f0c9a4d8c0e388ab10360ea419786e720be1e345e5423782ae19dc171838f0e961fe482d882725e22274827864d2601071e0ab867711321a7a047cf9f021641340ab90510cee10ec1718fd5038e090c82381e3071e1d2c96487f120b606cc0da88c725e23d8c3cc904f006e001404780e2838f3e7c0ab90510d3a41241308461038e3f5407b8f62838f042c0a4809508ea08dc1778e4d038e038a11bc1eb02ae19dc11b929f20ba06cc2ae92e688eb088495044619faa03f4790438383d64c4a171cec902ae000423f8487090a413c828844105c6014402b8055208e3ee434c92d685c73b240ab8001090e413c220848520a211fc171854f00961184314866920b611d42b9932e85c73b240ab8001090e413c242905108fe0b8c2ba844126e10b8e7648f9f0706055c000848520a211fc98f90491f72042c3e385570ae6417417181550f9222ac3fa92d123aa411a3e3c1571d920004243904f08fe1f1c971905b0c963da23e3c1571d920004242905108fe121c827844108ed1f0e34a92c087074134764800108fe055c243904f090a0e0c82847b1910219d64668860870711040ab874b0e92416c82e92e30ae61a5423d424184820e0a311d169083d0dee91f85bb022e14c2171c36506e6411c120935a8003055c76482e30aae00042b9905d0aea3ee43a4904d263e4124726837b208e4bb41b987ef0fea231445587ad0f924bba1bdc1eb00f21a6412091ad04660dec8f2434d8b061b9a171c001263e4124764834d05c6015c9b08241208d11b60f182cb04350b8e1718fb903020d32227c539070b10e422742e38c464174764834d070a055c3a2905b010211b401486350c520b8c7cf4623870a000434a846c870b00040ab87b30f62209c43e889d0fee0e14823867925da4b4482e83650d2a497a1c2c7b3104e22741a6800108864c7c824815703d601e434c824108f646b42468385209e41743268674869b055c82692cd263e4124764834d00ae015402990471f723d8c16f8622869b000434a834d08db0004221931f20923b240ab8081005a4ba4827848d25fe11ea1a6d31f20923b240ab834d00ae015402990471f723d8c16f9054869b00040ab87b110fa1fdc1a692cd0d2a055c3e3930706ca0e4482c90470ce608760f1821c869b00041a68fb8871f078c33c92b0869b1ec443e87f70f66209c44e844302ae1d2482e86950f8e4c1c1b2905925a219cc823807908f6123482780d78c9a1a7a000cec920a2016400081570cee10ec06b8557069a11ba1c5c6b726bd035e82880012696035c82e905100023b2402c843b25ca0d3642088c50f5a0204014934881af414406b8181000108c60f1936f05964c5206bd31f2092414400080d7208e3ee411880011d9201640ab8677010200b4014904f1f3e4c8c82d864b1faa03cc9868f628463078c764805902ae19dc21d87af0f661ec4463882710fa1f0c424889d0fee11bc968821b06ca052c0a793070002055c33b931f20923b24726905905963d8c34f86470c961924326905b20ae413c37e91ef05c6153431c86331f3e4cd4394935f019200a4197834d024a0f841dd8b070816163c7ea8b0503ba2c3206bcfb920a239340f58241070a1a5c11a8231082a01c41708f6320b214145ee8bbb029e070c584400181ae411c8268ec900b200043d8838b10fa41743fb92848003413406b904700023ee4764805925fa02049bc92e88717055c33b87b3104e22740ab874b20b64a4434f854d25d50006764805902ae19dc21d927306d2127400092e90ff21fd441388ab10921f249bc846d02a206cc06992f281af41340ab92cd02ae19dc21d8ec900b20e2c2ab846f108a22ac3e48841118a1eb40f580d70aee1a5c7dc92ef01020d94974937904690e2e8268157259a035c8268ec900b24c7c8249311104e1ecc040802d00524ba48278f9f0a9e1a5c0ab8e4d0e961f1c82d905f071e0e2c37e86690e460a7c3c6831aa6231a5c0f5884926f608cc0388f6326de4c4206bd04d1d9201640ab867708761a7413280d70aae11bc42088c50f5a4df47dc807525f94df60ab86770876) (ReplayFast.packedGroup 6 0x4e0497f8eff02a63e2c02980810aa643e488d92d1222e19cc96f889b01ae1a7c87286472679054e02281e92702154c87c844325a2445c97f8eff012a01cc0118109251206cc8e080810f5a223427788490aae05b40a98fcaa3834bfc77f805500ae3f2c83f816d2381212603980e5238e0aec34c8848a703154c87c92ff1dfe00ac016906121ca19b499ed10d2603122c1714553a5fe3bfc02c911b25a2445c3398553004a011c872864d26112126823907e8aa74bfc77f930125fe3bfc886938122364bfc77f805925a2445c339884924f6140c280846f221a028474c8e9d0aa602043d791af0fca4e1487284e7251e4a74140887d085241842ef866d08c5154e88d92d1222e19cc97f8eff00b22124237927b0a06140488680a11d323a7499e855321ca22cc9c24553893e154a9c2c64d26d94cf688d92ff1dfe016496891170ce6212493d85030a0211bc9689117223a192c88680a11d323a7499e8897235e4db487284e7093e4e0e2a7886aa67b4b4488b911d0c964cf488d4849a21a4bfc77f805910921ecc04092ff1dfe4e06015802d20c243949bfc66d093e0b8a9bec8490f660202968d2ff1dfe4b449bdd0a126f303fc81c53718cbe1284171536f8096154a171c04705c54db61c2844d0b8e1484410c4d310a6208297dc67f25f54d8e129866106a6083a997c02d00524cba9a9c33d26a54d8603b91e8a6bf196422653138d164c4a9a9c65703ed4b4697f8eff25a24c5698a8f42a69712843535349897a1af299fc321072d4b4688692d126454ac69588126a66b19fc10d52d1a236091483f867f25fe3bfc02b825120c2096486492d104364bac15d82cb1f964cd47c552d1a5fe3bfc01587f725be020423f92d1267e43e2968d2ff1dfe4b44241804721c94cfe97f8eff0d163934980d3011f154cd603792a0a65f439498c8fa8a64f084c8648fcb07320da45dc53258cbe4392354c6610d514c8e25586aaa63f4bfc77f931581f240e2989c4951c994c463778fca889f113c88e530da5fe3bfc241910d257e4392983c29d07c14b4697f8eff08fe120c96853039f164bfc77f930181e640e23cdc79b08994bfe890910d0c3612b428d52fd80ce025493652f9847a0232979c0310516494a977c037067607da975c06106d20872974c61b0a354b9e335820ea5cb057408d52d78cc2083296ac83f0f4607da968d10d21ca197c17152cd8cb2494c8d08384a56f4adc43e52c98cda083a963c04109460232962c66d04194b0632792b78fca4922958c7c50fd14abe02084a901194ab6052844ca523067481c527f8e964472939c13523a516b617380e489ff0b9c95044f989f216b427f526d8d0a0194446933f04352336178869323a1152e17888cc8a8b152c2a252098d2e482292fc3b3085d0a9e15386b78d6e47c2919c7ff07a548be30387b9110148b6190835aa44f09f432251f1812e09fa8f6c4090869479e3439328a3af196c5f051d38bc610a28dfc64717c146b620883e0a32f10b418d51738d22471a8b7c41722af17fc89d51478caa0e12896c4130385417e20481c29fab0da47ea505d8bc606c282dc5b509ed41662ff81c4a0af17e40e25055821600bc0488fae8aa7154c8a0505180da4782827c6890d4d027e25f809ea09b1e7c3fb504980ba4d4a823c67904353f564638fb9a6063b227d5c65b0d453e7e2fc913a9ed317640d84e138baa187246bc2e1119b1a4c11940058f8a0012462c69908f522fe345847a916b1714303437ba2c20dea458c05725a922be0eb872691570fc489642ef8cf20bba118c67d0461224e1f992b6854b1acc152489183d6475a3eac1d90fa90b8e22082e29113015c41c48878cb64c9a24ec065093921f60f08e1290f31d4c91341a3831a068a0dbc18f036d06f60c781bc8ec31d4c3b041f383c207ca0fcc1e103f107de0f081f6834b06340d2419f831a067a0d0c18d0341114621c845090ef0e848b741bf831e06fa0ddc18f037506e60c781b8843f078c10f421783c6085a237c43b08dd086e0f1821a8433078c10c41c988260722356c30b0d5920d63a991968ebb1d4c3ae475f8ea61d7a40cc83510311f5e41a87d68f7f20d43df48559112221a413c88910a91e8641387a08f67209c3d9479f90fa1e7a423c87d108d1e76457879c90a722bc429484b915e212a3dec8af0f79203645f880c8f7323343dc47b5919a1ed2427c8cd109d207e46b881e8127235c049481191ae204243ac8ab11691e5646287948df722c437d46279126189a439c8910c4d169e43b85a6904321e42d3481f90e6169a3dcc8750b4d0f4e41083d28f6b207c1e940938f6a024a3cec7b9012500163ce80048f2b1e54002479f8f3e00123d0c7a100093d8e3b1866325f13d4e31d86e08357064c0d54f218d224b3a784c05f26dd3b2603293249c9b110c9624b0983d24ab20fac65303e915be223856e918f019493f48b7806a3c2244ec195246522662228faa90f717d4916486b888247b2430c4071ea508be220822e908b01dc8f341af832606ba08dc197023509fe0f6827e846707ac11944c1888a1302306c1d70c1906a60c981a88363064c0d8421183d20842107c1e9041d082e0f4820a841b07a4106445d88821172231c44108c511ee221847a865b07bc1964531888e14c20e2c1950389072e0ca81ca838706540e1484187ea)))) (q (q (ReplayFast.packedGroup 6 0x7ec96892ff8ec60aca968c1fb06b941861869060a5971c543a752ad8e160d7a948c13d06bd49fe0388022a40303fc7554cc78e1e1c4466351fb91a6215430151f58b9220d28e0c5f9246146fe34a92cea28f02840f882b0a27b232c41a512186c244761ed82b2a22f102c3c78434a21b1724387875ca1f31c3c42050e5a60a1a3c9b550c98d8a2bf2850c40b086541fe431853aa0c3101c21a45438a8616ea2b3c4670acd40e62ec84289f97162c6b44f438f1e3bfe1de843697c3209c469479d898216ea25dc8d110a6134a1bfc6630e4a18ec36f437184420bd2179c07723c10a2620283b308650a0e01f820c82a702040f0843b0f5e1eb43f2888d24ae494c764927b08de0a24141837106de052c1e98faf09761e72084c15326060dfc13990f902123f2c7a182f30d0e4bfc77f80810f5a22345f086f50c561a8a7e5c15326060dfc13990f902121a1c9864fa98cc2491a7a1c10925fe4cbc77f4e9d80de44f25f0c2f32606054c15d82f120fe2336342821a8cdb49dc394437f821212ac88642f382124bfc77f805500b24c42084c15325fe3bfc084805100aa015c02c8fcb20fe43e4349933c848304441964109821243e40a98691260601cc8e3858904e5042697f8eff06fe00940168029004e43947d48f43030a0904830866d222e0424981815325fe3a6c864874b223a0d6410882a904ce01c404a866d088207a401181110256084415183e105e603923dbc07111990dfe120906125fe3bfc084903906fe41fc11c8be086ff445c97f8eff090a0904830837f0f5a1edc4468109093a43241268be181fe42823dbcfcb0f6e2f840c090c89d3301bc965817497c34c0c03792ff1dfe04240a9839f04ce13fc98a47b784824184084823921424bfc9bc8efe86ff4bfc0408efe8483445c08493030196054c37492ff1dfe3a6474e81f100560dfc87c8059090a0904038907f04c60c04040864f00561ebc3d687e5111a21f40fb904707d609b43db424184824bfc0f881092606054c04a84ff04c60bc4072437f83e20424981815325fe1a4403991c7263e3d0c04a84ff04d2098c46682f117c20dfc07585fd243d2f8646682f102e603aa5e7c7eb25be201e07480808f6f19e402b904707120872227c80505a50e2618f83ff03830b4c40383d28213054c981810904e6124c8864109a21a43e43db8109112a113c0a993030a9641fc34281c109561a7c88b4109a1f21edc22781532606152c83f868503824bfc77f810920c200ac02b888d04360aec073910d0956127c88b90e5082e17fc3c2861b071214623dbc10920c2193c88b91bf02a51aa62fb8784889f2f4c0e0d30302a64bfc77f847f04e643e424281c1222d09ce03987ca8383054c34391c08213054c97f8eff04e6042423f87cb21f2121488b86870d5104261398153021243e434887cb0b12471a084c15302122f82092c539228d04260e093930382054c981854b20fe1a1413992ff1dfe015c74d802901021ebc3d691f5111a086c15d844f065e0d2c890877b07c21aec04d827f0dea08141518637250e3d0c08492910249113e97f8eff005246bc22782732606083c00480e48383054c981854b20fe1a1413992ff1dfe015c74d90c9264e1edc7d48029010222c43d787ad057646bc8fa888d24ae113c764846f06ca155c3a5911d23f61934872804d041e0834197834f240200645e781c102e9480697f8eff00524c0c74d80eb23fa0704084903907c20494151819d1e8547ee0a993030a9641fc34290c925fe3bfc02b87b724023ea25e7c009013647ec10747b7a71e49fa139d10d02a64c0c2a5907f00e643e497f8eff00ae01bc7e592d1222e12149bf87f71d9209cc3db802d093e43923dbd2ff1dfe1214342843b00ae078c74c8e9d01021ebc3d691af24ae231c237855b0296127c7d790e509761934956936c84e7054c981854b20fe01cc87c868525fe3bfc02b806f1f964b4488b848526fe1fdc10d8ec90876078c06586e91d322f3c9ce80810f5e1eb492b846f0ab6052c7d79039097609cc07c87b6a73b4bfc77f802d004e43947a1866d05c54dfe97f8eff25be0204016802721ca4dfc7a1532782a64c0c2a5907f1f964bfc77f805721924c9c24e87f725be020401690e5093e4432968c66125a1152e038854a97c32f8488b539b8c6a4daa9ccc04504194e5e25586a2a6234c4487c45538cda154a9b1c04926c52f863308be0a72b1c041965393830a3ea29c8c2330f324d42227c6470cda19ac22790e4a71f01243358359041d4e36434855ea717011c22e53898c9e4bca9c3c66d009a118a9c0c40523014dee04c8898a67b15d48e353258d7609fa968cbe102a5470697f8eff08fe120c99286a6a23700b40404f8b8c7618ac39448498aea1234462479b849a0d541074553809a4d1a1c4c4c30f35054e0a98241a63e3d0a0a9d2d1222e4bfc77f815308fe1214243910d21f2439402384e7260211d422e86470c5219a483085330a9e211488e802b1f523f2c1a0810b03674ac40fb4153a5fe3bfc2a990f90366015402b8fcb20fe054c120937a82a7154c87c92ff1dfe06cc02b907f0d32014c7c580551f96014496881531d362124134935b046610341c482e907c1212697f8eff0366014c7c5805720fe014416f92a083674b4488b815320c2193c9c0911b0ce64bfc9848efe82a7) (q (ReplayFast.packedGroup 6 0xb045438b13039a372a472c5af0b7208ec02084fd07be0ad424784c71cbe06640ca88e503ea1f9c45186c901e203846fb48e5808206640ca8e4909962fec16080e11bdd131e72f88e51bc216e40c985af14e2131c708804b09fa39fc2658b8c898f131c6f048e59bc203ec0438dbc891f08ec1ef82b50b72065c0c985af033247f402484fd091e39fc6f08e1109960a3c54784c7833a38e2247c5af0b7206640cb91fd09fa08ec1ef82b5091e50e41478b94891f012401f8199032e47f401282012872123c07d8db2891f0a3c0c984cb0ca21b245fd8a8f1816229415f883d089a11440918e051b4608fc2438e0c84770f7c15a819707b2066411d848f03d207c48fe84c7262e008c6ce88e5051e4c246f08dcf05ee0afc4cc48e58b5e16e427e83df03260f646ef8e9512be0bdc72e82bf131602bc472495f847a3a7a423d20b01ad123e11d83df056a065c1ec8199091e493472f884705ee07ac4bc48479cbe06640ca895f108e3a5416080e11bfd211e4af8199032a03ac0cb819912ee07ac0118441108d50ee16080eb1b89397e72f943b1bbd4936247823b07be0ad42dc819707b216bc0cc84fd0882008c0f582f712c225dc4af8e5f249a377a72fc28b051e394a4bbc97705820af472f49778b7216cc2d785b71be20afc700496183320654075448f84760f7c15a85b9032e0f642d78199032a39bc6e88e711c8e258414884fd0882008c0f582f71cae257c16580eb1be508ee1ef82b50b72065c2d78199032a08ec7378dd1262e391c148896109fa110401181eb0c72244472b894d091e07d473487e30d0a0194446821b057603ac4bb80db1be525867238291032e06644b084cb1cd6399c220802303d618c422f84a30942098c4a653179ba239bc1ef82b50b72065c0c985af033207a48fe802309fa399c2658975015223c2926cdcf1b8a373415e828d12bd131e0cb8199262d08ee26383df056a08ec0cb81991b3a0a341478dcd03d2008c8cc863d0c6e0f7c1ec924ca62f08340f4862f004536761ef82b5032e06644be89799302008a4b9c3fd084525860cb819912e625d40114847832a25e44ba891301b637dc2658dc4898f065c0cc8ddf098e008c0f48e5305160f7c15a897c891f477c248848f04c5131e1ef82b5047639746ef86e90332065422084431cfa3a1c019868500ca131c729828b0cb2494c42387e2898f18bc10684c71d26095474f4847911a20e498b44c79cba110c74380650d0a110473e80331b3a0f7c0c5819307b21204326943f107a211c1c2844d24f611bc2e384c70a4217c43dc885b0a1a032c15e82f511ca02bc4b0543f80ca1a140cc81950fee412498bc21b262e37fa74fc0fb1b7508ee2dc81970b5e06640f58023088218bc27e943f1bbe5104729820d047608fc73a8e930e923a7c3b98e9aa883064c145897501562382a1fd309287b0a344c053098c5e110c2209309051e2602984cdd71bb23734328820d047a08fc6cf8ddd005a121c02c86772611257e0cb819912c2257c011543b851a3732a1cc03f1b3e50de0cc819501ea038c6e252378bba48daa07c1df281d50d61aa820aa86702bc0d2543187f20dd42118815902a20b2a17c6b90b754ffe0f681eb05e905c68d28043280505b60b6817100450d661ac93fea85b1704269542b8e361c7c3225429881e17f40b9921ea84f18d43148728a84b17140ed9410a847103c0b081c2a8431424436c7a710d9507e2fe8163243d50762f6941b8b8a076ca0cd411282f2174304541583aa034c0de94138282182a3dfc60b02060f0e3df888a85371eac0de429785360f0c14b541187e202a40d2540f83b60754530540d83b623b2a05c51b09f13bbe86a8eef090643a2a04c2270731501e2e684bb278150162f2876ea80717942145401826a0d8a9ffc66b04214ff62f2914ea29b088c12f42fd876a089c12f42f985fa0f5c17c41ab826e06aa43cc5c123f621e26adcd5b229a34929fdc521103d4fe61108398a7af1d049eb4cab874e0e9465553f7844205f417b52cb874e4b2a9fac4110e854fce20a8786a7e317648a753ef8bae17dc3c5861ca7db46942759212a7d71c4438a8d56a7d3102c3c793da9ab7356c5af53e7814206a29f2c5c310694f8e205878d08694f8613683051125356e6ad81cd27ba2b6a6adc1d51ab546562039194a64f1e3c2eb876d264e4f7e3c88288a7bb1764214840b0f1e061421953db877210ca9ecc57b118a0e529dcd3b9119d4f5e0b48396a7ab102c9e9c78d08654f463c6876ca79f04d40d453cd8cce0832956c11d25594f2e08993c98e0614c29e3c8bd10814d963c79364a78b19ac3338770a7870c3c21a53c18d8a17343b053bf8b9a21e242bc83310ad134e25b84d2a77b198c39493bb8c761b8a9dcc8630a7d4ede11592a6a76b1e7c439525f880a497a9d9c8d521f14ec618893af876210ba9d6c1fb06460d6a9d5c40b085d4ea61359356a74f07ec1ad53a58cca4d1a9d1c8110e6a21da432d1670eb9203e4078864a7431c5c98f539fa2a21d7a98fc3ef263d4e7620085f3029e1cd40df8379272720543ee537f882a0bd27b5c0e71ed54de6295811aa6db1f5c432536b9066230a99ec2b1265f199c10753278b0e486c20585f70f0a1a3c8f7531f868e2034467875ca62b102c3c68435262346942f282ad0edd4c3609a835ea607) (ReplayFast.packedGroup 6 0x39341408e5d03d237fc729805d059600e470c5443a3ba3a4c0ca94430cf551060239440a8873a3c24284811b7639f401d944189ce4a32957c3df0326066406080c5008a0aca8eece8f032a47ac8ee8e871b764abc74791dd1b7650fe6ef919901da37faa1dc0f91c6d50e612c9322a55f4dc473e84830cf547762dc85af23ba4c5c957932b89fa145a98bc03b011947761ef81930332095412d803d056600ec05f4e4f832e06640f58079004538668ee92529c1b0acc2dc81930b5e066406280bf008e13d26ecc045032606646ec4ddd9cde376615480be81d70b7c0754dd78b1e161c9674dd1914a477a075c199032a01c40754dcf9cd63a4497d8e5a9b9b17441fa875e971b44d42114b8b8ba21d7a4bbc7ff105d25861ec85b30f0d253e3b99210929b39fc5e78db691bf0da45cc4005800a049a46ec6912651223e73f8db8894706d46d3423b847600f42518dd101f203bc6d780671be5128e07f80fd01ee367c0338dc4847700f47108dcb01e203ec6f580671b4d00f69958977095a223c01e80fd111e00f407891991bd500f66e5888f032a356c01e89611c9d00f611d897726560af401e83df07b2237417d82f71c72128a46ec23b12ee4cac15e803d07be0f648cc87cb05ea128e1258dd71bba12046ec42bd8cca01042518b8c807b223c1ef803d03d20ac44a688dd051646640f58dcf07b24ffc6e282bd12a123760c988dd03d202a46e6403d92ee223c4a7803f171600f407e8dcc807b25dc4a783df007e0ac45c58e19007a223c46f828b1b8d237e5c583df12ee253c01f82b111be223c0c981951c1a375c0448d5b090237643e58e391c9f03dc6e24e198326065457f81cd14e13836145931697170f7c4bb894f007e0ac4a1c932b111e38346e58e2b051612b45c5869f0f9638e40788dea9c1b00fc70e494f8332065c4ae8022921f1a7c71548df91be50e46ee888f07be07a400682b11c9e0a2c4a748dfa87237744bb91991bfa065c0cc81951c6a237c0ce8e0d007a008c48781b502ee386246fd4391bba25dc44783df032e064c0cc88df004600fc1588e4f051629c2a1cd32b12ee50de25786aaa6e74b049c4524d87be0f64926532b9bb6223c07e8e32929f065c0cc894d129e008a98bc19d14e14c261dd825e9c2b127c70a52bf8d121e22926c2f712c1482e013802d1bad47fe1299322a3d3196c27286e30c664afa8eed13f04350d660248358a24706547084e9f88fe1f2c73f8487090a381273fcdb5090236ca739c0f51bf5397e6db84871cf538e61ef83d90332065407591dd1c9937a60298055108a37a2702c95f1cf125de4bb8e049c5f127c2728e158a9a116a4bbc977111d38466ad8da69c0b223c6cf80f1233236826f2c06505dd378e3a28dbe9bc3370c3b186e09bab1dcc6e14dc98d6649d26cece671cd619945c6488f911e374261dc6330dc5223e7109199111d30de326864f1cce01347234c0b929a02a446e4bcf8cca127c5c6c4e508bd262e27b86e2917f24f40e789e2914b065c0cc932a911f03bc6f948078cb64e5a3d9c1951ab6388211dc23b058239bc6e887b31cce01340208025111e39ac7368e471b5e127c45f88a51cd2121440348a59c9a229245fce6d1b5e16cc1ec88bf090a39a44af89798d2a1e2245fce47100e36ba447c04d1c8e39bc6e881f50fc622340258e07008236bc73588bf257e39a4346868900b2395c739888f250a38540c08e62917f4c4c452c0ed1be5201e5e781f48f670b046e88e6f0476194426588a50522391c01f8daf004a22fc226883f0f6600fc6d78025100d22fe23f84870906262c73648a58b5e16e422484fd0582374473784cb04760f7c15a8979007e01246d788a5181608045c648a59c0e064c54788a5024630dc61d84870906160c73688bf1cd125e62d785b9089213f41608dd11cde132c11d802507be0ad44bc804f030a36bc72384cb0ca207d45c687eb04d220f4226847f0906262e8f48e6892f3064c547803d1c0e067471048e5832a19ea160c2c11bbe03c48cc8dfe8cf7356c71b42c187be0ad411d82c112ee239433d80fd1b4d239633d804111ca03f471548e58b5e16e402084fd051e239234fce2f090238d233dc0251b3e010401f803d1bae397c6e6869f1bba1a1c33d84b1010e4b6a33dcdc71b9a375c2d783dd0b6e378c1b085550cf51a7e328887d0fca225c6ed84ad0f96376424086770d3d25de07d943692bf1a448ff48e589963102462c687257d22960c98a8f0246163461d48498332065440dc2f101d51bde452883d089919ee29c8341181d131e263804d008236aa263cdb3007e3922160c3df07b20b048cc82fa891f17bc14d42c1891e0b040cc819501e2131c0758da0898f03ec247c2c107be0ad411d848f098e397c2d785b30b7216dc89180251b9a367c32992530fc62234472867b1b9e015c97d467b8d5e3734329802524a61f9444b87e309de0784006800f07ba206c6ee868d049247446ea88491bae10e433d87970dee191432e8de306ba0cf460a467b8cf619f46f2920d1bb121266ea8dcd03c2003400783dd0096197c6e3835b0c8a0cec37b89630f2e19ec39d8de4903719cc34f847f090e12146eb8dd900962124462881b1b8e37242ab836500aa4dca472c3df056a06640ca943b17090b061ef82b50476123c2638e5f11ca064c0ca89611b8a))) (q (ReplayFast.packedGroup 6 0x30dc72b8e71249a08c46f94495800e00f40228047004a014c0da83df07b2125444d868d0a06366444b82fb046609246cd80591bd2206c44a80811bce1eb492b8dee9037001c01e8043103537a607a8df49bcf140497087ea9b3703d46fc4d998d1a001c01e8047100e2122281c05311361a34003803d001e06d432d86b30a0649d244dc89b000e00f4006800f036a014c32d8c37000e493407a8df09137001c01e800d001e06d4029865b107e226c61bc6b30d0e1914281c5030d660034007894f8b5e253a44dc213000e4934739483f800e00f4255883e909339ec2418e84907f13ac28b45038dbe02ec3704495892a014a280c65925dd1256003932c83171a2c32d84950d45014e03e81b50476014c23f87c71d2a062c24284871cbe39e434c80071d3e38e444a418b80a608ec0da847f0f8e3a540c580070a010d4e0f480450045014e02983531cd9140607a91991bf90d4e07f8e34831737747464053847601f40da81930332062c2218053004a00b401580291c9e3a5c1a980c7107e0abc0004053831608ec02985010a062124280844308ca393c0238e051cf5140e11d818b00a6140422185031c9e011c44d45038476062c0298501036a065c0cc889b23fa20fc0318e911cd6396c327850291374664733889581ea37da41fc665260114060da8e97000e4a32029c18b047606d4029800700e6377441f405380a6062c2808849836a0f7c1ec88dd23320bd2280c0530c9a062c11d807d07be0f6417b85011cae39ac7388699008a098c2498e391d262e6a34ccddd036914068cc80f51be21404281c05705dd014e0c5805300f246646f980f31c41014e424869900f203d4281889b25be02048cc8052909301e4424895f107f39cc735481b9c0e03d46f34503a69a1402029c0531bd237ea280c5b90b6616bc2db91991c010d4e7248e090cce386c157821106a6099a0c5c23b0a02062c2818025005a00ac03e81b50326066474b80c7055e206c000450380fa06d40c981990a0603046ee80bf186e0a04157883f112a000261bc4c31b31206e5e78e488a0706d40038c370a06130c40d91af1b33395474b4c37808a001c140881b0fca21f407f8e1c9037206c3d78080903706640ca805900ae014c72c881b1bf1140e0c980c4831739a402c81b5032606640c58025005a03042788e66831706d40c58502912b1e8c43e418b8cee366c050818b0326011c0228c371cce391c44a80c5050221f43f187eb24ae20f493d846f089a12dc2f89384912b06d42758e6a8a0308ec0da88951cd239c402c8503004a1402281cddd1cd5140633b8d9b014206d40c58193008e01147338e471cd613ac062828110fa1f8c3f59257107a49ec23785030a024e1244ac1b50b7216cc2d785b701ea392c44a8e011d22377444bc0072331225633b81b50326225474b928d018a009402380450502392432792b6912b19dc02c80a103160654016934d0c9a225c44a91af24ae113493d846f0986140c280928d270a001c9448d989c9706d40c98e891d0a13ac6ee9441018a00940228e790502392c9a691f310f93a5e27584f11cf5253e4a785b307b20f742db87090ec61e1272ac64d0899222634288889bdf37bc7848e549d2b39b42438e669d270b2c6f94e8fa38a1d7a70dc0451c353a1e024867a9cfb013433d4e759b3e03bc6d34e6f855a13ac0624e5d833a369a729c7410739371607980f91b8938de8cc82fe9c37199c157820c9c1f383c0e781d71205383e47781d113cd37fe0c981951bfd236e49188db03ba2502443c68d110d37fe6ff892303b2236a6ffc1cd03a623ba6efc193032a503a6eec4eb251936ee0c981951202073449e48e587b216cc3c447ed8cb61b8a3e5c68f0de919ee15593cc836b06d474787ed11ca3a1c02c87cb1cfa19ec7298039036a11fc040867b1ca606d474787cb1cfa196401c847f0b5e1ebc8d787e5070a11340fb853309860cbc38a8e970a321b9c30d876e91cb06d42498e8e8cf719ec01f8dbb000e0114a1f467b836a3a3c33d84ab1d2519ee74781b50cf61fb62568dba8cf706d4747867b09263a1a3cdc66b0f3519ee33b87cb1cfa1934a1d80590f9639f401681b508fe064c0cc81951bbe1fb46ff80c12332130c038844d01ce397441b82bb0cf51fb66ef8193033203d46ee47cb836a127c74741b59d1e1f2c00381b51cfa23943f68dff00e6019c0378e871b76386c2428e9326e2197c98c92e31bbe4d1c7078e971c6e009c299810b1ca606ce32b8341036538de98c865f26e20f7c1ee8e37258a083c15a943906bd38de1ef83dd04a2094c15a835f16111fb60da8e7d1d1e510474a8dde8cf7223410d41b5832a19ec3e58007002e3a3c1ec83dd036a36ec24384831d263a1c3458e4f00ee38dca1c91431cea0e4c74b87470d463a6c31687ec9c6f1f2c0398dff01ea39ba6ecc25326a91a9e33082510d4d06d622487cb000e3a3c2dc85af00ce01ac03680691bfe3a1c2408e93036a4cac71b8dd901ee39ba0dace1b1c6e06d472e83df03260f641ee8199032a3a546ef8187017e39d41c982b306d2096c58147cb8f96377c8cc8dff1d2b03bc71b4971815225c270cc6691c291f2e8ee8e931d1e0654a208e7d0f9600ec6dd84870cf51f2e8ee8e931d1e510c74387cb1d2a19cc22194411cfa19340cb81930332229405f8e4f0046) (q (ReplayFast.packedGroup 6 0x36e472f88451b4a11fc7268da1054a36f41ef83d907ba36c410580791b5a099417f83930596237a105cdb10dd600c4118888f1b7211fc23d85730e923702057c03108fe08c46dc86eb1cbe223c7268da11b6621146d2805b0c9a10e400081b5032616bc2db82ab06b236fc105824d030a19ec70d8da30aaa00946cf8539021602445c88a7d12ae1e54057883708a1082e1ac803104621bac4478db91cbe21146d2847f1c9a36841528dbd00020f7c1ec83dd032a36c410582391b5a0bfc1c982cb0945082e0da80010556199c1ee8e8706be082a1acc1b500020aac333803104621bac4478db91cbe21146d2847f054a36f433983d907ba0d646d1879b08f6155c2b987ed1b620e5c3408dad04724d6a3f6c24d28691e6e000803104621bac4478db91cbe21146d2847f1c9a36841528dbd07be0f641ee800700f21e6c6d682ff1b620e4c165836918dd1bae018847f046236e40cb81990dd6193c3258dab1b7e4b8c8fe46eb9b6e06d43758dbf0cca38ba375c03108fe06d43e38d9f08920f7438586eb098e012c0268da30fd30d841a081931cba2aea375c70b006211fc0da87c71b3e11041188db9054a36f4339800107ba25349d2854f1b4600bc37582ab1cfa2c24126835e8dd7368c7278dad0e16065c1ee81991b560d841a089b903ee008c3f1805100e622343754031806236da375c46d1b410e3e1188db9000206d41558495258236aa018c001036a1bac3f682ad055612546cf8dab0fd21fac3e2883d1b8600c46df881b0ec618ec42487230a9a36ca018c2311b7200c43a58db1030206146d28da31b4e0d04085838e8933139424c47ed8fda368c4438db11b8608c46dc8001036a065430d842d0f26369c3b18d5b1b7e127c3258db3006e254c6d5824d0635221e1188db9036a06543a58dbf1b863d8c6d3858d1ab51fb61188db9036a06146d8874b1b7e15447b18dc28dd708c46dc81b50c8e199433386631b6636ac6df803912a6368c3a581851b610a961188db9036a1acc6ea8dc10dd61fb41528de3103700040da86630ec61b8436f82810556130c2728dab004e36ca152c6eb046236e46ea8dc1054a06d23f6c6eb1baa37040da82311b721fb4152c745054a36fa3f6c47f25d21bae6ea85b307b21e1224ccdb3098613ac72a80331b3d12561188db9000206d414082ad0556367c6d5803110f908c60da80010fda12546d58687093236d43758dad00ca196c99482bb119a1fc43f28db704620a04185883f269636ca118c4991b6a1fb400081b50d0e4ca46db86eb1b5a019415d88cd0fe212546d586b30cb647a46d9936904611fb64728db7036a1a2440346eb836a221c00044a386d2128c5944499836a196c24c86ea892b09448eb4231807246bc3f2935f107e130c14087ec83170ef412f40278cb21252000c001004e01b424d8d991ba101a6046818704c10006013800100d2124c6db406980d2000411d81b50f8e36bc013818b1b72397c6ee8da7000e257c71c80f71b4101a60009122804f00040da8195103608c4013823b0f8e39fc70840278462206c0da8195004e01a401e87c7112e356c719489b832e06644fb89f90045225e74284811cf501a60138e85004e019c6fd881b0462009c735806b00d201446cc81b50326066444d823b0f8e02fc06088971cf60a042618c36913710ec0da84811cf6396c70b866509e61f1c0f190490a9e376c3f890551c15009e6cc8026846308c400081b51b72366444d82311d19206e118894f094e12b46cc881b1d193666003803b0079206e6cc81b50326066440d823a9b3308ec23f81930332030426180bf050239ec61bc64d00c6125601c8494929f08c40da823b129e12cc332804709e21634231494f800208ec23f849f129e36ca4a9c12506824b524a7c1b509d6064c6ee80c5004a010c02282811b4636ac41f92cd0fd614e441e8dbf0cc6370c3b188488463000411884b1095636da424c0390cb24d7c1c284c30a664bda118c1b50cb64bd40da865b248e08ec1188007032606644248281017d21260da8231000e01446ee87c7036a064c0cc80bf055e018c73d883f0fc622346e7483f807219649294231800206d401e8231007620fc6db4231836a196c45286a280a7065c0cc895112a6008a000c1b50002014c23f823110921f1c11d4231836a08c444dcddd04751a662b9878880a7000423f81b500a6062e3458faa800308c400080278d3208ea000c0011d0a009c8cc8e730315009e0c580731ce500060298001004e00a444d920b2632371a44dc1b500a60004015802d1136392425287c6913706d411888978326066440dc2af017d000611881b504763774000823b0316206c7398195112b01c4944481b87be0f640ca82f701ce39ca000c23b031606d4029865b0d66206c36f86e109d60abc00081b509d61a1c35986f5057622541788e72912b06d427584c300b2396c74b88cd22f24d7a000c07d0001206e0da823b0462064c0cc80c10dba02fa3d9c0172501140e359894e8317062c7354495889a4684929418b80a612ac0da8231031639a43d9847f090636720c5c053031606d2118c053036a001c01e8047092a399c11884831cd2062e0c58e6a846312541188e6900a6065471084991ab508c6003803d0086125470380451c8e011c7338025001a003c0da80530cb601646f38e632672) (ReplayFast.packedGroup 6 0x1d86825908d119a00e496a46bd949a292432246b1814a0d666f38d711b62315a052c959014a1e4c1ac44cd9b0236cc5bf4359882a4fcc2d98a4d099a1b5436d8358899b4fcc52684150b6609d46da8fab06b33d8c4528bf0814b256435e879301490abe0a185df03620abc1b140a58d7e10541f4875327e603242d985e90bf61e648aa8e85063a36046b88b7f014a12dc069818f037a1f6c3ef87b50f4e1ac428640a58ea6292c5238d811ae234645bf8d91096e034c2e6814f031e06f41ac87db08d211ac42788cb0f72134c26687610a4a148c01980a50caa4ed235ec9590d7a1e4c7d5c6290c5a10549f987830b6617ec3cc87428d7b25643c993f30b6610543cc8b0904ea0fa49f980c90f0616c42f48e850d7a29347b1869705fe10940658829226606f45bf4e9f8646008a4acc7931d3e0a044ac820708aa130c23f8fdb004e40524acc6f10de63eac18584151c8625647b14fab882a3eac35f8001149a3d8a7d5cb091fed3a7e74f830b17e13d8e8aa917d064a1912784c41522ad3a7e37886f304ea105474f86bf0dbe000433182070cb60d8c158804328024a3c06082f500224e4404582689d3f09d48bd82b3255e07a41039155064a29343224de19bc233aa1b7c2cd06de06da74dce1b06c13a5e38583609b8f1cfc6e34e9586122e4a749c2f71ce20bea748c4150e7e1cec7444e6d885239b48dd4e8d89da2bb2744d17d244e0f82743cd0b01a62d32742c3fd07f22d3273fc3070612300a73ec04525ad39ee02292aa9cf3039c70b8f6c9cc70fec7314e739056232c2764e7180e24d42736c043018539ae8dd842900864a72734d169084d399e91c8fec9cc70fe46364e5f882a472272ec32507c1396e0a781b69cb32bb424a8d669caf18b431487429c9f367c1b04e4b81ce385c7ae4e4997462f7c43d8b0c9c8f0f848be82790c8938e60738f4f1c2f385c64980d3166938be5eb84951501385e06880d516d9385613b80e49c23487c89d806f01c9382e1838ff69c1344d420f4e0780ce4a621a5c34b260d381602384629c030c1c5d14de19bc235226fec5e3205a13ac8dd4dfba27e07da6fcc519213d37d628c902c9bc30e7c1f48de10d7e37e46f384271056232c3af85d10b9237d26fcc6bf07d20e7c6fc84271056232c3af85cd0ba235c48978af89bf30fa41cf8301060e2fc465283ad082a34646fd83f90142108c41587cf1196131c3af85cd1bf137ee13a800122b20ac26fccd71017a2be26f0c39f1bc237de6f384271056232c3e783e918ae368c8868df595f237ce0d68d8a9be30c6c7fb4def813609fa6f4c0d30bea06f26f3c30918ad37861f4839f1612109c41588cb1bc1378e72187989bc344342c68d8a9bbb0acc1a583e096130c041838bf1194a07ec5844ddb8bfe105c3c44dd5828606c26e8c6f30c89373e183922a9b8f1cec32241318bbe04c26e2c0ad09a536663628d989b8709e49a44dc19066108a6dec5f3037936e605e82b49b6f032c89d4db58de24d226d9c0d3037936c61f493bf112623541e58833084936be20783e09b5b053c2f981ba9b5716d427a4da5840609a26d1c5d12821367e1ed82b69b3b0ae415b82750631366e0f882969b3302b414c4827904e200261bc1fb04d12c2613a82b291cb22d447248df8bc2237a4fcc5ed282927de2f5915c912f225c746483988224f5a17ec08305f91bee02e883883231d5437d40938322024a452c30b1149223e1f8888e898f0fd426348cd80724d7a160c0651199049618082c0806f00dc092497987e64f024abc57724111f0e22187c292a710247cf41c9832a0722152c3510549253e02692c4929b17943b648e58bfe032499092310d1e1d0a46fc4e50edd22d6204941e914b105437982252321223e2e79432910f173c2119169286504c621491bb012a04c2424c22700ce098a422c3f50ba21f3c46581a3255a210240dc13d0e420d7a3f6c221254d1fa61f28309083d1e6e2e59410892b173c24a46eb864205841d7868120b20bc434cc793019102462f588b4805f485c0dd4005812200bc0024371881a0dc2340c161081e0e4a33dc3db03f60aca339c2f705f6025493f464ba23a0d72276c3e92219131e2e881a4894718d42b744998dba484a24ac0ab034911e664283071a4911be26e84ed0b750e3e35786ec86b317d48ed81b886a717c429094210ac10a9608893948463015c823420b895211e2075c0390cb20e12057c19703320d4a03cc66325ed017e6e28dcb01da37aa018c079046236e40da805f000e253401886330c5219c4057864b1b7e0e3c6f040af80f208c46dc81b500be001c4a6803101d602bc6db40eb8ce2492202fc0791b6a00c431482311b7206d40cb83dd033222946db805f1cfe12048fe8047009613942638d9f1b4638543f48dbe80bf00c46db800100f236d402f8671015e1fc4421927b08de03ac8cc8dbd0a0a3682075c6930d1e36b46e087351d9102be01886330c5208c46dc81b5235e1f9424c84950dc5017e032805f1b5a03ac6d0407980621a441ec85b312f100c61188db90b660f641528dbd006211fc3758db31cbe223c21c8e4d1b4221146d280af1b56078401c820b00f21a6423d407980b608c46dc8673036a064c0cc800700f206146d68da30596042c10d87f10fca3ebc24a80911b3e13ac063420b815e00c411886eb111e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b1290bd443208e398c1ac83e72896126490b9008a8971dfc68d5217874a433490b5449874a3462a21d44315f1511e15b876306c5510e731904707ce109441587cf0f26510c0fd944707ce411c212882b0f9e12541ac91b8a88f0ea436e8721288e511615b80a1288a0692a23c3db06b604740d194458b96362aa21d04723420c647f354418b961f52a1fd27b1702058434090590426032c166543b82720d6aa1ac3e71cb212543cd8c3e86b30d64743c3bb17e12b9e20b85ff244d1bae0c0921e86b31bac7438358900b0ff46f446eb8eae50d47438de7100a1bac1f483fd084a20a441591330f9e37a457354359d0e379c1f48d1907f2109441587cf20b950ce22584d0a84337a462254158b5616d427e53858f9e0c249c2535f827a0c8c9af53d785264f060f88362a76b0ff4866539183de3a7a995c413279e453c05880b70b5207249668022a61b2b141d28fe69d0f201413a8757082a4b347438193026a45f46db930d06022fc45848a4d03f64594a0080b70cc619cc37886dea61b1d5c7438135100a10540c991550f320fa49c893b51d0a109441588cb261a4caa9dac415032645f496685ff279e44ec05b8a4d1b614e463ab88051d0e04d46db81930f320c2c19780a50a3a1e4c8d090c4a5ab10542ff869905ce44ea743c80504ea0fa4743830117e22c2457c91650d7e1744050875f2312131a743c757100a3a1c1fe92d50dd71bac5bf52d587f23462743c8050eae4b541f48425105620147438af92697232c3e785d1230f131c8c3875ea6571e4c9da530d83f64d2a743c757100a0c2c3c98e86a60316f48a7527584f20f821b7c18f2266200c1b7881c88ef057c23b4e7387d239cc2124e87a34240221acd27306b1201640283170eae0cbc0528e86a0bb315c6d18af89d0f411c28d8fec9cc30e948424805900a49d470b904724ea0c8441c915907d21094414882b2266232c4228e07026a4c349808e609c0f4cac5534db7817a41726d9ca6b01a22a9a402d0471cc6201470b80e707d21d5c3c98e871ee520162ff84171b6e32948238757065e02949c884170bfe36cc3749227032a398c3ab879326421f2c347862b0d661a8c402889d278207ec7038264a7831d5c3c98319276b468484253918eae1a629c2c82b08494da620b80cb22ad20164028742a4eb0c8493a516ba2d61f7a2b4d35508ce168c2b4535f82b24de2573cc451b462b9a9aac4670a114d360738f4ea6970d8c33d870b0d7e1d6a99cd13503754cb6586927b17d94cae535927b15e54c062de85930b9a06c40de80bd16c54bde0528d48a5df100c0de52e1a4e634b296ad2d50f314b5e0698deaa5ab1e4c72152cd832e0c8c8aa52c58ba20fd492681a29b63037c6d852c1840a04e41b152ad8f264c82946d3bf17c21332940c26100d609a293fc0d31a6d49ee06884031b794156340816120aa08ca93ac411032a1a040b083e120b209dc03880e4a49b462442052498ffe1f4a743c425074a20a48998e86a473039c70b8f50a44f482c9e75217958a12546825083954e12546464e8d840a4a3a402c3e9064a1bf41f0835f04d6047409e82d3100a1f3c4658e8ca0cb4a7c003929c9cc31c2c3ae42c5a106398483282c51039482e89d80951c21482603a8232a3fb17fc91851f3a276026c70851e98e460d7a8eec8030f99475e097813f004547266f48ae69d0f2d3468585f5169a3a1c0de51a1874a2ef28bcc3db05ed43368b484249bc344d42124dc587fa034c2fa84250ec344d40de44cd8b9a1b146e240a59bc233ac05287930ec20fa40649159099a1e1c20890cca2b30fec1fe8b348ec31e4c3b090cc9d1b454c74651238d660aca866cd190eff0e9480447618ec21a3c3bf879306421cec866511d87c209e43e550cd9c86411c652922b10561f3c46584ed1b16433462b83591b4649cc57c50cd908a0f8457c827902861af4103835a8ec31ba43c98e43208e0fa499087611cc6109441491331006398c8238ca51a322dfc1d280d1036e43341b982d48ec34c841908411072a1a4c3b08e1701ce0c5c7b650a3897e384282ac07120b12246448807122ad396e6528b7f1a3236440688e5a899b411c2128829226603242f484cca08f0c1c6524df18c524cda6d9c7b7112201d40e547618642104422ac3e104f21bd2052cde119d602946f384550f2636cc3b086a11be11d868918629082a1e0c9f985fb0c5a1d0c323847f0cc619ac3348761063608848234761a1461d843628c569b671e4c9f985e90192293420a8783014a379c1f4847f223a1a2435290551b6544fe1d28b4ca0ab10543c1868905761cec110905505ee40fc7f2825104b619fc7ed8ec7005622c288ec793014a4474891d00920861d2c81a511da7e617a40648a4d082a1e0c6f383e9223a1cfc6d9511d882a1e0c37e93f30bf6390c3a1905524ed08664468218a0ab0f6c1ef8e889bef0f6c1ae4db181ba008a358c6310c5e0f6c13d835f06ba0124095802288ab33ac6f080a50d621e4c6d88df708aa1e4c2c68d8b0e1e410a22ac4550c8e130c6f3847f0cd619743b0831b05c2411e04582649bef1bc437980a50d7a1cec68c83a51bed36c63c980a51bce10541f493210f0a17a46d88db29f5731140698b229b630c846d883948e130c943844db39d0a10944149133099936c61708ff692b30d741af80490419) (ReplayFast.packedGroup 6 0x17fc90f814928de346c6c983ff0e6a20742d085a50ac551be13687531a320ffc40e53d784da0fc4a358b7f27ae100c1508d1aa7af51bc5bf532d823a04f49968c4a961302a41f8920f0f9a1fec58493d6a90f02a41f8920f06ba0d7c0f89467161152160868ad4a907483c0868c30a90345442125473a8e6477294fd29f28ff001c955547da2a22102720c3211c8151ee204913aa56b176c27a497987e625e495a8d98a8f317f40b981caa8e74f54a39547787e21e6c72c54758e6a14840a78562a8e71c2ca38946da8da365aa38d20f18ad51be1f98753080603441368da30f9a0dbc68c4fdf9fbe0202a36d24d15f151ae1828c56a49b49346d154698426097aa33d24905254a0662c80a915f50ab605882ad2502008aa32d3111fed518e2ff9160a57f1a1c95f546181aa040aa2fd1690845517639a8521005f17cc017545b84ea0c2c159544188025102a2cc5e5234a0ab43b8545785520d6aa2ac06700d60bd2a29c5191fd94ede0b293b6a8a34c8406485ff0d1e3a1a700ce011791513e1028e44a89b08148a5544b881210caa24c0ab034151063e69133288151161fa8494a41f3d8c907840b1a91510e1fa9152838f071c6ed54419bd234daa1fc4811dd150d61908392a41f483c8ee4e0787ea381a9dad21f00de44ea907c3b9241d4ece09f80b70351496e92d8840a66f1c8c1ae5333863a1ed2907cf63241e10bc6a442338d2e01c4119532d87ea454c3eb93b2a61b14c42dd520fa41e2fc2981d3292531483e18891dd9ec635228a5c03b0561192e103864aa0ab01ac9a8503f862244c27b1c4190219286e20a8a1a9d2f0c741b04e9188264552722c0b7056139060b983969c6f052490f4dd58bbe3752703d1531082047474b4de38f263fda448c5ff082e2242367c3e90eb91b2e3a087888c431b3c31086ca8c47188c57c4d9f827a0d8a576cd9f06b52b7e28d8f5494371bcc3788f628eff1a3c99b4359a2960ada086c10d026a500c1ac46b1884e10941d283e518411326069916a86b30d646cb42a1a26603441b785a1037904361ac810d0542365c26483af1bc6379c190840d1c863fdc8be83e106360b6c16c827d0fda483c9f9903f1eba11f439f85a9204248442828a1a899304341d7832106b20a846cb88390992379c3b286b1152a2bcc53583e507fa17cc2128829226606ec0a487ed15011ac61ac810d075e0a846cb84c906420ebc3b28de71036103456f82210fda0e540b287750ee61ac41ef8e368d631cfc1f38321075e1d94206917d07c209f43bf87cf105610941fe89411d2250ac358477f87ce2c243bf943506bd2b7e1f38de717262f9c58693b50f351d96206819502c21a041f082e920b113261908bf104ea0c2c98142a1821a4c3415083170eca411c7fb42a1821a0a8498642cfa19a1252150c76509320ebc190881b208e104441c82cf120624045768af315be14842e38e4307c209e482a8e0714d639047fb8e450fb617cc14f82a10f723c7c264903aa0ab0ebc19081610d02032499090590d2e152ca1592d0859f0ebc19088390eca206c82382cf20a91aee9998494859f0f9c20883af064206540b0868101924c842ff917d07c2416410986970dd21aec135854b1d0e07ec96885bd06b650ac08e899503460fec8ee82ce8ecb2be43b283af0642206c6528c572882362a3b2c3af064220e440d876515f241568ac904707ce1094414882b22661f3c82a81fb06b604740d185cb19362dd493d8d86a0ab4cb45d1476588220ebc190819502c21a042ff917d07c20e5c34b827920aa4b443b29435a2c250aa986d047021a0ebc190835915f6329c3c9841110720f9c1fd8d931c86109441483e12266200c135943e9d0f4584908410d9d0e04321abc0a91e1d0436a24810d201251241ab52c184020d6a958c20106c50d5e3c98de7084e0d5c41551b9882a1bcc17b8ff18d2e376a584c11d027a2c226cdc4150bfe45843228db10de60bfa584c1a3033e172c0548c4a86af1ff43e78de718ae2be47f880a90efe1c8409e8356821b04348dc8d9b17e22c245269449114a1b4c36c84151c4a3d8a6cdd44915f204346cd91b90932188e1f38d191ae20fe43118494a3730d64086944b1b3709d43c98d9b06022fc458488a526061b4c36c83250d79366e6cd8af89cc31b4c36c86449b371e4c13a8d9b1fce46844529165260619ec0f783250dba1b4c3b186d90c8a4b0400e80c09b370f9c20a879304ea0d6418591a1084e20ac3e784951c4a45541408d7123620ea4390834f288907e605081a4821b04341ac831703f23a1c8238e631b3646e47308ac4a3730f9c8669237210a0e94610879b1a1d3fc662b879b1b15366e7308d1a83f33a1c0fc477f8bc21774a1a41f9862e411c9868793208e398c1f3842510561f3c3fe81f9210617843bf41f99cc6411c1f3842510561f3c414818d0f26366c1d28c210f3650441368d0f0b3207e26cdc3171fcd1dfe60180a90f36067c64d811d0e420d5e3b883630d7e366a0fcc81d063a206a086c3590efe0e7c0868d9709322be48238e6307ce107c41587cf092a35c2086c77f07760c64823879315f20e7c213882b0f9e20a4731835907ce12548dc8e23031a0a0419783a90dba0d541ab82b305723fc47e68f9304d602843298035103a06940fc810d0b964ac290bc7351ad91dfea2192170efe)) (q (ReplayFast.packedGroup 6 0x1e340ca840922fa484c7938305187d3c9e20493d30fb1040603e8100988b0fc40c687cf0ffa1ed40cf8335866a0a4a3ecc7d91b2d0bae110837105f20f6c1754c0380ca413416047d98fb22be2449d25b06e11f66a648f2716461f6461091dd182610048c287db28411f6679394c91646477460983f50fb20ff4a6947d99e4e53244498c0318620c3c11083b1080a2c8c8ee8c13230a1f6c62287d91f5645e60dc814927f21fb43b99178988b0c3c1d884050861300ea648c031e4e2c8c8ee8c13230a1f6c43d8c44a4b70f6c3f64f27a942316492d8d4b06122bec1f8818d23ba33b494081951126105c3c983a72642109c3978829105620443e794110b32535468d9495063e0fe443b8f27103a0524135905907c24aac382949ca9ab03241da8161210a533482c54d3a30a20aca68c3a7084552c61fa94b0a99f0c9c3f654a1a4b6528457c54cd85ce0c5aa50d4b70ba252841d3883522a2379c2138d488a5714ac294832ca92b525418b54cb85da4c9292dd25b1b2d531e3e687d3103a1ffca63525ba3fa496aa64cda30fae23548b894b6a98f0f441988292a98b146c814546da24e1f2a92dd46d23ba304c6108a950e220e8c45a925b18a1530e18784368f43047c09087a0a8db51b4a5b475b904a23543ad546d8e2251b25c9d1711761224e4498b92a98347745d89171119239268998e48a97f08ac17a54bd817602d401191cd064e056c9bc54bb87960a4a16bc2d702f952e66f48cd685ab07c41a242d185aa0f2c16854b7a3ba33aaa5ac661057152ce3eb88d522e152c63e788cb22a60cfc42054af98f6398ca54841e91272fcc8ee8bb10e22224aa56cbbd26961f6ca418bdea9570fb42e58123034552a68c2882aa743174409193a0a943528461854a7905652961fc8422a6970fd49a554a396fe520c6c04dad880236b2a50c7112499461e1fa85d10f9a23248c34337866e028435f881d04d60ad2a4ac413292a032499082e70e0a4164a4fc15906594b2602692c8a727053c2f98379272606eaa4ec00b0659526e20f91630689526603380e4a92f101c1868430a33f467c1a35493854a0f82a44c2b505664b9e02292e6a8ff006c00680c0a8e70114021835a9c371c8409e8e1b0531510628c8f16a87714647fe51dda3ba02949ccc3b927a90a561f282949ba31bc46e853818e6a45722d2c5a50ee1386e70d8362912b0bec44a82f6a65b004400380c2a637101c2d485af2636486297bc01d001e02fa907c20128750a6639085dd0ee10436a3f9288814b0a64086920f22de02946f3869905ce378a052c3b9014930fe0628c3f28e5348e2ed84fd0b6a1552052cd9705320434907832f1a46379c8b792f7014a146c7f682e70d314bde6a48d2385320434209842f061e2fc2268d485007e0d6a086cd9723ba04341d5829927020c3c190920f02de2dfc41c8d910be6524c907816f152a4cb4422948506b61f6c01f8189029206e40698c4482df04d49cc93ce821b04341dc816f021b0cbc08692f716b2348c907810d1862510456a81ad24e64f3c69f8d2d01421b1422584d117c24efaa20ccf9241e5104618416f9a322dfc14c8415085e0c3c907816f24e6522462b416fa41e05baa20d4411b4552560ca931b0191524ea36870b0e1e0d7c09e8d8aa9231b146b8505d850e1d6a0b7c16f20b9523e330865d06c5379e6f38d48a26f0bdc17c827b226d18ce31d86330e85523633186e09187206446146978d2e1d0a175c77305d5522e0f681eb05ed52265ef928d17ad521e2fd8788a7ff038c9ff548586b6492410642eb85d60e520b7c7cd1b0244cca41416b82de05ac0115483880237a2a37c043008a0d8a449c89317e54d4617d82f50d264d4214cc29928dd51de20b920aa54b001c072429987720a6261fd2a5152a02ac61f532581364c92a39cf0f085a3c7aa38c409241551be14c810d07762f22960c5e503265014a2886b30191484e2f092130da25142952c0a9254939fe3e794109127493454042998532224c73f85ff082e482c8d2413f827e4b0273fd20f1cfe256418b8e38a8cf0f942124e7f91261e3473f52a384260e4a8dec7212545224e73f87931b2e0a6473f8419241e3294a35947104da224c93991bca7af04748af4a05940a28240115399a4924e641ad53c191964432970c8c9221939fe850810d1cfd49261ad866b06bd39fe8508d489b5f04fc1b180450351364e4278675099e168c29d4979864236ba4acce7f28ce31ea35bc97925c116961ae866712b116861f9910c87a71adc1f04299853252149ea85a085331684a39920f031a49249e09467062e51bc1f880a904da364c9eb831d28ee1dc435f829910021ffc3d494110b3216941fd83d2a8ef09b405483f128ce06342de85e10faa03146e985a4a8df4924a415467860e0c1461853c1a492043463d52498b421e349078ca50b4251cc91b876b0eda1afc2f08c5707e202a4182826d28ee492414c45a18b422be2958c13d27813d8e09c92b08b433d8c2d04d9387e21f343fd819f1b260a4a9ebc3f106ba0d7c0f8811d28ce067a6c9c11d27812c2602392aa8b4351cc90785a11a9631ec61883f31b4602a4182826d0fa61f5c3ff88d5052607c41b1813d21f234fa2d2c31d064220741ff8cf88b430634a39920f08163294a35947107e209b4a438b09063a0c8443393d7116a) (q (ReplayFast.packedGroup 6 0x329c6a58d1b07fe1094414882b100620443e794ab092a36346b987930bb60ffc2ff8417032a032499086e90e5e21dc0a4905901960b4c13583e10a5650bc3e5474d819e1dfc3c983ed0602033c066828123ba4c843979233295e52cc26391530146029c08f8bd707fe1d34a5484248e9b0c7c1f689e113ca1c448b888c9119e204440687a506ee0de41a2874d00c2494443e4bd7a95231b49158cf88eff477467580cf0f26033c06493210e760ed43bf8d9688a7114c28d477fa3ba1c443bf90cb0fa30e9c6a4477f8efe1c92067c0cd23ba1f4413a830d019e1e3424c929715022ec45ef8bd707da173c05584950fa6214c26986bf28d12fb65f683e0819f03343e8830d187e033c5408bf3161a52b406687d115f70c3492f40cfa3ba342c66b8ab915f62b145358711063e0e8c20080cf1f5d461e35691c89f5f0fbc40488c9068a3ebc9254cd79a160c348ee918d19da2d146588cd7230d4636685840b061a46341d18d18a31b365c13a871122e2234c3d484c7014208ec8c64d0b88160c349d74c3f819a1f445f8830d0d612fb68cf82752372032499086f10e0a191419686ad03fe006400580c105611f4620580cd23ba342c3c684990fa24a4c5408bb117ae0fb42e780ab034a39243e647d19a1603348ee94510b7a1774a518be715022ec4a55812307da1f44406886317da2ef418f83a3187d2fb63c6882317da52ee38a915ea8a3102c0ca917d0f1a4ec63b786d328a1342e9d88d0b17e6530454053b19a162e8c8fe8bbd07fe47745d88bbd063e17fc5408bf30816487c0a483a322e223244088379116a1cd45f64d0b819a4ec4685518d87de463415a880d0d7e233c9254d0b95f2342c6cb51478e2a3632685cd0b296d335e899948319ad342e1fa8753294606341888d0b166a31b43889171063e10041d188c9119e234c40e880d0f5209ac8a34d0b87ea1d4c0c6840b2966131c050823b0e2245c446488cf2266203468583ff063e0e8c40e826b2319342e5a684031bd2342aa51c3110d61528635f82b8a93b1f4c3de946119ad526e29585baa92b45f41f082b3233e1c140ff8644a763102c9d880cc85a3084c37482d0a8f302ec158546b8e0e14bc1964c4587da1b741d482b50e1602846225147898e451c1a25469a9121daaa18c0a1015645ec36e8d2ca46750c49198cbea8630e9c1d18cf8a843034c66b53d386520e529e1c31f06894d361858221081a4642909d213213d4a0655c80ab199d484e79e80fb1df1472613a822505e2191436a934886570cac1f0519f8c820084196504d8032002c0604fdd85621eec12f4faf8d7e07c4a2d439787320e5c11383db297a0ad272cc3ed29563962793c307059f0f9c1674c03863e0e84a4d46239a320e84311493ba95646248fa47e9a08e3522286c4b70a191f66091919e8f7700ec06046b18812460a227c327072d03360668c568677388c7fb40cfa2664722066caf917e21f6406680cf1bce352474286b1105244cc199d4a31a3104363e784951a59033e066844f23ba3c9c67583a701520c2419d83f1084e20ac3e79411033e166408f81211a320fe419981e504de4a0418f84271052204415d814902c6057c43b94310e5e376c37991c7019e45bc1738fea819f10ec60140cda3ba33ac22787d90fd208843dd8de71e4e0ed420683f1019a0ff42128829105644cc3e7904d282209ac2c981bd0376032c0a482ff0ee64fe2066c7d906ca02a41f8844f057624ec49f9213084e3c447ee882b0f9e04345b6819f1ea2033c066811f02423ebc3f882168f771f648ee8f2719d6379c054934c86770fc43dd87bd0f9e1ff4417819f084a109c19d94baa69b0e9c213882f0f7a0584940d05924ff032c0814f278fb235223f4cbf115f21fa405480c528811fa63ec928124fe02a43ec83011e4e35247428d19296e0e843f4882b209a3c7c804824d1fb60a1c81684eb20754a7e1d08d18a4ff1f6493f92819bce3fda93fd1dd19d61f6479380a91e3e0ed4804810d1eba0e9c92dd27f16b1484e1d38b589e4f113c711c0c905ce45ba3ecc7d90f1a113c5f88e1f880e4f0a6d9d17d242531168cf819e954f08b417f444f98ae2a9c8ee844f188a31ec59a8c6107fa324c6f491331b650cce054818d066531162278aa7188936ce41483a70fd131164ac8317188a36cc9a646cb88221b2a622c9591c46387c13691dd01523c3c94f8f4f01a22d145ac91590667311441587e91e4e0cca71bc3b10861113e71b844f15f138dea358ca4889f4774675844f1949374e0918c3f8e2a0d1a227caa70fb21e34227840316fd113e70b826d209a113c3ed86e916fe48642f481bc954f2a9c62b42d58e160b52227c26d209a113a553cc3f12b2477418b84170bfe374c5408ab9154e2b5413683fb074e1fa47f3882922de200c40880cb05a61ba46ed872f076a2b1471b88769ba747746e98ceaa4670e946584dd39ba632928abc3a7083d374e61f8dd322ae0fec1ff8bc9076a33e28abc39f04da0fc44ac904d1056107c6a4504d81521f3c62285992821374e61f831712b2374c1fd8d489ba709b405483f1031a105c7f383330f9e20ac2128bc91ba6455a199c0a907e20634a08819f0b320cca6e9c26d0f9a3c9c4018dd301964aac1668045007651a27d5c40f28f10cce19d833324660a4a793c3eb298d30fe62b8ca50fb2) (ReplayFast.packedGroup 6 0x26562f1813313292b560ad94ce94d72b540ec81d314d52b5656a81cd16b131161f483a123ea45449304c3f826a515c9e74bf3876e10ca5f6c1b1271e0ac25efc70f19bd1d6e1f58285067a0cc43ad4bd78d020b7ca114ba3874e33aa1a3c3e3068d2e4e0a48876868702f46db82b1023a07c41a14995817206c2416c1711b61204e94f8cea8fa30fa43af43d18b62428a1cbc26d07d61ed2086d311062d040620283b10865033e6cb949118ad03365f88101019e03341e88397105a1e4c08691dd0fa2188a086d1dd24660c2c13a8cbf15aa2d64a188cf9063e0434374925b1a6e4e744ca8d450246160c69f410d8802477465f83ed063e278c4f3830b082a397c8c880cb04264e746a285fb1e8e1cbc39c8377230e0434409482da3ba4d343b98793105a1f4467583a716fe28266c083fd13c32e346f4482d882a0c2c9a6877f0de21ba413a8371019608844528ad513ce2d64a1889e1073e0e541cc882d00de4a24a2049e19a6e279c8ee8cbf132a048c69f83b524520ea4a1d49958bea477465f83ed033e1f3489991b71bd214341e48c451a590e5e1e88101019a105413a80cf23ba06548be8a09072e47745049233082a17fc90f916f04ea06543c9899507c204549ca882d13c236c428c817903fa40a47cb8063068233aa504c4150bfe45124f0d43b149a20b24cac19504ea10541f088a50616376c72f91910e0a03748c3832d00160304730917a905b0ea435687d98e023742295c1fd28f10f4606680cf07a214ac6cb84991be91f461f183e715711aee35d8de88eff006c00a93fe8a5714ac1f491dd19d6188c1d383b52011188e74291dd19d62dfc6c08d191bd20e8489a94a48a57477465f8ad5127634fc81684538b1a146a1e8c0cd020210540ca917d01921bc49908453149a0f42229d1dd019a040420a819522fa0654185841504ea2fb21e8c30b04ea08841b883b51b8e03740ff86ad1fb90e5e8cf83e0866f08841da86808203033c8ee810115022ec45d18bc91c020fb41fd8337084a39244144337819e04045e48ba307f62a048ee8bb107da3804066842510561f3c40588cb1c5e2e4c5eb8bf285a70fb4a6942d1a30a20ac162c3a7084d0a760918f9a83f3176c27e845309f5040657c877f020207e48238e3882031dfc1f381f9019a4774080829d18c24a046678307187d0a761f3829d21060e9c3e7882b208e109a14ec29d082e17fc1f383fb060e1094414882b10221f3c24a83a7058a341418f8bde858b0e9c1f3830707f6109441587cf092a282472c882d0f4a20a44018161076a0f44168429d87ce0a7484187d711aa45c4653429d860e0fec1f3842510560b143e784951ae504068ee8ceb032a105c8be85ff0efe0f9c0fc80cd23ba0a744488e6305a6265463683a1294a20ac41782c50f9e1ef465394ab0dba0ea42f08c9b0e16411c38e8719066e300c32281f122de4afc15c80cb04c6028408042d385a61dfc14e80cf019a477418389e10f250cde25e949b24e90b163a9882b11961f3c414818d098e454c420833717150a760ca841722fa1dfc0fc80cf019a0b4c16289950f260e9c8238427105605843e7829d2956326a162c30707ce0fec21288291006105c0ca818d02c20ed482c82d101961dcc16683a71cca0b149d4881c85a71dfc0fc80cd09324c843978e0b194e1c441d393c685430fb43ec429d876a0ea436e84990e3a14ac1cb41f995f2477467581f90fa2033c18086231a9107e63e880cf053a0b4c066830123ba48cc7d7915907ce1084414913303f252e45a241f9819a033c169829d0fa23ebc1f3915923ba48cc180842110561f3c414913307521c2c36e94ab1cb6343c5ba8c9b18060a8406881f104d606f415b859303f1396e067829d0fa20b4c0668faf07ce45648ee92330602108441491330b06396a7d7d1dd24660ea43858c7b197e2d6467c80d107da0c7c9ce8d450b0634fc3ecc7d929551f468ee8ceb019e1f4414e83b52471392e0688dea9a17006c00a80e0853b0a7457c43d1882e06548be8d0b0bba0f443b84bd7874e17fc20b8bd722dd0a768ee829d19d530fea4e84948e9b1cd43a7429d8bfe105c16980cd0602033c8ee83ed0efe1d34731829d2466346420f831f105220ac40887cf092a2f7e90f814902c6485c1bc429d819a033c18082d30efe1d3473183ed23ba10949198829105620443e794ab053a343c18f930b0292058c1bc87351b0d0a763bf80cd05a61d348ee81950bfe17848b083a9082e0a7490f49e1882e17fc8b78e6307da1b741d4870b084a48cc415880b13c11d361f6830102c20ed45ef8995074e109c41587cf2956420c3a68c9a97bf05841da83ed082e06548be830107f62f7c61f84951cb228241d385dd083e20a441688030f4a0b441e887711a171b4c36c8dc687a31c2c1e842d1a0b2032c1684cd7882e06548be93b0987f0fec8664bdf87f6058482c80cb076a0fb418083a90e161094414882d10061e941d382d107a31cbc3a742cd87a20c7495182cc97af1b741d4870b13c34ed40ca91f323164a6214ec19522fa057c0ac939507c20a7c13b829d250e47340438459009d1dfe0678d488e9b41641d486dd0932105c0ca917d0e3a14ac1cc822704724a62295c7731b86371a168cddb05a20e62169c2d3019e1e4c72542d395f24774675877f0602033c8ee83ed0e9a)))) (q (q (ReplayFast.packedGroup 6 0xc2457f4e6181a2262272fc5c30b822d9a71bc5c30b8234c2717c1931c2f45f474f83e09bf318d431487229a6f07a40f78d369bcf4b64a004db387d252043674d3f83f64c22580cb05060e2c0269bc6430c624cda696c4ed07d245b261fc1df03aa2c125d1cb8d03792e2e201848e92830e9458b49038b8617042df8d6a853717bc1fe829a90270d7c37e87f7a49247a23f4c8550c151f662f5855e8f6f1b141f994068c472f341f98b8886eb190431b8742869b2f1c8868bcc836f100c0c781b6868717cc0a781be8667190431787288587105c6d942ad8bba48a43b642a187ea1f3c46584c717160284a50424d8e2a0a820dbd133102220740db82c306e904560e98b44821f05941158398821b2f240e98b0c814b02945f840cd83260432052c10f019a064c05283011a6e1fa46f384150efe09d41f0811523ba4b340fd9165289e19ec4a088950776286c32d82ac822b029469b87e9082a03340c98de704ea0f8418e810f16fe04541808ceb049a1e143c185e90dd2352469683331b02204c1f187db0fbe034c40587a7068614346b8424d8fd210540c98de704ea0f848cf8ceb114a0c043bf8b7f0e0a2a5400c8111023249946db8e5f0a321df43788dd1292a130433186d90b76177c12681d31b02034c481424da4b6352c69f87171f05045620880cd032602941808e371bce1fa413a83e106524d343788371114a043c08a81ff0d79045617e9289056102960878d37014a34b48ee40a5821e029469b87d9019a064c08a894d280a198c1a6824d1eda496c80483e32199093607384150efe09343c1434d819a30fc08acd370fb2043c05280cd032638bc73c808b082a3b5c1a687850f0642a42fd8d19022a188c7b641158f6e0bb483583e106e63efc037811502e90d36717834d214e16345ef4623821e496c079900907c6188a3ecc3651a6e029408780cd1c5e11fc04583b51dae421473c82bb044241ac02b82170fee4b7c04080291f4604d45d1424d85da0f848cf87d8821b179474340a5819a02942f2914f019a02944a694050cc6064c1268df9021a10543c186b305b61bcc1f087010d79043608680cc9bf303340528c3f929a501433186fd07a706b4394424d819a02944a69405081610cc187831103260ec4a0191a5054a0f4a052c0cd014a09345f983bb229e16a43c283d5082a30fc18b4bf388162fca126c0a5021e385c15d841506160c3c3c182e105ce3984126825904ae37e492d92bb076a43326fccdf91f1e3d9c7b28f871d5611fc3a2864f04623e343f886e7235e1534299933b1eed39867308e17821e34dc70b80cd062e44bc08780e70a323e1269bc3bd2141029605283bb014a34dc18780cd076a0d347d781ad17bd43366a48d2d0c453ebe0878fae9ee71bcc3a1434d869a3dca052cd37061e043c8668d2d014943367308d36a01350845a24e61861e2e8c7304d379a6e0eec1de80cd035a1b9c0878bdf1f5f34b48214f738dfa1c9431491ee97bf2f7c8a38cec97bf1c445ef4d37821e033485083171ee6385c69b4f73814a04d40fd8941035250041ad81ad276602c437e872303de0c84191862900461d0c0418167031134de8508d3717463dca730d0a1021e34b48044e4587620edc19647b39a161ecc3224e2f8a36427a6fcc51b1f0934de08780e69a5b3524540c1d316fd279e1be83e0928325040e989e6920744bc730410f97e2105c2ff921f22de03341a5810f23da0324990819312061fa46f386f105da44bc8be83e106fa04549d9867b1c9218bc36f4903a3fa105c2ff921f22de0334087932101921a3c526941f02b2449c3a186431c9226546fc438d83fa39121a5c417032645f4960410f8696032420b85ff264203340c98e2f22de487c087917d149a449c724829f816e04cc0d4410f83260454087829f03510df61c68d2c86974c84064868f082e17fc0668193289645bc9da8e2306fa0edc69b834b26050df6990944b082e17fc90f838722de03240c98d2d07c2532c14f8179035103360668faf150243340668faf1fba240c53584170bfe487c0ac9231019245bc3db941f26421a3c1be91270e86392431681fd0dd638e2753d2431d4e03f476950cd819a3ebc53584170bfe4c840648e2328d9428e07c8ef4a1073ca407c8edc9fbb24040ec89e29207240c0ec89e69f5f0334927840b27b60df4990840b086617fc90f8387019206548308d2d22393e6e7878eb501da3d3a742c00925493996004800701c5398e10780130c5a0cb2730c5191ea91ece3d9801d01c1396e00d80e286fb0df40668a6b22de03242ff9231082e507c990868f2996065472cd3750e8539266d887ca9c73098412f808b0d4538be71183169b6706546d9437d86fa493c06643898bf64fca1bec40b0712065499080c90bfe4f548b78435243e0df4a658d3707c22fcc696c11515290df61be8d2c95032f240ec8a8097472e8c6a44389871238040664e0b87760804043825e9c0335240ec8af8952b1c14196438988164f6c6758d9717e203341de8389152a4c842ff92311842239437e87110746432a1c4c0cd077a10dc187830107de1d4c57c924f194a063406485ff22de09b4374923101960e2468c4d7388024e4a69bce2306290df61be838707c20bb482c4d2d86fa0e1c1f0932520b120b6a018129105a508a591c0e503852a5654a81cd1645) (q (ReplayFast.packedGroup 6 0x52a4019900b201e121475c84510c1622044658841030e1d2c7fc4451936e00cc22084432016179ca54900f090a3ae43ab81831f2a11440c38ff888a30cbc317864108820cfc39290108067179ca5494b90906120475f81871ffe00cc05084c703061f3c3eb8f99110223543058841067e26da019c5e729721204a5484831d7e061c7ff87570042005c007801d1e3200cca5e818302fe3e647d9810b08a2220430589b7140a0cbc49d8a0314591146a5994b1236a232ca5988410caa1142a5ec63d0c5e130c26586df205d52e62f394a9088640642438ebb2972061c7fd54b98bce110ca5490192042110448787570c5e111432094b90e46150c3a48775203d52e62f38443295240643a5901ca95311fca1fc6370c5e1a8a8c4c487287d280e3ab862f0c821c942228441088e176c2aa84fd023a1afc8c494428c3307940f387b48bcf179c30994b88a6b14d440f4613a95238cca5e902c8bd3104c90f45e78c16184c2f485e7088222043e788cb2966510c26388411b9a0474050870b0d7e348c51946138bce182c44087cf1196131c2658dcc8bd3182c2f389fb110252cc2c68a028bcf110480685e70c2652e4a6084c68bcf028430994b90bd202ac2f345e98ba21d5c31e862f0d7e373436f88d309d2215430485e90bde17b48b08195125d179e30994b90c32179c2ed860b07ea2204465910d1465179e30994b90c3227ec0cd87570b1a179a30cc445088213f430c811d288653063e788810c15186630c933b8fd2234a30cc3f50882111c420910d0e1615545014613a9824cec22086130c3238ac8b054c188824032a5ec6170c224582a5cc63d0c6e18bc32086bc936f47744db5189a3123732a59c7cf1196510c29c8840a58b1c2c08e92c4a95f17dc8b054a98c36390c307861522c14cee2209014a56b16d495a4c3b8c5230ea7b2c05500560202767cf651d9d49c639092908c4f19443134e0f8ca652a246dce0f11b542a62fb851a996f125c8544627806652ba11ac4b70b8e08d230fc05924e1087e0f186f906e6189c30f821e8c9b1934243933a995732ac67883a3196d3ee67dc927885530114154929ca95f132c22654ad8b0e4142535d40f14d50bce2ba82f2a9530a3492952f980d600fc97c54a5a7b6051a82dc5db20b615520dbc3fd07c60c7c20f81b7105152860ec84949f4710347d1549d81a60a6aa4dc3a529494b9e2fc8409243d30fe01686510709043661f810c86ab0d549734455a2aa1152a4ac3dd07b20e4a73ec251055239f293cc68524f11bde26580330dee1b2233ec67d0f2d52461488ec0a22b176c27e46cd8d5e1b32862c063222a0cf48624e4f83f6393aa40c5d10c0646a442054798f2210d2948c321075e4a42a3ac8bd0d9d51a638785cd0ea614842f5921d10fe220433a88cb0a761d743ac83c5098a207aa2fc31124bd515e20985ff22de487c0ac8db0a8a30e8421048c190de2302a25c68b259d4d263689348a8931b5c38e8770a8830f8ca6853b9a3ea1c5c9dc508787da068a7b2cf65090e1214843543b8be651d2782c5cf2891399e7828e66868710041a14ad5876a2b527b1c3bb1ec536d613e8db4a86b0f7c00086bf05694f6601580628ce7522c33945038c6a140a747c5c31d1d4bbe03b93d8a28b0f9c8a2432b832e0caa325c65d0c9549761f9875ca31b0fc40d2518ba31646328f6c15b0235023e0f5808ea28b517c0d24a8782562a1a85ac8fb0e1e242a857c48d0b212e2e0688b8aa1230ff492e508b81a24bba7cdc07708f53c0e0088007017d3aa62f794169c0b3e6c8a28ea901f63c0a278c4f11c093b6e8f68f549db33b642408eda9ecb422c24190909dab42bc24190b49da33d9422e4ecf9daa3b3c2408ed0a8630c245cb542f97125086a0d8a76a80f182c9108426a7ff006400580c2a7630c9494553af89963c5a99bc1e9266d3a361598e8d05694ea62f28770a73b51bc9474979832a25e2443c3f1110d4e4e1f381a4a66f07b415953258b8216fc6944c898b8216fc6445217a836298273cce791609466ea37929c9cab1afc00040d781ae466c72a4a878a5e485a435c86b151a0c1c543486b86120c1454e447588ea116c435866906c54c2632e866106b94c0e3268de4a5cb197c9a352c18b8616fc6a152bb83b62afa952c5c50b8216fc56e4f65809a3d9252cc1db03aa2962951d42b0ee13aae7538eaaa53f39743914eab9d563fb294bc323064a4c328ebd39106be0d740f491d6a527178c27a5281a23a25ca930c3f92445461e0f49186a4b702ac52d52518402013a925c321248710441c952398cce0a0a90bc32325c91eae2f787ab037147b67f680f51d792b8e81190290e963ff22a4c5c30b8a170457145438a92150a8f4c1df03b62b2a8e4c1df03b629da8e2cddb082e15ec90f519f8cea14ea8c6c91f03a223b28c5c1d703ba2362311c5c30b8a16fc578434d8c460d328c3c1eb04bd46167e7829120011996332845a9c0b1994702516d960a0e94581515388221cec9e951478bde47128a2c0f501e23a8288ec3e707ca0fa454c50cd9eaa3c5c0768ebca15301b401f808ca01317bc7dfc7ab03753ebe05680a914c51d861fe87609f47371c3c44f8f864246b27c3ce5723653dde60c941b157d3db62f586069ecb011c0258e4e9d573c5c07d8ebc9d3f0c8c095811a9d0f01bc03894349cf3) (ReplayFast.packedGroup 6 0x23c487590d7090244020cec00f003a02fc0ce4447824a03bc7df800f003a111c22884f5017e262a27ac5d70edd111e13f80ef1f7e293427a8981148a111c2f0929489eb04940778fbf0c5e11143208441280a16b42f184f529be1df485484ab0b1a1c8c82290350e8a410a2d6d40511e240ea13fd3af024b03bc0198fbf0ef61dcc3bc81250c2e2934a6087930bba17842d6827f03be076c477427f8c16220444587cf106609fc2f394251211179e47083e7293648c44b445ad949a236c305887f1102222c89987cf106609fc22388e112f6244c1f391252936048c306897312d223a40a4839f267d111e30588810f9e24244478a0e84ff23bc4b7888f13ad049600b800f003a25948b08193036a09fc06388f1024a1e2c52688db0c16222c41989ef128e0ff4393946711c109fe0c9929481df00cc7df863d0c5e1afc37186e101de259413f87790f16537c8b08a4d11b60004180890913de1c9c4a3427f80663efc31e862f0dc203bc371896504fe293400b801d1246390c816916109d642a478f84ad01c63b1c0768f5c84ff1afc31b8443002e003c220801d1cea4fbc00088070b5a14446ff890f1bd6179c44d40ef8c7a18bca7586e280673efc13f8447130a00cc205863d0c6e1bd407794ed061e2572077c40b004219041d983bd077210d418a8333065a4c6c3b64033a5ee03bc4c58a4d11f628ec30588810f9e232c48580330e1e4974470498b8c7a18bc37085f7033a175430a88f12049067631e862f0dc211142208a5681df18f431786e125ee1114220898b149a17dc0ce80ef14af458427e88f1036903be31e862f0dc24bdc00b801d0baa18544788f3701c603bc7bf419d8816003c01094a50c7a18bc370864112ca175430a88f11e6e1c8c7d3910b033a42d2502c8f1221d261613f8a04921726143cd890a888f09fc2238a058f1e2812522c90914ae53940194a059f7e29344848a21283a2602478cfb314ad111e223863d0c6e23c452285dd0ede1afc00094ef12b923c613f8fbf0c7a18bc37092f7140a23c42c58a4c91e3262c4784a05888a110488a498b8c822394a72444784fe3efc31e862f0b5216cc2ff87790bee29342c6898b0dc2111422092f729ca13f4223498b8c7a18bc22284410ede4bdc502898aa52b003c2228441003a02fc27e44478c7a18bc371876f11e109fe7df863d0c5e1114220929504fe4a4ca6f86e10ef22534a699273066509fe228840b1f7e110c0078447003a09fc0d685910bf6030c0d4817b030a15f43b9843284ff4a540c9840b1f7e18f4007801d018653cca3183e1232a09faa31d2951f7e003c00e80c329e653c4a3154f38c6e18bc22184410d4a12cc0c181a8a9e318f431b94ef861e1bd2a31c40b29dd4a56228929529be146294ac63d0c6e1bd42288193081600843208779252a0b6c28c83e124e60a2419652958ef24a527dfcfbf28c6102c31e86370dea0c340c9827507c253be010864124be4604196494b83aa252aa74c58905120dd2a31cfbf29d2518a4cdc99b129553a6228912f0a31534e2a89402a8c718f431b8fbf08a22934a60946329a61bd2a31cfbf08a253049d7c5ff28c54b5e2c38289260946d61fd84249f7f18f431b89091f7e29342e281db0066295c37a8a210bda4a0c44087cf109e46d42f0849912ca1e344a3949d13dd46d613a8909001e00740608a0f0156125426983e70d7e53a44f74fbf8c7a18dc37a8a21002e00748da896501c63efa8dac63d0c5e003c220801d0baa175c30a80c1141e1b7c8da8a129f7f2594a5789471f7e4b5a509d00d275e4092478ca1311e1068608e80a10341534e8169061124529162228441088e15142a194d29337291493d899aa9831de4a608792a9db1e34218492383be248a7cac30d1f2913de31e862f088a110497b84f709f253ae2f086e0a9d30c3415a54e787d2488a49cc4430882403480b848120451c9e2e283e70e4d24d62e183e90e4d248e0ea8922923b24e449a891d0a424ee2a72c94703a2242247dc5c50b7e23ea874c443088243a4777848129c7121477150e988861104867918921d153564298884a44348842115463a642269e91894d492cb0654a3148e9934e259444788e8a27b180c89e8880915717140ed88aaa9c3105c2ff801d1c21537e0c985e322c153762ed8554a6db102c1f04edf8b9652ea76cd4ab26da14fa76aced91daa3b7a6e0c3a70e220fa441a931f11aa0f246e054db8f1a10daa6cc78d246d45468a88972a9af1bd46ed54d58c6e19043a190ab882e507a76cced9090a121c85554d38bba1552a67c4831d7d35ce18f83a30e6a35caa64c78d01493b3e3518ecea98f105c708486587d221928b3c3ef22ce47d2a60c1930bca4582a5ec67b25a145a68b481a2a973437c2658f3ca9670c841d5835e91e323c448588e126764efa509c03314262614a60888e947728ec01988faa9630d840c2835c937b49cc4de54a9919647d2941c1db0c09498e072916e9ceb175ca574da1a332017c73a8da088a3064c22851b5801e007448480c103b227bc7ffc30d22f53efe4a381cd12113ece50786c513012276204889c9f330ee49414f95880e498a516c28d107d281628b851b0baa52ba501c413283d26de2d48428924b19fc97542eb88220baa32ac5ef08023efa2f3c0d3124911462ec94ae8067184c2f384430882))) (q (ReplayFast.packedGroup 6 0x74c9f7878b280a37f42c78bcf1a0e33fc22590149b63162c6888a4519f613b446788630e1e17242ec85871a2e457c663c11d085132de8fa91a924392eae32e91b2948b06b46888bab148a2d3c9ee878d1a32075468e8d19148a2d3c2f789851102232c88683c113f234325dec407061e44c25d5d0a1077a2efa591c6b30f0929164e78a45146717640d78a33085129165228d1894af44ec9da8130949b17ac4c24a45835a22d46888d170b7e17ac52288810c0529164658675035a34442df8409139e291468e91f51966453c93993cf0b52341c89d921f277e025461193b308ed29160d68d11116a345c29093fd280632cc08e87150a7d28ee39e87390c8928ce973804312a528861f4939f0849286e1f380a9270a4632228c27505ea45ec22882b0941f17dc3c7840b0f09281635f829893f704743e7944293df17e40e449d78bf61e02007c5f91f3e003c90f49bd8f161db24d3c5f70bae1e1435987869337172c0918ed881131a243828644810b0224042802280870254021800e93330d8c4a78d22931f0c24734941091d3175c2fc8429035e05c47cf921f012a003a359c68f0ede1acc474498b80e647824c2c5bf0c0d0016a218005098d26067c7874288c7011c27884630cd21dc24bdc6b50132130226cc4d924d5003e0078e9c92eb003c7d1496f801e515a4b4c00f23ad25960078e4692bb003c951494b801e4e424a3c00f1c9124e60078e16925f003c71742ad801e0ab20b5c00f02d511de0078476905b003c4164923801e374248ec00f1b61245e0078a1a9227003c744490f801e4caa485c00f1b8d04c600781308ce7003c3394503801e140a0b6c00f02d9242600791cc91f7003ca1548f1801e4a1a477c00f245123a600792108c8b003c3224023801e008a33ec43b0cf9238680c901d0e963fea127c24f196d236e5de81d51605226e29088978b924ee23f0c04108b91e0e185808c8efb33bc60a86c519a11d165b383f316351bde3288039051a4ada324cba9074a2eaa320d3eb198e332a31ec3e703b2171475481a48c6f003c15a82b3012a1f82317c00f081a09d41908799259a0664a1a947300463a1ca5f46138816521a2f3c3db06b5114600786671b9102be00780af00790dd637e93d28667003c8a98dd0801f0ccc007894684ff04d49d3400f84fe0ff40078a4d13f22882077c30928cd003e007861280670f9ca4d401d881e05841d7933e801f003c228801c801f18f400786370c5e1a8c199803301de356a007c00f0bcd00ce2c3803306e918f6007858f0bcf0ccc46d45ad90c621421bac5f706e913d61fe89f8888f170ca73444387d222ba220c5f70f0103be22184410c36185c07743758f0e1e042088374888b10443c3427f801e27ba063c55d1fd5005e2ff84ca801f0ccc007801709ea007652681d50666251a00bc033018e007400b80e309aa13d4221912f0a323d54813827f202d0b2620189f8811f1014222402187564812007c2c9018e00cc31b800f080e0c3413a919515f63a4a007c0c70c6e008400b800f003a4744a2f808e859313d4526833329ca0ccc01980c70a0a266401980c70a0a13d4526863d0c6e18bc32087b3088e3d347ab82c91212251c2e285ef037a44cc43f85ac888f111c068892e8b5b13d452689470bde1822282c407061a464227bcfe3207a0b2c7ad44cb8f1a4862222c3ab267d10b673f8880818f031c4ae43338066376c2ff89a6818f031c27a8a4d085a11140d6833329c2146493985e329be10a42fd811d0996252c2e181d51239132e0d684f5149a28cc305887f110244cc465899b23ea26f2199c1ad018e003c00e91a50bca4ff406184eb06661dc2222c445077a4f52222c42d09ea2934a708a44885b10b406386370c5e4e5a216c30f080e0ef4317800f085a09a48c08210885b031c27a808b0a35091e2f7941a824b102c3c140c7824a031c31e862f088a110427b92930dc200cc205878d29d21e0a092c9fb024a50fc8744125818e13dc0c191d2818f091c31e862f0dc604940638443088243ac86b9101090227ea092c0c709ea293400b800f003a091c47889fb21d22574092830f018605fc8d2893929ca10245914125848e031c35f88f113f618bc0078441003a283c4c08125287a0a3c0318211053228cc22580c31e59091ea1f80c78c7a18bc221800f0882007423f86e30bce12cc0638063041a08f412780c3048e10b426590d51e6a16b484a442d80663ce484c828f0859132e324800f003a030c2218a0f130202b47978f251bca3c8a123c03308861104875910921ae440483b9303212d031e31e862f0dc6091c063878d048d10b6019844121b2003c00e89750996030c79c42478882110c2f384b30c7a18bc371847f0066190447886f721d6442486b91010cb2091c885858d0e45091e3a58745217a04242168247212e379483b40c7801e110400e9405221e031ca5c85051e79179e31e862f0dc600cc2f386f70ede16a490c46f78c7a18bc3718a048bcf003c00e80c3096218f431786e30f1a23c479b8ef101f240922d6c6510ded1416148897489eb00cc90d444781aa034c48b427f8a0a24bc068898e833b075481641258886110484a90890902423a077c897295d00ce7df803301de049413f8447033a248c526419d8c6e18bc221844108a217dc27a858f0d46356c0ce85d50c2a) (q (ReplayFast.packedGroup 6 0xc7c49e91fd13990a7671286310c861cac0ee829d074e17140ee83e7146e45c47918f0d11a624c41fc8855138e3db47298a249f230e9c1d2899c93f717441f3842513f636ca79cc90503b2294c79c89049eaf0f9c3ed9133054220a418084249ea318e432191c11e971d0c9904f399e963ce41fe83f9128647044e74f3987ce34b47868a2f0e16369c09e8f389e970e7c1d38f3513713ce60f781e906c13cde290899a9cff0eb473f49fb8e1620ac4fd83629e6b07bc0f48f2d86ba4b141ad4d3783de07a469b4f258b921c3ca3a4d3786b604f469b4f238b86075c1f483a722a220d2787d1a91ed9259e006801b017e23ac785835712cd239e47381dd13653c2e0ec88ea851f0a3c785828d1e1d3c4e2e186ce9e1b51f42114ea9832a3aa2783c14f28b9394e20781eb03de05cc7294ed991964f92760c5ef1483170c3034a3d947a26bc52085c30e221b3a759c78b129923f6475873511f93aa620b917c9d43105c4c34e9d8bca06c2730c92b13d5396e2f781d52115395613692448317102c21781870316256a712cf250e223c8a0c5c1eb03d2062a70ec1ed03de4cdc72a83e09b4f26e43888a5293471b7499b4901881245f245fd18b117e24024c6c5f9002a006c82b921f082603923bfc63f0c721e143bf878091ef0c4c47b891e92d325cc4a149518c7e18c489786df266d24ae184897c91ef076446c48b792860734482483d8542529a410c0ab09a51dfe20a86f4870b003400d80bf093251fa189c1d3039a23b2142c5c7096e20820bbc1eb03de07a44a883850e160a142088393062605dc1b14313862626e232bc0150036498a189c28502fe25440f581ef0d020e140f492a71a160c4c32b866d81a2034c4c6465783d225441c281eb03de4a9c685831312562452189cf51067a3d2a142c1e9062607ac4a88265070a0a1400a83650cda3c2c7868f111d42195c19e802b03ee1f8c4468ec9268a3c549068f1c8cdb0c4c4a8800d003602fc47b877f0cd90e1620883848cdb07ac0f4831704bd0e164b48951050a18c40f5800d03da190c0f781e900360d941ca8393130e02fc7858f0d1b963c4433685330aa215347838f13116e196428087e30fd6223441e8ec9070a3c5423f857a930f064c8be4969803600344a88015050a3c6c05f89690efe401475489a3081a342c7ac8987074e398448f4987923203444c349a39c7645f24a8c3b506270c4c4be48f7832610348be4313850a23dc6e5831291ef003400d80bf03260c4e18986390c62190c0f78951081a244a3bfc1931d390c4e006801b050a0aec1828313017e064c0f681ef23590c4e6e58f0f1d3a0c4a142c97d015a23dc3bf8285014210444d1917c9257035449549a3832a342c11d8e2500be095c6d3477f881a268c8fe877e934725f405480ad050a028431f863103d2387472d80cb01da45bc18d88f3234a1b848c282571345396e142840d1cb63acc1da8f509d6700548cc917c9cb725f4056831b1c3b0c3c47b47618ec2109a142c28512f90a3e148828f1f9927fe70e82910369268ea488eb291e7236406988f292ab005401e917c91ef028460591a312a90a161cf81eb13460a149258c0b015207ac0f7868111b207a40a4816911fa17cc1ad813d02ee23dc8c38e5b01da06e43ee91a713fe0e54397915c9cb7369c8be89ff880a103418b4285850a05fc1cf81eb03de490a142c39f03d607bc92189a3181602a44738ed903d60e7c1f581ef0d02236431f814902d223f42f989ff05220a141988e5b1d863b04a4687631d8d396e46c80ed03721f6c46c818f1cb637b46f587b507ee45f272dc0151cb527fe00a81e9003627fa76cc1e903d60e7c0f78681002a006c19e833f1d663e440768f4b01c205ec3f649a381424f3c0d591a51db2268c792c9bf0e2a28da4d1c0a103564f3c05691a3134527fe75980ed01c63d2a4d1c9a30e2e27fa791c70f13553b6605093cf0c62190c8d281ab0e5618fc0f48fd705221b8481b4ea983d607bc3404e9d880a45f2744c91d22dd39fe11092049ceb215440b4e69820a0f0c3044e4985f6522c48e40118022001c0604e47829e0e8c39a840122912e365c681ba9c2f0c841d7835e8b9f07642e780ab228936e636e8db89bc31d4c2e487b89ba3133c2d1853c9b630ff41838de1211529162098f9e8a1f17c4233850e84fb09f49a4467b948a33ec6d88d191a1a077c33d8b4f293a170c70b8d1c8cf737446868db11a32291467d81df0cf644a42e1919d1a39374633d888111964f3c65991a503563742717c11d1b8137466e88d1c9c2f19ec8d244c9899237a2157c721055e0a626e4c30728c119ee6d88d19148a33ec0ef867b1b6234646e48b4f014245bc6ffc0cb0f7d19ee6e48b4f1bfe31bc6868413014236c468c8a4519f6064c4e783010612308c5df912f04ea341c2e0912907c2220442788cb285a1afc33d8cb31c2e34748fa85ff14ae344270bc5e528060a943b84dff948a33ec1838a4519f60fec6e48b4f0142273c2ff841722de487c06580430206500c3de8d1d105e480a6f2c5ff298d37266f28c23148a33ec18483e51b6234640eb83fd1b9210926f2cdb11a3244bc68385c1148a33ec0eb949d1a19003e209800e9ba347d46884dc9905244cc6f48d0c9b8f44d443d4db19b6234742c589cf1b8e2d3c20b88e89b8f05c46888a4519f6) (ReplayFast.packedGroup 6 0x4bec824903d1eb609cc245902a846300ac3f8888d0fca22f49c48e0f08fe3c743e38108836701bc98e901e82a719e42438231111a22f2037c15300de06cc76284832056404c9b8855a836701bc23f81530d0a06cc80980390cb240ac0c39007050a1fc43f292f31c1e20fc9a98f1d02120a0482084eb1876450a142d2eb02fe3ed20d9c1530cbe01bc23f8041268e14cc0bf92f126323ed48208f9d006b00d408581b280df054c18081f100de3b1481584af050a404c15e937102120ae41478c38850b01bc7628465050901be815806f0ab703ec78e406f8056054c9b890130cb201bc3f1883701ea383c92988cd1eb6042414084c3113101be3428065111a086c37d82bb1eb60254073926d00de4c2a0a9d0330ab61a14815937302a5156e8198685060207c4109847f090a1204762902b2026054c02080692712019c3f18f5b111a1bea0a9d033060207c41098f1d02a611fc24284811d8a404c01d84e700d200449c585df0a9e10a20a9cf1d0c9e1a140328e3d1c7e156c762802b117a223444482311eb60aec04a80e500de054c7da48bd8c9e4c3a2adc64f0d0a4c3c44692fd20923d6a142c17f203e061c7da86591c7a38fc803849d1faa0da43f88fb9235e1f942ac855b01d6233451692f30509226694e86e502e2031226dc09909b622622a8d4030aa23aca270c5df0326149c2dd9403234a13842a893a889c7170c38888bd1069117e22f934709c6135c937415582160db40aa49bf8bda17ac5ee49b387ce488a4d7d3c1110126ae1d3838492bf0f8c4af49a788023c1a4d1c1231dbd261e0ca8e90811307bc04448e9930e23a2010c4050041267612d9436931b1784a24497b87ce52824b8c67b158d1386270897a92d31b546e147ef892e1fba3adc1951b350a46148875a86df0ffc1b742cd87920b322b4c5f10ad1257e1fc8c0292ab1994768495187ba4a5a14dc1d7053524c62f89354924f0fcc6cc49198bfe4712325c65b0c9524561dd920e8a07190c281466f8d5619ba488c5fb1e8e09f451d490d8bf623de20584cb8f1a2c8c26548f3874e1d82475c3a90dba02f46db938f1b39239e47385bf17d1239e2e288e3835a2a0a46cc3a7280d201e09b8db68eef0ff407746df8f26208a32bd20b0355164e2e18bf4870b488430340c18f16269a02fc031070a03044be830112a2164c02f89968b273aa4264438592fa0e1418389ea899324641898f39123d03064be80c1070b0c0499b86bf00020cde0f681ef26d9030606089eb060e265a060c0c112fa017c4f540c192fa10640f781e906020e14060890507ce294c150882b09920e7c41e896912b60cdc4e744c9860218e431881eb03d238e44ad43d3877634da1c2c301036f07b40f482b1017a4cdc31f863100621b7a029c06125f640f497690308063195c0db898700620f4c0298417123103861d0831f068d014e0db898700a60c1c20a899680a706dc8d280a1130e0e141f280531d4206da029c1b7234a02844c383f707a628742648053122244bc0709452870b0fdc2128829105e44cc3de8417143a0fdca308de9082a24520dbc1ed0b2606dc20981ef032a0f820dbc9050cae0e140db863d128506de32b838500620f4c12b80c103da07a405080ab01521c9c0db89268caf00c44f54593806227ac4cb83fb070a195c1e9803104ae03044cb877711b217140f681e9059e164c50d8927014206de0db89108eef342c0f681ef01a237ac7a78f5d01c20f8235ec93d10f6285a1c2c3d30c72190c318863f0d79095e7ee81df281900c6395803080a7469431f8631100e51946fe86e280631ddc1e98031080e45f412b80531b75095e018805f03160c3c006801b017e101c8be8c0b1b95017e203830d1c3900c61e994c908161e34018405383b6075446c4031a2fa16bc3bb8d0b001a00541c2876f086a10cc02f86bf0062095c0298a591c962432403d40507091e0e18280d511551dfe2e294188cdb19b44a1477b83de0fe41fd89cd066e26422c2c3ed09290f4e2c283d31d6505e60bc898c8e57102c4c343d38c62190c9f883d28d3f17dc3c340c1801a006c18088e31cc2268c0604585a64e1dec47b85850bee1e2c3bf93ef0e561dec2eb86390c620034321876f0eda2f3c40387290d3e15fc9fa45858bee1e2c3bf93ef0e561dec2eb8639001a07b4321876f179e201c9f488f70d3e0f644c085850ada464c28b469f8bee005400d80e30c7e18e400681ed03de0f844aa87871b4238ac6e58deb0dea257c95c88f30d3e1e0c4b848e383da07a4180818b056239823bdd3ef131a186c99085771ea11dde0ca89008e571e2c1c241b78dba0ada070c77b08560c0448c81eb002a006c3c984150eee104407089430e56278c4c889cd09ee03441d291dd1bda3d344d98373036d1cae4f587270e56238c8d280a111cd1cae39385ef03d613dc068872b0ec23d34050836b234a23aa48cc919123e077c49e491983aa074c4f148e7932e1cae72d80d122d5164e1f38425105220ac89987cf034a164c2e2893d2116264214ec99f1e7226cc4df890511ce369c2e283e71e26234c46a885510663db4a4d89af133a394c7608918828f3ce448283e71c4a051c47389b3137e26ac2e28f1311a6235442a88331eda2614a4d89af0bde26747298918828f007c00681471e72241414e8a4f14520e9c49d93a1039e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b44f1891f0bde278c0d981e9006227cc3bf860b12da0a844404147849207bc0bb895b036618e431881eb03d238e4482839f028e24f41f381b303d607b4211882922661af450b89910bea06f4065937e828f0f9c1dd839f0b8a108c4158831119621547b68031028e160c51e424983de05dc4ad81b30c7218c40f5864303d238e41cf83b5077609248558743006e273c47e83e7084620ac4658735006228f2124c6390c86270c85589dd0e8608c639a803683df00c44ad81ef049e06cc31c863103d607a471c940d13c6095c4e188ed0776267c18f89f30776267c1cf93a10b1627620f7c419046105de0d981ef031605dc1248257046300c411842578626503448f91c113c509260d9818b13d60fe47854177836605dc12483f91256259a124c1b30316003400d896d11da398405f835683df093c12481b305020fdc31c86310c8607bc02f8e2112c9093e0d9818a8493256c124824f0062095c8e084c884af09240d983f70c7200340f6801f03de270c1ff84011312247c724819508a9093ea0689e2849300c420c89051e72092445f81dd0ef509260d980311e721064140805f1bc508fe6e3922a846b17bc6d841e38b8644a20d9c0310602294c0d981e313d6077c0ec81d3149224144a193f1238226e44e78f9107f2459c2c58a2e83c706cc32181e314921cac45b85f925ce48c40b19305141d078e0ed81d5120a250c0c98900836700c452981b307d20fd44f5872b120906ce0188a53046a29240f189eb1e721764214811d036644bc50585cd1b824fc44dc41b3806208d452481e3062e27ac0d98f3883c700c431f86390c62190c19b819507b208fc18687b30cda078a11fc1930c7e18c400681e900361b8405f897d13fe372a11ac23513d61cac11a89eb047e0c444ad423f920a003400d80bf12fa02a46e5917d08563c7a11ac03114a6170c1808235084a20c442a9129143908d620c860107f60ff44cb92d5128508c679c82568367064c0d9420b882a1a7a0f1cdeb22f906ce31c86310c8607bc20a891282af0e9c432415383fe516a040cbc9160a19545db406f8bc21dc2036c205129501a6133803f04c1014e3aa8736806f00dc819820b202601bc2438ec52056120480f87ef207a11fc034806d0102401c0a98fd9049e3fd402987f10fe62284454874b208a41040ab81090d923c7498b823d1fc60afc1c741578c361fbc3b187930c264142029c0372066082c809806f090e3b148158481203e054c7ec824f1fea1fbc23f81570aea3ed402992f91fc5055e01b90330416404c03784871d8a120480f847f20a1054e040900700de11fc1059013006e40cc240901f00d2121c762817f03063ed47ce923d0fc622349758152810300dc819820b202601bc243815680df40ac105901300de3b1401681b3203e01640408037206606cc80f86770416211c80941b3892606ca0c8c9b7243d01be03781b281d713a426c406f895a40aa034c037206619e40a94037806e3b1425886ab006e3b1403782bd1fc500de0378fe30416404c0759007006e120c80f902b28723fd40348fd90cc2376201bc0eb200e01bc7f180371fb201a40c88ff4806f03ac803806f1fc6015c1059013005a4d8c1298f9d03c63fd404087af235e00dc82083550ab5078e0759007032350e481540eb80de3f8c02b820b202600b407592d3032103ae0758fd90416404c23f8483203e40ac34593130d4e078a0c8c06f1fc6015c1059013005a22cc0c8901f04621bbc7da42318322407c0758fd900de3f8c02b820b20260da497582170cfe0aec81e91e70212189c78e902b1cfa4c4c0f1c2851fe906460378fe300ae082c809802d26fa01bc7f18ec906ca0b0415d849d1f6a49e44638557032204248f384f71bb63a620c8c5f10416404c0168e3d1c7e194461f844d0a4208d2075c06f1fc6015c1059013005a38f471f8659046208fc3d787ad235e1f944469257119a03ac41f81f726a6171c198833920560644989901f05823b2493c88c704da0d9c29085f1096e0e0a0c8d0410cba0a041059013119a130c0759257111a01bc7f1865903c610e471e8e3f1eb609249a181090c4e0a1c3608f1d265a47ac80f8685058249e43cb82c70a4220940c842499fc640f427b9334847f01bc7f180570416404c88d823188fe06ce0d9902a80df082c80982ef049609147628ff500de120c118406f80de3e74177823f1fb2092c76282451fea07ac07d8f1d051e1ebc3f2824920550a3e07a8f65051d0926105901305de08fc7ec82451fea092c76280fb1e3a00b4707883f02120a042758899050901be105901305de092c7628249200e09147fa823f1fb214043f592df01ea3d6c03784830c3d0bbe991902a857b096c12a8ff500d23f62147cfb500863d6a105d02b093e06ce974904482af061c7624153a3aa3f8a037c1b3203d01a60a98ec500de407c0ab901304160104248806d060207c4109806882af40ac1478f5b0072054c762806f203e4c4c3f79033057a21f43f1888d00a6055c7da42bd85020a3414581091e3a13ac96e428f80de407c0a98ec500da0c040f8821301e23c7401d902b092e47ac034428581ea3d6a0a9c153206601bc118d01f01ea3d6c0d9d3132055054e0d990130cb2015c037901f0cf2121c37b815305de042415d88dd207906ce02b806f203e06cc81986790462) (ReplayFast.packedGroup 6 0x290432c922f1116258c1e6883301dd1c962f18949147249cc2df912f1382260c1f5872513a61d544fa81df061249823aac9950b7e178c21c843f087610f421491bb023a02cc511872b8a7a07b442f905f236e032c28447258b7e10e421f843b087a508c51180cb0a12216c33a8cc70a791bee25686fb0e4a28e233bc43f087619da392c1d50b7e063c2f58725079e181443f91331bd2288a392c5bf0bd610fc21e922e8df7063c2f586bd83aa10f421f87530b8648ba256c12314a21af437d893f031e06b451584ad24e626d237dc6bd024649cc4ca86fb1369070e20981b703851c5e2e486588df7048c21f843b0bfe105c98582570292482c2b081ab10d252a451546bd824617c450c44ad8ea610e421f843d0b921c5c25646b38d6606b4a01811d0d7a17ac21c843f146216fc37bc53d0cea220490e46c987664f5235ec12329911ace28389ed035a077c2858a308d4f02cc321c1ed2615142e2f58439087e16fc4c2850b078a22043a3919e878b10fc21e86070c8621fc1e383c5103d1a7e2e18f0f10691a1621c843f087a3a0c740922e8c8710fc21e8385079a0f3c917461f8aca24ca2e5c5cb0c05005620480148b97535426742bd929227d42ff82bc8667177419945a78bfe003215ec4090579159620481908a1710fc21d87d923562932283c1231495132609184c913c911369858043a34a500c021916e8247190c2c38123089a4f7447f44eb887210fc21e8684889b190c9ee864324361ba4507872f0d3e23d4091c44d024613ac2e58439087e169c28341238c8613ac2c3812327d226c2283c507089a161c321921b0dd2216c50a843b087a142c2fa80cb22de24da283c44d0b0e190c9938a4324361ba40c684eb087e10ec21e8de110b6141c50a444d8aca17cc27585cb031a190c21c843f08764c9c507872f0abe113443487530cea14f49f4812313811596321861f0c86254c06584eb087610f4973814906a6172c21c843f141e1cbc2b288690cea14f409193e91351187e90d8a0f0dd21cbc34f892c89d713ac4f6858b0c3d1a7e21f843b087a17c4283886d0abd113621f843b0899187e9938a0f0e5e4f7447c861f081606349f489ad14721d4c2c38a27087e10ec37387110d3e24cc2f9844c8d3f163c2fb843b0c8a47044e486eb074642da2a2c60f0bb210a40d781932436136c2a246858b8e16b626785ad0a7912c621c843f09610e3e1c78e190ed1190e27589ec8bbf10fc21d85de89d713ac3218a0c8ca34afc3514645a2de09cc48c462fa7de1e2c9f644eb943e18bc32284eb0ca11916322858f08761a7c317c685120e17dc0e98995128a095c20b920b11d206ac3174645a7de1912342c6850c891a7e30d82f320411a1621c93ef0f1612644bf80a903b23c7c27390148cf31c841d44677829e36b490a85608cdb011c8a044eb87fa13aa007c1af016210a405b800e8cb310e421f91f50e2e4962275c0d309d51956397855e889b11349c64651a6162512327c1cf134d19162c5862e8c87162c2c784c30c7218ba31fc711074e173443246398a2e4fba31bc415018118be3178a548c631c544cd462f899228c2313c321075e20e230fc5d10b9628e22efc44d10d215822d3c6750a79156e38792588a031e4420492e709ef060421944eb887610f42fa91db037913a621d843d0a1113961f4897289b3207c97044cb8b9a2832264c439087e1c3c2e4925909d912c638785c90a7512be20880c0895b41fc2d34497892e03540688b6e892f32540698b3689231dcc17f448b836e072a23bc2a30185119614c87211d351156190835e8373034c0ea94130371113621e843f0f710fde20693f687b30fd4747437186160dc21e9c5d70ede0e3e272866487071d5c19787110dce40121b3c3fb060e488a1abc79320590d56182826d099a209c493400d88161784006433984ea0bfa19bc3d522fd003600684ca8667003447b4331801a2432189c00d1221010e0068042810b003404242ef801a28ea163c00d0d65003e006800e8183003406042bf801a3a2215ec00d14ad0ab60068a32853b0034317428f801a18da145c00d066504c60068130850b00344ba4257801a25ba127c00d12b90926006894683df003415640cd801a03320b5c00d02d507b6006847683d7003441641e9801a248a0dbc00d123906ce006890e831700344854179801a1d6a0b6c00d02d905de0068908828f003447d405f801a23ba018c00d0c89008e0068022803f4d643b6401b896e24c200ac5a9243d00360a3803102f2017c39586010366378c00681df02f100360a38179003e00c402f86010e5627cc0d98631001a07b400a86430036105c497872502ee1e4c853405f8e56017c1408e6082f329244ad8147003e17640d986390c6207ac0f48e3902f210a200fc95b028e062c39581b30c7218c40f5864303d206dc0188e390f260f4c1da87250b16389473089cf0b0e07ac0d990690c72005400f864302ea1d0c7de83732149062e01881ad0c62190c1e98725036618fc0f48e25036e1b8488f9063214e0a3402f41778e22267a0a3c1b30316051c0bb80311e7105de01888ed03de256c0f489f307ea05dc05084c70fae23548b88841221a0a7438589d90776367a0bbc9f302ee0eec79a417793e606cc318864303d2267c39287111fe63f5c78d828b00bd051e12481ef028e)) (q (ReplayFast.packedGroup 6 0x40521b3cd7f194617b41b346779afe50746294659989250746bb46259cba260230fc829226637a46be45dfa93a35fa2e5c5ed16d508d61f482348a8b18f439380f181e20a6a283c835156d13ae5be8ca30b862e2a175c22105d6032c8bc44e9906a339a23ec83518bd10fe20b8195002e1e3447294cb26ea4c8221ec32117ad055e388815688770e9c8b34439a07206bc2ec81930bee486c507936509b615149e585ba878b104c522921f02b206da1b6d3b3279e02540f64333801614c211bc1fb06423cb20e5d10d235226120aac27511d60c2c6dc408f8292023a091c68f26ed014e0d58d86802b1a5423e400380a6000c2ff861f002a141c2e28a1f0bda0f141d2923113a1014e02989ec81db032c8e7400380062512029c0030c3e102c02984eb12921e3407685fb066624cc2e593db123503b6029800309d625243c6861f002a141c2e2818d087e10f449b85eb245e196409140538c3e005428385c5031a10fc21e8753245e17ac2f68053116a2852029c507002a171421f843d0ea6187c0c681cb245d000e001861f002a141c2e284e90ea62952001c61f002a141c2e2805300060f1c27440538c3e005428385c5079e13a2001c4390a0e17bc30f80150b8a10ec2748607091e402444087cf034a068c71885730c3e155c71f80031c4e061c0768da88007000c312836d02aa08dc029450b8cd2116a21cc5070bde187c00a85c5087210fc35384e90c0e0f1c440888b0f9e19d441981a3023a1a1428585df13be289c1e2949b0a760e7c4e5870b08a9142e30f80150a0e171427483c70bde181c44087cf034604741e790090292222c419867510fe219c21f843b0cee1f64397850b13b627241e294d108220e7c99f89ac8a17187c00a85070b8a10e421f850b0b9614ec4e289a10e16385a342c5070bde1a9c30f80150b8a13a43c681238a0e187c00a85c5024610ec34290af1d151a9e51f86a70a0e17bc30f80150b8a19dc7b684e911020f3c1e387cf091e069435e86b313891af635385070bde187c00a85c509d20f3c1e38f6d111620cc44087cf034a123c93886bd29a227b235ec3c7079e187c00a85070b8a2684359c0f124451a9e283861f002a171427486598bba10e43c693d10a9a3a0a30fc0150a0e07444a28507002a07744f684eba15628fc98581490a0e17ac2758a5503024f5223ed1c708fa01cc82c45df944e26c42e5c015087e18c22b2c3e7039e053c2f98b8c8ac3104439d87888a7b14b438444f587f63c9a275c0150ba21d4c0c685de89c30ff469644cb8f260292264c08715aa020c01140e1a2c60382256c3e329350d4e0b391a5017302cc05c8022858f1dcc16342bf8cba196c9d442bda61645bc0af81ab132a0afc95041cb8bde17b449640158a0e132c2df8a310992241c2658015095a0af42fd84e082db17ec293841702da376c0e5857d0b0209ca15ec5bf1472288c275841906a60af2275ca2313ea42ac27a89488997005425684cb14a913a621f843d031e17bc91744cb8992241c2f283310996077c26490ab03aa2482265c9ed09964ff448344cb89960f142f685ef125a113448344cb874e26ea264c015147d0d4e0ea80d306a61e9c442860a895b12b451f44b18bda21e2256c507095a17bc32c44ada1562512246c4170e8239021a9c43b087a06c62f68508802b241c256801506a606c40d686a68363048c503843f087606c48db8867143217c427485610196034c06a8149127e44b44c941b18bca10e421e884d10be12340d884ce891b048c21c843f023a04dc29e8a2a86a712b400a8353280617ac21c843f023a04dc35386f714010d4e25685eb002a10e421e85c1234a02842e54015802a12341a984b10bd6132c21c843d099227543018881109e4f9c26744c98bd610fc21d81df14820f1443f888110ce232c3ec87471e2512c61a98015024613240d68a2a836302840d84353891a00542658123087210f40d480a106a6281c2678123035a12c45154353891a06a40d6801509961d4c27584cb0ea6187c2f5843f087a0d4c392892886a710a42d4843b087a1594204913b0292032c1a989fc8c3f17ac0d480a1087210f42e544eb8bd6028421c843f087610f450084cf109a219c40f8561031e052430f448d802a132c21c843d023a04dc24686bd014213ac2f586b30b962802359c4eb0bd6132c37d44eb824628ac2758a06891b04d409b81230d6604dc099811d09961d4c21c843f087610f42f5871713b6077c9178e29091a38b238bc5eb0df710e421f86f68d7b04d409b80150d7a280438b89a48d7b04d409b81230d7a1ace3598a2a8d7b46ec2d4813709961d4c21f843d0bd61af437d8725831e075491746fba8d224ca35ec40902f6487a00ac123087210fc21d8a1114a217ac2e086bd023a04dc51c853d09d6217c33a80a110ce22042b086050292077c0ea91bb13ea00544a446bd8352048c52885c10bd610e421f843b087a0284267884d109e219c44085610c0a05240ef81d513ea15944a446a782461a9c51585c7140d1ace38b89b48963214443184b08d4f16fc2e08a00891b123422e44ad8d6612b232cc18f0d7912b60d686fb0bc612b449989950d4e46ea256c4ad0bd61bec39285c30bd6178c21c843f087610f48979273132a196438b89a1123610a48dd811d01661cac4d446598b861d4c21f843d03be) (q (ReplayFast.packedGroup 6 0x7ec27443558bb24fc489781ad0852339c1aa8e2e854301341508d4708fb076457a42a1948a17e4209921f01ba07b45f781fd009a47041808d4707d2345c57a83a51079093618f83a3049906ce0ab800880a706cc00480530542101c180918317dd0a86651830518a5014e6c8805303660024150861f0bbe1e5c1808506854300240d980530c3e177c2e1830115ea2df45f785ef0c1221fc440913311960a84845847c8c3f528c5f745df83aa076c53440539b2206cc89781ad0bbe01343cb80530dce146481481d516d62dcc5a185ed196d177e30f85df03aa2df230fc77f0365177e89781ad06aa2df42f7860910fe44cc8458ca281e32bd45be80f10c7910ee9ab87050d2d06ce0d98d471b222df42e181df0bbd06460ac8129032106ce004830102ae0dfc62981b31a8e364457a81df0876078c6bf443ba69622021bfc3091a8d06ce004804d02af328c1838d4681d721744bd400980123652026c29f04ad00261bf804d02ae101c07580090c3e46042c5843b0365187e1878bee899f18b47a9443b839a2df221cc01125110dfe026800902ae17e4203878f059f388c3758436857b0dfca444157809a00240ab878f27d2039c1ec858b00a60af20abc04d02ae002215ec6e71f19055e20485f9243651b450740eb8012013421c8af4809b0024075804d1a8e0fa40ab81d916fa0ff43aa415795ea4fc46bf8b7d19ce034c2fa81d311e501368e08d47009a0fe468b404da382095c15e82cf03b20cec20a85f707d2109441587cf098e02842e88a210d7e47042c5861b0dd6055c27c804d13f50b3e68b83f90b160b3a15ec257057a265457a42bd9ade47046bf928d057a0fe4561800f183d0af657a93f1001e0af460842cf83b217441678db30e1e35920abc05310ca055c1d28cae86ab17242e68d64847f112c26740eb81d6351c1f48ca315ea0fec2e881d9143610945108db30d62314c414882b0d7e1c2c38791330f9e362439d9393027a028439540eb801208fc07542bd8c7e30f211fc5f727e217640d691bb1a8e074ca3b86b316e610ec5a141b38dce014c7f940eb80124fc40d686e700a6410c30d9028801300246c840538e221c3c66e400980a6106400481d516fa014c20c800903b607541aa865915ea070c6bf8c53251a35ba029c1b301d6014c5bd81d307fa0fa430f842480a703ac0d98053047e076412b8af31afa0a7c4ca8c51251a35b211fc23f15e647741688ce4847f477467285ff07d248c412b8d7d1a2a0a7c4ca83f9074231446b6841f10ae1332075c23f0366077c075423f80a606cc0ef8793067506ce02981b3001103ae49a8b7c80a703ac3d78ca100a62dec0e9823f1af9014e3d780eb00a607645798ca107f617fc985923102b234543d98c5127c235b493982bd074a33948b38d868f6717fc9188d1522de4c2c0d6836d1b0e31146724053a3ba339465083fb07d2105c2ff87b324622bcc68a83a1083e20ac465920b23ea014a3d9c3fb0ba247740ab8ce48f5f03ac0ef85c307d20d9a3d6ce871c291ac61688ce68cb32df412b829f15e906ce6a281d503b62d5c5698d35036630bc94681c31a5506ce5ab8d350bda06cc0d6865919790d5600480eb1b22076c57a81d516fa07541aa86b08f430ef418a46b1881217fc98593b502b21ac43b6c0b923451ac6985815923fa10248b781930d6207b494e809b03524f3c3b683e08df71d6c19646b1835a04cc0d480a10d6232646458c010e1e21e42cf87b68d6335bc9f08c5286ab1dfc5be40eb8012351463c81d503b62d5c56980eb185e0d546959273197a34d42f68de500320af432cccb71a7903ae0048d4503b62b4c0ea8b57035a34f469a85ed196e32f4985836d22dd00260048d471b2203ac37d85c30d6235fc2f6912915ea507444083f50f9e232c3ae875f039620d426394430e161afc32c8c11014204741dc8bbd13311bee07581ad0df62df46298d890bde1e522e5c5ef0b951e7e9e485ba8df7070c35840eb861a1bec07587970a0f170c283934b1102078c30485ef16d5141e2e18a69228e141a3cbc30d1f3103ae1868275080e06548ca925f20c246041f08fed04ae46e428c800b01763a4c1968fff0e0e03aa37dc30d225e514a35ec6bd0df5070e2f191a3132a10a4059812903da070a358c6e50a3240946b786c518a51a9e894814129051a562e1860923524efa32bc0e707b23d72275c4170bfe195a004c6a71a8e00242758d9088fb07ec23e43d98d2a2ccc06a8b6a801300246c841f98d7e07e2004c4090bfe45bc708920b0012027404d91a30f2e0f6415886b1056a460499743d9881245bc2ff8e11241602748d1879706220f623cbc5c31afe17b4894888111962bd41fa8dcd03961afc0fc865887b329fc1fa89bf07b2072c35f81f917c91e561f981ca86ab0d5469a46a79b22351c6518d6f0b861a9c5c58b7c8d4f328c9f08c530efe2bd405593690d4d1dfe9858159081217fc9da916f23fa065414f836d0ef723c490583e103521db61208769952a1d6e31a863b29ad1d56212882922661cee6bf8de916f9003e2ec800e8e57393c18c82b504ee3792199c18b2641001619993468007000c002421f8006087a392c0031fbd1c5e00187a08e13000c3ca46fb800621ca37bc0030f2d1af6001879e8d670ff41fd8b328d4f44ac263469581a2034c64846858c36) (ReplayFast.packedGroup 6 0xd5489488810f9e44949c980a110ae0d5c08e860104ea06548b784630196037c06e806d05620c0417380c910a21e4a42bc3550a1a0f9c2e287552252222c41987eb2852526c63747558c021d5428683e706ae0d5442b94290c16220444587cf106625eca4d8d008eab14341f3835528521d5444588330f5a108c1d28d0c8f5b0fe41fd8c688eab0d54305450d817a0d543aa850d15de16fca4e8a6c8a1b14341ab86010f5a215e2098275032a45bc23192cd01be03740db806d01760ac415b82e70dba1a623d6c7550bda0d5c05e8355106e2bbc4c2888b1066109c1cf83a5091a25c2286c755017a0d54952949d14da1d541aa80bd254a44a41ab888b10661eb430085ed017a0d548b780df130e03740368413259a06dc065819504ea397443f91b7027214343c98851060246e40298e8c90a3222c41988850f7a109c081839f0142511a286c0cb01921ba417882e70a1a382c53c47ad86ae02f41aa8837084e0e7c4268979081e1eb47d5484d874a25c2423c3a90e3e1c6c3db483d86021efa41bc307155120b62df8ae4904f178412747f392d20bba284c5ed096e142229ac5bf29561f3c44086070e2a16744cd43c78b8a06342f68495015612dc78283c70a6a48d23f5c30723691ede0f483128f6716fc1c243578b120d5a3d7d33b21f11dfe3a083988eab02f457447498a9a502a1abc58306ad15b62e2854486af0d5405e90ab06ae15b430588810f9e2b5c66094ab1a8115b62b6873b8b8a16fc577456d8ada17bca4e83fd0c12222c419854528822aca2b6c6010a36182c44087cf14da25ec9c980a10e761b741d484f90aa6450497182b7247615b239dcb6129562cf21abc60106aa0d5a395c5c30b8a2b62393c5c50b7e2b42382c48120411c0e0688c748dff4a2436ac0bb0ad51ae633086a2825f15cc09746978c020d5e28d83568caf0c1c64e4639a02e408c2408485201a010475e45df8bbe18e424094ce8c7340642438eba8bbf402c80784851d7115b686680871b3915ae2ef80b5004514be3e5932904f20ad2231c27526810d461fe944084e718a4316862b065a4902097cddb04e6416205ec5830cae02f40b3815d0c7102f632b8355025e05c48d280bd0bca118c3008519032617ec297834f016213042dd94030bf640342c481850ada15ac0c18ffd202e3af42418cab0d96043c93e839882e31b4c7c593a8825f195c34b9403025e05c48d2819304ea10548aa83512752516436c89170ce51a5e1aa86970c0244bc359c51901ce1ac624b8f548d2f113432b46778d720274260466b860e2cda32cc7492045195e897863d86aa180431e46458a960e7231fd2b319861c3c65d463d8f2637d231cc34f23490e76190839c8c3f1b6c36a80308bbf177c011453f8e1e14fa245ceef2312538c86743c38826122a083c60b0786041a2efc8f1013d0e3613a830b071915468ea8273232114be00c852f0f3913a613a830b22ca1544a2784e88aa30eec18581fb0106453223ec16708f90d3e058834e8a0f0c9c1f044e98162008a1aac1db06aa42ac0ea8a6c88fb0574011435586aa11f49d981d5215604d41dc8a87279e02c401181670312020c587447d86aa4c540ea90ab170606b40ea90ab16ee07548558b4703aa42ac8fa88d310aa0e045b743d991e20f821c0c5ed24390d560ef90ab03aa2d6a16dc59d112d0446150804320c20b6c30082a10012126428c811086970e048e542db85424c84064868f008610240ca800923fa23949f191ef0e0a1bfc3b542a58bce4bfc1b1428983f6459415c87631bed049600482a1008625342f2876f0cc606b48a787290dfa500c14482a52376064c1a58407086a007c16d812486970a9c9b642c3854a09049d4862d27750a86021878d0011055e112826282230f640738f8481e317949e8878d080e064c1868275292e0f8400f81110bca064c1f08e4517d9010e0ab80431a8e074c5be404382ae010c23e80f100120b0c2c782a1238234843c593ef264203248b7930b0c8a162c72b868f299a05fc1e98ece858703c40048355072d055e078800902ae351c1618b7d07fa1cec899882906962bd41f38355054210921aac78b09310b0e0ab800901e21e2c161415781e200246a38d6f1afe055c57a80ab12f61f4c3de8dc90c6e328a0abc63702ae0d521cbc58f0c710dfe069876086970024078878b0c6e0d2c32b4367845a244a1aac78b129a50141b393fd06a90d9e1d393f119cd0d562a893bd28061e2c98881851fcd0cd63fe83e307f609b419a8396869f02dc01140f19b22002407881d503be076c5ab844d15a50abe3de946081e30abc1aa8d4715ea03c41a7867681e32bd42e28b7d01e21c9a1a7c2750012171420a819507c235fc89488810f9e25ec6b786dd07521c042e28275272602848bd82b7061619ac1a792c90e521634a054355855e351c57a83e70b8a0d9a157cd470012113415782a118a62df46bf83e51b890abe00482af02aa351c2268b7d1afe35bc2e0949c855f351c004844d02ae0f645be8ca30bde0a6c6d887610b7e0f8c1cf8d89055e339a08bc703022e14c20d9c88b10660b12029c6d90da600c2021c5ff082e0024021921e80133654004805303660a841808f4317dd0a861bf8c528367014c0048301222e06cc029800917de0a846a38b7d03a60ff41aa8af50e7617443ed8f571196)))) (q (q (ReplayFast.packedGroup 6 0x1ed413582d4921712dc649472d896e2422339c3af1215093e1d7872c840f09d4159917b082a4b3410386730de61bc448b85af049d24361f68dd292170c840b7472d835a0c848a7813510261cb2095c12b0272008a318c5e5229e06b4a0293bd129906861dd81a0843f0e9410f41e78a4218c20f2c1e503ce20723c8c5d70f22187229fc5210a7d136629084d8840b081401149098be24fea483c5cd0e1e50cc5f08758847f171c25b823e920b1a3405e4901952a1e22144c4d5112a399436d41a18512068415248ffa70e0ada47ec6d902a5141e13a840d0a0d000e085800291f7064c2314815902a21da47cc3f90d29138e39a84e28d7b025c061438d8326118c193838c8c8b170c3e8446b8b8635d21d8c3b105d511a6234846b0d7905ae190816b0c8923de30191ab22b900be2008735005d23d60548c1a91e712dc40f48f1984e223c56548ef99ea119c67848dd9676298479b8b5486c3105c0ca832102d649d41b088dd0e422e8216ac2b305aa1dc2476c32124ea2372475c5ff082e47ca232cdad1831050e19081431baa46f41d6846485d7102c18782eb298523a68f78dda91bb0c8420883ad11b9191646587cf1c0d05ae0fd897904ee1044190819524ea081c102818b02d6376c322905891bb4b440a3873f04524812463c6f3112922fe3478624917b09ec44c438d871a06dc1b848b787b60d7a282c22d0a0922a676c8880876f0edca6148a1964a1b145c1489d8442099244cc40d24ed225e1f28a5a9113355ca558cca8cb31794198442d885a182a25dc5c1097515b6056925a8acb19647fe45138a2640b21abc1d506ad11460ea8b8a81e303c474e421f88021592030c061043d10c62188450825f15d409744f583b615b213fc3bb04fd0d4e0ec84f482bb05741a9487d880a49da11ac1d5046915161f18544900b074c402411180e604421b8c27506e121ce2068e7e85231d4c148486d87fa2e3210fc683043d1aee0e686ba90bf07644c7479d83a636c2382c1d914351b562e292828d97075ca4e46b187f60ff459b46958b8a0f9c1c246938b8216fc6b4463d8b8a170454f461f8bda2cba309c88b106615f22dbc5ed16dd16ae2f685ef16a512ee34a93bf0d8a167c25d457d87f60c0ca33456b87ca526a295c3e7152d14363c18c2c870313b48d4838088a331f41828c3288630c1c1848c04842303ec75b4049842201240228e9c87b3398c9a8432b8bf61b2c3a0885e86532a541ec423b8816470a0b3c1670de902f615f86a280e702f403990610d61007ea0285e5003e014a111c405076610c20b3c279224502ee202920680e702f43588073017622d4186827502ce141403892890c7a143430941678d6202f403980bb05e21e5c45a8407061a09d42fd87731cca1c1436d80b508fa059c2db85ab07660e620b3c57d0b12154205dcf9509aa101c18680bb076608ac41c8329064e1b5422840bb861a101c26a8f9504461a4c13a80bb0c3e14b49a8935b02ce21b2111c2750a56088a05dc30d09aa3e543cb840704ea3ffc15980bb016a11f4111935126b6083c009886d0b6e09ca111c2750d5a088c0f4832b0ad501ce358807315f602f2039c0bd0d620c3411d8797116a101c13a83550c0216ac8ca879d1cca1b6c94780b1112a4a2423e807310db17ec3b9857c8f3b465418684d51f2a1a4c82a85191db51b4e3b386d30f39217e17883988477000411d86bf255d1ac62c486b090b7100424748518cb652d208dc3db023623c2423c5fb0d95210e5fa8a83288a2f62358c0bd0d6222d407346b18c0202f428d8355113a1ac2382c0bd06221c149d5426784ce4afc35c42a583f60a9235cc2670d72097a3f9c2671f52097a3aac83516f11c161de80bc8ccf034433347038c3e456a36dc30d04ea4cf47ff46b397063734536466f84ea5154046803f2295199e0698c968c7b0ad433382b08bfb481c30f45aba8d60f822a2c3ef07da2b621abc3fd060e382472d41f38e0a40d205ec5ab017a0d5c1aa854509321a5c72185fb03e64fca2c0cc7d1cb62d6a2a2c355017a18046fa40bd817a16ac1ab83550c021e4c42382990a8a160428e8e328a4f17f40b183c2817b16ac1ab86010f26211c2c4860106aa02f428d87930bf616ac1ab85271c6640342a2863d122e3d1c8c785732046405c2408d248c7b081c38f81530cdd16ae2c490ab017a0d5430080e705ca2b7a239c0e71eaa0b96172870316a50b9606980d5165507ce48b82750502191c10386db0566456c15b80b51fb611fc721832f0aae0b9417089391fca11cc810927910861f940f945458bf61b4c36c891705de3d1a297c5ab1b55149e22d866912a914363b987f2817b14341ab80bd0cf20d542c08696817b14341ab80bd0c7a1c8414c86d30db217ec1778f470a7a07a205ec3550c0202f435943598a321ac20b6c307174902f62fe81950a1a149c1ab916f017a0a642ee86d30db23a142dd82ef013a05b205ec601017a45bc1ab87932642032439e8e8526521bd4947827906b214ba286c85b0eaa0d5428685c50a8a0d5c42f860b1102232c423885090bf1d541aa850d0b8a15141f383570c16220444587cf106625eca4d8627169521765b484ed16e1216e1aa850d0b8a15143aa866b07ce0d5c42d87eb084a0fe43138b2890b70d5442bc7e9106121465bb84ed17051d5628687550b8a) (q (ReplayFast.packedGroup 6 0x2e922a5d273155214ee602850d8bd6506a13cc1cb1545007613c801d097b47f49858159082e17fc9da916f032a23ac74283e106521bea246c5ff082e11260ca829f032248c49da877a855717aca0d8c14854b395c6ed42798bfe105c00e819524624c2c0ac80e507c21da419641f98e0e0cb20d0d41d1971052e55e941b182d0416204842e81d300548b98dda81cb45bc2ff84171bde532c8938dda803b42ac072801d082e4f6c1dc93d5207e0a848b780b7082e17fc9058e11013a03a454185c503b63db444088cb0f9e18045fa884303f23732074c6231506076c7b6888111962fd487c8be8803b0394013801c814f48dc09e8104803b00740d690ab008617ac30080a70e420a641d486bf15ae171436a8881109e03a2082c3bb05560a92074cd39104234ba053c79304f1007685580430bfe105c913801d04f218043c987270bd62b5c0ed809110fe220443387cf0892029c18081a11795029e0ed8091110a1ef443f81050f7e03a405380a310ce17ac4f48d3919f6350439a852113ee157c0a584670e49112606580d520b233d46998149270108ce233850f12621ba42d186551bb50396855841701ca4f6c150841723020c54985814922de10fc8fe83b90bfe06549138e11013a08cc300858d0a3611240ed85431b3e0944571444992e21cd42f58afd15d22b6c2e184492356159a119c2330bd6076ca0d848c88af188c0ed860511021f3c22b87af10b1123662687af18b508ce31185eb12e2180c43f88670e6a457457740e5804e17fc20b9227091a2b5a00ec19506420ebc0b0801d1f1e1a0482c809b0466089c072448d9a721e0c61944898a1a34ca23fc3f3221a2bba22bcae52836310a13cc417032a032499087cb0d1e09e431242ab8e420a641558d9e889317b4301444791961f3c1fa84c728861d7c050811d0d7e26621cec3ff26650d866668335874a13aa13bc5eb15e907160ee86f482e7105c7d58847091a1d040b9839d075a152a0b5c277013d035e2c68748804f071463181c502d60cd49fe8aa903be182c4458833110219d43e7887f082e06542e2897b224a4e4c019811d0142029c22b84470b8a06342ff841702220a0430085e107521b74385872106c2148429d844909fa502c25a84bd08fe24240a380270ce24afc06b8ba503f639421b0c36118d5115e5cf88ed18d1111e63388ed17390cd660293fd155210642e2941d0e0a217ca0d87ad073e17ac38e416b838a105c2ff9227066a077c08885eb088e0fa40e58a411102222c46588331e26526c385816b15464a4454d416b91963c4c38586450d7e1f3c2e1816b224a4e4c5cc811d0142393a223c1df15560f9c048888111161f3c4199125293604745d38c71081f07ec1d6922c866b105c2ff92271552103c2e1911d0bfe077c2238bfd0bda078c3d78881110a2ffc3e788cb109604f424a93930c8a3c4c5fd80a10d7e1c2c5c28d230b1a11245fc833501f6160c244846700110cd63d78bff027a232c789870b0c8a1afc2e187cf2726028469184570b1a176c9af819524460fe45fb8321075e1a0411392c308be0cd2223c1df283a509438287cf0f5a2204313884c881f2aac603941d192d0716223840f038a113455d41c583be0f9c0e287eb022220c442a8090838b077c0e244eb8e6a3c92223c40f03be0c1c223888b106648ac21383a523fa32d2223c40f088e1f542e185bf09d6338a3eac1df08323db48558042888f077c20c844702224af43f5883110aa1f54461c5c30b8a2af23eac1df22522acc3ea8c0c888f17ac18381df07f61bd42238abc909b3db4004440f83be213408885eb060e230c1fd819527fa1bd4a0383a51506103c4b8484d91864ff418383fb109a14ae39d81df121e182c44588330a561faa487c30703be0fec1f287d5244617b4574484d83be10649388583008617aca0386f51099184e309860a921b3a1494e48c395ce230a47fc55d2041230e18381df07f6230c08885eb088e17ac18381df07f61bd457e48c383be0c1c1fd911d10ae109242ccc47284a2baa0e2c5c507ce1f543f5883110aa216205bc135279e10a405b80b10b5207b40e29499031121668948c0c904f44a442c850e8f6f49cc8cd93ce8e3b123402146f58b8a26ca352c195082e0324990916f0d4a4c2a368c31f07d620ac368880b27851b5e72388c30e991b463a9882910562074465905c889f056c22744d98b921362005c00b000e05d20e3c2e1038d1a96a6589e68ccb2f7c865440f881e23b22fac68f006116be2d785b3121e25822d2c66511fd14f636c871d27510f5e2fa8d8087270f5c1ed83b5072514a62909367287508a61da822902f90eae42386270b06509c7c586f4825b0c9c096937880430eac19093090d4a4d74344802089f31dcc9d881e8887f10fc8b7427d8bc20ebc190827d0ee2169448b887284fb105438f827c897f268c407890c866b13e427d8459097e008a189c7cf231a067c2cc8334858f0b1c36886d70f6e0bbc38d853c858f17843b88db5104e1c7c379831284fb1c6c0c581e9240a09f4116814683df26342f086f10de60b1c0f481ef00be14a4945877900de15541ee846e923717cc2fa8d7c83171784163827d031524661d38bb0922f1b4436b818a92231b5c413429584da15f44bb8294921f0b1c3c240498bca4f1402447b5a87648541a142d59016) (ReplayFast.packedGroup 6 0x163497785df17a502ee1909249081a204c3fb920505ae18ec05d82e10b660a121afc6010f260c6c7638ff71cf2239c5e580f505350d6e0cc88bc841b52141068de684f34f3c93993ff265a05d2104c54d104105ce583860d1785013e097804e828f2f8c542941d172d04be0bf930a811317fc20992bf0112051a027c5ff0c4a104c300916f0dd6013c9fe81ad215648c43db8f872559013e8fe86010c4a013c95685ff08261bac8b7812f02e6095c7b186fd0e864afc13c41738b06149c1008f6323662eac8ec8da4825f1804312804f255a45bc06f80dd025617fc20986eb02e60d8c2f386fd025e1d0c18d91b8825f180495685890b061cf42b992db236619a428d812e82e718940278173008617ac2c98a830c0e220444587cf1066509431c41738c02189402792ad0a4e1ce410481e90d3104be305848b1102232c3d9404fa2de037c06e812b0bfe104c3758625032a013c0b9812f06b60d8c2f383250e3e07a46ed87bf087618cc18d808904c904be2ff84130dd605cc097820104ad05ce1908764825f1894027804322de037c06e812b0bfe104c3758595063605cc38587210e3e1c6c3b481e91102220c4458ddb0f9e1e94419872f025e18e20b9c413032a22dc1af893904120bda097c74f284a29d41d28a76809f45bc06f80dd025617fc20986eb02e60b1c2c185890a4e03140978475009e19c4104859506361aac17b81470e7a1bcc34d46718776160c2c4852708ea4942293ca870a4d18e65c48b87006629c2312c4130772460421e88b508264f6c15083b9177a46040ca82bb04ae10fc8b7930b01960b9c16c82df029201dc6ed872f0c4a395c34486710c7206b48d98dae8c7300942f591810602180442d85190a9218e47f088b11cd1216e1dc8a830b8a17ac304885b10fe22041fa886711961d744fb870b088e2fa242dc5eb28362e5a42ac0ab11e9187e58c861f16a9213657b8dad1591172e2f585ca9097015c6fd82168c5718a4315891090871aac571483181a6152c42d867a9043253c2a783628fab4ad42aa414588b20514a378d228f97180428d902c8f7f104c0ca83db08760bda3d9cbc317aa13b45e847ad87e217140d1478388260654064932105da1bcc3124769949a024457742f787b60c940f482f6828f104c0ca9331028e0d7a2cac2f11fe239c213cc225227101de03b80e8813f09ec04f402f9b5a053c899887f1eda1654017400d84f200349cc8008801b050c00685c108a209e40068143003a01cc9cc8b2527c22e0a1acc4c30c020d62006c76902861e0c00684510b064a92006c14304f21da43c181430bf600342c1862308a11e0e8a785bd08a11dee2e28afc8ed309e400e8b6507724f542c1927314da2e0c5bb8b6f0e1e17b4a40474983b629ba3a2c1db14d91c969fe81ad16ce1d140e58b608e3b49343878b768e0f2c9c537941d16e1016e1fa85ef091e016c804435593f20d5237dcd3b1a661e5461546558b861714537461f87e616ac0e541c5a446071444b46138b8a16fc533454b8b8616fc6c74443804e2baa1c0c8f11a3d0d562e185bf1af509e600e8601008609e4a0793fd24e60d5213cc14304f2010c03985830bde422c899882910fe0e043bb898518990e064c28d4084f300740a1827900850d563c9865484f301cc5ad86131649050e631808f803a050c04786d524e606b40ea8b2d166251a4599861f06aa21e4589408f803a050c1c08b370886023c0d681110b863db443f91331b5a22041dc8279108a0c8463742798222170c7b6887f226636b444088cb15364a44385875d078227e4550408f8222170c7b6887f226636b44408073077209e437d808e84f3232c87c8845064231aa047c5c31eda220433a85ef0eae2a8c13c854b0a7e0f04190811d2012204c04746fb8cf61a0609a819307721014190925f260e48b2221c01d02862cdc2f78443035a3014a0d8aa8888730141f984428703050c00e86810df6075c0ee8a5d035a2cc41c08b2e8df707545954681803a1a040a1405b80061f3c4408a408007016c00181a28d032cdc3408c7d09ea2aa2340cb37026a17bc2e186071102232c63e83e9115e1914789830108621afc3858ba503f644820a1c68102851b560ea81db14b91a069cc8ca88a971a045524143803a050c2a581d703a231fc9fe8a9c8a972cac59c81dd0a9514ee2e285bf1545050e00e853b166e32a42f7804318fa0ff427a8aa90286181c804888b029e20cc33d877706422e9413f8c04828716542df863d193a050c33d46819546269c54d463d829e00ba23bc3af0642064c09a8e9d1f1e0d6ca39809708ed14ee00e853b0c7a32a232ac60100e610c418b85890a3a427a31ec5830c7a322431385ef0c0e222c41993fd18fa31bc0198aa88c7b189c2c185ef18fa327463783fd0b7e0e9434a838515520f948978c048c0b0f943d9453b8a762ce22a5d3fd14b914ee595862716520fe41d293fd14ba187c34a444383963272154c5c30b7e327a05bc3e90395009e2e18442803b009c00e8c630a9631f420493db23020c0445a82a107720aa4a5180b70c7a2aa42f5916f0196076c30488850f7a040c0558b9c85530aa420493db116a14ec15042a9881246041dc819523fa45bc07293d511220f8418a8aa9035a04d49e787b705524b7496c948f04c9152e63e840927b622d4150854b2946))) (q (ReplayFast.packedGroup 6 0x2bbc2df83fd07ca17bc30388af05360e14804888b0602032c1cf814910662a0c449949b12e1042e3c683b700410156123803f00aa2b5c3c683b6816f1194617409f8402008a02dc3b7013d00fe01080b7007e016c2f7941b0c46181c44088cb10fe44cc1dd82eb08fe042a02dc623007e17bc30388811196016c54c8a93221a0f044fc8a9080b70cbc05b803f0c4617bc303887f226622044658021077605d42009483188e17bc3038881031e1d4c1fa81cb0c32016a0bac5ef05d608b468e40b78c4602dc2f786071102222c465883302ea1ddc0be835e82eb188c2f786071102232c0ba911d09ea2a640e58a9282eb05d41af40b7809e02dc2f685ab163a2994a1287d711aa217205bc6230c0e22043e788cb069a110ca0d8a6f016e2982221ca5b21f22c9a1a6cb7914ce368c58f40218042027c02a813d05321c8491c818706c5015604f93fd05ae17bc1a6843b10fe44cc01080550886520ca0d8a7a888717bca0d8970869b0b5c2f7843b10fe44cc01080551846520c5c742d7809e184c16b860b11021f3ca08834d0bda299221dc73b0c0d015619083af00a9042e57586a71591041e2e185c51531027e04f81ad013e04f40138021009e041c1dc84d1064210ec2f7810b0886506c5648401088f27e45754443984a10044fc8c46821717bc09e83b909a20c842e1860710fe44cc085941b0b0600246d68970821717bc2e18607110221fc899813d07721344190810b06cf36b41b3410b91961f3c54584c71082042c42a443b809e027c16b834d0bd60d9e2c18008869b506c53642d7809e2c92085c70b088d041e39581070bde0d7ca1085ef0c0e220446587cf0a660cbc4b58a8d00b65114420840118521c2c7bb83af088d041e58c8a610b56506a04fc0270042027c083810b1799041e09a807d020d042e08585ef0b86181c44088cb10fe44cc010809f069a009c16b434d826a0c841d784d0813f042c2f780270042188c303887f22660d341af809f06ce506c31385ef0c46181c43f91331592520c5744367804e042c2f7834d06be00841dc8367030613421b3c10b0bde0d34311860710fe44cc44087cf06423094a418858813f17bc0048dad013e2134a0d8c24813f0ee404f435f95b2506c61a434d821617bc31186071102232c013802102fa0d3431185ef0c0e21fc899948308ae2ba21a6c3b90bde188c303888111960d34a0d925d0e160d7c05d94b286bf1c3c560434d813e08b660e90f9151505f60ba941b24ba1c3c5684175985a43e4546410b804e008403e804f007e2c442db8135009e042c083c407230206a418080a1020d042e5aa8795163100fe0278b83009e00fa04fc32100ab02ec268403f964a1c7453640299082497452d4027805206b401f85ef005201549808027045a22ba02ac309172e02dc5c8403f805204d420c8021009e39e4a03839f22da0c842684029807e10640278e7900520024a03862722d900a62f58029007f0ff427a89f908860c245384029883200840278e790caa181c440888b119620cc213839f22da1c1c3228f130d7e1c2c19093b700fa013c0838e690142032c014809f02560d8c01f894f004650548f640298ada3ebc58d402180420ee4014810b0b064ff40ba872700aa0ebc2f78f770802123c065817d058e03120bec31b1c0905d602a802902164ff401083af07720e7c2f783fd0d2a160c4fc882d0c0e0e1444583e5106618e202ac0290216160c9fe805482a32afca0e8cf4824f30643538c2a821700841dc839f021617bc093914f035a16f4303888111960d342f78607111620cc21384e52861049e0148583021617bc01083b9073e188c30388811116232c41992810699042e014802107720e7c0278e790b0601549e792730142501c5ae8b1909762d4202ac0210772013c73c839f06ce501c2d540298042013c0be93fd0772010c1d7839f06be00a42f58175285d00a691b8299232e1afc000813d0a660ee402183af065e39e47c98eb5030216340148fad0216015409387c10f8a13bc41d81510e6a00dc3ba86331cae413c3718fef0c9a3fa42a0846e86cf39e43098607111620cc213836682fb00841dc83af073e013c0be4367a42e2c621afc5eb06be05d45db89a7178d05d62f588e707fa40241c2814f02e90d7e5828b0b15fe2c0c1fc860485f3034c24742d78df627e4a4183c119ee443467e4285829e21b2116c3e5172d05f62c980090b96181c43f888b226620cc0be8bb71b5a2c120bec4271cf225cc6d6817587ca2e1a05dc321276e0d6c095408183d21054057836705f100860278021017602040b9c583027a0a64390818906c6002c9e6408181764f549fe80210c16220444587cf106618e40408189023a1eb4541408181764ff4305887f22664f54010804f0c0205240408589058e15d4355851b02e611d424540818c1621fc43391330c02010c4df817d0b7e27dc04087350c1a2c0a05dc021009e180405d9273026a4f3c99693ff031205d42bb8589006e1aac28e856481770084027822d0b0600242f585930c0e21fc89980ba845b2a0c0a387af17d102ee5878dad177d008619093b700420d6c09584550e364f5405d417d94fa506c5c840bb86424edc1ad812b249248b4206831b015e2264489822d0e7e05f2010c321276e1034027835f230200841ad862702560624916894f0176) (q (ReplayFast.packedGroup 6 0x13a01fc021001a16f48a781df0c46169c393403183b6077c568402983be3dda006c03f005200841978055003a0034a0785eb27fa06b40184055807e00a40108601082a013c9fe81ad0f26077c02a941f0f0645ba02ac5ab0061013e0108601281e47248fe8257082a507c7b1804f0f264ab406486fd1ee5013e12b8087077608047b18139261617fc20a871b0e3e07a46ed91270112255c132403183be2d7458c803116a900fe1dc803f009e102402a91808103076c5494055865e007421e941f0eae17fc8b7825726160b9c0a48ddb224e395c3708055035a46cc3db405580421d5c00485eb00aa020430188791102232c92e870b028a076c57040818e5e17ac301887f10ce506c4fb8aee80ab00840ed8a96809f013c01f802924e62c942db887916c9013e01080290e8900fe1dc832f009e4ff40d68135229e06a42d4803f08120074a0f9195020a48c40e4947b09fe05bc3db82a525b1013e1dc93d50042076c57e403f80524e645c1403187e626bc301402983aa0082013c2390729008604081ad007e0cbc010801d004e013c32a800d011e3db444588330afa2d6c1978021001a0074013804f0caa3db444088cb010204f402a94b30e1600a40188a6e80ab0cbc010801d009e29b401f83f1031a0cbc1dc8021001a0074013804f0caa3db4440808f04da2e0c3a98845073a2d3a01fc04f007d009e04081ad004e1714027832f004200745364027810206b4013832f009e008400685eb003a023c303888b1066041c2be8b5a804f0cbc0409271009e00840068557003a296c01380b6809f0cbc04081ad009e008404780db0b8a170c2018446809f013c1978081035a041c14c86bf24e21c84010808f0806063c09e800d0aae16642e2809f00aa09b42be830307ca0a54414881d03e23a5a083d4d901030cbc010801d001a17ac0188081020e049c09a81a924e641941ac8724824f299c52d879514dd041e04080db2602188a06dc32f00422e2c047408180620cbc010800d0bd60074047808127324ff43098a6114b60fec18181c4810300c41978021011e4e649fe804f0b7e1c9c549857d105244cc43d8ae4809f0cbc010800d00624ff49cc808f080617ac247860701b6222c419804f0afa2b3a027c32f004200c49fe808f0806123c06d8a9080630cbc010800d0bd6023c018941b007f0cbc010801d164900c62e28b8a804f2c844a08b170bd623e2010c0310832009c2c6869700420eec01f8027027a013c39082991036367c45b86bf01022c9410181f1064a0f540f48a6d1baa028444a8301052e1fa44004081804e00841dd9271006200fc02786010b1a182c28d88811ffa1f3ca128940806300fc013804f006206b453640318102041c004850d0102041c00485c500420eec01f8027009e2c9c58c83f51eda101c18788810f9e232c42294450eba1d7c1928b1b0e1600c2083c081007e009c0279237054217aca0d80b7a9b22c62001c7cf0005027e55f802f15a5000e8998753031e06f40f280028103160c013405b95fa00cc68e403f804e06b402d8021077600fc013813d0b060024040922d06b60c8456a93b7013d02067b685c30b8a00bc564405b807e009c300805b0832020202dc87f226600841dd803f0bde009c300805b05d602063c9858d0f95016e02d887f2266220401f802706ce1f3ca12897080b721fc8998021077617bc02d83210fda052417581b91a71016e02d803f020e00840138127082a2204465887f22660eec1878583001236b46128a8b108221146e6870b064a00c635f8d9f1b6a080c018822505ed016e44087cf10fe44cc01083bb007e17bc04082eb007e22043e7808100b621fc89980270b060a846d68c251516511460d4081986a2a34a228c28807f009c01083bb10361c8409e88b7007e09f46ea8d9f07aa028491b804f09f2225418082391bfe0cda01fc027246e1c842f7813d00420eec40d8d9f116e0f54101860b10fe00fc89983fd0c1a06f40a484f90196062417d824305fd00fe01f80270b0648dc150927110fe44cc6d694d902a100fe01f887f0c1500fe013858324e244cca6c80b6804f020401f813500420eec0be804f004e2d3c027802702ea2c9442b856a827f0eec1908ad506b64edc09f802282eb0204013804f00422ef430f8b5c821744d43bb402782ea0204013803f026a008414d822c804f05d420c80270bde00fc300808102161e4c303887f110244cc465824f058e36b462484ed18a90b1e61284ed183905d6040803f026a00840ba829b877605f6190881310e5009e01f862702fa009c9fe822d87fa0d541f285ef0c0e222c419949b0cf5009e0be84190bf6189c20a85ef007e1804040810b0f26181c1c487851102220c378872f11961e94177822d0e16009c13ec3bb04065002116c6cf184a0e943a7417d8c4e02040bac5ef007e00845de88310df5042e2e185bf189d02069fe803f807e0b5a02ac02f151500fe02a8a970bde1714303888b106622043e7803f02160ff41f3829b224a25cc91180cb023a0e7c180817506424edc70b922d24921c6c0404175911620cc02a80331845042e02a803f021630ca02ac04f00aa29b40ba804f00aa184c01f817d169e189c13e822d1eda2df2116c8810f9e223c5b2417d809e0fe41d28695110e172c1638b6482eb015401f804f02162d6a02ac24700aa) (ReplayFast.packedGroup 6 0x3459285c5283a054459f4077802a503c03b8a9715d2042c40241479152182206cc0d9029a1eaa09ec01516b5030e2e285c115c1024e1d0828480ef00545364025802a00345a34015832a00942ff801500ee06b421f88b502e645bc20b80c31c220274300851923fa4c2c00e8549018a04bc375817b0a86024c8148f97067e3ff2049c1db21060e8c04940c3a616056400a8025035a03148fe800d0c02146409e916f082e065417382d92536376a03bc015004a16342ff84170dd601dc097916f0c0214542ff8195001a1b943c98161221e032406e877d299a19dc9098543018601148624077804a180400a858d0a2a11340628077062e04f60978eaa80ef009400a812f22de16342ff84170dd611342c180df01d201dc06e85dd032a04f42a0854d0b76130435a8770827b00942c1916f01be03a4006858323fa395c09e81a080ef177430085150bfe06546ed86f30de20bc4a6687f30cee017c35591c90b76182c2a085471102122c8bb87cf0701005698580250bb6105c2ff81950c0216340bd801507a2482c2dd85430a82146c82d4015802a4c2c0bd85ff082e1bac012858d025e22d403b817322de47f421f813b0bb6003430082570a3611640a391271cae4aa437087d4828f180428d800d1bb60bc417387f30d56051c2458bb900aa2eb200ac0250bfe105c09d8583002904ee0d581c32415005609d8015004a18042c68161862e10c428d8793213d04ee006801502e617ac012860122de037406f92ad02ee058409d887e82c3180c30581df0e5504ee433930b0e5e176c0a4816103da158c72b84590a3e4aa42aa409b82c2527a00ad30b02760054012800d02c20df472b817d082e17fc04d8e1082fb05840be825708b2068620b85ff0c0204bc2c686eb0a363ff48c7848b195505f612b8459027b1804097858d23d2146c8c7848a827700940068ddb082e17fc98591fd02b204ec708939b065a026a09dcddb04ae04ec0f7409b832a44ec04d83e0824f10cc3d08434820b42f41469080812717ac89e8ac880534e8c4144025824e00a4855812502ea04148fe8025012605f40d04093a6160524226813c804b049c01490ab024a17ac226817512060414985814922de032c8fe8257004a44f42f58903146a313c6bd8d6b1a2602b425b831f0e6a0e8c301887f110246dc4088867109e14241bc8563285a0f2c29185250d821b0c0498468824f04140148175089a0034093417d80aa05f20d0c0551a0504f6481813c82fb34242588c1c820b00a48fe810501ca4c2c20b85ff032a003490581a907c209041be875a820b16fc014930b029245bc855844d024a17ac0be860310fe219c4fb872f1bb60b9c0c0810482fb17ac2df8601255a1cbc47b4175a616056420b85ff276a1db20b1cc9f055244f20a2d28d1a65049e6078cd5199a4a3467141078386104c0ca94030bca07ac736827b05860f82040c6030f6252ea014c081024e00a408388b518ee12245684029824e00740408029028a2a4c5ff85c5060e06cc8948c42828b00740a285c502a30e9c42f41458a562a8a093c081005200340938145185a303c45a843f02e61a7c62741458102049c0a28173116a05445684145810217aca0d8aee824f0204014800d020e058c0a285c502ea303c6219129111620cc2568c1d024e2e420bac5c5283a217c1d38cd4828b00a4040800d156a2a4c1d38309280d041e040817315de143462640818052020408381750a6a05120bac10722de00a429a80cb02960c24455414b801a3052083c081116a041c56b41278e82036a083c029020e007404088b510d616fc0d991290a562a82083c10706122a5a083c0290b7e02048b7816311b200345448ab306120f942f691292446222c1fc8833155a109c1cf832a810300a40068081020e05cc2f58a4d11021f3c46594ab024e10fc87c814a82e7010c21f8008820f020456b85bf082e17fc21f91fd243e00240a4810681131c5404440818052003420c8043149a22043e7808129560aaa040c0290832010c526888b1066020400e886b05890206014841900862934445883302e62a5c014808082e700a420c8043149a222c41988810a4217ac2df85ff032a003454483e501de0f341e783f90f722ab425a8161156612dc0e58ab1157a29cc2f08ad50f3e036a0a8d41d1a65051600688b503423022093c00d2836302206dc3b527f1020618482c48053076c014808101b62b745728031251a10fc578402983b64c2c0a490ab23fa036c9528029087e049a014d0ab04ee47f401480432616052439a88f6827b17ac6898c9f063e0ffc1d187350273180c73a837881b71cec0ed8aef2616052485591fd01b6049e00481078bd60034301887f10ce27dc55d8cb70e6a2b2206dd30b029200342d380b7008617ac014873513ee21c440c887715ad02160428590816f077c557408f83be2b62044c3a30e9901561d184e2809f47d41ff831f1ca900fe18f83a3097d003600685bf0b8a170c2de8021065e453c0ea803f003a503c53794d914cd00fe010800d0b7a453c0ea85c10b7e17142e1803f281e298c5378a6707722ef4315872124e204f40b9828306c500fe010800d0b7a453c0ef85c10b8a00fc952854929b22b3201fc00d0b7a453c2e285c30c0200fc02783b9177a2bf409e87210b1a386c28d820920b5013e00685bd229e))))) (q (q (q (ReplayFast.packedGroup 6 0x8841454077881601dc00b410f8766043c22786ff03c709d41868fff286a17f20b1c275061a0a2203bc0150222058c374869f1b0a2bf406985c500ee209c6c7858d1ab9058e13a830d02220cbc26a88951cca1b6c9a6869f005e3472080c69f1705005e00b801d02c61e3420585af03c64e649f1817726222534a029403234a0c5415381012925078e0b1878d0c02078c6fa42c3822200520adcae11552056c5364017865e058c3c6840b0b5e0b0c00b93210d1e4f549f1930b22de1a941c3837d00e647bc1f0838b0ed50b0e0f181630f1a18040738519092e3e120f1c163038b1e3424c81c48347078c5b7416382c6007419784bd0029067698581590bfe4ed48b7819511d63a141f083290eb6026a0b1c01500e600242f5819d035a068c0a18163196e32a20d1c1ad225e240c0398009034611445bb946916c9068e8978b8302b635d20cec0150586068c36a814300e606720d1c60103de0b0c2e181a308a229b20d1c015058601cc00485eb0b860fd4162860911021f3c46584c703461acc42080a1023a1afc385869f168e393c58742c58b861142161cca915fa2e0c2e28450836315740d84191832a4ed414f81910651007e463801e85570cbc46e871516a90a961528b52855319dc2dd4161910205843e78cb9295634ca152ccf51ae632e20b0c87f110244cc3e7887b02c22a7214dc5c107fa06ca095ccb5005e33a200cc01902550a661fd81b283bb0fb42e281dd0365075e2f783fd03ad000e001882a852b33040198cb2850b1b4c3b841d7874e075c5d1412b877604ac9d640bb875e02ea141c02b109509f60ea82f884ef17c42b3424fa7161692123c5c90a7d07be0f7924e82070f8c0814241839e424211cc1d30eed07e62f7891a832f065c283416b8286318208cc11903f102d605a816a83a30f6c1ec41cb83b60f1a00fc193003d06e624f838e829b17ac0dc414b8f160f4a0a3c49f08bd0096a0b9444802b05342f7814b002a051c0d681c5039600340e88025028e316a012c0250f1a00540a581c50c02163428941cb8b8a170454741c5829a17bc0e285c5002a051c00681cb18b607463038881119620d460a41cb839600940a585db028e0cc462941cb829a00940e28015028e0034048887f226636b40e58c5b0d3e30520e5c6c9184505360a3814c802b051c00a81c503a22c920e2c147029606b454b419d8d3e00220a3c19d0bde506c0e285c3033a17bc0a581ad001a072c0a38aba839707540ce41c5804a07140ce814b035a00540e58afd077a06b4305887f2266396c554830f29b5072e1de81ad27aa08b20e2c8e3029506760a581ad002a29b4a0e8b6e8297067462681c50bde0674006814b18b630540ea83ef0395052e0128239038a0674120819d0295090603b8a96838b0054592819d804a067400a800d038a2ddc670854b1b1e20d446491331cb62fa48ca8c9c838b009411c819d15de50746bc419d833a17bc0e283f303aa072a0e2c19d03aa090401285bf171632a48ca8bf4833b09040ce8015001a07145a382470b120022123c5eb196d07160e28241804a08e401285bf002a003412081ef048614d45c58aa90f1a387c54142438a6a29b2093c40b0f1a049a120cabb048e2d1a11cd403030a4f520cec015001a067411c8d5b16be17bc66483eb039635720cec00d04721b9c0ce85ef03aa18041208715298909062df86031102232c2d0800d19dd067600682390dce067400a8601168e1c54120811d085206a42f1938b0a3a436c2258b6484832e0c16d8cb6810316fc2f58080847300940ce86010cb216420cec19d0b7e08e400a800d048217bc55d8cb715f9090611c8a6c833b009400a86010f1a164419885e10a3a031479e819d1f5d08e60ed842c845b07543a441ef83aa1d120dec0d30a1d05de0ea81db14bd02ce38a8d8e80ef074429a4025804a06b403b401b81a6006a012c177004a003430080b30dce18fc3c99042816702cc01280772806469408e80a103de16246a081bd1a4907be0f780b2841307545a840b3804a02cc69742038e2a0e8c36b41ef804a01dc0d68d41001a00540128077280604740f28cc10b82180c44086752976351a0f6c1d516a907ae0ea8b5c83cb17ac2f78b5683931b146a641c5802a2e0a0dec5c1089606f444086030b3e16742d641bd909e19d46e840e181c2040a0d9c5eb135506861fd8b3882a30ff44fc8d62827b1e7464e410387f25142059c1770c1621fc0128177002a02cc08191330c0234e45ad94830dbe33ea081c0b3004a05dc03b801502ba21fc8998b5b0b0234e4a418cfb0e82040a059c177004a010c059800d19821a7c6a640b3808605dc43f9133027a36b40128015016626342c08cfb1a72062c0a8810381b62f2a059c015004a010c0bb887f226604f46d6800d00ee012444287bd110219d4660858119f634e46a080d302a216fca5d811d1d3a0284059810306022f2c17e83b501c6224a09ec025027905f61da889c804b05dc01281a10c160ff4006887f111644cc419817c834300940a6417d900a5104606402582ee009442b8776804b05dc18488d9004905de0ea801503be2d6a0b9c5351a8505860a194ab18ed056e2e0845082a317bc0a481b882171ae4379810a829b0054592412d82b604b2085c73f07ed01de03b810b1866507469c410b95ae01de03b84f5002a) (ReplayFast.packedGroup 6 0x179400d8429023a113400b81ed002a01cc04080428037027c00d805501aa017c00a86dd075226343858719074e0f8ca03860b06020c1c44088831116202c3d288330e9e12b4a20872f0792376c1a281e903e22e9463782b30452059a02fc01501aa017c02a809f0bba006c1d3832f280e182c18083071102222c3e78833095a037c06b8d0712f625c206fcaa912f6323a06bc2752372105c0ca916f032e481c06f80ec81ab017c04f805501ae00541d486dd002e180430588810f9e2b5c2e280d481af005c02f860b11021f3c06b8ad681db014c3b8828f291103ae1848c4c813f0b0c2f5805f0876027c1d3887f1102222c3e7880b1066109c180809f00be0054a2083fb07920e9c1f1805501d61b741d4870b068a07c415982b904ea028429d9393155103aea2083cf079a4a94075853512f635a2075caef15d21cb4570409f802e027c02fc01b089a015200dc01b0202005407580170146010c2f5805f074e0f8c02a801b0a7a03b45b285c1280e0e1433583f9161e19ec078c3b5051503b61f183fd036627e42e08d6081d7005c05180430bd6017c1d383e30d263db41c2887f079a0f3c1fe8b6516ee14844798b6e80bf005407580550036017c00b832f16b6005c05180430c16220443f91b7005e44cc0f2908b01da14f407882a519e6170408740f1835602840c9846304ea10540969207069e07a41158337112a032c41e40ed802e31cc2e0810f18e903ae00b8b5b00be005c0518043264a3db443f91b7110234bc0878d3881b323f4145408f876a113c1a781652811017e080801b802e006c02f80a300860f8c0478a6d05362b82047c4f5012203ac5b2405f8146006c02f83e3002e010c39d81b307fa090c5bb405f8146005c02a801b074e0f8c02185eb01b21054047801504ea1b741d4898d14da36d438c81e903ae024c02f80cb154e25c2047c5c501222204047888a81b30e9c1f180d914da0d5c55440d98d620772047c7cf106600540d2842704ea1b7405083010569006e00b808f0146010c00d932505563db443f8881236e1f3c06c8acd021e2b3a06cc5350b0a34a200dc017011e028c021858d0c1621fc8db80d914c22b3c566801b1595036630588810f9e035e2c28d2e811f028c00b808f013f2b5c29a8d40811f023c00b804300aa035c2cb85c514c22b3c04f80d3029a182c4c6818b10fe00dc8db81b081af005c0218f6d11021f3c02a80170c02005436e83a915ae03561f681a50142035a047c08f014701cc00a408f802e010c19780a31eda023c155816108a22a72051c5c514c22a741648ace811f005c300845308e5016e1fe81a080ab005c00a807300b6010c0478055065e0fbc0ef81ad00e6010c2f585c30c7e47ec3ae4055802e180453591fd03be015495d408f802e005403980430d3e016e00a805b002e077c0f580a303b6013404740a380b6005c19784bd03d5016e06a80d9009a1dec06a80d901460e9c00b807300863db44458833084e0c0430092ad0e5e220c3d287510d3a4b2c026805b0d32363c5fa916f025a1bc41788249076a01a206cc0d5082e17fc1978449014603642e28aab060e236206cc01700e6010c05183e3053232a206ac0a301aa17043bd912f02a2397a06ac01700e6010c1f181b307fa2e0a051c01700e6010c30080f11eda21fc43380d518fe028c02692ad1a762b6439781730b1a349c23382770fb205242d180ed20b1028e00b8073008603c47b688810cea21fc8db8b5d014603646988d3b021f063c2f580d304fa053425b8509079e15643dc40d99b6e201c08e94bb1a85028e00b807316ba035402180f11eda22043e7854515b206940b980a30b1a349c69d8f6d11021f3c843801710fe219c8db89f10bd6034c06c84670a1e24c438b85a3097222b42af87310dd9035600b80f100e6010c197845116ba17fc20b80d5246206441188cfc81ab005c2288b5d1eda21fc43391b70bd62b640b9858d1a4e34ec06a823281e338dc96088070e55007e20581e30de6141200bc017002a01cc078810f0f2e007a087c78d0255007e00a801f002e03c4087804d03b62aea087c01500e6002400f8017021e03c2095c19508c609d418691b926420d2ca4b410f832a118c8fe94a326160df401b8735175103c600a8017061a1e5c9f1801500e6002400f80f102ee44bc0ea8b49167a06b4a348b4081e30054039800901e2005c00a830d00e6102c300912f238610bc21a851902c61bcc3b98181030e00dc7d88edb0aba4d3c80b40f1802e007c00a8073001217ac4618609110203c4186934b157503c600a8073001217ac00f88c30c1222043e7887f2266005c186840b157a2d2466d812b13f2088c1d883c102c612543798773021e334a03bc00d19b22aeca0e8c14803f005c00f930b00ee005200fc017003e1e348308014803f007c00b80f1002a2bec03980090b96075472f81a7035a180c4408883169e232c3d280890ea9069e89e822c81e3007c3008015225e07ba00fc015003e005c98580778302218200fc017081601dc0d3878d002a0c3413a801f01e1069e00a81c500ee005c47d8275061a064c197840b0c020a7c8e1843524be0af436d8119112a4dec28c8779205216ec0d38f970682018c10781d124ca09ca0e2c077020344bc00a40778c0201dc3c681c51be901de00a811100ee0402145d34d0513)) (q (ReplayFast.packedGroup 6 0x3b600687570a661044675813506420ebc70b827f10260e546fc9209267d037e1fd83071ce502ee006801d01764c54676868100a502ee006801d0176033406bc0d5016e4ff40e98b8081ab00346588b450186269a066c00d16b200bc67c40bb803a008405d8193018604d49e78f8f075e0a8c91640c3801a045205dc00d296d02de00691dc80db0034675401d8aae0074042806c8147003468293e1184101b6006806d0eae0074197819323fa4c2c20b815902ea19ec25e80e5019e1b941f08a950e6a0422036c06d1952113400e406d803a01b42ab8085a616056420b916f0bb217e40c9920b1c2206ac04e85bb27921d6c298406d803a00348fe844d261645bc68d814902be04c41ff831f07461cd41bc8d8d102222e4044401d80da162c042806d0bb2007403bc07716ed0216036858b00da176404285f3003a0fbc03b813c813f20a4899880481231d5c265408580da4f74036858b00da00746a0807b8bb201de214811d113501b6006801d0ea601b459a81ad031e17cc64d852123ea172444d88c9103e047421485e312163232036c00d16fe003400e8757014a1e4c0d6840b01a201dc03d806d0bc610a408e889b1b1501ee006832f003a1d5c0528793035a1b9c38880d101ce102c03b855724be021418a85e3234610a409480b902ca089c041807b0b22124c7c1406d801a0cbc00e8757035a1b9c38880cf00da1b9446488cf1f1244cc4318e6b20ca0d0c2de81a927ae343a042c00d24be0c041d984030be6063c197801d0eae06b4373871107de033c03686e51192233c8638f892266200c40688631cd641940df85bd03523d040a4811d059a0d248af8291189501de20185f3031e06b4897806d1192233c46a91331006218c1a181bf0292020492f830100ed02060068d1880ef00348e181ad07de1d4c2ab819307660b34412826b07c20c9c03b811d048e2f9a03bc1ad03520624058808480db003441a91f50b9a359a02dc5c709a5007600e806d195100760368b83003a0f8c036830700b6074c93d91331052455a036c32f00da0094039c00d194901b6036832f004b1e2c012406d801a00745bf83e300ab17cc3ce401d803a015402fc00d225e4f740938d9680ab003400e832f00aa352c5ae8c7f01a244bc21883170b1618fc3738f6a80ab0074006862f1a91014e00681ad27ba2e046538d8d1a3600be06887b4804b46940d6894d280a198c2f281930bee4fbca138f8b0e52033491f84db088100761978025003a00340d680e727ba2e0428c8bdf0dce199c7c1401da62a0072012cd4d072e00860068d48803b1e34318401b898a1d6200bc275130e01b4158401586024d2a006c021002a0034012841700360074966801722de06dc9d981df03b62b5a012c021002a003400b860100e629ac0d68043225e4ff40ef81eb03da51a410440158036005c0178025002a006c026801c804b006c00b8024805f076c05b402583be075459d4021802e18040108415004a0034966827500e600c40298055002e0084012800d082a4b3408880530062024402f802f03462e0a02fc87f1102020489988cb03f613a4a2d8dad0d7e1aca029c021004a003420a92cd0062005c088827500be065402680771cba027c029887f1102222c3e7884f1066028c05d8033150502ee69c8ad71a5e171405581cb09a628146a040a392e233ec4bd8d0680bf00940068021082a4b3401880170222017c04880810c15027e0618f6c812325c45a784f519f5020643f91331b5a2c3a02ac1951cba015203bc275082a065472e80530bfe4b342f086dd0c5636d48ad820702f2071c1e1405f84ea10540fd830b22ca014ca2d88950a06397202ac793255a3dcc064405383f62294029945a80630ebc1ad80bb064248b49db8204804b005400d81110bd6015467785c300be2aec304888b1066005c14a8021003604442f5805519de170c02f8abb004a334401884f5168e182444088cb0c8a1afc6da87cf098e028400b86010d3245bc173879305720ccc0ff8bb280bf006c02a8cef0b8600c40108cd90d9601345a340558036017c03b805f00aa178401080310036005c0888abb09ea02445a3888b10660a5406b830b1765017e0108055002e055400a40558062006c00b80a3008617ac66885c10c1222043e7897b157611345a386cb19b100c600d80171981008600d814300620fec00e802100aa19ac00a8111244a2e0a02ac01b0042005408885eb028600c41fd801d00aa44bc33586f514d9015602a801b004200c40a1801d0cd6182c44588330fd6109c1f3815b074a11dc33d40558036008400e8b468043006c0a18031002a008402a912f09ea08d457e4055802a044402a8f6d0b8211aa02ac143002a017c0884021802a027c00d814301021714010912f157500862f780210cf2015421d409f8036007400a8111010217142e08cd10d26056c938802f0cf5020600d8b8b0285017e43f913324f501560a08e5a804344bc01040318036007400b860b10fe44cc2c0401b8036077c00b801b00be180453590ab008617ac98581590292015400a916f082e17fc8fe832f25760c7c39a83a3010200c42ee8cd7013e0ea49ca89870339027e95d80150c0229ac6ef809f01ba261c9ca81190509027e0ed8acd153a17041ff813881031cd48ae88c10111017e02a801b0bca10a409b81df00aa) (q (ReplayFast.packedGroup 6 0x12203bc3a31971012600e801b024a012404280b90186160c0068077285248cc05e808e80ef00343738bdf208601dc12e810c80ef00343738bdf208601dc047825b2466429c0b4808901fa132444980951e89030e04280b90f2502f612e83be8173060ca014085804a1e4c06194030252012415f91a5003a006c0929247010a4ea405e918f215617ec345868d18763d1c0ae92670171021602480c3035a509c05e4049804a01243c9407b82d21dfa03bc00d00f61b9c5ef810d20090126a0181850036049485594030306030ca018129003a006c0928049032617ec042826500ee0c5c8f282dd04420b8448040c380361624092408580f60c6c01080c31fce074c04240cd89ce4e2a061c00d1d29023e00686e70cc902260068958810b0034586407b801a24645e4407784be2414134401d803604942c3801c80b7016c5f58711175d016e38787151769007605d823b003900ee0069046805f006c2c38124803b006c0928587004e009400e8155003604940c985fb035a05c401d93a90db200ba01dc00d0326118c380872911fa2fc2017c2ef1e8e07a48d2852d01621b4a00ec027001a3294006801b024a42ac0108a81001a0084183801b024a42ac8d280a1005e48cc213801d105e0abc5b6402f801a469400d81250e8210440478bf0804b0034052401d801a0c1c06883d70ec1006e00e801b004a0ee48a785a9080e46043cb802f27fa06b42ab803b22761edc1738df911d100ee006801d27e200940d6801b232a49cc9fe83b90f2e00bc37280cf026a06a42ab8279031200ec1068e5700f500be09f8672804b009400e93f1004f00342654025a7fa007600e93dd004a009c897801b038600bc5a38c15047220a48998053900a3362013c02f19810096013805b005e007400d80250bee1054372877d1982145c2c5805300ee470412b86eb02663da4050808501120d8465640898b9a1f44468885309a633544838cc4810b32d41d290bc80a7074c8124027803a1764214811d035e02840d6801b001e016c017802500a6009c66c88050fb6213c6688ce1047e332203dc1090e6a19ea03bcb49162a2cfc9468b3c80b7163c00e4027804e2d22026c5f9078900be01793dd003900be00e858b003a009403b805b009a006c0cd83a70e2201ec04280eb12e231341fc802e810b003c06f407b866a19ea026c01d00ee009402d801b010a01ec5aa804d038630b40a28d28810b030c6a0405b80b602146c7801b033625c45c18089009a0c2462d408981124dac081408587c617cc06180851a25030e101867a80b7006c67e8d430112080c45d8b5d109e01340e18c351a6234ec05681c900b501de00e858b01ae030c00e80250dce006c8e085d9074e037c0768309019a074c03b40cd8e220e0c0668ff281db2c9462681d309c1037e38883a70bb2064c897846308520c7408e889b068e4c7c40485cd2266357c4028b6081af030c00e801b0b1647045ad83ef0bee17642ab81931a82035c25a85bb17962b5411083b522a614c206bc5f3031e1d4c26c40c3803a162c00e80250dce030c1d391c10bb210a45c18d8f03a61c540c2900481ab103411080db07261242066c3b50635030e00e80251a9900760068ceb003a006c8ca80bb801a2fc2049c00d18ad02460068d96810b074c049402f87de1084432859b0da1007600e800d01210076006801b003a01340838d4b255a31648fe930b0e5e0c2468d8149102a040a00ec01d005d017e0068b7e805f00340108b7f001a17cc0e98c571b020e9c184837e803b003400e8b811a960ff40e983e3074e27846c1401d8036055401081ad001a23ec18e801d16ea2d8c1d387150b8e500c08e94bb101e0d1a00ec00d03a60f8c1d38a088037007400d802f27e2318a017c01b27ba006c2ab808500364fc400e802f00be0fa402a8b46804f2d0401384ec80bf006c9f8801d1981014e9f88cc0805f006c00e93f1004a33ba013d255048d006e006801d005e05ac9fe93cf229e06b465385a91936006c59a923118da0cd4a388c7a803700348ee93fd194e06b464d870f0ea6453c2de9273191a4f3c050818f0be6074c63d802718da14a4a1d88691b26232c00d4027877206b49fe81350d020c84916840524be19cc4098026805f017c3ab801d005e47f4985916f082e224405d81ad02ea01b409a93cf23020ee41b692dd253a0c543db805328e502ee017916f261602ec93993cf06da243205dc00d005e105c2ff805f003a47f4658848d246632fc39a8c131e4a4f8466f813b199d017e006801d005e11342ff8417244e33b2029d139291e4b62017c00d1be600742ab85330176017c017813500a6035413c80cd08160ee48c085910312022c18a4053803a017c01780c3019a4ff4029402f801a32c40178b448187003406b405f817600740c9805f018603b492f831500da49cc190887d279e245435e40c38eae14cc0c980c3026a0c847c783af0fee18ec8f893ce8187030c06f40ed801a30c465f830504da1c3c35b405f801a00740c980ed00be497c1d993d519da0c5409a887d021e48b2076c19301da040409a83211f1e0ebc916927302de043e9e782010d7904060068c13168a0f9402a40ed801a352c9fe8cbe8177003400e80bb01da0354066840b2386040405b8b0d005e236a080c00d1761035600680d5016e074c5a6913f09d5) (ReplayFast.packedGroup 6 0x6c00e830101120a8404980d108060fac136878d1072211c048831d0dd21d4c0e0401f803e00948fe805f016e014c3c6809122e224ec46481012266160c93d8128803f009405b805300e61e3404891710e22234c92687a90126161426380030142007a083c18d07c6041a087c3b50175041e0548312820709a497a825e81671c4405940f1831a0fe408183a1063e45144148599103903be33f846c805700ac7fd40eda15a42cc2418edc815b3cec8519028815702ac0568a9681d70f9c0ec91690fd5036e24d9050800b18d400240d98f863c8422040afa74a11748a0806e8023284c001c003020e02bc9f480528007036c6b78107015e014c9f88ae11a5e076400880031a0e03646b48335134e35d45b28055882e0302001c107015e014c9f88ae1238210445b280c107fa17cc0018d748023041c057805327e22b841f383a51a0e2f648e0841116ca03041fe8d750ba21c1402a8c410022323a057c0ed16ca42ac6b7832f01d602bc00d81d915c103b619780eb03a602ba075c1070b0e041c69780eb27ba2b82075c1071a5e3f2c08380eb1a0e47045b28d6f039a079a075cd6f01da2d9402480eb15c103b60838e47102e21bca1d8fca815f014c0578d6f020e10640678ae103ce3f2a075c0d9007e35a2057c1070832033c57080af16ca470468380d9049a35a2057c0af074e0f8c1fe841f105244cc6f48d60815f041c20c80cf15c20c1c6478415283e03045b280af1ae9036e2c3810681b3162c08340d58bae26f2057c3fd05a5028e90d90e5141d02768fe81ee811302ec03dc30f00e6486c187932719520c3c1888c050f1e4f745f98aa900a64e6c388924d039a239459b405991422d9201eca9721922b82000c03d015e0f7c00086bf1c19012645a803b80360492006c39f00b20274010800d014604ec024802701d60f9c06a80ab092a0d4c3e987cf01da1ef4415822101b201ec044803b083649fc8b740d5874e0442051c39f00b202dc04ed1fd14d6037c024400d8042003405b804901d50036010805907ce02740068741016e00ee021802100b20e7c09d80a3004e00941fe85f30f3a03b406c8089105244cc6de81bb0196052406a400d813a008402c839f001a02dc09d80a3004e088406c80db07fa01ec0a4808903f24ce2006c0b7013a008400683e700b203b4013803b084a20a489980a301a2039c7a78317075236f41d5804281470e9c08a409da3fa0166010813702720e9405b81d3013a01649fe8127003649cc09581250146280c09640ed874e05aa075c3a7021d037e190801b026a06b49fe8125245a204c0b483990312162497c406d895201049a3405380da014c5a3809f19de035c2808cc081af106406b80851575035e0298b4701ae01b40298b47238232cc04f8cef074a03b42fc85570e6a076401b8e57082e1e2c9f7930b0192163c0bf86eb0af61a3c664814b0d463b5204fc053168e027c06bd0ab19cd027e0368053168e035c04f8cc081af03bc0368053168e47042fc80d7198222d420486eb086e283c90d8e230245035e03680f100da014c04f8b4681a70ab4067405381d62aec0e680d701be01b407880d7198203ac55d806d0bee014c3ed87cf12f6334470980eb15761f6c3e7897b19a21f748d387df0f4e01b42fb851119b23324069813d0dd21104222872f1966053c2b4405381ae014c660413d8fbe1e9c0de8cd8801b00348ac413b801a246209cc00d246504de00691a0826700348d84131801a291a096c00d18d904ae0068d1a825300346c84127801a2d3208ac00d168904460068cce821f003455c410d801a3602083c00d1ae104060068d8a81af0034675921b0dd24c9c6778a0f0f1e035c60a906127364b5a06bccd9001a03ac55d85d101ae1f4c42987cd236e44cc67585f701a6520c2668cb319a21d042ea8ce70c3a143c2888cc881d7003467593dd01d503c62c38ce681df00343c78cea81db00342c58cea81d700340678cea81bf00346608ceb0f1633bc1f481d307fa021455d85d10e0a30545d980eb01be318c18380551ce6339c2c18ce081d7003466083fd19d632cc10f83a519ce34b42bf8ce081bf0ed400886ad0515035e0e69410816337e48a1401180224d3418580d710a202c415c82530511035e06b81ff01e1035e1858221076a0982008c011081a09d40c9920706164d341b881e9071a4a240ff81530cb62122008c30b269a0dc41108275012a0044826928f0f760a3c0fe87c90cb6098a067c5d9229e0212058c65b0f91029e20a86a8814b3f9c1088f10813b003456281d919f10166006823b00b24774535930b02be45bc05881fb014a1e4c04e876328b64a6204ec0a70bfe45bc0fd83bb07523d8c1ae8df7251e190c15b809d0ece2542061c00d1c0102c602c90ab14d5016600e801b077609fc09a812506464f3c14f80b1069e11f4041818880573adc7e7826500563fe47fe84a123ee030a015c0590056120c06788b31199033e2618ffd0956145a061cfcf2002194c0f093711e2246140fa87e30186401432f86a3118a1a2480180370d5e1be433e40c3a6e23c440fa87e71146194c70c91430a9a130c3438df920061d5c36640bd801a2be205cd30b0e6a2e4a001cd2d039e0ff42e883e7048221b40018828813f470465983350b163382047c09f0471022600680ef18ad021600d81250b0e)))) (q (q (ReplayFast.packedGroup 6 0x11c05b8ff8808b27bc50185f90b1e4784209921f009a29148e080fd01fe0c04083810d017a021c0c0817b020608040228ea51d4600cc20e807711dd040e209819504be040c13482e90c5a523c04dc09b07c1043650189ef0bf2163c8f08413243e01341808f430d5606040bf84370c363a9c0238014820f0c0402182a11dfe2fba05ecbcb003e02f2080c58b17d102f60ec8a82811f02f404781d914d903c630d800c81df0034031861b209503b62c7800c81d7001c9a340e584d2192c08140e188f6005206fc6911f35035e37e85f481ab156c27640d1a6160324990916f01420aa2065c8bf0f0d030e2fb800c817b074c04740bb96a60764532400f890e003a03fc07f001d02e6242800e816f120c00740b38902003a044c4a50111017602e80ee8153096c8fc401980260062050c579022d01b632f806c813f0354006409d809e1dc2049c053297a30ca048c2a10ede0022047cad7039a2d6a044c58b045d021641b8ad681031754006405f81da003a02ac6ab0029013e2eb800c80930954355403f801e07cc80a403388ce003a00ac4b30916003e00780151a4900c6993800c802b0054012c5870019005600680152382356c00e93df004a0cbc2c586e70c82410a00ac025001a33fc2c58a0f0e5e4c9c19786410746005456d8d59007e4f1c6ab4025801a4fa4664401d8f1e003200ac00f1a4a4f74006400f88320034067800f190a0fec00a8adb001e009420c8479006235742e88dcf0e0a36cc51080eb105630e438586bf023a1f3c26380a11c9e2f4a00acadb001e00940068419003a010c0198479002a1f6c93d805516bd00760078c85060e00343c5882319fe0e940078c6515b60f9c012841f1056005600a800d0f16126461c87cf004a041c3cd80d7246e355200ac01d002a2b6c00680d316bd0076007801d000500ce0078c84802b005467f800f004a000c4bd87d30fae214c46a803306a6321c641917118ba2e6c02484cd17f100ce257800c802b0f9c01283f9074a00541d283f9001e173c6404015860e107c41587cf12f6000a007c015001e023c6a84029a7de003200acb5f002a2b6c069800c802b0054007828122ee0f940128d5d01520b442e88da3249a035c382885f0fa61c2c38783cb073e1ffc6aa92b105250056006800f050245dc012804e801f30e40078adb0832007a007c00f16be003420a80c108320ff40148043002a00c60128d5d05a6332200ac3fd07ce009496680310fb644cc4148425002a3572018c0251b5a00c467f4029801a10540608029006615fc040403387fa0f9c0128973084a00cc1cf805e81030034414882b2266232c402808109da353a040c4150182354a014c025005220ac3e788cb010219044208888805300a404f8d5c810315fc006405f86020a7467f4029804a0d42013c58b0019003e0ca82bb001e30e4014802715b600a467f83f9074a173c02f407384ea261c192870280bf0094019882b1196003420980c104ea357406b80031b9a1afc8ad804c8053104c00685f9004a10648e0941f19fe487c02184ad029200a2027c78b0675003e006800f187101261d68236804f30e406b8799190900960068419019e076456d4021881a4b34018401d8832007456d801f819e003200ec3e707fa1aec1a98c82803702cc029400d801a0074094801b003e014c05b83b90185007e00e8129003602f400f8081004a008410f805f013a20a440880b8803b003400e800d073e007c040802107f2009c027805300e602141f18423017a20ac3e794ab01bd0096006801d877a02ea006c10d001a02440138089003a000c9f080e101250076086800d004e022404887530602007c04080f101260fcc136802500be043c0c780d1016e0dbc00e87cd1b4602f2012c10d001a009c044809304da02441f98025003e02041ff82bb08561d4c180819500920394985916f017a0f840ac80cb031a1744054831d0382207437487fb1192376c149875d21f22a540f8870b1b3e0402087c75300be07bc0c79273003903c60068027021a038618880ba801b043418080250f1a008400f8081009e014c039800d07f2021405e85cf000603c404983a90e16257c1f180e10242043c80087570c42194c45387a324a503c6087801f010200943c6804f00e6014c04280bd004200341fc85cf021a0c04213882b0f9e20a440883e3063e1d5c09880a901e2067c138826f0242047c800828712be1c4c38686c7113e1c2437b8733042a0dda087c01f010200943c6804f00e6014c04280bd049a0404010800d07f2173c001810d0602109c41587fd0f9e0f8c3ab86bf0ec61b74099831701521054078819f052e09ac08e83410b1a3cac73b87c707c20464a6e410da756009c0278085004200340298073017a063400f808107f2173c00185e1003e0204256882b07c60c7c3ab83f91fce389c184809302660b5206fc5830201027600f80810042030c05b84ad00a5013e05b93fd0185007602983ef003e02040d6801d0202013c049401f813a014c00f91fd03de007404983eb00e6043c202842f011209b40d681010e2a017c20180d105760c04012801b0542063c0738839108e0eac18e86e91c06070204ec10f01be027400f4073810a030a00fc0b700a647f402f801f00420434402913310520d4200fd1fd00be063c05b8053021e009400f80bd24be) (q (ReplayFast.packedGroup 6 0x42a4015899d00fe146c28b85d500ce01cc065407f814a161c0378e57088a37c40bf8892805700ac350851b014a145c2ea90a90f86084c06a865b0cba01bc330865f0c52191c35c80d90122395c1b284451be20aec1738e2301c201fc77686a10066033c024407f80fe03cc02b82170fe21f9406e80b71eea4d4c7af40dd9ec203747bd40e19d8e038405b8fd301ba4072070cfd12022037619e828281b3161c28d407d9d8e01f4342402b8d42146c2c386a10a36084c00080a5215203643e1806f0cc218a472b84451be200ac4ce908480571ae401582e71dc203cc05b8f6e81b301bc32f90b081ab01bc90d94c31be1034e28d85170baa019c00480cba512478c27e40c18d424ba2037c00100dd02ee05d90d6817f41bc05b907280df096412e86610cbe197435080ef00de422484d80bd0dde3eec01a81851f4100d629c803480df1a8497486a10cba196c060806f1be21f0c4eb944a80df512c2b887c3017e01bc20a8785077a1e4a060c25904ba197c350800d0c360132037c06f0a3902fe30d87c3014d02f676980b7211d02ee87580b71de102d675e80b7202d029622080a71be1027e6eb800c813743bc77a80b721b502660078ef0812f3c848df8788812b036400640878f160032042cec7202a01f605b902080f33c0487d80b721cd01de06d804480d3018c9ec80391dc5014e05c8ebc8033006475e404da11a424c05b8ed6808b405c80680b32045005e77c80b721e50006076800d002e0002011cb0f039a2a0a000c009001a033c04780008043437487880b71ded0066811800f201900460818044800300440008301009a0eec00c8069086207ec0724019801a161c0108053002201341dd80cf0b16000418080770c361e2c7558edb016251bc04a92ab003234fc038802280ef1aa4053844107aa10c4343914325a1014e72b918e8043004402683bb001a033c2c3858b000200241808c37004210c2026c00d0b0e010c067858b00220004180805300d20132010c0211d563b6c03b8e7b02ad008630d80a71cae1f0c03c80cd00424d1a03cc1031d8d01de7558edb1e062c240704069876a0884085405380a602140f386571a81013600685870086033c2c5800900a601345bb8d731a2101360f389711ae629b2022ceb91d7e02cc75d4011817a0004008800d00ee01a40228eb71d861aac3a58ebe808b3b0c2c380430b1600241d78181030a3abc756809f008a013413a807917d2148429b853901aa2fd2026cb01009a053c3878bc080d301dc0068587019e162c008800100120c0407d8097075e06140228099013601a42fb8275082a029c06c86ab1cae032c03e82e3010d026e2fb8eab1db618742ea843881330114180861b1d5640a47198f9700d22fa420a853904ea3774278900c812f01dc00685870b16004404b861b1085025e07a80fb019e00247ae8f1f28de4aac9ce85d501ce262c13a85f7082a029c30e86ab01960334043c0a51c6901e65e38b05179a269c3878bb71b7e3e3a03bc00d019e161c2c5805300ee010c5f48f37150501de5f4871500a500460068011008900867328e048023162c00886e70c6e01a2008c0690b1618dc6fc85870b160004004830125b6008420a92cf0182004430d8eab1db60054971928880233e1c0534001800201140348301082a19ba000c00d0022000403b861b0b0e010c067858b030e05fc00494ad20423d74019830100f22ba45b784971af2193c4498d0c80f300cc1728d3316a6224c290863d11dd01de2c38043019e002403c94ad00ed01e6019804880ef03dc30d8f7c809302ec0e980d2800300442c38043019e020c0c3800923c2000407b8f7101ba3de2000c3010022399c2c5818702fe060c0008431010e025c05a93ef0602012403b80790565012602481fb0dce2b8a043c4310602399c06780870106008c3dd80190132012457193ef0dcd026618080990dba02bc159852f0235026637380768003020c18080011cce033c2c3858b010e061c0bf8183112610549f780bf05ea08f403b86e7013616d404c8e9f004502fe13d8275017d026e20a85f70dce3e1c05386170b7648fc29892cd0ff101de1b1801b205100462c3858b010e020c0c380090602039c04d800101d2038c8f1928924ca09ec18085f727de01dc8b280fd0b7614c431684cf268e13ec00840fda7de17543f086e5002103a604180cf001203f402191e125123cbc79480dd8066107405d80d3839a2b3a04dc0090106162c2c380e70c2a186c30784150d52478c8cc92650f3d01de373801b24d240a2026cbc7060e2e82004c00d23820024180804d00d22244039c4170bf2163c09786eb04cd01a60b68bca809b003400bc301222d002600680090602163c0398413009a17e400b806880e7104ca0f8a452382065411282f105d239646ed40698dd601a200bc4130bf2487ca0f804d148a47040ca92bf0d4618b472b865d1bb63d8c176809a8013163c0048017008b2e541848bca802f1aac4f78413283e00248e080e9148a03742fc921f009a034c1808275018246e4022801700e6513402385170029011602180bd06020efc2c5817f17d201dc290805b0c92266c1d38a7680130114209941f060251e4004918101a6014c54181e7020101de03b8eb68207029480780b72031029605c800f201501f678a80b91e3101de03e80a51ff6) (ReplayFast.packedGroup 6 0x101c00180f109ed000e00180810149000e001830d0175000e00280c5003a3c5c0558002803b03b428b4005880e03b40138517000a0c34430919504ea093c031818700a9001637280ed0a2e101c01380250186019404b801d0056001406e8038803b00740618407059d01e603c80368133440c87780b91de902260ca80d080f703b4069406f80de00da029c0ed004a027ca2580188027405c0299022800f004c003934708ba18b426b930c80f3031c7d6406f91fe3eda02ec2df1e11016e76e90b3017242ea02bc0571cca117202bce652512038c9d2805c808f0c6c19c83188053011c0618411005215d42bd80df0f1100a601280470822030c00a817f004e154c01d91fd030205ec0b2802900ae19b4334872306ea158446b8eaa80af00a41b1802300b6440c80e80b91d8500d601a9104808f0094023801502fe009c2a9806f00f216c42dc805726de142c8a0866909ba002c0c0807b0bce2bb4755831b0182102494f407b80521b9a037c015004e0204037845d08b6002c31686291e9501e600a802700ae4504005819500e60dea02bc0290302009c00a855302f60d8c023817f00b602b2023c015004e011c9c5866d268e18b42b78057004e154c0ca83dd032602bca58805b004638ea02bc0c309bd00560bf82f3002900f688390f301723be2002c005007a3bc488080b921d5001601e807b000a02cc28b805709ce01e407c8f3080f302e407c8f3e809701a403f93830096153c26b81470b7618b408980250a61015e80d80b9205d001601e80790cbe06d403f8069004a009c04484d700ae00142dd407b81e23c02028c07b086d00f602880cd013203c4780800f00790266066805101324402028c051013f0094013809f23c218a4075405180a2435a059c0b321c23b9405c90d0816702dc00780b31dd5037625387e0806b00d4878407981e201e205bd0f5016e3bea031d1d500c5035681a80d51d8d034e00680d3016602e477340d98066003206ac00f2029034e77e80b721c5033e00f808e819b1a2c02b402d810206648ba400d805a003202ec05d00190186030800c819752b4006402f805e0032044c0890019028e051800c814f029c00640c18f22003205fc685001902f6220800c8177445c00640b5a5ce0032052d3650019024e95c800c81231844006407f8c1e003203ec5d3001901ce2fc800c80e31874006406f8c2e0032034c615001900d605c8ef680131aac004918e805b43cc2c58eed204200bc01690d3019a03e4799402da04218542c5800f005a00d487b90b90d5600248c786a321fe1a3483a93450fe21f9400080f921263ccc1288e6f20a61dbc9a98df921f900d60c28fa503023f1c2c5800f21ee47fc355905300de0eec01a86a3284e43f2032c65100121aaa031c2750aa20bd2030c78f214101762ea846080b31a1c02bc6ab00121a8a028c0f121cd00f6006861b223100e686b9101016643aa015c03d039a0162004c6610012018c32e865f0d4200e48ea824b013601bc02f833d0cb602ec122807f051a00ac006878f01261074026c0b5201900e601586610012018c037865f0cb619743508629009a42f486b910b20ee00e49a987e3111a01442388e4d1de23dfc9a2805d0ee60422028c06f0012196c02690bd0cba442c33080630cbe435c01c93530fc6223483b86a1017643ac12d80650582032c97d8090809b00ac004806f0cc2197c32e86a10002015c6f8877305760144026806100f9013684090ad2166096c026406180c201a412d807100421f8c1b58683043101a63a3909c80c3426c12d809a80a3015c6f882bb00561dcc330800900c601bc32f865d0d4218a432384711c9a512c8ef936100d2155c02880bd00c21fc43fa87e510ea07dc03990c11f82430c34186f906e61cda030c21704361a0c86183691f91015e00086610012018c037865f0cba1a84314864700ae11c4726936100d20184052805d1ee23e044928f48814b41b483c87c30149017602e8ef3217e4d143e1911080c31fc43f281f700e6430483690bf1ee23f0435782cb00c21f0c8614073867a3bd47c180f32051015e330806300de197c32d865d0d42015c3f887e500e2096c039908880af01bc32f86a10196096c05f805700bd02fe05f8eca80af033c77490ed00ae4d1433f821d00424bac1b280c11f89033e032849d1d924a141b280211cae15dc75880b71f85032e8409067211e019424e8ec9250a3eec1b2909d018315dc72b40bda0da41e4052c74720f5024615d8df1221100ae004865f0d420034015824b23aa005a03fc0bd2111005e00b90de8057002403786a1005501f683380bf04b63b2a039c039107e04149a9909b051a442a038c06300d2026c9a9805e809b02dc76e402b8cc2018c32f865d0c8e437c83e90c5007207dc3f1888d014a00ac6f882bb05821f0c879402b8416032488980e700ba3e12004c65f0d4200ac00480c100e2146c039824523aa013403e80f7240101ce7668f6701e63f92038c0c1001200ac4ce824b20d63d9c07b8fe480131a8428d861b00561a8432f865b0012267412580d320d5002635080730c523934015800920ea02dc76640098d42146c32d865f0a2e17543148e4d048a01c40658009009901ce31486a11c9a00ac32f80c120e2092c28d8245009a3b9c07f868480571a8428d861b0d42146c32d82130cbe))) (q (ReplayFast.packedGroup 5 0x940768027000e0604001800f05e6154c0148265002609a400a916f00a1005616f88911d31003e00080ed001a03c40038181004e003c00480cd0162008402f87470135003e00080ed001a03c400a4003801a03c4048800701da47f420880650006014400c40038006009c000818101da0034048841100ca001c078802902f6154c179817d04ca09a402d8391062e00d420787470dce0262006c01701da145c00b807f00d2003c0008181000e03b4013801b003a154c26b802b00ea00341348023003e06548fe805d0b76128c8e8400d804e03b400d801700060094021800f000e0032015c02701da00742a9801b002e000c0128043001e00040c0800704ca0036011800d003e00cc8fe8bbb17c62f6c19a8bc4803b006c007800700f5006e0768038802f00c4007800701da009c00d822f002d006e007800701da00f2007c00101da0bca000c01b003a03b406686ab0012001c007800104b2062200ec00701da0074078802b005a0354076809e805b00ac00e80f1000e03b4011c0231d8d00ae00e800701da4c2c00f401d803603b400e800782fe001a00fc0f10006007c01280430092025406c4023a06a02e4810400f81da009400780f10046014c98c8012801f03b47218ec7205a012c05f8085001e512c81a401b8006007c985808e800f03b40129051000e03c49858003003e006c01d80090152023c000c003004a010c00080788037009407690510006010c00f8007012203c40c38183004e4c2c03680dd09e64bc42a9808f06c63ec4016808300ce01ac01580371cae1dcc2088087008e44dc00d402da0a201b40018043003e023c2a983630082015c046802b006e395c01680870037006c24b8f588057157447040078056001c03985e8800f03b4017802b004a0114040804d004e061c03f8051007e13cc72b802d258e01aca4a8006807f00940049051007d00b62648ad5279200b2026c0a70055011628b802f804a009c076803101ba036c01c80ed005e00ee001808f008900ae001930b005e023c026803b004a020403e80ed00d20374015404da61600ec01280c3012601c4a1b802700a201343c084450736395c2798054809b009c3f7804c80ab03b401f403ba616009401d80518006033a01dc08b0196000c021806f011600e401380511cae00ea028c08b205a00e403f8027088a013601f8df109e500ee279803e8073002402c80bc8063020406180708057008c35580768047013406680188007000c030401d80a6004a001c003076600940514003804a00ec0188002800b01fc8c940038576000c078801d004e101c9ed86e7000a02d400d8023208500761de8050800b) (q (ReplayFast.packedGroup 2 0x160048003000203b4003800d11be002c00f8025004e0004001800d23fa4c840ca804f0142395c3198005013a035c064400d80fe00240008003009e03b400380270372002c044801e80170bcc008400981da000c0438038800700040768027004a000c007800d00b200249728ddb00150036000800d01e2) (ReplayFast.packedGroup 0 0x3010e0024001804f0002001c076800500e201cc17980510025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38121 : (runProg 6 (evenMask 217) (s38121,get4 s38121 0) p38121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h40 h56 h60 h64 h76 h80 h94 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38121 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,(R Z7439 u80 80),(R u1 Z5 1)⟩,⟨Z923,Z4595,Z923,Z923⟩,⟨(R u29 Z1565 29),Z5425,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6154,Z2435,Z2435⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3759,(R Z7635 u40 40),(R (R Z165 u12 12) u20 20)⟩,⟨Z1095,(R Z5083 u20 20),Z1095,Z1095⟩,⟨Z1821,Z5542,Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R Z6565 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z374 8),Z4170,(R Z7803 u40 40),(R u8 Z374 8)⟩,⟨Z1201,(R Z5194 u20 20),Z1201,Z1201⟩,⟨Z1989,(R Z5672 u103 103),Z1989,Z1989⟩,⟨(R u113 Z2928 113),(R Z6877 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4356 u56 56) u120 120),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1393,Z5305,Z1393,Z1393⟩,⟨(R u108 Z2270 108),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7148 u40 40),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R (R Z7460 u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z967,(R (R (R Z4636 u56 56) u103 103) u120 120),Z967,Z967⟩,⟨(R Z1628 u64 64),Z5449,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2491 49),(R Z6302 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3811,Z7680,Z247⟩,⟨Z1125,(R Z5107 u103 103),Z1125,Z1125⟩,⟨Z1856,Z5572,Z1856,Z1856⟩,⟨Z2670,(R Z6716 u80 80),Z2670,Z2670⟩⟩,⟨⟨Z476,Z4211,(R Z7848 u64 64),Z476⟩,⟨(R u93 Z1281 93),Z5216,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5711,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,(R Z6951 u40 40),Z2991,Z2991⟩⟩,⟨⟨Z693,Z4427,Z693,Z693⟩,⟨Z1414,(R Z5333 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2304 45),Z5958,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3327,(R Z7230 u40 40),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R Z7486 u80 80),(R u65 Z65 65)⟩,⟨Z1020,Z4686,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5477 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6345 u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3863,(R Z7709 u40 40),(R Z295 u72 72)⟩,⟨Z1158,Z5131,Z1158,Z1158⟩,⟨(R Z1920 u103 103),(R (R Z5604 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2744,(R Z6788 u80 80),Z2744,Z2744⟩⟩,⟨⟨Z503,Z4236,Z503,Z503⟩,⟨Z1327,Z5240,Z1327,Z1327⟩,⟨(R u108 Z2164 108),(R (R Z5734 u56 56) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3044 127),Z7028,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z767,Z4463,Z767,Z767⟩,⟨(R u29 Z1468 29),(R Z5361 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z6022,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3412,(R Z7345 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,Z7559,(R u1 Z102 1)⟩,⟨Z1037,Z5062,Z1037,Z1037⟩,⟨Z1762,Z5516,Z1762,Z1762⟩,⟨(R u113 Z2552 113),Z6449,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4132,Z7754,(R Z347 u72 72)⟩,⟨Z1181,(R (R Z5161 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1960,(R (R Z5634 u56 56) u120 120),Z1960,Z1960⟩,⟨(R Z2782 u120 120),(R Z6838 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z544 76),Z4316,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1358 u94 94),Z5278,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2211 u44 44),(R (R (R Z5792 u56 56) u103 103) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3183,Z7086,Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4533,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u109 Z2363 109),Z6086,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3467,(R (R Z7415 u40 40) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R (R Z7443 u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z929,Z4604,Z929,Z929⟩,⟨(R u93 Z1582 93),Z5432,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6194,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z182 76),Z3763,(R Z7644 u40 40),(R u76 Z182 76)⟩,⟨Z1106,Z5089,Z1106,Z1106⟩,⟨(R (R Z1840 u40 40) u44 44),Z5552,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2603 113),Z6586,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,(R (R Z4176 u56 56) u120 120),(R Z7808 u40 40),Z406⟩,⟨(R u8 Z1215 8),(R (R Z5200 u20 20) u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1999 u40 40),(R Z5680 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2942 u125 125),Z6907,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4378,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1400,(R Z5316 u20 20),Z1400,Z1400⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5839 u56 56) u120 120),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7164,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R (R Z7465 u40 40) u80 80),(R u1 Z37 1)⟩,⟨Z971,Z4654,Z971,Z971⟩,⟨(R Z1632 u64 64),Z5455,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2506 113),(R Z6309 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3821,(R Z7687 u64 64),(R u8 Z261 8)⟩,⟨Z1133,(R (R Z5111 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1860,(R (R Z5582 u56 56) u120 120),Z1860,Z1860⟩,⟨(R Z2678 u124 124),(R Z6733 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u76 Z486 76),Z4219,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1293 93),Z5223,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5718,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2996 u124 124),(R Z6984 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R Z4439 u103 103),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5340 u20 20),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2313 109),(R Z5971 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,Z7285,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R Z7504 u40 40),(R u65 Z69 65)⟩,⟨Z1024,(R (R Z4694 u56 56) u120 120),Z1024,Z1024⟩,⟨Z1712,Z5488,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6362,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3873,Z7725,(R Z299 u72 72)⟩,⟨Z1166,Z5136,Z1166,Z1166⟩,⟨Z1934,(R (R Z5613 u56 56) u120 120),Z1934,Z1934⟩,⟨(R Z2757 u56 56),(R Z6798 u40 40),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z512,Z4247,Z512,Z512⟩,⟨Z1332,Z5245,Z1332,Z1332⟩,⟨(R u108 Z2174 108),(R (R Z5743 u56 56) u120 120),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u60 Z3061 60),(R Z7060 u40 40),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4487,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5368 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z6038,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3427,(R Z7375 u40 40),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z7575,(R u65 Z116 65)⟩,⟨Z1041,Z5067,Z1041,Z1041⟩,⟨Z1782,(R Z5524 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z6458,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4140,(R Z7770 u40 40),(R (R Z351 u72 72) u103 103)⟩,⟨Z1186,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1186,Z1186⟩,⟨Z1964,Z5641,Z1964,Z1964⟩,⟨Z2787,(R Z6848 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z548 76),Z4324,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1368,(R Z5285 u103 103),Z1368,Z1368⟩,⟨Z2215,(R (R Z5798 u56 56) u120 120),Z2215,Z2215⟩,⟨(R Z3205 u125 125),(R Z7110 u40 40),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4537 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z6106,Z2382,Z2382⟩,⟨Z3493,(R Z7424 u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7450 u80 80),(R u65 Z24 65)⟩,⟨Z934,Z4615,Z934,Z934⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5437,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u108 Z2467 108),Z6218,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,Z7654,(R u1 Z195 1)⟩,⟨Z1114,(R Z5094 u103 103),Z1114,Z1114⟩,⟨Z1848,(R Z5560 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2613 113),(R Z6614 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4194,(R Z7813 u40 40),(R u65 Z440 65)⟩,⟨Z1238,(R Z5206 u20 20),Z1238,Z1238⟩,⟨Z2067,(R (R Z5689 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u60 Z2959 60),(R Z6935 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4402,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1406,(R Z5320 u20 20),Z1406,Z1406⟩,⟨(R (R u108 Z2289 108) u124 124),(R (R Z5853 u56 56) u120 120),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3306,(R Z7188 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R Z7475 u80 80),(R u1 Z41 1)⟩,⟨Z984,(R (R Z4659 u56 56) u120 120),Z984,Z984⟩,⟨(R Z1654 u94 94),Z5459,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u113 Z2510 113),(R Z6315 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z3841,(R Z7696 u64 64),Z281⟩,⟨(R Z1142 u94 94),Z5118,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u108 Z1864 108),Z5593,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2694 49),(R Z6771 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z492,Z4226,Z492,Z492⟩,⟨Z1309,Z5228,Z1309,Z1309⟩,⟨Z2133,Z5723,Z2133,Z2133⟩,⟨(R u60 Z3007 60),Z7004,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z722 u94 94),Z4447,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1444,(R Z5347 u20 20),Z1444,Z1444⟩,⟨(R u109 Z2319 109),Z5986,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,(R (R Z7299 u40 40) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3674,(R Z7531 u40 40),Z88⟩,⟨Z1028,Z4703,Z1028,Z1028⟩,⟨Z1737,Z5494,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6379,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3877,Z7736,(R u8 Z308 8)⟩,⟨Z1171,Z5141,Z1171,Z1171⟩,⟨(R Z1947 u40 40),(R (R Z5621 u56 56) u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2768,Z6820,Z2768,Z2768⟩⟩,⟨⟨(R Z533 u12 12),(R Z4258 u20 20),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1343,Z5259,Z1343,Z1343⟩,⟨(R u108 Z2178 108),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7071 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z781,(R (R Z4499 u56 56) u120 120),Z781,Z781⟩,⟨(R u29 Z1477 29),(R Z5375 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z6054,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3454,(R Z7401 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R Z7596 u64 64),(R u65 Z126 65)⟩,⟨(R u29 Z1051 29),(R Z5073 u20 20),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1791,Z5530,Z1791,Z1791⟩,⟨Z2575,Z6478,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z356 8),Z4156,(R Z7774 u40 40),(R u8 Z356 8)⟩,⟨Z1193,Z5176,Z1193,Z1193⟩,⟨Z1969,Z5653,Z1969,Z1969⟩,⟨(R u127 Z2828 127),(R Z6858 u40 40),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z556,Z4330,Z556,Z556⟩,⟨Z1377,(R Z5290 u103 103),Z1377,Z1377⟩,⟨(R u108 Z2220 108),(R (R Z5807 u56 56) u120 120),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3209 u94 94) u125 125),(R Z7120 u40 40),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨Z883,Z4545,Z883,Z883⟩,⟨(R u29 Z1508 29),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),Z6118,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3500,(R Z7429 u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R Z7455 u80 80),(R u65 Z28 65)⟩,⟨(R Z958 u20 20),(R Z4631 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨Z2475,Z6270,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z227 65),Z3797,(R Z7663 u40 40),(R u65 Z227 65)⟩,⟨Z1119,Z5100,Z1119,Z1119⟩,⟨(R u108 Z1852 108),Z5566,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2617 113),Z6681,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4202,(R Z7836 u64 64),(R u65 Z452 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5211,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5698 u56 56) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2978,(R Z6940 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4408 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1410,(R Z5328 u20 20),Z1410,Z1410⟩,⟨(R u45 Z2300 45),Z5883,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3319,(R Z7196 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R Z7481 u80 80),(R u1 Z45 1)⟩,⟨Z1016,Z4667,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5469 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6334 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z291,Z3858,(R Z7704 u64 64),Z291⟩,⟨(R Z1147 u94 94),Z5122,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 Z1885 45),(R Z5600 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2719 113),(R Z6783 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4232,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1318,Z5233,Z1318,Z1318⟩,⟨Z2156,(R (R (R Z5728 u56 56) u103 103) u120 120),Z2156,Z2156⟩,⟨(R u127 Z3037 127),(R Z7012 u40 40),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z746,(R (R Z4454 u56 56) u120 120),Z746,Z746⟩,⟨(R u76 Z1451 76),(R Z5353 u20 20),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2326 109),Z6006,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3366,(R Z7312 u40 40),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z7542 u40 40),(R u1 Z92 1)⟩,⟨Z1033,(R Z5057 u20 20),Z1033,Z1033⟩,⟨Z1756,Z5501,Z1756,Z1756⟩,⟨(R u49 Z2532 49),Z6414,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z318,Z4122,(R Z7744 u40 40),Z318⟩,⟨Z1177,Z5146,Z1177,Z1177⟩,⟨Z1953,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1953,Z1953⟩,⟨Z2778,Z6829,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z539 76),(R Z4296 u20 20),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1353,Z5263,Z1353,Z1353⟩,⟨Z2204,(R (R Z5775 u56 56) u120 120),Z2204,Z2204⟩,⟨(R Z3179 u64 64),(R Z7079 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u8 Z791 8),Z4526,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u93 Z1491 93),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z6066,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3460,(R Z7409 u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R Z7609 u40 40),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R Z5079 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),Z5536,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),Z6534,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z364 8),Z4163,Z7789,(R u8 Z364 8)⟩,⟨Z1197,(R (R Z5183 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1973,Z5658,Z1973,Z1973⟩,⟨(R u49 Z2895 49),(R (R Z6862 u40 40) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4340 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1383,Z5296,Z1383,Z1383⟩,⟨Z2231,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2231,Z2231⟩,⟨(R u127 Z3245 127),(R Z7137 u40 40),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z908,(R Z4560 u103 103),Z908,Z908⟩,⟨(R u29 Z1554 29),Z5421,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z6134,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3506,(R Z7434 u80 80),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R Z7440 u80 80),(R u1 Z11 1)⟩,⟨Z924,Z4596,Z924,Z924⟩,⟨(R u29 Z1567 29),Z5426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6159,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z175 76),Z3760,Z7639,(R u76 Z175 76)⟩,⟨Z1096,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1096,Z1096⟩,⟨Z1822,(R Z5543 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R Z6567 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),Z4172,(R Z7805 u40 40),(R (R u8 Z377 8) u40 40)⟩,⟨Z1203,(R Z5196 u20 20),Z1203,Z1203⟩,⟨Z1994,Z5673,Z1994,Z1994⟩,⟨(R u113 Z2933 113),(R Z6886 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4363,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1394,(R (R Z5308 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5830 u103 103),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7149 u40 40),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R (R Z7462 u40 40) u80 80),(R u65 Z34 65)⟩,⟨Z968,(R Z4643 u103 103),Z968,Z968⟩,⟨(R Z1629 u64 64),(R (R Z5450 u56 56) u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2494 49),(R Z6303 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3813,(R Z7681 u64 64),(R u8 Z249 8)⟩,⟨Z1127,Z5108,Z1127,Z1127⟩,⟨Z1857,(R (R Z5573 u56 56) u120 120),Z1857,Z1857⟩,⟨(R (R Z2675 u120 120) u124 124),Z6720,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z478,Z4212,Z478,Z478⟩,⟨(R u93 Z1286 93),Z5217,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2095 45),Z5712,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2993 u124 124),(R Z6963 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z694,Z4434,Z694,Z694⟩,⟨(R u60 Z1417 60),(R Z5335 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),Z5962,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,(R Z7237 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R (R Z7487 u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z1021,Z4687,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6346 u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3864,(R Z7710 u40 40),(R Z296 u72 72)⟩,⟨Z1160,Z5132,Z1160,Z1160⟩,⟨Z1924,Z5606,Z1924,Z1924⟩,⟨Z2753,(R Z6790 u80 80),Z2753,Z2753⟩⟩,⟨⟨Z504,(R (R Z4238 u56 56) u120 120),Z504,Z504⟩,⟨Z1328,Z5241,Z1328,Z1328⟩,⟨(R u108 Z2165 108),Z5736,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3049 u124 124),Z7029,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4470,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5363 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),(R Z6026 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3413,(R Z7354 u40 40),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R Z7565 u64 64),(R u1 Z103 1)⟩,⟨Z1038,Z5064,Z1038,Z1038⟩,⟨Z1763,(R (R Z5517 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2553 113),Z6450,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4134,(R Z7758 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨Z1182,Z5163,Z1182,Z1182⟩,⟨Z1961,Z5636,Z1961,Z1961⟩,⟨(R Z2783 u120 120),(R Z6840 u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z545 76),Z4319,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1359 u94 94),Z5280,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2212 u44 44),(R Z5794 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3195,(R Z7087 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4534,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5395 u20 20) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),Z6090,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3488,(R Z7421 u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R Z7444 u80 80),(R u65 Z21 65)⟩,⟨Z931,(R (R Z4606 u56 56) u120 120),Z931,Z931⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5434,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R Z6202 u40 40),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z187 76),Z3764,Z7646,(R u76 Z187 76)⟩,⟨Z1107,Z5090,Z1107,Z1107⟩,⟨Z1845,Z5553,Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R Z6599 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4184,(R Z7809 u40 40),(R u1 Z408 1)⟩,⟨Z1228,(R Z5201 u20 20),Z1228,Z1228⟩,⟨(R Z2000 u40 40),(R Z5682 u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2946,(R Z6932 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4388,Z618,Z618⟩,⟨Z1401,(R Z5317 u20 20),Z1401,Z1401⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z5843 u56 56) u120 120),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3293 127),Z7165,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R (R Z7466 u40 40) u80 80),(R u1 Z38 1)⟩,⟨Z979,Z4655,Z979,Z979⟩,⟨Z1641,(R Z5456 u103 103),Z1641,Z1641⟩,⟨(R u113 Z2507 113),(R Z6310 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3823,Z7688,(R u8 Z262 8)⟩,⟨Z1134,Z5113,Z1134,Z1134⟩,⟨(R u108 Z1861 108),Z5588,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6747 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4222 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1299 93),Z5224,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z5719,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,Z6989,Z2997,Z2997⟩⟩,⟨⟨(R Z719 u80 80),Z4442,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1440,(R Z5341 u20 20),Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z5974,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R Z7294 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R Z7511 u64 64),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z4695 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1723,Z5489,Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z6366,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,Z3874,(R Z7731 u64 64),Z300⟩,⟨Z1167,Z5138,Z1167,Z1167⟩,⟨Z1943,Z5615,Z1943,Z1943⟩,⟨(R Z2758 u56 56),(R Z6810 u40 40),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z528,Z4248,Z528,Z528⟩,⟨Z1335,Z5249,Z1335,Z1335⟩,⟨(R u108 Z2175 108),Z5745,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u60 Z3067 60),(R Z7068 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z776,Z4491,Z776,Z776⟩,⟨(R u29 Z1474 29),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),(R Z6042 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3430,Z7390,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R Z7577 u64 64),(R u65 Z117 65)⟩,⟨Z1042,Z5068,Z1042,Z1042⟩,⟨Z1783,Z5525,Z1783,Z1783⟩,⟨(R u113 Z2557 113),(R Z6462 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4142,(R Z7771 u40 40),(R Z352 u103 103)⟩,⟨Z1187,(R Z5170 u103 103),Z1187,Z1187⟩,⟨Z1966,(R (R Z5643 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2803,Z6851,Z2803,Z2803⟩⟩,⟨⟨Z550,Z4325,Z550,Z550⟩,⟨Z1369,(R Z5286 u103 103),Z1369,Z1369⟩,⟨(R u108 Z2217 108),Z5800,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3206 u94 94) u125 125),Z7115,(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4538 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5401 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R Z6110 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,(R Z7425 u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R Z7451 u80 80),(R u65 Z25 65)⟩,⟨Z936,Z4616,Z936,Z936⟩,⟨(R u93 Z1593 93),Z5438,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2469,(R Z6234 u80 80),Z2469,Z2469⟩⟩,⟨⟨Z218,Z3774,(R Z7659 u64 64),Z218⟩,⟨Z1116,Z5095,Z1116,Z1116⟩,⟨(R u108 Z1849 108),(R Z5561 u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2614 113),Z6654,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4196,(R (R Z7814 u40 40) u64 64),(R u65 Z441 65)⟩,⟨(R Z1248 u72 72),Z5208,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5691,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z2961 60),(R Z6936 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4403,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1407,(R Z5322 u20 20),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z5855,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7190 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R Z7477 u80 80),(R u1 Z42 1)⟩,⟨Z985,(R (R Z4660 u56 56) u120 120),Z985,Z985⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5460 u56 56) u120 120),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u113 Z2511 113),(R (R Z6318 u40 40) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z282,Z3854,(R Z7697 u40 40),Z282⟩,⟨(R Z1143 u94 94),(R Z5119 u103 103),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1867,(R (R Z5594 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R Z6779 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4227,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1310,Z5229,Z1310,Z1310⟩,⟨Z2136,(R Z5725 u103 103),Z2136,Z2136⟩,⟨(R u60 Z3008 60),(R Z7008 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z724,Z4450,Z724,Z724⟩,⟨(R u76 Z1445 76),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2321 109),Z5990,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R Z7301 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R Z7538 u64 64),(R u1 Z89 1)⟩,⟨Z1030,(R (R Z4714 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1749,(R (R Z5495 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6382,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3878,(R Z7740 u64 64),(R u8 Z309 8)⟩,⟨Z1172,Z5142,Z1172,Z1172⟩,⟨(R Z1948 u40 40),Z5623,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2769,(R Z6821 u40 40),Z2769,Z2769⟩⟩,⟨⟨(R Z534 u12 12),(R Z4260 u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1347,(R Z5260 u103 103),Z1347,Z1347⟩,⟨Z2182,(R Z5766 u103 103),Z2182,Z2182⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7073 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u8 Z785 8),Z4507,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u29 Z1483 29),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),Z6055,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,(R Z7402 u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R Z7597 u40 40),(R u65 Z127 65)⟩,⟨(R u29 Z1056 29),(R Z5075 u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1800,Z5533,Z1800,Z1800⟩,⟨(R u49 Z2576 49),Z6486,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z358 8),(R Z4158 u103 103),(R (R Z7775 u40 40) u64 64),(R u8 Z358 8)⟩,⟨Z1194,Z5178,Z1194,Z1194⟩,⟨Z1970,Z5654,Z1970,Z1970⟩,⟨(R u127 Z2831 127),(R Z6859 u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z557,Z4334,Z557,Z557⟩,⟨Z1380,Z5292,Z1380,Z1380⟩,⟨(R u108 Z2223 108),Z5809,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3242 127),(R Z7127 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z905 u20 20),Z4546,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1509 29),(R Z5410 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6122,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,(R Z7431 u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3585,(R Z7456 u80 80),(R u65 Z29 65)⟩,⟨(R Z959 u20 20),(R Z4632 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1611,Z5445,Z1611,Z1611⟩,⟨(R u108 Z2478 108),Z6274,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z7664 u40 40),(R u65 Z232 65)⟩,⟨Z1121,Z5103,Z1121,Z1121⟩,⟨(R u108 Z1853 108),Z5567,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2626,Z6682,Z2626,Z2626⟩⟩,⟨⟨Z455,Z4203,Z7844,Z455⟩,⟨(R (R Z1253 u72 72) u120 120),Z5213,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5700,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2979,(R Z6943 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z671,Z4416,Z671,Z671⟩,⟨Z1411,(R Z5330 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2301 45),Z5907,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3320,(R Z7199 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R (R Z7482 u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z1017,Z4668,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5474,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6338 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z3859,(R Z7706 u40 40),Z292⟩,⟨Z1148,(R (R Z5123 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u45 Z1886 45),Z5601,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2720 113),(R Z6784 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4233,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1321,Z5236,Z1321,Z1321⟩,⟨(R Z2157 u44 44),(R Z5730 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3038 127),(R Z7013 u40 40),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z747,(R (R Z4455 u56 56) u120 120),Z747,Z747⟩,⟨(R u76 Z1453 76),(R (R Z5355 u20 20) u103 103),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6010,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3393,(R Z7335 u40 40),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,(R Z7543 u40 40),(R u1 Z99 1)⟩,⟨Z1034,Z5058,Z1034,Z1034⟩,⟨Z1759,(R (R Z5504 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2549 113),(R Z6418 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z320,Z4124,(R Z7745 u40 40),Z320⟩,⟨Z1178,(R (R Z5153 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1954,(R Z5630 u103 103),Z1954,Z1954⟩,⟨Z2779,Z6830,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z541 76),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1354 u94 94),(R (R Z5264 u56 56) u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2207,(R (R Z5779 u56 56) u120 120),Z2207,Z2207⟩,⟨(R Z3180 u64 64),(R Z7080 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u8 Z792 8),Z4527,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u93 Z1493 93),(R (R Z5390 u20 20) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),(R Z6070 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,(R (R Z7410 u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3739,(R Z7610 u40 40),Z139⟩,⟨(R u93 Z1082 93),(R (R Z5080 u20 20) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z5537,Z1815,Z1815⟩,⟨(R u49 Z2586 49),(R Z6538 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z365 8),Z4164,(R Z7790 u64 64),(R u8 Z365 8)⟩,⟨Z1198,Z5185,Z1198,Z1198⟩,⟨Z1974,(R (R Z5659 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2916,Z6869,Z2916,Z2916⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4344,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1388,Z5298,Z1388,Z1388⟩,⟨Z2235,(R Z5821 u103 103),Z2235,Z2235⟩,⟨(R u127 Z3246 127),Z7142,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z920,(R (R Z4576 u56 56) u120 120),Z920,Z920⟩,⟨(R u29 Z1555 29),Z5422,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6138 u40 40),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3527,(R Z7435 u80 80),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R Z7441 u80 80),(R u1 Z18 1)⟩,⟨Z926,Z4602,Z926,Z926⟩,⟨(R u93 Z1580 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2457 u40 40) u44 44),Z6182,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩⟩,⟨⟨(R u76 Z176 76),Z3761,(R Z7642 u64 64),(R u76 Z176 76)⟩,⟨Z1101,(R Z5086 u20 20),Z1101,Z1101⟩,⟨Z1828,(R (R Z5547 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R Z6570 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u40 40),(R (R Z4174 u56 56) u120 120),(R Z7806 u40 40),(R (R u8 Z378 8) u40 40)⟩,⟨(R u8 Z1204 8),(R Z5197 u20 20),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1996,Z5675,Z1996,Z1996⟩,⟨(R u113 Z2934 113),(R Z6893 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4364,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1395,(R Z5313 u20 20),Z1395,Z1395⟩,⟨(R u108 Z2273 108),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7151 u40 40) u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R (R Z7463 u40 40) u80 80),Z35⟩,⟨Z969,Z4650,Z969,Z969⟩,⟨(R Z1630 u64 64),Z5452,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2497 49),(R Z6306 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3816,Z7685,(R u8 Z251 8)⟩,⟨Z1128,Z5109,Z1128,Z1128⟩,⟨(R u108 Z1858 108),(R (R Z5577 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6722,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z480 u12 12),Z4216,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1287 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2096 45),(R (R Z5713 u56 56) u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2994 u124 124),(R Z6974 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z695,Z4435,Z695,Z695⟩,⟨(R u60 Z1420 60),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2307 45),Z5966,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3333,(R Z7264 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R (R Z7488 u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z1022,Z4688,Z1022,Z1022⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6347 u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3866,(R (R Z7711 u40 40) u64 64),(R Z297 u72 72)⟩,⟨Z1161,Z5133,Z1161,Z1161⟩,⟨Z1930,(R Z5609 u103 103),Z1930,Z1930⟩,⟨Z2754,(R Z6791 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z505,(R (R Z4239 u56 56) u120 120),Z505,Z505⟩,⟨Z1329,Z5242,Z1329,Z1329⟩,⟨(R u108 Z2166 108),Z5738,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u60 Z3054 60),(R Z7035 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4471,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5365 u20 20) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),Z6030,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,(R Z7362 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,Z7567,(R u1 Z104 1)⟩,⟨Z1039,(R Z5065 u103 103),Z1039,Z1039⟩,⟨Z1765,Z5522,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6451,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4136,Z7761,(R (R Z349 u72 72) u103 103)⟩,⟨Z1183,(R Z5165 u103 103),Z1183,Z1183⟩,⟨Z1962,Z5638,Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z6843,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z546 76),Z4320,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1360,(R (R Z5281 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2213 u44 44),Z5796,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3196,(R Z7094 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4535,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5397 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),Z6094,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3489,(R (R Z7422 u64 64) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R (R Z7445 u40 40) u80 80),(R u65 Z22 65)⟩,⟨Z932,(R (R Z4607 u56 56) u120 120),Z932,Z932⟩,⟨(R u93 Z1590 93),(R Z5435 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),Z6210,(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩⟩,⟨⟨(R Z190 u72 72),Z3765,(R Z7651 u64 64),(R Z190 u72 72)⟩,⟨Z1108,Z5091,Z1108,Z1108⟩,⟨(R u108 Z1846 108),Z5554,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2605 113),(R Z6606 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4190 u20 20),(R Z7810 u40 40),(R u1 Z414 1)⟩,⟨Z1229,(R Z5203 u20 20),Z1229,Z1229⟩,⟨(R Z2001 u40 40),(R (R (R Z5683 u56 56) u103 103) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 Z2950 60),(R Z6933 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4390 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1402,(R Z5318 u20 20),Z1402,Z1402⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5845,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u127 Z3294 127),(R Z7171 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R (R (R Z7467 u40 40) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z980,Z4656,Z980,Z980⟩,⟨Z1650,Z5457,Z1650,Z1650⟩,⟨(R u113 Z2508 113),(R Z6313 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3825,(R Z7689 u40 40),(R u8 Z263 8)⟩,⟨Z1137,Z5115,Z1137,Z1137⟩,⟨(R u108 Z1862 108),Z5589,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6749 u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4223 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1304,Z5226,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5720,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2998 u124 124),(R Z6993 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4443,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1441,(R Z5342 u20 20),Z1441,Z1441⟩,⟨(R u109 Z2315 109),Z5978,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,(R Z7295 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R Z7514 u40 40),(R u65 Z71 65)⟩,⟨Z1026,(R (R Z4696 u56 56) u120 120),Z1026,Z1026⟩,⟨Z1735,(R (R Z5490 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R Z6370 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3875,(R Z7732 u64 64),(R u8 Z304 8)⟩,⟨Z1169,Z5139,Z1169,Z1169⟩,⟨(R Z1945 u40 40),Z5618,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2759,(R Z6817 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z530,(R Z4254 u20 20),Z530,Z530⟩,⟨Z1337,Z5253,Z1337,Z1337⟩,⟨(R u108 Z2176 108),(R (R Z5748 u56 56) u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7069 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u8 Z779 8),Z4494,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u29 Z1475 29),(R Z5371 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),Z6046,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3451,(R Z7399 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R Z7580 u40 40),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R (R Z5069 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,Z5527,Z1788,Z1788⟩,⟨(R u113 Z2558 113),Z6470,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4146,(R Z7772 u40 40),(R u8 Z354 8)⟩,⟨Z1190,Z5173,Z1190,Z1190⟩,⟨Z1967,Z5645,Z1967,Z1967⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z6855 u64 64),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z551,Z4326,Z551,Z551⟩,⟨Z1370,(R Z5287 u103 103),Z1370,Z1370⟩,⟨(R u108 Z2218 108),Z5802,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3207 u94 94) u125 125),(R Z7117 u64 64),(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4539 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5403 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2384 45),(R Z6111 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3496,(R (R Z7426 u40 40) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7452 u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z956,(R Z4627 u103 103),Z956,Z956⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5439 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u108 Z2472 108),Z6246,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R Z7661 u40 40),(R u65 Z221 65)⟩,⟨Z1117,Z5097,Z1117,Z1117⟩,⟨Z1850,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4198,(R (R Z7816 u40 40) u64 64),(R u65 Z446 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5209,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5693,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u60 Z2962 60),(R Z6937 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4404,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1408,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,(R Z7192 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R (R Z7478 u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z986,Z4665,Z986,Z986⟩,⟨(R (R Z1656 u80 80) u94 94),Z5462,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u113 Z2512 113),(R Z6326 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z283,Z3855,Z7699,Z283⟩,⟨(R Z1145 u94 94),Z5120,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1871,Z5596,Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R Z6781 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4228,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1315,Z5230,Z1315,Z1315⟩,⟨Z2145,(R Z5726 u103 103),Z2145,Z2145⟩,⟨(R u60 Z3009 60),(R Z7010 u40 40),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z729,Z4451,Z729,Z729⟩,⟨(R u76 Z1447 76),(R Z5350 u20 20),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2322 109),Z5994,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3361,(R Z7305 u80 80),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,(R Z7540 u40 40),(R u1 Z90 1)⟩,⟨Z1031,(R (R Z4715 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1750,Z5497,Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6386,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3879,(R Z7742 u40 40),(R u8 Z310 8)⟩,⟨Z1173,Z5143,Z1173,Z1173⟩,⟨(R Z1950 u40 40),(R Z5625 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2770,Z6823,Z2770,Z2770⟩⟩,⟨⟨(R Z536 u12 12),(R Z4278 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1348,Z5261,Z1348,Z1348⟩,⟨Z2187,(R (R Z5770 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7074 u40 40) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u8 Z786 8),Z4519,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u93 Z1489 93),(R Z5380 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6058,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3456,(R (R Z7403 u40 40) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R Z7604 u64 64),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R Z5076 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),(R Z5534 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2577 49),Z6514,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4159 u103 103),Z7782,(R u8 Z359 8)⟩,⟨Z1195,(R (R Z5179 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1971,(R Z5655 u103 103),Z1971,Z1971⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6860 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z564,Z4336,Z564,Z564⟩,⟨Z1381,Z5293,Z1381,Z1381⟩,⟨(R u108 Z2224 108),(R (R Z5812 u56 56) u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3243 127),Z7134,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R Z906 u20 20),Z4547,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1510 29),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),Z6126,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3503,(R Z7432 u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7458 u80 80),(R u65 Z30 65)⟩,⟨(R Z960 u20 20),(R (R (R Z4634 u56 56) u103 103) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1623,Z5447,Z1623,Z1623⟩,⟨(R Z2485 u80 80),(R Z6294 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R Z7665 u40 40),(R u65 Z233 65)⟩,⟨Z1122,Z5104,Z1122,Z1122⟩,⟨Z1854,(R (R Z5568 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2628,Z6683,Z2628,Z2628⟩⟩,⟨⟨Z459,Z4204,Z7846,Z459⟩,⟨Z1254,(R Z5214 u103 103),Z1254,Z1254⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5703 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2989,(R Z6944 u80 80),Z2989,Z2989⟩⟩,⟨⟨Z682,Z4422,Z682,Z682⟩,⟨Z1412,(R Z5331 u20 20),Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z5935,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3323,(R Z7200 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R Z7484 u80 80),(R u65 Z63 65)⟩,⟨Z1018,Z4674,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5475,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6341 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z293,Z3860,(R Z7707 u40 40),Z293⟩,⟨Z1154,Z5125,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z5602,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2731 u125 125),(R (R Z6785 u40 40) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u76 Z501 76),Z4234,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1322,Z5238,Z1322,Z1322⟩,⟨(R Z2158 u44 44),Z5732,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3042 127),(R (R Z7015 u40 40) u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z748,(R (R Z4456 u56 56) u120 120),Z748,Z748⟩,⟨(R u76 Z1456 76),(R Z5358 u20 20),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2329,Z6014,Z2329,Z2329⟩,⟨Z3395,Z7340,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R Z7544 u40 40),(R u1 Z100 1)⟩,⟨Z1035,Z5059,Z1035,Z1035⟩,⟨Z1760,Z5511,Z1760,Z1760⟩,⟨(R u113 Z2550 113),Z6430,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,(R Z4126 u20 20),(R Z7746 u40 40),Z340⟩,⟨Z1179,Z5158,Z1179,Z1179⟩,⟨Z1956,Z5632,Z1956,Z1956⟩,⟨Z2780,(R Z6831 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z542 76),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1355 u94 94),Z5266,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2209,(R (R Z5784 u56 56) u120 120),Z2209,Z2209⟩,⟨(R Z3181 u64 64),(R (R Z7081 u64 64) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z793,Z4530,Z793,Z793⟩,⟨(R u93 Z1494 93),(R (R Z5391 u20 20) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),Z6078,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3463,(R Z7412 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R (R Z7611 u40 40) u64 64),Z141⟩,⟨(R u93 Z1083 93),(R Z5081 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R (R Z5538 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z6550,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z367 8),Z4166,(R Z7795 u64 64),(R u8 Z367 8)⟩,⟨Z1199,(R (R Z5188 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1975,Z5661,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z6873 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4354 u56 56) u120 120),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1390,(R (R Z5299 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2241,(R Z5823 u103 103),Z2241,Z2241⟩,⟨(R u127 Z3254 127),(R Z7144 u64 64),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z921,(R Z4591 u103 103),Z921,Z921⟩,⟨(R u29 Z1556 29),(R Z5423 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6146,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3528,(R (R Z7436 u40 40) u80 80),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R Z7442 u80 80),(R u65 Z19 65)⟩,⟨Z927,Z4603,Z927,Z927⟩,⟨(R u93 Z1581 93),Z5429,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6186,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z181 76),Z3762,Z7643,(R u76 Z181 76)⟩,⟨Z1102,Z5088,Z1102,Z1102⟩,⟨Z1834,Z5549,Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z6582,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u40 40),(R (R Z4175 u56 56) u120 120),(R (R Z7807 u40 40) u64 64),(R (R u8 Z379 8) u40 40)⟩,⟨(R u8 Z1209 8),(R Z5198 u20 20),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1998 u40 40),(R (R Z5676 u56 56) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2939 113),(R Z6902 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4370,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1396,(R Z5315 u20 20),Z1396,Z1396⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5838,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7162 u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R (R Z7464 u40 40) u80 80),(R u1 Z36 1)⟩,⟨Z970,Z4651,Z970,Z970⟩,⟨(R Z1631 u64 64),Z5454,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2505 49),(R Z6307 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3817,(R Z7686 u64 64),(R u8 Z258 8)⟩,⟨Z1131,Z5110,Z1131,Z1131⟩,⟨(R u108 Z1859 108),Z5579,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2677 u120 120),(R Z6723 u40 40),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4218,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1292 93),Z5220,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z5715,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2995 u124 124),(R Z6981 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z715,Z4436,Z715,Z715⟩,⟨(R u60 Z1426 60),(R Z5338 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2312 45),(R Z5970 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3335,(R Z7267 u40 40),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R Z7493 u40 40),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z4693 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5486 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6354,Z2522,Z2522⟩⟩,⟨⟨Z298,Z3868,Z7724,Z298⟩,⟨Z1165,(R (R Z5134 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1931,Z5610,Z1931,Z1931⟩,⟨(R Z2755 u56 56),(R (R Z6792 u64 64) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z510,(R (R Z4240 u56 56) u120 120),Z510,Z510⟩,⟨Z1330,(R (R Z5243 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2170,(R (R Z5739 u56 56) u120 120),Z2170,Z2170⟩,⟨(R u60 Z3056 60),(R Z7053 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4486,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5366 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2334 45),Z6034,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3422,(R Z7369 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z7570 u40 40),(R u65 Z115 65)⟩,⟨Z1040,Z5066,Z1040,Z1040⟩,⟨Z1770,Z5523,Z1770,Z1770⟩,⟨(R u113 Z2555 113),Z6454,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4138,(R Z7762 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1184,(R Z5167 u103 103),Z1184,Z1184⟩,⟨Z1963,(R (R Z5639 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2786 u120 120),(R Z6847 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z547 76),Z4322,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1365,Z5283,Z1365,Z1365⟩,⟨(R Z2214 u44 44),Z5797,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3198,(R Z7106 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4536,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5398 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2381,Z6102,Z2381,Z2381⟩,⟨Z3491,(R Z7423 u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R Z7447 u80 80),(R u65 Z23 65)⟩,⟨Z933,(R (R Z4608 u56 56) u120 120),Z933,Z933⟩,⟨(R u93 Z1591 93),Z5436,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2466 108),Z6214,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z194,Z3767,(R Z7652 u40 40),Z194⟩,⟨Z1111,Z5093,Z1111,Z1111⟩,⟨Z1847,(R (R Z5555 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R Z6610 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4192 u20 20),(R (R Z7811 u40 40) u64 64),(R u65 Z434 65)⟩,⟨Z1232,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1232,Z1232⟩,⟨(R Z2002 u40 40),Z5688,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u60 Z2958 60),(R Z6934 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4392 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1404,(R (R Z5319 u20 20) u103 103),Z1404,Z1404⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5848 u56 56) u120 120),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u127 Z3300 127),(R Z7172 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R Z7474 u80 80),(R u1 Z40 1)⟩,⟨Z983,(R (R Z4658 u56 56) u120 120),Z983,Z983⟩,⟨(R (R Z1653 u80 80) u94 94),Z5458,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u113 Z2509 113),(R Z6314 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3830,Z7691,Z267⟩,⟨Z1140,Z5116,Z1140,Z1140⟩,⟨Z1863,Z5592,Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R Z6764 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,(R Z4224 u103 103),Z491,Z491⟩,⟨Z1307,(R Z5227 u103 103),Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R (R Z5721 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R Z7001 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4446,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u76 Z1442 76),(R Z5345 u20 20),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2317 109),Z5982,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,(R Z7298 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3672,(R Z7523 u40 40),Z87⟩,⟨Z1027,Z4702,Z1027,Z1027⟩,⟨Z1736,Z5492,Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3876,(R Z7733 u40 40),(R u8 Z307 8)⟩,⟨Z1170,(R Z5140 u103 103),Z1170,Z1170⟩,⟨(R Z1946 u40 40),Z5620,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2760 u56 56),Z6819,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z531,(R Z4256 u20 20),Z531,Z531⟩,⟨Z1342,(R (R Z5254 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u108 Z2177 108),(R Z5761 u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7070 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z780,(R (R Z4498 u56 56) u120 120),Z780,Z780⟩,⟨(R u29 Z1476 29),(R (R Z5374 u20 20) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2338 45),Z6050,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,(R Z7400 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R Z7589 u40 40),(R u65 Z125 65)⟩,⟨(R u29 Z1050 29),Z5071,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1789,(R (R Z5528 u56 56) u120 120),Z1789,Z1789⟩,⟨Z2574,Z6474,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z355 8),Z4148,(R Z7773 u40 40),(R u8 Z355 8)⟩,⟨Z1191,(R (R Z5174 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1968,(R (R Z5648 u56 56) u120 120),Z1968,Z1968⟩,⟨(R Z2810 u56 56),(R Z6857 u40 40),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z555,Z4328,Z555,Z555⟩,⟨Z1374,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1374,Z1374⟩,⟨(R u108 Z2219 108),(R (R Z5803 u56 56) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3208 u94 94) u125 125),Z7119,(R (R Z3208 u94 94) u125 125),(R (R Z3208 u94 94) u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4540 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6114,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,(R Z7428 u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R (R Z7453 u40 40) u80 80),(R u65 Z27 65)⟩,⟨(R Z957 u20 20),(R Z4630 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5441,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u108 Z2473 108),(R Z6262 u40 40),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R Z7662 u40 40),(R u65 Z226 65)⟩,⟨Z1118,(R (R Z5098 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1851,(R Z5564 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2616 113),Z6678,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4200,Z7835,(R u65 Z447 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5210,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5694 u56 56) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2965,(R (R Z6938 u40 40) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4406 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1409,(R Z5325 u20 20),Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R (R Z7194 u40 40) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R Z7480 u80 80),(R u1 Z44 1)⟩,⟨Z988,Z4666,Z988,Z988⟩,⟨(R (R Z1658 u80 80) u94 94),Z5464,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u113 Z2513 113),(R Z6330 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z290,Z3857,Z7702,Z290⟩,⟨(R Z1146 u94 94),Z5121,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z1873 45),Z5598,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2714 113),(R Z6782 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4231,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1317,(R (R Z5231 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2155,(R Z5727 u103 103),Z2155,Z2155⟩,⟨(R Z3025 u63 63),(R Z7011 u40 40),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z745,Z4452,Z745,Z745⟩,⟨Z1450,(R Z5352 u20 20),Z1450,Z1450⟩,⟨(R u109 Z2324 109),(R Z5998 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3363,(R (R Z7306 u64 64) u80 80),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,(R Z7541 u40 40),(R u1 Z91 1)⟩,⟨Z1032,(R (R Z4716 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1755,(R (R Z5499 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2531 49),Z6402,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z315,Z3881,(R Z7743 u40 40),Z315⟩,⟨Z1175,(R (R Z5144 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1951,(R Z5627 u103 103),Z1951,Z1951⟩,⟨Z2777,(R Z6828 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z537 u12 12),(R Z4285 u20 20),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1349,Z5262,Z1349,Z1349⟩,⟨Z2189,Z5772,Z2189,Z2189⟩,⟨Z3158,(R Z7078 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z787,Z4520,Z787,Z787⟩,⟨(R u93 Z1490 93),(R Z5385 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6062,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3458,(R Z7408 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R Z7607 u40 40),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R Z5077 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),Z5535,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),Z6522,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z361 8),Z4162,(R Z7786 u64 64),(R u8 Z361 8)⟩,⟨Z1196,Z5181,Z1196,Z1196⟩,⟨Z1972,Z5656,Z1972,Z1972⟩,⟨Z2893,(R Z6861 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z593 76),(R Z4338 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1382,(R (R Z5294 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u108 Z2225 108),(R Z5817 u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3244 127),(R Z7136 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4558 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6130,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3505,(R (R Z7433 u64 64) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R Z7459 u80 80),(R u65 Z31 65)⟩,⟨Z962,(R (R (R Z4635 u56 56) u103 103) u120 120),Z962,Z962⟩,⟨Z1627,Z5448,Z1627,Z1627⟩,⟨(R u49 Z2490 49),(R Z6301 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3810,(R (R Z7666 u40 40) u64 64),Z244⟩,⟨Z1124,Z5106,Z1124,Z1124⟩,⟨(R u108 Z1855 108),Z5570,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6686 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z465,Z4210,(R Z7847 u64 64),Z465⟩,⟨(R u29 Z1255 29),Z5215,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z5708,Z2083,Z2083⟩,⟨Z2990,(R (R Z6945 u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z692,Z4426,Z692,Z692⟩,⟨Z1413,(R (R Z5332 u20 20) u103 103),Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z5954,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3325,(R Z7207 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R (R Z7485 u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z1019,(R (R Z4679 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5476,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6343 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3861,(R Z7708 u40 40),(R Z294 u72 72)⟩,⟨Z1155,Z5127,Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z5603,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z6787 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z502,Z4235,Z502,Z502⟩,⟨Z1323,(R Z5239 u103 103),Z1323,Z1323⟩,⟨(R Z2159 u44 44),Z5733,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3043 127),Z7022,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z750,Z4462,Z750,Z750⟩,⟨(R Z1461 u124 124),(R (R (R Z5359 u20 20) u56 56) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2330 45),Z6018,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3399,(R Z7342 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3707,(R (R Z7545 u40 40) u64 64),(R u1 Z101 1)⟩,⟨Z1036,Z5060,Z1036,Z1036⟩,⟨Z1761,Z5515,Z1761,Z1761⟩,⟨(R u113 Z2551 113),Z6434,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z343,(R Z4128 u20 20),(R (R Z7747 u40 40) u64 64),Z343⟩,⟨Z1180,Z5160,Z1180,Z1180⟩,⟨Z1957,Z5633,Z1957,Z1957⟩,⟨(R Z2781 u120 120),Z6833,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z543 76),Z4314,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1356 u94 94),(R (R Z5273 u56 56) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2210 u44 44),(R Z5789 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3182 u64 64),Z7085,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u8 Z797 8),Z4531,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1496 93),(R (R Z5392 u20 20) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6082,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3464,(R Z7414 u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3758,Z7625,(R u8 Z154 8)⟩,⟨Z1091,(R Z5082 u20 20),Z1091,Z1091⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6554,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z370 8),Z4167,(R Z7796 u64 64),(R u8 Z370 8)⟩,⟨Z1200,(R Z5193 u20 20),Z1200,Z1200⟩,⟨Z1976,(R (R Z5668 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2927 113),Z6876,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4355 u56 56) u120 120),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1391,(R (R Z5303 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u108 Z2269 108),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3255 127),(R Z7147 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z922,Z4594,Z922,Z922⟩,⟨(R u29 Z1564 29),Z5424,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6150,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3531,(R Z7438 u80 80),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38121 ok38121)
