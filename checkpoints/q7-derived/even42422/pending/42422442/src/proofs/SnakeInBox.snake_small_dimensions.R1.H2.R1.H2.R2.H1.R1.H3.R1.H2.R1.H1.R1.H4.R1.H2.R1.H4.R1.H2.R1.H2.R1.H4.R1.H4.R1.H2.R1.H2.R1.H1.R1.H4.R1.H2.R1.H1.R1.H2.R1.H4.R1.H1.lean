import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s37909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 1153049057083326472) (lf 57349)) (node (lf 53330676293657) (lf 864790095440904244) (lf 1153052362329145452) (lf 53330676293657)) (node (lf 680003) (lf 139649252048936) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1044920335231418382) (lf 1892581) (lf 1892581))) (node (node (lf 22541666230281) (lf 3490135) (lf 114359141859348) (lf 22541666230281)) (node (lf 3825541129) (lf 7526956208386795044880) (lf 3825541129) (lf 3825541129)) (node (lf 15772262603) (lf 8264952085320225423400) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 138001997414432) (lf 15638257833) (lf 15638257833))) (node (node (lf 783705509597364358) (lf 878297594512916496) (lf 1107976775717404704) (lf 783705509597364358)) (node (lf 16308936883) (lf 6715317487938654404632) (lf 16308936883) (lf 16308936883)) (node (lf 12544200348022960848916) (lf 9371909858729212428340) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980549813) (lf 138004547862584) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 1135014318951071772) (lf 1071971071664439334) (lf 1237015)) (node (lf 516147) (lf 116558702215196) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 1130493675550572552) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902529118) (lf 1099008061853302892) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597579) (lf 3424565) (lf 8707745985290935238668) (lf 1597579)) (node (lf 11342749829) (lf 918839882200670272) (lf 11342749829) (lf 11342749829)) (node (lf 1630279) (lf 117659824472116) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 137998641856532) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325701) (lf 3309923) (lf 9076861015148939018260) (lf 92919001325701)) (node (lf 7181000715) (lf 98965710602256) (lf 7181000715) (lf 7181000715)) (node (lf 112713566560397) (lf 8265060171711282511912) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 747687708499165220) (lf 8389501005) (lf 8389501005))) (node (node (lf 114908697059469) (lf 1144021517400522768) (lf 1062958370958917664) (lf 114908697059469)) (node (lf 134702322573477) (lf 123155503644696) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003847) (lf 9371954895824997842998) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798732086115580952630) (lf 1130533261996294212) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 963870386017198214) (lf 12885450816) (lf 1062977062656868408) (lf 963870386017198214)) (node (lf 1400987) (lf 9371729701549977747484) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 1130534357481406472) (lf 6241820749) (lf 6241820749)) (node (lf 17249067201) (lf 5534689829625983565832) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 8707745986390446866446) (lf 10000343173)) (node (lf 100617059377319) (lf 1135017070347386952) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 123158187999296) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 747682760361295894) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3211639) (lf 1071939182068695062) (lf 13624270987)) (node (lf 1062952877562298508) (lf 7822203192758487072784) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 7449862215) (lf 9371810776238875213870) (lf 7449862215) (lf 7449862215)) (node (lf 140203773485231) (lf 1130537657895387172) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 918817891968114712) (lf 1108016358136594464) (lf 14161207443)) (node (lf 65424633159703) (lf 7379508360984463310872) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 9372081002112122585152) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023669) (lf 1071965573368102982) (lf 2023669) (lf 2023669))) (node (node (lf 84122774184073) (lf 16912769148) (lf 1107999870696734788) (lf 84122774184073)) (node (lf 12685058205) (lf 7527136358968959959068) (lf 12685058205) (lf 12685058205)) (node (lf 9298167940976408625308) (lf 85221546852364) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3449251) (lf 738665108095631368) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3440973) (lf 1153003977911222292) (lf 4764852231)) (node (lf 2751782949) (lf 1144030864524427348) (lf 2751782949) (lf 2751782949)) (node (lf 128106595147913) (lf 139652204838996) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1107970730551590934) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940485) (lf 3383707) (lf 9076861016248450646038) (lf 9731940485)) (node (lf 1071961176664260750) (lf 8265006115321614434320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1008921229187940496) (lf 7896071253637961613364) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662515) (lf 1130534359494672422) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 1044949473765949476) (lf 99516339626131)) (node (lf 35737953558569) (lf 9371846792941266337816) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843401) (lf 90170356359204) (lf 1843401) (lf 1843401)) (node (lf 2056435) (lf 135253890130038) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663781805736280076) (lf 1008898686447255592) (lf 1153049061244076102) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 9371900838335818137628) (lf 17114325175) (lf 17114325175)) (node (lf 193520556818464) (lf 1130484879860072462) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244303) (lf 8560036922513145774088) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 1153052355618258952) (lf 77978150488493595035746308)) (node (lf 303139) (lf 954870335466537012) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1130534357884059662) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605864921497911300) (lf 3473755) (lf 936856484565254164) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 85771570872336) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 7896026211044618059816) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 138004279394336) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1187857) (lf 900809545336029200) (lf 13959102496) (lf 1187857)) (node (lf 8929043885775664726162) (lf 8264843990133075312664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509764628) (lf 7527136373262611120182) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104664330421) (lf 138005219033144) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256632912558071889926) (lf 13087604776) (lf 891820483057057848) (lf 10256632912558071889926)) (node (lf 1564861) (lf 139648446742556) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 137997836550152) (lf 1826971) (lf 1826971)) (node (lf 141304358953199) (lf 1108015258960576620) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1089541) (lf 3211577) (lf 1153049057351761932) (lf 1089541)) (node (lf 125905424130181) (lf 954870336271843392) (lf 125905424130181) (lf 125905424130181)) (node (lf 6912925767) (lf 105565330604086) (lf 6912925767) (lf 6912925767)) (node (lf 7852630117) (lf 1130512368053829652) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261243017) (lf 3260777) (lf 891795194289324054) (lf 110512261243017)) (node (lf 11745452171) (lf 112159850332176) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 9371954888128416448552) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 882795697320525860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 936828446616682632) (lf 10201096216) (lf 127557308317728) (lf 936828446616682632)) (node (lf 1098981675319574692) (lf 6715371531134182948888) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426780905495) (lf 7822338327135587500096) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 1130537660042870852) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 13690830883) (lf 140753326932024) (lf 13745439023113)) (node (lf 1548349) (lf 7896017197248293535772) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1130538755527983112) (lf 6241755165) (lf 6241755165)) (node (lf 141304224555201) (lf 7231790284410349322248) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 8707908115977032499214) (lf 11074117765)) (node (lf 127005875314855) (lf 963882476215304259) (lf 127005875314855) (lf 127005875314855)) (node (lf 1477220814650114056) (lf 116561655005256) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9003074085041038983332) (lf 882790749182656534) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 15944059559947) (lf 3342711) (lf 8707745990788493377558) (lf 15944059559947)) (node (lf 3154436111) (lf 7379508356586416799760) (lf 3154436111) (lf 3154436111)) (node (lf 1504262753647902734) (lf 9371909855430677545006) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 131407344877742) (lf 137999849816102) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465171) (lf 963859940656201752) (lf 140753998102560) (lf 29139004465171)) (node (lf 100617327796375) (lf 7084369463003828371480) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761493) (lf 9371900864724097204300) (lf 1761493) (lf 1761493)) (node (lf 17248985321) (lf 1107994370387132486) (lf 17248985321) (lf 17248985321))) (node (node (lf 84122707067016) (lf 17046986878) (lf 8781713136357328388164) (lf 84122707067016)) (node (lf 16980091037) (lf 9298023790048298139676) (lf 16980091037) (lf 16980091037)) (node (lf 8523620447) (lf 114359612309516) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 891787497707929608) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 882786895388737556) (lf 9597689991)) (node (lf 3825541159) (lf 1135024762163740739) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 138553498501216) (lf 15638012101) (lf 15638012101)) (node (lf 16040911047) (lf 90162369658907) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246853) (lf 3506559) (lf 882795691481792544) (lf 10537246853)) (node (lf 385065) (lf 7822320286348798918672) (lf 385065) (lf 385065)) (node (lf 14295916691) (lf 7527172400960118521908) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415253) (lf 1130538757541249062) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108525703317) (lf 864780749122306076) (lf 1107999868549251108) (lf 117108525703317)) (node (lf 35737953542169) (lf 8265096191712208519192) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008923978503880856) (lf 130852286586990) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 14020088513050675347516) (lf 1062977065811017832) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 990878240020267148) (lf 819750800632234030) (lf 1153052359779008582) (lf 990878240020267148)) (node (lf 4362543137) (lf 9371954881531346681884) (lf 4362543137) (lf 4362543137)) (node (lf 141302345490641) (lf 137998239006734) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293463) (lf 140746615619592) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 7305577262904345001996) (lf 1335429)) (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 123156980039726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 140754333843470) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432583) (lf 3408225) (lf 1153030366190682132) (lf 84122371432583)) (node (lf 92919873962120) (lf 7084252365015470014480) (lf 92919873962120) (lf 92919873962120)) (node (lf 12249124504285601153092) (lf 7379562412976084877352) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960235) (lf 138004682096672) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143082831881) (lf 954870333050617872) (lf 891820483057057824) (lf 18143082831881)) (node (lf 31339638464533) (lf 95667712540696) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482325) (lf 7822338321638029361206) (lf 16443482325) (lf 16443482325)) (node (lf 65428660084791) (lf 891820488761327684) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118207768879251) (lf 12080021539) (lf 140750642249784) (lf 118207768879251)) (node (lf 2056381) (lf 7084306414808068325404) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130512367248523272) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106302) (lf 1130537662861443182) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 882783596853854222) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 1008911876090257472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 117659958689846) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564517) (lf 1130531059751780372) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793297612932) (lf 3408241) (lf 1098960780235374614) (lf 7379454317793297612932)) (node (lf 12684927117) (lf 138548129792016) (lf 12684927117) (lf 12684927117)) (node (lf 130305886822541) (lf 7379517380278345973806) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 114360215437339) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114358941221000) (lf 810737553325326360) (lf 135253889826848) (lf 114358941221000)) (node (lf 1098981675319459988) (lf 7895963151853741735960) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14430134471) (lf 8265096213702441074752) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 140754334285892) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301641) (lf 14228414548) (lf 8707755023276515573828) (lf 31337759301641)) (node (lf 4094074909) (lf 7084369465202851627036) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 698139315498287116) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 8707529810309797806088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 1153051256509267982) (lf 13221798021)) (node (lf 127005338427527) (lf 1135019267223158860) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512069) (lf 139651399532616) (lf 13490512069) (lf 13490512069)) (node (lf 7047274567) (lf 114359612391446) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 1044949472826425366) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 9371756716550672252944) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724066449) (lf 7379517383576880857140) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449976937) (lf 1130512369261789222) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190542357) (lf 1135014318682636312) (lf 114360215601188) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 7379562404179991855128) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101255833) (lf 9372081013107238862932) (lf 15101255833) (lf 15101255833)) (node (lf 140753999134952) (lf 127557308735592) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1269907) (lf 810740302842593320) (lf 1044949476047650886) (lf 1269907)) (node (lf 8523358271) (lf 7822338307344378200092) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 1062934733606715404) (lf 17114603743) (lf 17114603743)) (node (lf 3260681) (lf 1098953083653980168) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 1062930883167911956) (lf 10134610055)) (node (lf 57728185999399) (lf 1144052856904466556) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027399305) (lf 6715398561528040243240) (lf 14027399305) (lf 14027399305)) (node (lf 15503777959) (lf 137999849668640) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 734170311808974864) (lf 1107975676205760544) (lf 1171471)) (node (lf 4362412049) (lf 9298077826646756917264) (lf 4362412049) (lf 4362412049)) (node (lf 8929188018558074372242) (lf 7822338320538517733428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798452) (lf 138001863180344) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117108525670533) (lf 918820090991370268) (lf 9076861023945032040484) (lf 117108525670533)) (node (lf 11511056563710617616408) (lf 9298167903037351002136) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778323) (lf 698136016694919176) (lf 778323) (lf 778323)) (node (lf 141304224719085) (lf 1099005862830047336) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18143888220177) (lf 900827139535339566) (lf 1108013065641574504) (lf 18143888220177)) (node (lf 140750441922748) (lf 100066832859176) (lf 140750441922748) (lf 140750441922748)) (node (lf 17248821457) (lf 85221681070094) (lf 17248821457) (lf 17248821457)) (node (lf 3375389) (lf 936857583271591944) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1044912086343483404) (lf 1335431)) (node (lf 10773348921001831055364) (lf 1008906378532118582) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7822338331541218279556) (lf 105565196386356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 85222083526676) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 3514795) (lf 140751448211476) (lf 110512261111943)) (node (lf 127554691580040) (lf 9297861653864642740240) (lf 127554691580040) (lf 127554691580040)) (node (lf 12249124504285601103884) (lf 7822320299542938452008) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9224444023324234301610) (lf 135248185573408) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 1008913528579162128) (lf 1107993268392067104) (lf 1140957193)) (node (lf 93089501971846011145191444) (lf 109961363914776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416725) (lf 9298113876334496874550) (lf 16443416725) (lf 16443416725)) (node (lf 13798732086116386390102) (lf 138002669535300) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 819738705199775878) (lf 12214362166) (lf 127557308317752) (lf 819738705199775878)) (node (lf 2056383) (lf 9297915703657241051164) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1130531058946473992) (lf 6510321749) (lf 6510321749)) (node (lf 17249067261) (lf 140754334629998) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 1071934784021987342) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 1144021520621748288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8486466154191170060422) (lf 109964048269376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 1130537656821645332) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3277173) (lf 8781397859094644441110) (lf 1006739467)) (node (lf 103365502861452) (lf 9371702673355143708688) (lf 103365502861452) (lf 103365502861452)) (node (lf 8707854109071898132620) (lf 7379562416274619760686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 1044925283906158628) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 864774695835664408) (lf 1108013059601661984) (lf 10134659219)) (node (lf 31339772698647) (lf 9297942723055982067736) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038103) (lf 9298122889031309770816) (lf 14967038103) (lf 14967038103)) (node (lf 140204310192311) (lf 1044943975603830854) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31338296188937) (lf 14362894422) (lf 1044949475913433156) (lf 31338296188937)) (node (lf 1581245) (lf 8264961085922410414108) (lf 1581245) (lf 1581245)) (node (lf 14832803997) (lf 85221546655756) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 675614714654539784) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3375433) (lf 7231799298206673846292) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 1008922871206674499) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035271) (lf 138552156323916) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 1062934734277804054) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246859) (lf 3473789) (lf 140751448227862) (lf 10537246859)) (node (lf 131404458745999) (lf 9371765723749927010320) (lf 131404458745999) (lf 131404458745999)) (node (lf 1008921229187940496) (lf 8264961099116549947444) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 202317522370664) (lf 1130531060959739942) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 83418980840614172431630340) (lf 10469531676) (lf 936856485638996004) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 8265006119719660945432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843413) (lf 85221278965768) (lf 1843413) (lf 1843413)) (node (lf 1007731) (lf 130855843618926) (lf 1007731) (lf 1007731))) (node (node (lf 33537319477261) (lf 900827139132686376) (lf 1107999870830952518) (lf 33537319477261)) (node (lf 12953575607) (lf 9371864809538799108124) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818524) (lf 1130538755796418572) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178765) (lf 738665109437841416) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 140747420729364) (lf 13355901063)) (node (lf 7046766629) (lf 6641512492847125954576) (lf 7046766629) (lf 7046766629)) (node (lf 630859) (lf 6715425583125804515368) (lf 630859) (lf 630859)) (node (lf 7047258185) (lf 107762541953056) (lf 7047258185) (lf 7047258185))) (node (node (lf 96216999387275) (lf 9664225296) (lf 891803990382395424) (lf 96216999387275)) (node (lf 1369129474180055056) (lf 9372080975723843518480) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 64327135158293) (lf 8265096207105371308084) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662517) (lf 16846028856) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230220957885309074) (lf 963856087936163868) (lf 8707745999584586399782) (lf 7822230220957885309074)) (node (lf 516157) (lf 100066027552796) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 698140414741495816) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345000124) (lf 140753058881640) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53328528777233) (lf 1135014320159031342) (lf 9076861061328427384936) (lf 53328528777233)) (node (lf 1597507) (lf 116559507521576) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 891797947900542990) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 1071971069651173384) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 8781713103371979554824) (lf 286725)) (node (lf 53330676293649) (lf 900818892459933748) (lf 9076897092324469669996) (lf 53330676293649)) (node (lf 1614019) (lf 98967723868206) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1130531059349127182) (lf 1925349) (lf 1925349))) (node (node (lf 40133852274697) (lf 3359067) (lf 1071938082557067284) (lf 40133852274697)) (node (lf 7046897705) (lf 7822104113566684741648) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 7379517376979811090472) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 13959913504) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95667176464522) (lf 810737552788455440) (lf 140748628738080) (lf 95667176464522)) (node (lf 12282388627) (lf 7084252369413516525592) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 9371954894725486215220) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547829) (lf 130852286480440) (lf 16443547829) (lf 16443547829))) (node (node (lf 47832447000599) (lf 1144021518205829148) (lf 8707908129171172032550) (lf 47832447000599)) (node (lf 516123) (lf 117658213859356) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 747682759421771784) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902398014) (lf 1130537662727225452) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335443) (lf 3359031) (lf 936857583540027404) (lf 1335443)) (node (lf 15369314469) (lf 918841539252813888) (lf 15369314469) (lf 15369314469)) (node (lf 5839069255) (lf 123157382692916) (lf 5839069255) (lf 5839069255)) (node (lf 7852597349) (lf 882790749048438804) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001391241) (lf 3342691) (lf 1153052356423565332) (lf 92919001391241)) (node (lf 1433771) (lf 100065222246416) (lf 1433771) (lf 1433771)) (node (lf 130305886871693) (lf 9298113868637915480104) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1130494776941264932) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114908697059465) (lf 734172511369134104) (lf 1098987168514752544) (lf 114908697059465)) (node (lf 103915996881045) (lf 138548666662936) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 9372080996614564446262) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783987) (lf 1071964473856475204) (lf 17114783987) (lf 17114783987))) (node (node (lf 963870385950048390) (lf 13087801408) (lf 140753058463800) (lf 963870385950048390)) (node (lf 2056363) (lf 7084360458003596869660) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 1098963530357309448) (lf 8389369941) (lf 8389369941)) (node (lf 141304358772929) (lf 666607513789169672) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 8707754993589701623822) (lf 11074084997)) (node (lf 96218610196615) (lf 954875276826345539) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 138551351017536) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1130494776001740822) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3252619) (lf 140747555143702) (lf 13624500363)) (node (lf 129754989887628) (lf 9297942718657935556624) (lf 129754989887628) (lf 129754989887628)) (node (lf 6375923727) (lf 9371846805035894243374) (lf 6375923727) (lf 6375923727)) (node (lf 140203773452463) (lf 1130538757407031332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 918841536568459288) (lf 140753461166112) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 8264952076524132401176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 7822338331533634011208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249001705) (lf 1130534361642156102) (lf 17249001705) (lf 17249001705))) (node (node (lf 10268893333) (lf 16912449603) (lf 140751448604740) (lf 10268893333)) (node (lf 16980091061) (lf 7822284264148849655836) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 882790748511567884) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 747672307484590088) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 738671705165398036) (lf 2617434119)) (node (lf 31338833174565) (lf 1144030862041055299) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399365) (lf 123159664394326) (lf 14027399365) (lf 14027399365)) (node (lf 15638257863) (lf 1130538756467507222) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537279629) (lf 3408255) (lf 1153051257046138902) (lf 10537279629)) (node (lf 1071961176664227982) (lf 9298023783451228373008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 8265006135112823734324) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 1098969578946330662) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 878297595318222876) (lf 1062963872275464228) (lf 117108525670547)) (node (lf 35737953558553) (lf 7822338305145354944536) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101141145) (lf 13959913595) (lf 15101141145) (lf 15101141145)) (node (lf 2056427) (lf 138005219770486) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 1008913530189774888) (lf 8781713137456840015942) (lf 85837127663780156267462668)) (node (lf 17114325167) (lf 9298122869240100470812) (lf 17114325167) (lf 17114325167)) (node (lf 193520556802080) (lf 698140415144149006) (lf 193520556802080) (lf 193520556802080)) (node (lf 3277077) (lf 1153012773199069192) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 936826797213990924) (lf 1106053)) (node (lf 319523) (lf 963877534721294388) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 112161863598126) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1098963530759962638) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869319544422404) (lf 3490139) (lf 9076680871163843870740) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 6420169578360718196752) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 8264961092519480180776) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 129752774836256) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 900827137522073616) (lf 127550328602656) (lf 9346855575561)) (node (lf 1482805) (lf 9297861658262689251352) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 7822284278442500816950) (lf 14295916741) (lf 14295916741)) (node (lf 9298262528114529304756) (lf 17181139000) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84023517546404981246148614) (lf 11678277678) (lf 114362363183160) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 6420223628153316507676) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 882790748243132424) (lf 1728715) (lf 1728715)) (node (lf 141304358887647) (lf 1130538762238869612) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 872488965) (lf 3277113) (lf 9076861010750892507148) (lf 872488965)) (node (lf 12148056197) (lf 963875879145463872) (lf 12148056197) (lf 12148056197)) (node (lf 5839052807) (lf 109963377180726) (lf 5839052807) (lf 5839052807)) (node (lf 7315693637) (lf 114359612375060) (lf 7315693637) (lf 7315693637))) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 114359275880470) (lf 6198790635083801870468)) (node (lf 15772016811) (lf 116557896908816) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301325) (lf 9372080988917983051816) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484325) (lf 1130511269615927332) (lf 16980484325) (lf 16980484325))) (node (node (lf 936828446616682632) (lf 13087473688) (lf 129756331606048) (lf 936828446616682632)) (node (lf 1098981675319574676) (lf 7084306412609045069848) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104422856248672326) (lf 7896125303430559924288) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783959) (lf 1107993270875504708) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759301653) (lf 13691543628) (lf 140753461166136) (lf 31337759301653)) (node (lf 4362575925) (lf 8264952078723155656732) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 140747891343368) (lf 8389369885) (lf 8389369885)) (node (lf 17248821441) (lf 7305577260705321746440) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 1153049057485979662) (lf 13221601413)) (node (lf 127004935774343) (lf 1008918477656555596) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532526851584983048) (lf 117661166649416) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1892455) (lf 1130511268676403222) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559941) (lf 3449251) (lf 936857584211116054) (lf 15944059559941)) (node (lf 7449468967) (lf 7527082309176361648144) (lf 7449468967) (lf 7449468967)) (node (lf 1504262754990112782) (lf 9298167915131978907694) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 139654017663150) (lf 882796796832153638) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46731190509587) (lf 963853888912908312) (lf 747687701855387684) (lf 46731190509587)) (node (lf 105015642742935) (lf 7527091320773662916632) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150809) (lf 9371909876321398472788) (lf 14430150809) (lf 14430150809)) (node (lf 2105589) (lf 1130538759688732742) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 17046683715) (lf 9076861041537218084932) (lf 1269787)) (node (lf 1564735) (lf 9371810766343270563868) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 138002669076492) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 114358336356360) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 891794094777696276) (lf 10134560903)) (node (lf 2751782921) (lf 1135024766928781398) (lf 2751782921) (lf 2751782921)) (node (lf 13490495625) (lf 139653010145376) (lf 13490495625) (lf 13490495625)) (node (lf 16040911015) (lf 90170355646496) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472325) (lf 3539327) (lf 891802890870751264) (lf 13758472325)) (node (lf 4362461201) (lf 9298059812248247402512) (lf 4362461201) (lf 4362461201)) (node (lf 16309215443) (lf 7822320306140008218676) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 140748629696550) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516071190661) (lf 864776894858919964) (lf 140751448342564) (lf 99516071190661)) (node (lf 31339638497305) (lf 9298113859841822457880) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 138005084799003) (lf 778333) (lf 778333)) (node (lf 14020088513050675216444) (lf 1130533264412213352) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990895282651873428) (lf 864786796906020910) (lf 1062977069367787624) (lf 990895282651873428)) (node (lf 11806208975238779568160) (lf 9372080982320913285148) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101305041) (lf 738675560569667598) (lf 15101305041) (lf 15101305041)) (node (lf 3326231) (lf 936856483759947784) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 882782497342226444) (lf 1597573)) (node (lf 1400995) (lf 864791194952532022) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 138550143057966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 698140415546802196) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454791) (lf 3440993) (lf 1044949472692207636) (lf 92918464454791)) (node (lf 127554691580068) (lf 7379400270195359711248) (lf 127554691580068) (lf 127554691580068)) (node (lf 12249052438445024641036) (lf 7527136365566029725736) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726091) (lf 134150821412896) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973577) (lf 963849490866397200) (lf 114362363183136) (lf 1140973577)) (node (lf 64325255864357) (lf 98966247473176) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832803989) (lf 8265060179407863906358) (lf 14832803989) (lf 14832803989)) (node (lf 69826975162455) (lf 1130512371275055172) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100615582834823) (lf 12080930868) (lf 114362497417272) (lf 100615582834823)) (node (lf 1564851) (lf 7379454319987958022172) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 114359612276744) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 1108016360619688046) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 891790796242812942) (lf 1409392645)) (node (lf 1368103) (lf 1135012670153392192) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789314) (lf 123157516910646) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6778560549) (lf 1062934734143586324) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 1107967979624333334) (lf 7379454317793767399558)) (node (lf 15906349221) (lf 139647641436176) (lf 15906349221) (lf 15906349221)) (node (lf 8707854109071898132676) (lf 7896026214343152943150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 114360216412196) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 878300893584719896) (lf 17181573152) (lf 1204243)) (node (lf 1499191) (lf 8264898033328603856920) (lf 1499191) (lf 1499191)) (node (lf 16577650899) (lf 9298113881832055013440) (lf 16577650899) (lf 16577650899)) (node (lf 16577650871) (lf 114362497417243) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 14227767363) (lf 8781541999571487998020) (lf 18143619751945)) (node (lf 8389107765) (lf 7527091322972686172188) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 1130484879725854732) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 9002677715489687502856) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1153052356020912142) (lf 1105927)) (node (lf 127005875298439) (lf 1135019269370642508) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 116561923440716) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 138002669158422) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 3391869) (lf 1062963871335940118) (lf 86321394720907)) (node (lf 61026049777679) (lf 7084369458605781860368) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556881) (lf 7527091336166825705524) (lf 123709085556881) (lf 123709085556881)) (node (lf 909421) (lf 114360350629926) (lf 909421) (lf 909421))) (node (node (lf 46732801155093) (lf 1143997876692082712) (lf 1044925280483213348) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 7527136356769936703512) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1761481) (lf 9298167937122211463254) (lf 1761481) (lf 1761481)) (node (lf 2056315) (lf 138004280246376) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 819747502097350696) (lf 1062963874557165638) (lf 1269899)) (node (lf 4228309039) (lf 7896125283639350624284) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 1071941932861472780) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 1107960283042938888) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 1071938082556870676) (lf 11208351879)) (node (lf 57727112241161) (lf 5756068777307456864272) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 7084333443002902364200) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 10402332704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973575) (lf 684626312694005776) (lf 140748494503968) (lf 1140973575)) (node (lf 532521) (lf 9371864802941729341456) (lf 532521) (lf 532521)) (node (lf 1744981) (lf 9298077846437966217268) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 108862053597240) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136348821) (lf 918841536836894748) (lf 1044926379994841126) (lf 117110136348821)) (node (lf 11511025036863824265240) (lf 92369446043676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778315) (lf 1130481580922486792) (lf 778315) (lf 778315)) (node (lf 139104664527069) (lf 1130537662458789992) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342732825) (lf 918829992434565166) (lf 140753059315816) (lf 35736342732825)) (node (lf 140750441922748) (lf 105564391079976) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564942032) (lf 137998239203342) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391773) (lf 1153030365385375752) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 1107962482066194444) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1135007169977540662) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 109963242962996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 137998641659924) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3539297) (lf 8707908119275567382548) (lf 84122371432581)) (node (lf 127554691563656) (lf 9371648630159615164432) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912724082885) (lf 7896107275837910876200) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 138005219033120) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 1134996725959720976) (lf 140750642249760) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 112160387203096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 9298122883533751631926) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086116386390070) (lf 1044942876092203076) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 963853893275631750) (lf 13087719478) (lf 130855843250232) (lf 963853893275631750)) (node (lf 1466539) (lf 9371702679952213475356) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1062934733338279944) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002337) (lf 1130538762775740532) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 1107963581577822222) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 954873083104755784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 112163071557696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 1130538756333289492) (lf 15638241445) (lf 15638241445))) (node (node (lf 80396297311661228071944203) (lf 3309941) (lf 882787994900561942) (lf 80396297311661228071944203)) (node (lf 129754989936804) (lf 7084333429808762830864) (lf 129754989936804) (lf 129754989936804)) (node (lf 8707854107422429315212) (lf 7527136368864564609070) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909359) (lf 1130531060825522212) (lf 909359) (lf 909359))) (node (node (lf 12013707411) (lf 878307490654584856) (lf 140753058463776) (lf 12013707411)) (node (lf 65424767508519) (lf 9371729699350954491928) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650887) (lf 9371909865326282195008) (lf 16577650887) (lf 16577650887)) (node (lf 9372058511608756486326) (lf 1130531063107223622) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10330428900450345598996) (lf 15033720928) (lf 1062963874422947908) (lf 10330428900450345598996)) (node (lf 12953559197) (lf 9297978754052024352796) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 137998104789004) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 936831194992132104) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 7305586274501646270484) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 1008922877850550356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614601) (lf 139651667968076) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 1071941933532561430) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093899) (lf 3506557) (lf 8707908120375079010326) (lf 112710479093899)) (node (lf 855780147877691534) (lf 7379562399781945344016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912656949392) (lf 9371765743541136310324) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986913395) (lf 1062940781927301158) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 13087506460) (lf 8707745998485074772004) (lf 86321931657363)) (node (lf 35737953558581) (lf 9298023787849274884120) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101239449) (lf 85221547401228) (lf 15101239449) (lf 15101239449)) (node (lf 1007723) (lf 138004682899566) (lf 1007723) (lf 1007723))) (node (node (lf 51129505521677) (lf 918826693899681832) (lf 140751448621126) (lf 51129505521677)) (node (lf 12953575599) (lf 7896161312436369653788) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348640) (lf 140747891376140) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195149) (lf 936838891573641224) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 936838892378947604) (lf 13356032135)) (node (lf 31338833158153) (lf 6715299469142098378768) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167996939) (lf 7084360464600666636328) (lf 5167996939) (lf 5167996939)) (node (lf 7047028777) (lf 138001863180320) (lf 7047028777) (lf 7047028777))) (node (node (lf 96216999387271) (lf 13087408144) (lf 114360349671456) (lf 96216999387271)) (node (lf 3691421747) (lf 85772107743256) (lf 3691421747) (lf 3691421747)) (node (lf 51132995510293) (lf 9298113875234985246772) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576181) (lf 127553751547960) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230218758660702340) (lf 963877533110681628) (lf 936857585284857894) (lf 7822230218758660702340)) (node (lf 499763) (lf 105563585773596) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 1130485978969063432) (lf 1810643) (lf 1810643)) (node (lf 9445872513899808129212) (lf 140754334580840) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53330676293661) (lf 1144021519413788718) (lf 1153051262549065832) (lf 53330676293661)) (node (lf 565315) (lf 117659019165736) (lf 565315) (lf 565315)) (node (lf 843843) (lf 1130512367651176462) (lf 843843) (lf 843843)) (node (lf 3522845) (lf 1107999866670202888) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 9076861008551869251592) (lf 548871)) (node (lf 10625612834976674545680) (lf 918833285130903604) (lf 1153056760375722092) (lf 10625612834976674545680)) (node (lf 1630403) (lf 100067235512366) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1062934733740933134) (lf 1990885) (lf 1990885))) (node (node (lf 40134926082057) (lf 3391835) (lf 140747420925972) (lf 40134926082057)) (node (lf 7046766601) (lf 9297843639466133225488) (lf 7046766601) (lf 7046766601)) (node (lf 15772246155) (lf 7527091329569755938856) (lf 15772246155) (lf 15772246155)) (node (lf 15638241449) (lf 16846028832) (lf 15638241449) (lf 15638241449))) (node (node (lf 95667176464518) (lf 819744752043212816) (lf 107756703383584) (lf 95667176464518)) (node (lf 16308953267) (lf 7379400274593406222360) (lf 16308953267) (lf 16308953267)) (node (lf 12544308434414017740820) (lf 9372080995515052818484) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443416757) (lf 138004682096696) (lf 16443416757) (lf 16443416757))) (node (node (lf 47832446984211) (lf 11275624488) (lf 8781713119864653971494) (lf 47832446984211)) (node (lf 1007679) (lf 123155772080156) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 1130494775062216712) (lf 1827019) (lf 1827019)) (node (lf 14093884496544365527102) (lf 1108015258624950299) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597587) (lf 3424567) (lf 8707754992490189996044) (lf 1597587)) (node (lf 99517145063557) (lf 954868685058244672) (lf 99517145063557) (lf 99517145063557)) (node (lf 6912811079) (lf 138550545711156) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 1130511268542185492) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187435657) (lf 3178857) (lf 82467130441750) (lf 110511187435657)) (node (lf 1400971) (lf 105562780467216) (lf 1400971) (lf 1400971)) (node (lf 121510062301381) (lf 9371909852132142661672) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484331) (lf 90170355810340) (lf 16980484331) (lf 16980484331))) (node (node (lf 114908697043081) (lf 878287699444989976) (lf 1107994367903711264) (lf 114908697043081)) (node (lf 134702322458773) (lf 139648178307096) (lf 134702322458773) (lf 134702322458773)) (node (lf 65427317907527) (lf 7527172407557188288576) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577880279) (lf 1130534361507938372) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 13422362691) (lf 1071986461069115448) (lf 1253401)) (node (lf 2056347) (lf 7379508363183486566428) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 1130537656016338952) (lf 6241820701) (lf 6241820701)) (node (lf 17249050849) (lf 6051198663690790535176) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 1153030365788028942) (lf 13221568645)) (node (lf 127005338443943) (lf 954875284275494988) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 139650862661696) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 85222217941014) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3277175) (lf 7305793441184017317910) (lf 7453250302387237781643)) (node (lf 1433647) (lf 6715425569931664982032) (lf 1433647) (lf 1433647)) (node (lf 7449665551) (lf 8265060175009817395246) (lf 7449665551) (lf 7449665551)) (node (lf 139654017663206) (lf 140754334023716) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1220629) (lf 954852741401444376) (lf 1108019656671526944) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 9297969744653746339864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101255893) (lf 8265096220299510841420) (lf 15101255893) (lf 15101255893)) (node (lf 2105591) (lf 1098987171132375110) (lf 2105591) (lf 2105591))) (node (node (lf 10268893321) (lf 16913031292) (lf 8707908145663846449220) (lf 10268893321)) (node (lf 1548445) (lf 7896071240443822080028) (lf 1548445) (lf 1548445)) (node (lf 6510338135) (lf 891797947766325260) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 74770549047304) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 3490125) (lf 747678904554356756) (lf 4764917767)) (node (lf 22542605918217) (lf 1144030866671910996) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 138552827412566) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 140747891458070) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479126669) (lf 3441023) (lf 747687700647411744) (lf 112710479126669)) (node (lf 8781505959233624260750) (lf 9371810759746200797200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 9298023803242437673012) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 1130537658029604902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 810737553593761820) (lf 1071971071530221604) (lf 86321931657349)) (node (lf 31339772715033) (lf 9298077831044803428376) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843353) (lf 129752774959212) (lf 1843353) (lf 1843353)) (node (lf 2072701) (lf 17181573275) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 1134999476013858856) (lf 9076861042636729712710) (lf 121506572181645)) (node (lf 1581121) (lf 9371909845535072895004) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 1130485979371716622) (lf 15101321425) (lf 15101321425)) (node (lf 3162391) (lf 114358336552968) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 666609712812425228) (lf 1138821)) (node (lf 352291) (lf 1008905279020490804) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 116559910174766) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1107970730014720014) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869320014209030) (lf 3318163) (lf 936857584076898324) (lf 79791760605869320014209030)) (node (lf 128104447402121) (lf 6641530507245635469328) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 9297978760649094119464) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 138004547862560) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143082831885) (lf 918813493921603600) (lf 135247849521184) (lf 18143082831885)) (node (lf 64325255864371) (lf 9371648634557661675544) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443416787) (lf 8265006136212335362102) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 17181925432) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238889312262) (lf 11677491246) (lf 1062957271447273528) (lf 10256777044238889312262)) (node (lf 1548459) (lf 6641584557038233780252) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1130511267736879112) (lf 2056403) (lf 2056403)) (node (lf 141304358887615) (lf 140754334613612) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409359877) (lf 3326265) (lf 666610812324053006) (lf 1409359877)) (node (lf 15369412773) (lf 963877535526600768) (lf 15369412773) (lf 15369412773)) (node (lf 6912794631) (lf 112162400469046) (lf 6912794631) (lf 6912794631)) (node (lf 7315693605) (lf 138002669142036) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 1044917583901622294) (lf 7379382255801213173892)) (node (lf 11476967565) (lf 117657408552976) (lf 11476967565) (lf 11476967565)) (node (lf 130306155323533) (lf 8264952088618760306734) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 891802896575283236) (lf 15906676941) (lf 15906676941))) (node (node (lf 114358941237388) (lf 756694357796782104) (lf 130855843250208) (lf 114358941237388)) (node (lf 1098977826827436180) (lf 7379454317788934766616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12617996332616565440534) (lf 9298077853035035983936) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17114783927) (lf 1130538759554515012) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143619768329) (lf 13690830915) (lf 936857587298123844) (lf 18143619768329)) (node (lf 4362575901) (lf 9297969746852769595420) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 140754333794312) (lf 15101305045) (lf 15101305045)) (node (lf 1157564759124213952) (lf 936830095480487944) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 8781713106670514438158) (lf 11074183301)) (node (lf 100617059360903) (lf 1008918473160097859) (lf 100617059360903) (lf 100617059360903)) (node (lf 1477237857281671176) (lf 123158724870216) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449944167) (lf 891797948437413910) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143965709) (lf 3187075) (lf 8707754997987748134934) (lf 42333143965709)) (node (lf 7449468943) (lf 7822230214356251344912) (lf 7449468943) (lf 7449468943)) (node (lf 1504262754990080014) (lf 9371954891426951331886) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 139654017630382) (lf 1130511269750145062) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801122323) (lf 1008913529116033048) (lf 936839992964333604) (lf 46732801122323)) (node (lf 135801968320663) (lf 8264961083723387158552) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255881) (lf 9298167936022699835476) (lf 15101255881) (lf 15101255881)) (node (lf 2007273) (lf 140750777180230) (lf 2007273) (lf 2007273))) (node (node (lf 237595) (lf 17047249022) (lf 1153051260133146692) (lf 237595)) (node (lf 4362592311) (lf 7822320292945868685340) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1044920335097200652) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 1044909887320227848) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 114359141662740) (lf 11208302727)) (node (lf 7046766631) (lf 1144031966183538774) (lf 7046766631) (lf 7046766631)) (node (lf 128106595131529) (lf 139654889193596) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 137999715434528) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758603405) (lf 116561319460899) (lf 114360215437344) (lf 13758603405)) (node (lf 532527) (lf 9371846788543219826704) (lf 532527) (lf 532527)) (node (lf 14430134419) (lf 9298059832039456702516) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300565) (lf 140754334040102) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 117110136316053) (lf 878307490923020316) (lf 8707908128071660404772) (lf 117110136316053)) (node (lf 35737953443865) (lf 9371900836136794882072) (lf 35737953443865) (lf 35737953443865)) (node (lf 761939) (lf 135250333098102) (lf 761939) (lf 761939)) (node (lf 14020088513050138345532) (lf 1071984265065775208) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990895282651873420) (lf 878307492130979886) (lf 1071984268622545000) (lf 990895282651873420)) (node (lf 12953567420) (lf 95668786282536) (lf 12953567420) (lf 12953567420)) (node (lf 17248821469) (lf 747682759824424974) (lf 17248821469) (lf 17248821469)) (node (lf 3408153) (lf 8707745983091911983112) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 891789696731185164) (lf 1138823)) (node (lf 1466531) (lf 878307492667850806) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 139649654702126) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 1130485979774369812) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499207) (lf 3473761) (lf 1062963871201722388) (lf 110510650499207)) (node (lf 1044928033423917192) (lf 7526974222785304559632) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124496039062568972) (lf 7822284270745919422504) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943819) (lf 135247849324571) (lf 16040943819) (lf 16040943819))) (node (node (lf 2214731791) (lf 1008895936393117712) (lf 1044942872669356064) (lf 2214731791)) (node (lf 64325255864341) (lf 100065759117336) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416773) (lf 9371864823832450269238) (lf 16443416773) (lf 16443416773)) (node (lf 69826975031351) (lf 114362363183131) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782161559) (lf 12080144436) (lf 1062958370958917688) (lf 118209782161559)) (node (lf 1564843) (lf 7822176177757792567324) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 138002669043720) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099197104318) (lf 1130538762373087342) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 114358739009550) (lf 2483134469)) (node (lf 30239724216359) (lf 1135014321366990912) (lf 30239724216359) (lf 30239724216359)) (node (lf 963880284776317062) (lf 138550679928886) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906709733) (lf 1071941933398343700) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399556) (lf 3178869) (lf 140747554947094) (lf 7379454317793767399556)) (node (lf 15906152589) (lf 6420223621556246741008) (lf 15906152589) (lf 15906152589)) (node (lf 8117504253868195217548) (lf 8264961095818015064110) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909415) (lf 114360216150052) (lf 909415) (lf 909415))) (node (node (lf 1543675923) (lf 819744752580083736) (lf 1062977062656868384) (lf 1543675923)) (node (lf 65424767508531) (lf 9297915701458217795608) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134423) (lf 9371900858127027437632) (lf 14430134423) (lf 14430134423)) (node (lf 140204310421687) (lf 114362498113606) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31338296188949) (lf 14228676692) (lf 9076689904751377694788) (lf 31338296188949)) (node (lf 8389107741) (lf 7822239228152575868956) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 698140415009931276) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 1153002877594271752) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 675621310113693716) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 963886874261880899) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 110514274869385) (lf 117661435084876) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 1044920335768289302) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731940491) (lf 3416479) (lf 1098992668354969622) (lf 9731940491)) (node (lf 131403384971431) (lf 7527091316375616405520) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085524113) (lf 7822239241346715402292) (lf 123709085524113) (lf 123709085524113)) (node (lf 909417) (lf 138002669289510) (lf 909417) (lf 909417))) (node (node (lf 29139004465157) (lf 1144021517937393688) (lf 1062939679261130788) (lf 29139004465157)) (node (lf 1107986125593821334) (lf 7822284261949826400280) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14430052505) (lf 9372081014206750490710) (lf 14430052505) (lf 14430052505)) (node (lf 1024123) (lf 129756331991148) (lf 1024123) (lf 1024123))) (node (node (lf 1286173) (lf 864783498371137576) (lf 1071971073811923014) (lf 1286173)) (node (lf 8523341879) (lf 8265060165114212745244) (lf 8523341879) (lf 8523341879)) (node (lf 139653010940118) (lf 1130534357749841932) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326217) (lf 140746615422984) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 1098959680723746836) (lf 13355835527)) (node (lf 3825541157) (lf 83572547584016) (lf 3825541157) (lf 3825541157)) (node (lf 15638012041) (lf 7379481348182792060968) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 16844783648) (lf 1908841) (lf 1908841))) (node (node (lf 3154255887) (lf 734172510832263184) (lf 91263223513120) (lf 3154255887)) (node (lf 335889) (lf 9298113855443775946768) (lf 335889) (lf 335889)) (node (lf 64327135158341) (lf 9371864822732938641460) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549875) (lf 138001997414456) (lf 16980549875) (lf 16980549875))) (node (node (lf 6641530511650192507012) (lf 954852741669879836) (lf 140748628885542) (lf 6641530511650192507012)) (node (lf 11511056563710617518104) (lf 95667980976156) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 680011) (lf 698139315229851656) (lf 680011) (lf 680011)) (node (lf 9445872513900345131228) (lf 1108013062084804712) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53328528777241) (lf 1008901984982138926) (lf 1071986467645800556) (lf 53328528777241)) (node (lf 17181450430) (lf 109962437656616) (lf 17181450430) (lf 17181450430)) (node (lf 843877) (lf 882790748645785614) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 1044949471886901256) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 140746883858444) (lf 1204363)) (node (lf 10773348927598900822020) (lf 900827140743299136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 112162266251316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1130493676355878932) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 3162467) (lf 8781695095570539806740) (lf 92918464454789)) (node (lf 1400875) (lf 92368640737296) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 9298059825442386935848) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501035) (lf 17181138976) (lf 8389501035) (lf 8389501035))) (node (node (lf 2214731785) (lf 1144003925214478352) (lf 114362497417248) (lf 2214731785)) (node (lf 93091568025196665124454420) (lf 116558433779736) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 9371909859828724056118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086116386258998) (lf 1130531062973005892) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 963870386017198226) (lf 12885426211) (lf 135253889826872) (lf 963870386017198226)) (node (lf 1466523) (lf 7527055294175667142684) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 1130533257969762312) (lf 8389402717) (lf 8389402717)) (node (lf 141304359002305) (lf 140754334679156) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 140747018076174) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 963880282359513160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 116561118134336) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 140754333892628) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3342709) (lf 114359276077078) (lf 9597722763)) (node (lf 129753781928076) (lf 7379481334988652527632) (lf 129753781928076) (lf 129753781928076)) (node (lf 8707854109071898083468) (lf 7822284274044454305838) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735147) (lf 1062939682415673380) (lf 8523735147) (lf 8523735147))) (node (node (lf 14161191059) (lf 900809545872900120) (lf 1071986461069115424) (lf 14161191059)) (node (lf 65424767508503) (lf 6715425574329711493144) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430036119) (lf 9298167925027583557696) (lf 14430036119) (lf 14430036119)) (node (lf 17249001717) (lf 1062958374113345606) (lf 17249001717) (lf 17249001717))) (node (node (lf 10330428900450345598984) (lf 15033172035) (lf 1071971073677705284) (lf 10330428900450345598984)) (node (lf 16980123837) (lf 9371765730346996776988) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 738675560435449868) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 8707538817509052563464) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 936831195797438484) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 1135023665269669972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 123159530176596) (lf 15638012103) (lf 15638012103)) (node (lf 6912794663) (lf 1130534358420930582) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472331) (lf 3539325) (lf 8781695096670051434518) (lf 13758472331)) (node (lf 1071961176664260774) (lf 7527136352371890192400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159329734800) (lf 7527136372163099492404) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577896691) (lf 1130533259983028262) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 756694358065217564) (lf 936857585150640164) (lf 99516071190675)) (node (lf 31339772813353) (lf 9371810764144247308312) (lf 31339772813353) (lf 31339772813353)) (node (lf 1745097) (lf 137998641618964) (lf 1745097) (lf 1745097)) (node (lf 2072827) (lf 134154378502260) (lf 2072827) (lf 2072827))) (node (node (lf 85837127537679366701088780) (lf 954855490918711336) (lf 8707908146763358076998) (lf 85837127537679366701088780)) (node (lf 17114341567) (lf 8265096193911231774748) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348640) (lf 140754333827084) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3244301) (lf 8560027915313891016712) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 882786895388934164) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 7084234350616960499728) (lf 57728185999397) (lf 57728185999397)) (node (lf 876619) (lf 7379508369780556333096) (lf 876619) (lf 876619)) (node (lf 13282128667113555558440) (lf 108856349032475) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 783705509597364358) (lf 878294295977984016) (lf 1044926379994693664) (lf 783705509597364358)) (node (lf 12282405043) (lf 6198808653873847435288) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 9371900851529957670964) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 138004279394360) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822230220957683957892) (lf 1008895937198424092) (lf 8707755006783841157158) (lf 7822230220957683957892)) (node (lf 499739) (lf 109961632350236) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 85221278220296) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 1071986464089030764) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 35736342700049) (lf 819754099167117364) (lf 1153052362060709992) (lf 35736342700049)) (node (lf 581699) (lf 123156577386536) (lf 581699) (lf 581699)) (node (lf 942147) (lf 114359612325902) (lf 942147) (lf 942147)) (node (lf 3178785) (lf 140751448113160) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155659) (lf 3260709) (lf 1153051256106614792) (lf 155659)) (node (lf 10625756967207516176400) (lf 954862087988478004) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1663171) (lf 105564793733166) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1071941932995690510) (lf 1876163) (lf 1876163))) (node (node (lf 79790579942186610048679940) (lf 3440987) (lf 7305793440084505690132) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 9371630615761105649680) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 7822239234749645635624) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638012073) (lf 127553751547936) (lf 15638012073) (lf 15638012073))) (node (node (lf 95667109314694) (lf 864780748316999696) (lf 108856349229088) (lf 95667109314694)) (node (lf 16308920467) (lf 7526974227183351070744) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 7379562420672666271798) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 138005084799032) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832446984199) (lf 11274838056) (lf 9076861025044543668262) (lf 47832446984199)) (node (lf 94905178124558540946620442) (lf 138548935098396) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 85221278416904) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 1108015261108060268) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 8707908114877520871436) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 954868679756505152) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528711) (lf 139650057355316) (lf 4899528711) (lf 4899528711)) (node (lf 7047258149) (lf 891797948303196180) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261177481) (lf 3211625) (lf 882787994900365334) (lf 110512261177481)) (node (lf 1925291) (lf 109960827043856) (lf 1925291) (lf 1925291)) (node (lf 130306155323589) (lf 9298167911833444024360) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 137999715598372) (lf 15906726093) (lf 15906726093))) (node (node (lf 79724123619464) (lf 10939990040) (lf 140750776483872) (lf 79724123619464)) (node (lf 846776247694688404) (lf 6641584554839210524696) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 52232641372183) (lf 9371846814931498893376) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577880247) (lf 1098986071620747332) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143619768341) (lf 13423370312) (lf 1108015258624950328) (lf 18143619768341)) (node (lf 9224227824150015983770) (lf 7527082315773431414812) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 1107970729612066824) (lf 8389369933) (lf 8389369933)) (node (lf 17249050817) (lf 666607515399782408) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 1071971070053826574) (lf 10000375941)) (node (lf 100616656707719) (lf 963882481382768716) (lf 100616656707719) (lf 100616656707719)) (node (lf 1477237857281687620) (lf 112163608428616) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15369543845) (lf 137998776074262) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3309943) (lf 936856484699471894) (lf 1155085)) (node (lf 3154468903) (lf 7084360451406527102992) (lf 3154468903) (lf 3154468903)) (node (lf 1504262754990112838) (lf 9298122879135705120814) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 1144045712696983726) (lf 91269867438118) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15944596496403) (lf 954870333587488792) (lf 140753863868448) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 9371756720948718764056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150857) (lf 9298113888429124780108) (lf 14430150857) (lf 14430150857)) (node (lf 2023657) (lf 1130537660177088582) (lf 2023657) (lf 2023657))) (node (node (lf 10268876937) (lf 17046683683) (lf 1153049061109858372) (lf 10268876937)) (node (lf 2072765) (lf 8265006121918684200988) (lf 2072765) (lf 2072765)) (node (lf 794719) (lf 1130512367516958732) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 882780298318970888) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 81367618813972) (lf 4765048839)) (node (lf 57727112241189) (lf 1008923977362178134) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 139652339056726) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 140754333909014) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758505101) (lf 3473791) (lf 90163711868960) (lf 13758505101)) (node (lf 4362461225) (lf 7527172381168909221904) (lf 4362461225) (lf 4362461225)) (node (lf 16309199059) (lf 9371810779537410097204) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 1107976778201088038) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 819740898585133084) (lf 1098992669294493732) (lf 99516339658901)) (node (lf 35737953542185) (lf 9371864807339775852568) (lf 35737953542185) (lf 35737953542185)) (node (lf 1646745) (lf 138004682096667) (lf 1646745) (lf 1646745)) (node (lf 14020088513050675347548) (lf 17181925584) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 846763051944411276) (lf 1144021519011135528) (lf 1153051260267364422) (lf 846763051944411276)) (node (lf 4362575929) (lf 9298167905236374257692) (lf 4362575929) (lf 4362575929)) (node (lf 17248821471) (lf 85221680873486) (lf 17248821471) (lf 17248821471)) (node (lf 3277079) (lf 1044909887320424456) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 7231790286609372577804) (lf 1204357)) (node (lf 1351843) (lf 1008913530995081268) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 117659421818926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1130538755930636302) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869320014209028) (lf 3375457) (lf 8707754996888236507156) (lf 79791760605869320014209028)) (node (lf 128104447385737) (lf 6715317483540607893520) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 9371765736944066543656) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 130852286480416) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973581) (lf 954842291477438480) (lf 17180327968) (lf 1140973581)) (node (lf 33538930286613) (lf 92369177608216) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916693) (lf 7896107283534492270646) (lf 14295916693) (lf 14295916693)) (node (lf 69826975260759) (lf 891820483057057819) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615582834835) (lf 13087653934) (lf 1107993268392067128) (lf 100615582834835)) (node (lf 1548443) (lf 6715371533333206204444) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 891797947497889800) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 1099009161364930670) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 747675606019473422) (lf 2483101701)) (node (lf 15369281669) (lf 1008911880586788928) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821732469624815622) (lf 116560447045686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1044920335634071572) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 1062931982679539734) (lf 7379454313395251101828)) (node (lf 15906201765) (lf 123154966773776) (lf 15906201765) (lf 15906201765)) (node (lf 121509793800333) (lf 7084369475098456277038) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 1130512369127571492) (lf 16980484301) (lf 16980484301))) (node (node (lf 114358941237384) (lf 878294296514854936) (lf 134154378182688) (lf 114358941237384)) (node (lf 9002857884217955877012) (lf 7822176175558769311768) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 9371864829330008408128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 140750642962500) (lf 16577781975) (lf 16577781975))) (node (node (lf 31338296188951) (lf 13691805772) (lf 8560181070686570725444) (lf 31338296188951)) (node (lf 8389140541) (lf 9371756723147742019612) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 698136016963354636) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 8559955857719852957704) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 9076861011850404134926) (lf 13221666949)) (node (lf 127005875364007) (lf 1008918479804039244) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 138551887888456) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 1130512368188047382) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 1153030366324899862) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 9297969740255699828752) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085556937) (lf 7084369478396991160372) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983726) (lf 891803996086911014) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29139004497941) (lf 1134996726496591896) (lf 8560036937906308562980) (lf 29139004497941)) (node (lf 855784546461073558) (lf 9297978751853001097240) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843415) (lf 9371954912317672259668) (lf 1843415) (lf 1843415)) (node (lf 2105577) (lf 140754334302278) (lf 2105577) (lf 2105577))) (node (node (lf 1286299) (lf 783718705078321192) (lf 1153052359644790852) (lf 1286299)) (node (lf 4362592303) (lf 9371846795140289593372) (lf 4362592303) (lf 4362592303)) (node (lf 1040479) (lf 1130531059214909452) (lf 1040479) (lf 1040479)) (node (lf 3227913) (lf 1062924286098145288) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 1044916484389994516) (lf 13355786375)) (node (lf 31338833174537) (lf 1144037459110920259) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638077641) (lf 6641611585233067819048) (lf 15638077641) (lf 15638077641)) (node (lf 16577781927) (lf 91269867290656) (lf 16577781927) (lf 16577781927))) (node (node (lf 7526974222789667537028) (lf 123158389325859) (lf 1044925280483049504) (lf 7526974222789667537028)) (node (lf 385041) (lf 7822338300747308433424) (lf 385041) (lf 385041)) (node (lf 16309182611) (lf 9371846808334429126708) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 107762541953080) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626117) (lf 900809546141335580) (lf 8781713118765142343716) (lf 99516339626117)) (node (lf 11511056563710617616424) (lf 9371909843336049639448) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 761931) (lf 698134917183275016) (lf 761931) (lf 761931)) (node (lf 114852565098911132447113276) (lf 1130534363923857512) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414155484147122316) (lf 900815593925050414) (lf 1099005866386817128) (lf 8117414155484147122316)) (node (lf 140750441922748) (lf 98967321215016) (lf 140750441922748) (lf 140750441922748)) (node (lf 141302345474257) (lf 1130494775464869902) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424537) (lf 1153029265873731592) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 114358604791820) (lf 1204359)) (node (lf 1351717) (lf 900827140072210486) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 100067638165556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 81366008160276) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325703) (lf 3490145) (lf 1107999867475509268) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 7822122127965194256400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124504285601153036) (lf 8265006128515753967656) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15772246187) (lf 135250333057056) (lf 15772246187) (lf 15772246187))) (node (node (lf 18143082815497) (lf 1008885487811190800) (lf 1062957271447273504) (lf 18143082815497)) (node (lf 64324987297813) (lf 105563317338136) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295802005) (lf 8265096208204882935862) (lf 14295802005) (lf 14295802005)) (node (lf 65427854778423) (lf 114362363895876) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 118209782145171) (lf 13087703092) (lf 140750776483896) (lf 118209782145171)) (node (lf 1564827) (lf 8264898035527627112476) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 1044920334828765192) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 140753461534830) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 1044913185855111182) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 1144019866924638272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 139650191573046) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443580645) (lf 1130534358286712852) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3195253) (lf 936838892513165334) (lf 1138699)) (node (lf 15906349197) (lf 7379454313390888255504) (lf 15906349197) (lf 15906349197)) (node (lf 8707800064226900869260) (lf 9371765740242601426990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1040495) (lf 138002669273124) (lf 1040495) (lf 1040495))) (node (node (lf 3422740499) (lf 864780748853870616) (lf 1071984262045827104) (lf 3422740499)) (node (lf 65425170178103) (lf 7084333434206809341976) (lf 65425170178103) (lf 65425170178103)) (node (lf 14967038151) (lf 8265105220901695832128) (lf 14967038151) (lf 14967038151)) (node (lf 140204310323383) (lf 138002669551686) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31337759285257) (lf 14362001475) (lf 1153030369411907652) (lf 31337759285257)) (node (lf 12953559221) (lf 7896026204447548293148) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 1130485979237498892) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 675614713043927048) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 675621311724306452) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 963886881576763476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027399367) (lf 123158993305676) (lf 14027399367) (lf 14027399367)) (node (lf 7449927719) (lf 1130531059885998102) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 3441021) (lf 1107999867609726998) (lf 112709673787531)) (node (lf 131403384938639) (lf 7822239221555506102288) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329734856) (lf 7896026217641687826484) (lf 123159329734856) (lf 123159329734856)) (node (lf 893033) (lf 1044926383417786406) (lf 893033) (lf 893033))) (node (node (lf 46732801187861) (lf 10940022812) (lf 140748494667812) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 7896071238244798824472) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1761433) (lf 9372081019704308629600) (lf 1761433) (lf 1761433)) (node (lf 1040507) (lf 138004548681836) (lf 1040507) (lf 1040507))) (node (node (lf 18143888187405) (lf 900812295390167080) (lf 1098992671576195142) (lf 18143888187405)) (node (lf 8523341871) (lf 9298077833243826683932) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1107970729880502284) (lf 1843297) (lf 1843297)) (node (lf 3522827) (lf 6125057697579801018376) (lf 3522827) (lf 3522827)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 1107966880112705556) (lf 11208417415)) (node (lf 2751766537) (lf 6198790635077291409424) (lf 2751766537) (lf 2751766537)) (node (lf 8560226109437932765320) (lf 8264925063722461151272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274569) (lf 107756703186971) (lf 7047274569) (lf 7047274569))) (node (node (lf 9961448974183116652550) (lf 10939924496) (lf 882796790993436704) (lf 9961448974183116652550)) (node (lf 532497) (lf 9371900831738748370960) (lf 532497) (lf 532497)) (node (lf 46734814781461) (lf 7896161325630509187124) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662549) (lf 13959913528) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822122132367603810436) (lf 954870333855924252) (lf 7305793449980110340134) (lf 7822122132367603810436)) (node (lf 11511056563710483300376) (lf 98966515908636) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 104576584825608356753915930) (lf 1130484879457419272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345131196) (lf 1130538761970434152) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342732817) (lf 1135002774548742190) (lf 1108015264664830060) (lf 35736342732817)) (node (lf 17181450428) (lf 112161460944936) (lf 17181450428) (lf 17181450428)) (node (lf 942181) (lf 1130511268139532302) (lf 942181) (lf 942181)) (node (lf 3473693) (lf 1062963870396416008) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 936838891842076684) (lf 1335435)) (node (lf 12148088997) (lf 918839888039215168) (lf 12148088997) (lf 12148088997)) (node (lf 8412670172895966150788) (lf 116560312827956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1130494775867523092) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499205) (lf 3195235) (lf 1153049057888632852) (lf 110510650499205)) (node (lf 3154468875) (lf 95667175669776) (lf 3154468875) (lf 3154468875)) (node (lf 130305886871749) (lf 9371846801737359360040) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501029) (lf 17181925408) (lf 8389501029) (lf 8389501029))) (node (node (lf 79724190736521) (lf 1143993478645571600) (lf 1044943972181000224) (lf 79724190736521)) (node (lf 99517816152213) (lf 117657945423896) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 9298167919530025418806) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 1062957274601717828) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026202252887867526) (lf 12886237248) (lf 17181573176) (lf 7896026202252887867526)) (node (lf 2056371) (lf 8264925057125391384604) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 1071941932593037320) (lf 6510321693) (lf 6510321693)) (node (lf 17249067233) (lf 140754334695542) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 936838891976294414) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1135017068199903304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 117660629778496) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 85222217744406) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3162487) (lf 1044917583901818902) (lf 13624254603)) (node (lf 129754989936780) (lf 7527055287578597376016) (lf 129754989936780) (lf 129754989936780)) (node (lf 5033746447) (lf 8265006131814288850990) (lf 5033746447) (lf 5033746447)) (node (lf 8523735087) (lf 1071946881670430756) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 918823944382414872) (lf 1108015258624950304) (lf 12013723795)) (node (lf 30239992635415) (lf 7084360455804573614104) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650839) (lf 9371954901322555981888) (lf 16577650839) (lf 16577650839)) (node (lf 16577896681) (lf 1130533262130511942) (lf 16577896681) (lf 16577896681))) (node (node (lf 10330428900450345582600) (lf 15033983072) (lf 1098992671441977412) (lf 10330428900450345582600)) (node (lf 1548469) (lf 7379562406379015110684) (lf 1548469) (lf 1548469)) (node (lf 16980353181) (lf 747682759690207244) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 1153003977105915912) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 8707538824106122330132) (lf 2617368583)) (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 138552693194836) (lf 13490512009) (lf 13490512009)) (node (lf 16040927463) (lf 1130537656955863062) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720901) (lf 3359103) (lf 1153049058022850582) (lf 86321394720901)) (node (lf 1071952929991475342) (lf 7822284257551779889168) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123159329702032) (lf 7822284277342989189172) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662547) (lf 1071947981182058534) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108257235091) (lf 878294296783290396) (lf 8707755005684329529380) (lf 117108257235091)) (node (lf 31339772813337) (lf 7822320290746845429784) (lf 31339772813337) (lf 31339772813337)) (node (lf 1745049) (lf 16844587035) (lf 1745049) (lf 1745049)) (node (lf 2089211) (lf 138005085552756) (lf 2089211) (lf 2089211))) (node (node (lf 85837127663781805736280084) (lf 954870334661230632) (lf 8781695123058330501190) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 9298113862040845713436) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348640) (lf 698139315632504846) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162383) (lf 747672308692598792) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3473751) (lf 891794094777892884) (lf 1122313)) (node (lf 57727112224777) (lf 7379382255796850196496) (lf 57727112224777) (lf 57727112224777)) (node (lf 614411) (lf 7822230227550390878248) (lf 614411) (lf 614411)) (node (lf 15638257865) (lf 108862053597216) (lf 15638257865) (lf 15638257865))) (node (node (lf 79174434898054) (lf 783715955024183312) (lf 1071947978161569824) (lf 79174434898054)) (node (lf 12148170899) (lf 6641530511643681980440) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879364) (lf 8265105214304626065460) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549845) (lf 129752774836280) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230220957885309060) (lf 1134992876326379548) (lf 1062963872409681958) (lf 7822230220957885309060)) (node (lf 1007677) (lf 112160655638556) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 738675560167014408) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 1130534364192292972) (lf 2089087) (lf 2089087))) (node (node (lf 53328528744465) (lf 864790088797028387) (lf 9076870070726705397868) (lf 53328528744465)) (node (lf 614467) (lf 138549740404776) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 138002669092878) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244321) (lf 8707908112678497615880) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p37909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4be6202845525f14dee03d928e8dbb1b74321861c90a70fec032843f0a524dc4429818aa6f306bc87653778c86145497d483f880620fa9bac34126b94dce21e84510cfa18948ac48538fce214a9b8c6590a5210ba9b7d34b00b622ac9b6c08b26d722343e95369838a4d9e03580b086af19b4037843886ab0d541c98356a5c70824971535d84164d723f0c20b059208ec07b881111861f829b2c53d08714d8e007800b03314d86005819aa6bf082c137823b2616022a9aec65300c608f29adc40508654d66105813503560ce411e93578316204c3f3c8af0fcd4d5603a843686631cac396819c865b0cc41c5832ca4d701ec93553538a7610ca0d0c57f0af20f843c9419d8342005c0ce5351a28e43cc18b9078a69f3e8c7e883171f814d3609c8174a697194433e5349924e07f44cf5347962e2c4c1ad8b14a68b0f7c1a753438c36009a9a0c1390335411e07a86bb208d402e08a811b20154cfe05e80fca66b058c99a533d84220976337825ca6730f6c94043f787ee4ce299dc8eb106b0e1c4208834868f0d1c47288259196209299ccb21266f07c45c253358b72481a999d333266a080c58b533596424cce0ff81fd188107b60e781eca6634cc40fe81f715f54cc658b81f116f54cbe05e80eea65b074c0e780ee89cf139c372532b919e22da994c0bd01fd4c9e3c486c4a64b084c1528026a6470cec11e532187b60fb298fc0190c394c761fe8067085d4c6e40388b9915e22e298cc2fd074d4c5e0e292d0a62b0e3c1d082b8a627013c0bb5311842219ac30e530f841606b41a08087261b08f4985c6cb0f954c260a0853509e14c1e044880390064c1646787cc9037230c40d53038d962292980c089109e23343e552ff9e0e0c4471c52fd89fe235c439c8cb10e54bee201846b25f3011420e52f78c3a1d843718594a5eb22442ee52f38b3a1d9a978c3fb081d4bbe466884ea5db0cec6414219841208623b4c7550ed1415e0d981ad0372415a975c2db0d911d9e3aa8766a5d33a1c71781b3034e365c0358e549c27384c6bc81a71ae9384e0d981ad1c254b963b092e4a5cf1f7440252e58dbe1652971c3110c4e00e410d52e186e6209e40688cd104d4b7e80b810f20694b763848778a5b704e40bb52d988f2166c24952d78ebe174c39c87928ef7225c44c883c893317443bd4495892a15bc24c52d58b321762969c75d0b6e1bfc3be477b8ebe1e8c1ee879487ef07fc0fc8afa87eb16ec3bd417f8eba1de43bd86dd0c7a18720bcc179001e05fa05ac3f707120fd2059c0b5001602ca968c06b01654b3e02784188f6b00243da87b2a59b1a5424352c780f24b1a2c1c75f0e461e4c2c186e4a597177c3c292c991be223a3f7c8cb0fdd4b1e20285410cda10ea962c3e30f2d4b0e31c8416a58318ec1458688a537189c10c47b7880a4a6a3d8c53b087117de413882b0f621edc45f88a90e3e17dc33e5299800a000494c52bf860a0e9a95ec2fd06a14aee027817aa5734a8c41452b7803a066a95ac8cd11494ace09c819e8f2f1d7c3cb52b1915e20aa950c40525414abe22b9294a55b100c1078051004d4aa6954867c8f771eec45d52ab9c12381c2ca52a9a546229a953c64700a2106a952c88d10954a8e4678802a54314f422b8434a53f116494ec66325294a6e29e84570871202e09d83a68f7f1efc40540c583a6031294cc6250cfa495c2085297880a10d294ac405086d4a4e33492918ce20b72947c40525111b8619086450dc21c2a946c221004d485600e81a290d74854435528b8d221b12944c671086d4a1e108825ca50b04e40cc5283878a07aa433c86711c2223a940c2a305c107ae2dc81eaa4ff101421d527da4ca177a93dc40524f319c421d5263839e498a93bc2110ce2097293ac3bb07e51f7646187dca4c3073c930527391c2219a424c15910921f8e45787e2a4e316bc25a526f8eba1dea936c8cf108949ae338825aa4d3223c43cc8e110f1499e3f988908f871f0c435526591a62242440c89911011f063e0887ca4a3073c92852638b7a49861dd81eca4bf212c4468808a4bb16ec25d525b877248da3fcc5bd0ff1496641088cb0fe949462df92508f231d7c3c85257908a233c453525583a603fa929c2f705da2af2928c3c903d9493e41088cb11ad493633386c4a4970a8c16e524985461ab411182baa48f183430986c4a48b180430186c4a4871f1446d5241818e1a6c91b523f91be234291ec7570b9e1adc3c0523b87720fb291cc213042a0e9a91bc2a3057d48d640688cd108548ce3ae83c70d5e1df290bc755242d48c690f83eaa45f20ec3f9c8d50fe548b610f83bf0571207e46a881ea457101c2048594a453138c281522789c614ba912c2fd24470a8c1df83a6a44307342d581dea43f234c41d521d8782059c903521ba43607cc0fe8a92a43729fc0fb8b04a43307b40f483c102f5485e2d5876a907f190c20e46cd90021b2e466880c820b1b2c30586cc8207040c00a81048f8f1f1c41f489d8f6222742ff52159166239a469c8d511a5237e47088dea427031c15f47c991be239c3e487c311a221ac3b6856f099548461db83eca41f0f04194520d877e0aea905c8df11c220e23fcc1cf01da0f140f647c58f8a1fe2904c5c70bbd07ae0e7816903d5481e0e781ea8bc707342cf83ad03f6077a2f0c481096515ae2f1856b0bc1) (ReplayFast.packedGroup 6 0x22a446788cd115e227c42287b3109e20ac2078411085e168423c84f70a4a15dc445889910664e441ba8377066a0cdc388830f029a0e1c1068009054217fa3eac25f0fa9214e219937708d64f0a12ed15120f6457421988ad229a01b412e8852915b458413888ac90a741ec09a91510866458414188ad229a3244596846b22b2214c38e4c91a2a2458414190ed07d24df48b4856719214df6328833d0a5217dc1ba4c91a2c2454414190ed07d232443a280b484bb4574219937d21da097481f81151632029c53a425d886641ec8a8825f115a4534108813522c24e34235825ca71b454487683e927862d443a580b4915b45849c09387115a45a23eac03b22c2189432883fd271a19f212ed1590faa214c8b487d304b94e3645388cf108a104427e88ac90a70cf442947d5a2c20ccc12488530fa94df621990ed0152028c8a891610cea0a4c1f48a9326fa43b481f8115154d4df621980a3267e0b5c8b286d522c12a4e876907b1d66407c0eb811b15254d4e3369352a6e72244438c8d510e149ee03d927aa61f0fec2085289841608f293cc20b0ca64ed27edc10b011122b63a091668fab4ffc8b447d385ae4dca38ed40322d110ee105937c88671c7420293fd1fb6458414291510866154c29d853d0aae45a485b81b1067a2ca494493c6886745447ed938d0e3a10149fe8fdb22c20a14219907b005a22b43e9843d0aba11448ac93d30e8245a43ea808b00a610ea3e9c8ad080a1f4c03c8438915b50148b047d3805a45442029161050a42dc02b87d3088a4564456940a8fa710148b0828501161f4c44688150daa50348b28669087110ce38e840527fa3f6c8b08285261e10cc9ea805300b249e48a653d588a245640189161087a0a1404587d522d745a43a2916a886710148b08b2d088a456428b804f083a1804219530f8e3a10149fe8fdb22c20a142af8567038642dc8768057023a4c3c9ea8029006201d48ac84390c021072987c40522c20a1408e80870fa6223440a940d0872192c336867122d24c3c8a6540da2c201ec03a914d275240faa05c439280b19a49b9c6d522c922b68b0807b270a45349c391668fab1f5441b88ad26e521f643e88cb110d4dce8b0828526e54ea6329938aa74f01d493f471d9fb645748b0844327fa0a148a893a7216e4ea4a05871d0aa65012a05d16108860a1401681b726de188c8b3874b22d51c767ed9151271a1c72597c11901111c7683d8fdb27fa45748a893a7216e4ea402d916108860a1433a8b2d16621c742b08477165e172c599840b09c650262cc94018a0221c446a88910bb14ea68b08fdb22ba110c32893fd050a06942b3940103861f5483d90ed106e00b408e88ad26de2adc9bf861f0c4a04c48b184af22b14e9e02d916108860ff414281b1274e4dc48b4874122ce188c9a588ab111a1f4c9d454078c464d2aa02d38d1659500e33793fea80306948b08443050a4ea29ffd1610dae1b548b1916b22ca4c9e3489326a7fb458433a829aa7f7495c9a55373a2c2193c9b953f98ee21ac2944c07b25114e9e8b08443050a213c46687cb27511c768b0844307fa13cc28b93a722b200c4208871d01154fde9858086a7eb205c2ff883711454fce21e9294a6cb01e49b2450f8a1e16529f8c07526514fbe20280790a8210e29acc06326b1209e4138374886f101403d8436a7db197c34453eb87d20dd29f4c0450c724bec2af80b0a7cf18bc27e86f2a7cb09bc19d92e1011d1f7e46687dea6af016c0d4813526ad4f8e00e8106a6af0d042949357272d4f860e3804101611c8631c8720a7bf205c379883711794eae03393aaa7bb17442f94007800e0622390c5170e4120be470882f070d4f6e9d392fb22b14e2e105826b2715215e1fe87d50fa620dc4468857102a10bc0c19396a7534ea404653d9a74e4e529ebc6130d914f560978a9ca7a741ec8a89167065a0c549e8c4fd18fd4f3e19c9396a79b071c02080aca7971a1c05653c9880a198c2308436a4d7084493553c78e660d529e2c3b905714f0e83d915122ce0cb418a8b40a783100c20e53bfa0f64ef60da90eca7574e5c0478333275645a29ddc5b903d14ee630186c895272a4c56d83bb03cd4ede8a890ed07d22d441f6921107762c149a681d720f51f9646687e4a76b0ce411e44af8806012c257484b90aa212c38f53a78a2e14649d39158811f082c04753b3826a062a9b2c663080a11749b253b18c1e184401353af858a040295bd2b701fd4e061fe834126e24e5c9c08854a75b101431a804b08a612be258841a894312bc2508594a75714fc0cf47b1880a198422e87b0a753047487653a78c5e459a9d2c6910d8a4e8e391861ca74320dc464484b911a231a12dc21104b51eee3dd884aa73f233445f532384160164047c65b264502360468001011d4e761fd803108214e6e34886c8a71f09043645305a7220dd2390c403271d1c7698288448bf31c842fc871ca733082c32d834104794e4e331840508ba10da8b0d39322c14e3e027938ea72f082c32e823ca72b13cc28b841122b14e4e3a7916aa7230fa4876538f88d21072986c20b03620ce4986808ca71b06e4876538b859208ea9c4c8ab0cf94e1e19c831525c24d729c2c00b0036190c28a841ca707145c0bb5381911a20529bfc6210cf914e6333873b0c261b3a29ac5390a6a16529bec2cb0475)) (q (ReplayFast.packedGroup 6 0x217e46a885e90632384418482391c2208a443c8af11891ffe46187fe8fb7233c3ed4009919a00222ffc8a30bfd221645085fe8aef221c2bb4883911215da418c8830aed1f5e44585768f5f22142bb438790620e1a05dc7d7017500263d780088f731ee400447bd8f7a002280fc1cf27753ade334935a9d67019c9cb4eb1880a4d52273c76109cd324620493089663101c96643f58eba0fd2549c27d25c522fe20192ce915b0f6c91d489f80f24a82429c40325851ede03c87b6908b1994960414383a2050a372c7610dc91e3e3af878e8f271d7c3c947958ebe1e5212cc21104b1095e1088256890f101c24341e7839e079a0f4c1cf03d107be0e781ee8463083c11842558422095220cc4030831107e201841e8d331d8c34c47798eba1de23bbc75d0eed1dd63ae87748873101421c4309842a0c22278c40909e11df63ae877c90670ed490b441b8806106a20bc403082d20ae33693ee8fa70f8496b45f780f649da29ac403254d109e2dd9232832f12a420d400387360e541a84001a2c2000414191508003065c2a9883322ba000c21990ed000222b444f806b084e45440da934120f5109e2158b30832f0004456883322ba000c030903f0866227c0358eb322c24b44058811f008a0104876901f22b241ec0eb843f17262cb49dd81e719320f040a98c7c800300042a98196881f09040814197886620cc8ae8003115a018481f889f00d6109c04e811f081e065c942901f21da4544456889f1d6641ec0da81d7276e2c141c481e6832f10cc419915d0006019c8a68427013a103c8a88061207e43b41f4811f203e000428f889f115a4584328806b1d663adc199834d0696065c1209169276e041c2fb81b501820dbc83d85350616144c0bd440f90664574001843321da22b4033914d0422227c0359161087e456420784030a2e106497d863f10a5109e219883322ba4544456889f00d645840568045008200fc8ac843f21da0fa45494001915a227c0ce883322ba000c030903f08661f4c08f901f013a029c033914d22a2227c45690ed07d200041fe916106660d2c6488427276e4d2c0da88a7115241ec46788af02722114415939522c5109e419915d084e000a3e9c83322ba000c033914d0866227c4568061207e43b48b0865100d622fc056843d192211ac9a5915911524a6445784f310563ac40cf801d0fa60402758c83322ba000c033914d086645441f4889f115a018481f806b066609041b7837502020c2c0da801d02f641ea45fc00d001e0404120819e881f41ec456883322a206d420748ad8866071444f42c38dfe1eb211ec06b26810836329820b041a08f215ec2bd071a0b0a44fc8bf0866227c03690b700ca22b48ae48bf8866227c0368003115b19c422f9294913f42dc44f914c8d1715dc1c3868b1115227e0318003106710cc8b086d51066459221ac4050a3e10d2427c115153920ce22f880d80de1fae33492948fab01bc947435788be101429d83568e3b1a4435844af8ca2203495a934a883b18fc257414d87be4892001c14d22ba45848a88003087a10fc8ac93bf086601142019151034a145c20e84190c1218fc456916a8007000c8a8814d22ba1f549df4003829a45848ae8433229a08440368003087a10fc8ac9151277e10cc0d28045015a100c28b841d083218fc429916a8d1722644194003a29a3ac48a8907b0fd610cc036814d034a45848ae865107fa0a0c9a588a5119a213c217851f00061c748b44003a2c2457432883fd0fd60a0c9a588a5119a213c217851f115222bc41588bf114e233c422889f029a06949b890b7086601b409c819f0666458414187eb008243b41f4836f061605ec28c93d922ce000c36d85ff0e361a2c35e877f22ca49e633586c48e3b1c748b5d379216d1c7609c871ca2c70dbc75ac30b02f53ac60a693bd22a1324621991610c4618948b3937722b1205e41b8816916f09c493c480d84160ff4406884f047a10bc199887d8a3e067a38ec34d033d05360a6915d22c21c7421f91590a2e10cc97d863f10f922b6020806b10a602b243ed1630dae4582429c13925b6009c07285bd1053120c25c471d8e3a45348a887d58fd610cc0e391610ca209c433e88a5119a203493c90b700d604e49d5471da2a21f5485b87eb22c219441fe82830cfa2294466884f26e21c723eac43300da1fac8b0865105061f5433e47eb8866458430f862527b51f568b08283027210cc0e3865107fa229445488cd115e213c415842f0a3e067c199930488231b6c294834108211ece022846b26d11c462e992c489f71724965414da2a241ec8b0915d0ca210cc0a6843f22b24ddc8b3840f038a42dc09a84fb22d51496138938689f71b6c19e85290823062c38f93a10fd5103e83d9151086645848ae843f22b24ddc8b38315065a19d4207914d04e20a4c593440fa2d610cc21e916122ba10fc8ac804500da02c412f915126ee459c31186db21da0fa41bb8829119e1b5c45b91630de618fc27992fa866f00ec1fe88a7114a233c4668845109e103c208842f09f613dc2e58479066b15dc43e852e84bb09c4047820da60619f20a6d07b0866097485b81c510a645648a8915d029a0832150c00d02010836876885322b245448b0828307d22cb4595855d016a1d2c9e9414d80764584312865107fa3ad4758825f0faa45a433e88a7114a) (q (ReplayFast.packedGroup 6 0x3e147c480310c4a02243e687cb097e130c93692ef23ee4bc42178489287e031c90285f1024e1372a28c627279d513e3238051083d50861069005087a1104a108688886f10f4221843723c95136018808aa897165409e84f0a8934dac455820d200a110c9a55447a7123f6e01580551fb5511602893c0a887503c04345378a6e14c42ca415982b2086a8ffd3c323f21b548ff5389a6d64e22a20c44f286550fe3129430a87b145c45f543b8c8e118ca195439823a44faa1bc633043150d631c846528654a8602792a0a867012c0cb5431a61e4bc42d084e3285f125c4318882a85b4fac89f53e585164f9232bc51f24fd10ee32b843a8d330c4c34c542b80f24a72a14c63325e1506e331941a8d3318c410d448189021a62a13c2fd06a51f8e3318eb086e74ae41b941598fc60562a12c20d200a508e0dc913e990708cc8d390e106aa0ce464154218c72472aa0fc089261608eaa0ec20d200a0a048d3541b88b23ac2a0bc20d281e4012a09c67104b15046088913ea81f06b489f540380da02c2106c20d234d4fa615080aca75701a408f80bd27554f3e01a8218841b08349e453bf8e9a480a3eac03b0622086a257c06306724a22106c20d23ca01bc22f93ce88f714f494d420d88f6461c10691cb08d647dc25792050be2137a257c65304d204240918125209e40ac19bc0b90fc1083623d918700ce194c1348f851f12189421f934b041a0ce48708337038a01ac2578139214111eea0893c323f20a0ca018f851f12503c14491710412189c9df83130622480c85093770082071c28c91cb02f600f4099813921c21f541fd8651087e01949a588a7114a49b43da92ef25e24c3c23d842f0b42138c2e585030aef21cc2bb53bfa78647e4a07828922e2189c9df941321414efea07828922e24f0c8fc8283277e01b4549880725624fa4a0b80aca81f4f0c8fc8283280601b49f090a1283631f49df940f01621804338855f25f6479421f91caa8370c54188920322e2010ca0cc6450461503e036825b04b20f7c9e191f90506500c9df936906a644fc1c583e907da31ea9dfc0450086472c9df9170a807500ca07874d23f1503ea01937723960c2c03682830c4a4efc8b880430512503c8f2843f269622a495893e9282202c29f4c1a527d20dda9dfc62500da4ffc9df9418a8070c2c901940322e20cb43189412a8334a3c8f2541380da45c413a9413051a47e49df93cd282f47dca0ac12505794ffe01e843f27fe086a9dfc43d08be11ac8f291cb269600f49df88a6a82750449f05403a4060c2c0368f8b1f0e010c144940323f20a0c311940f23ca1944a0880b1034a157c89f83e906ee4ac4454867d087e472c32392faa82311c48fb540f8512010c036845f0ce249ac9b4825905fa0f7c1a9540d8c024a52a05c3bf246d06460c88142a80b09b41648c74a8070a3c021806d27c94ffe95188a72695001e02e87df0fca001c07b53fd909a1efc10d53ef86222a4c95c83768fab1f548f253cf8daa4f3a9f4c3e9227d4f96332863b27b7096c12c814d04614f663238230a7ab0ee41f693d3872a0afa9e7c7eb23fd4f268fc93c38e9e48129dfd2a304354ef603793c88fc71f8c40353bb86aa0ce464453b782ce4ed61e093af8b7a481a75ac03d261e086c2798eb4897b194c139823a896f12dc2be84bca61b1b2c9d58eb3003a4c329d5c65d00ce1b2c9d7823aa7530b5c9d0c66b250d144e16b907a8a1f144c2874189826a06ac0c453978dea18729cac3d907dd4e462ee87af11214aee09c92baa71b0bf4193537d838e4df29c5c51b083d4e1e30586b0a703197c9cd537d89e605da345c1d903b61a2a9bcc7f30bc54dc603188b6a6df0f6c1f8535f8c4a19f29aac8a526954cde34886dca61b0ccc0cf53098c4619f2982c62f261d4c0e625818318554b8e0c1842ea5bb145c9e052d7859208ea968c20118994b3e022863908354b362c285f2a5970cf458a52c58776481a961c74f016942de85b915304da452a960c5bd03d117d62fa92f0a56b157c9e052a7826a00cc05c87b4a543146c41f529b80de4a5a94cc06f11a949de14686650d1148ce24180c4a44b3ab47578594a433003c8b552178c6a1a228b5c06b033545a602f82c90ca608ea8b3c63f0835459634287470e9a1b9430e516387be0d428b0c1330f69457632f86890f3e49128acc0d3004d45463d580b4a29b01ac0e280aca1db16cc0f450b7850609a48a7507b8cd6096281fc62526952386338843891ab198c21c48cf8b3e17723e4c7550f911f8602f87e0919b01649af48cb88864dba462c26f2619230e0e7921884bb194c12e48b388d24fa2457c05927c9065e2018196914701549d448a180b24e2a36ec4030db922660339380912f0ff49b8488d80ce4f3a445c209253522260ff933690831d7496e41df839a077a3b7c7550edd0876104821c8437082410d41e1839a07820f1c1cd03c507760e681dc88270fec209423f841608fa11bc20b046d10be1fe842e8477082c11d4239841608e23c3c7570f0d1e0e3ab87828f031d5c3c0476b8eaa1daa3b6c7550ed91e163ab87848177210405d47fb90821fea3ebc8990fad219644c8896906f226443247bd906e1ef2416c83710591ee644687b890ab223442a47e9911a1fa2431c8b310c5216e459885a9043232c41047af91aa1eba1c3c8d5070d) (ReplayFast.packedGroup 6 0x57e466917123f2149ca0e818d23fe08347c58f872612480c192851b289e0a7c14c807302bd0a7e0768178840b413c8fb415f817a100c10780270276057ca2782b1055a039c1d382d9020102de106900523f2110ca0e94390f9e206c05b91a7227e04741f482f8817701cc9d440b7841a40148fc8443287248143e892b1283a06348ff913f016e461c03993a906664faa05bd1f90ca20834802844328721f2c977842f016e148c36592050b961f3c3ff83fd283a063407891ff0d663e147c4820b1d660f4c19f8185001211fc14f80bb0d16081205dc47f017621b426540b7831a47e4328820d200a110ca1c87cb25de10bc28f90e1283a1b2c05b91871d660ccc25e82c527c701c49f181a2840b0834802811d05da081205bc18d041a40148fc844328721f343ed91ff05ae5124850820d200a0634038913f023a02dc81580bd020d02de0eb8107016e033aa24c8cd22e25074106900523f2110c328936b11564c249018645031a01c4107804d064a04e4a2486252396100ca2e851b264a0afc1e2817ca8735074106900528720222466c527031a083410b88cd00e60a52466c20d200a47e464191e50886016ca0e88cd205651960178119260e5142466c20d042e149c0c691ff017a0a5416b88cca8c70b5c0835425831a01d48ff866924fe083480281b10a7a43829dfc1190119320e0c691ff00ea320a466c101024247da293d1ff031a149c95a845723ed149e9df820d200a149c8b8802f283a2334a08c80104312336466810923ca47fc0c68513230e1974106900500b25074a0848cda77e47fc0c68513230e233410690050a4e45c40178059283a508e04494218f9a4a8c10c5417a6d622ac9a554118d9608ec1628102a77f149c8b8862723f218c49df540f8ba21e4a466c18d23fe0834802843d256a479422188cd23f14ad603a87ea919b47fc32f94208a4f47fc10690050a4e233421e87eb23ca110c8fc865f242b18ec34448cd8a4e47fc46691e5190719a43f5855324fd23361069005281e428401691ff031a144c8c3865d0a4e469c0db88cd058a4f8c8ff818d0a26461c32e820d200a0164a0790a1005a50748d381b701161f2c977842f0a3e1b2c75983330f9a49b4641921523f2149c0cf92b523964c149df52b58c76014495a530589fa4c1295ac4692569503e8ff8527041a40140c68513230e0164a0e91a7190604e4a0887cb284a503c0455411827247fc0c68513230e1974106900500b2507436592ef1d6610bc199851f0345485690291ff031a144c8c3865d0a4e08348028059283a469c6419411214200b404588cd0f960b1436592ef1d6610bc199851f242a041c0c654118a4e50740c6820d200a514c09c92030c46232ca07c0310056472c81580bd2559481610690052846469a293c20d200a063403890e1281e149c8fb48c58062232a293c20d200a063403a91e5118a47e422191ff0a26461c32e83fd00e2438402c941d01e21acc7c28f89209e20547599205011a1f343e592ef085e149c2918185255e472c2318bf4a55f49b402c820b006218943da930f25e211fc441c5a109961f0c4415205a3fe0634289918700ea479432e820d200a0164a0e88c523f2110c827881504760b140848102a09f5074106900526d6022c018802b239650ec8154c83a3fe0634289918721c208348028059283a469c641888d036220549b5808b0062472c23191f6918b47fc0c68513230e01d48f2807121c2002ca0e863b04620c2ca0b91a7111a0ce4970451380e6144a0c6d469031922de329867c831b50441069005209e015490291cb0062518c04487cb0d964abc8c3818d06660d549448eb328cd0636a3291a728220834802904f00aa48148e5803128c602243e587e50d964abc8c390e1111a0ce446288b723ca192c8fc818d234e4abc8c390e10672083480281b116295196a3291a728220834802904f00aa48148e5803128c602243e587e50d964abc8c3946f21c2223419c88c5116e479432591f9031b06940c6845d0a3e4d6aa32d465027250441069005209e015490291cb0062518c04487cb25de4abc8c38199033a01e428f91e50cba10baa37c1c328c9510e19c8aa2a823413c1069005282247fc1069005240a472c22291f90cbe11048f2843d26b6147c9b290e1255e461c827805528861f2c3f2913f035a063419c91a6a8db02e407b5443a40a472c10690050882479422291f926ca4384018904f00aa510aa35c7cb0d96228aa34d2af230e0834802826f234d4f5e30693d6a8cf194c8f2936523f151968fb90a1041a40148d381b7255e461c137802d209e015408982c928ca021c8fc87cb0d964b5c11b865d0672479487084592855518ea31904ea88b191ca225465a55e461c106900504e600b4827805523fe044c8b4881526d6021c04481a9088643848fb91e50cd21edaa31c20d282240129e4c2770c620c5c043880304353ad63198eb4a55f4abc9e45461801608c2a2fc28b0461517602384030a36009c20f80db02f950b63e892b128594fae9f591a6a8b717c426e545984b2053412d4437a3fe19ac10684372009514e0268645064a08c2957d1ff0cd6514c8f2807b255e47daa2bc87b0a5551560258418a5bb114496e5453a8a6472c902c20d23ee118c90285f109ae137c2548126a8a71944106900508860a14827811300aa)))) (q (q (ReplayFast.packedGroup 6 0x1a44988555b8c7e5552aacc1d10a7a066a9a1c22b057118660e881d30c324d0aaabc63f08c65556253841aaaa70cec50b554d8e9a5532aa8c33b13f94ec60e881d32761546639195190dc9553e34891650d1155363a78778aa970c4419d8c78aa9307441cb839d06a2068aaa3c76f1d15551622b87eaaa87015c0d48086aa8302e408780d0aa7f09d46c3553d9cfe10fc743553b80b6074c08382d71b7e09aca9cc65d2a4120769b5881caa6f17c426b55358e9e3d32a31c1d328c554ce37c832a90334a8c40c553180ae06a49d9551783a6545aa97c1470f7154b63328258aa5714ec1a95529871e0e8415f5527aa4e0b341648edeaa4f164c2c485810b1e37b416592aaaa4b074c083552387420e5c975552183a6041c92a82c50212507aa8fd30b01115476a8e827904da3a82a8eceb904c23b5aa8dc12324a954663a48792aa2f048c07e551580b619443129389011121062db83c3108146e610191b8aa27090414c55118b3a48c43b6550f8ec61a542ca550d8426084416d550b8b3e4792a84d251008e536aa83c5c90eae07342cf87ae8e0f166c98346fb8df61c1c30e55058b8a172469d55038f8621faa80d2670bbd53fe2e48c44a9fb2a948dcc1f916f53fd68dc8ff508824742a7dc5b90f4a1bfca7b54f9848e0d52a7bc3c90ef153d62998594a96b16fca5a54db8b7e536aa70c5bf29c153ce1218290a9e3091c14854ef87c60b8e39585d30f250b7e171839505bd407e0b4901ea99b0f04a6654ed89c620c2a75c24106a953a612094e780060b72a72c5d10f3e538e1f18794a9c3059ca6d54df81ca4942a6ec5b10ba21e6c2f954db8792481aa6cc3c924a212b41fa41e981ca07a2a64c5b12991535e06381e6a9ab1bbc18d54d38f4e0fc2a68c7a3077a51eaa67c07304a952cea5988d68f931adc3e454cd82ce079aa1cc1452871532e1ed9210a9931ea493754c78b4e1db2a62c13d0dc71b8c27853dd8f464f72a61c72d0f2553061dd9394a97f125c2b985d8a97b234446f94bb87aa4a62931c0e524c552e61de94b78f4e4dbaa5ac3c924dd4f8e1e481eaa6770514280530788f2125a968c7a521c11dbe3b783e527c64c1c99d8b1929064b42a59c8730a0552c646f9298a95709349a2548587a21e0a9f1c76f134e159462681fb04062df455387f9078a520c07181e702ce52aa94cc5cf29091dbe61c83b90ede2df49f18c51296231340fc859f0b922a9c9d48c2b07aa22b405a8c090f4e313c35c83b525321e12a58d15118714a6647188d30eda1a6c94c94af81ce4f52a56c4d31f094f8ea3c8c388edf30e41dc87f90ede165c2d985bf189a313c94c93e3278631429f1c5c9249e176444888d30eda0de43c286b9115a3022927c5c918974f8c474488187661bbc3b5476f8ede2c641dc88cd154e07fc626917118a21eaca2e924f18120ee43b78b190d724e542ac854f185631249818c4b0b9a138c38a87870a5f220429754aba94a52a626b8130a8e3087c17f83268edf0ee43b783ed016a0e4c3a594708edf4a0c6248c1b294e313c377876ea94f1e9c05a476f98361fe46239283189216841dc83b30ede236ca538865028a481c2d98c4d07da0f7462885c90bb1529e2d094a68edf4a643b754a791ae21cc28184e30aae312aa52c3c501c6079c0ad81650122028c9929480a90f16c41e385d10f360f8493787930f2a1a94a43549f81c2527aa51c2a307c60b82a50c21f064d527e06a8026a93b087c148549b85fa0caaa4cc5850971525e31f93c0a92b0f1c3d285b10ef1524e3b68f879f0e1242a48c0e70261523e23c8490a91b1bbc8e5548b8d4212428e5c3b323961daaa44c5b3240d520e1e29482a90f199c0bf48778ff621daa42c6b70f09520e2d988cca903038c0f382bf05720594a3e547f857251f63208230a8f70f741f85171877245c2a3cc3dd0f420ee41f8547787ba0ee43ce83f2a8eb0ed42d594738d361db2a38c167065551be10f946728d31dc415d5467843e0ca2a2ec3b926dd51260719250a8731b9c19544cb88f2132aa16c16d0655509603980268d17181434547c98f921e12a0ec069020d4fae46d93e390ca17629e7c0e7057d4f0e1ee87a107e54ea61ec83eca6772c640fe8aa6a60f2df461c81f316314a663508c46a09f1d5c38a82fb209d493e1eb8c08a40b19b49ad520390d6131a8ffc217057147e6063869b057d47de35f8784a3cb053c0ef51cba49e0c6a8d3c78510d6132a8c3c39b057545c61ee87a307e544fe0b99206a1c31c043bc50a18dfe1de2827d33b0f0d14362868594a05716cc96250058e2a1e0a7c5d24527d93e263328256910322044744f87906e236a7c2c4870b29320e46c8863092d233607181ec8fdb1fcc3f6486d85721ffe15386b08d17184c358452787b2484228dc24105b511862d99260886f16cc0f6440f80f24a5a1b9c633279d0c260e0934085b3118494c42ad8d320c4c1b9429f80aa044c043420d836e1f54401808c83cb011c0be81cf03ca165205bd3c3016d081628f93e2831b197411d415fa79e046498340b78a4e50740c691ff041a40148fc80b700b2016c8c391e505ae10dc2fb91a7066650942078109285a023205bc0b71906479209dc13b061102de8fc820d200a194422180b7005200c4016802b23964284815815f23f208348028443119a45c445592050409) (q (ReplayFast.packedGroup 6 0x23f41408ef691fb4fdca94869103461f3c9f98f510cbe1b246c98f3500b636f41d0839711fa0b6ca9c8ed291fb54a434881a30f9e3d4432f86c91b2655c41d0838f05ae04ac15c828b11fa074c0e88211004e364c1458845009a3cbc2b38a76a7ef1f3c9f98f351b260e840e8838f03a61104ab78f169b7b07440e98dbd255a560a9f9c7cf03464e4c7a853bf8dea1de2947c089261610ea797ce2b036e3bda639c05927ee10ea40ed3651c811f3e0d187cf18e637347b68d970056046440e928f27e63b5c13580590876203c40a92a326d6022421e8f271c024efc9d8804f009a3c6c7978eb8a7e710140e881d3042219c4013804f009a3c6c75c827706e620249b593bf1c02115c79353bfa7e63f6a947c3a103a20e3c0e9956f034631cc6cb881d07421f3c1cb84571e4e0b849df8dcd1c023db47178f1b2b1e4a3c76b558f87f602e402a802b041610ec40787b5113e04d472a556d824e2ad29dfc25f04d6504c76b481d834631cc6e683a103a20e3c0e98f39277e0b14ab78f391b2e3c6c2208e872aea3bec0dc83e910394efe0d18c730f9e3db40e984c5020e3802639cf97071e0e8415c95290c6a1f3c1cb93bf05c231cc237956d108a1a24a93866318ea09acac6cedf1d9e562e2628decab131dec9044c738f9e4efc1c783a1057254a421e88452a4e0e5c17081d303a24ab431a839d2ada1a24331866127621d3c1a8822b07de561c1408c7318de0d6c63855879de61104777556d871e0e8415c87cf277e2114a93956d072e0b8410781d103a6088401381271201549616e9524ab0b18d41c785810d12182c3a6874f0ef21ac2ac1c02b0062370a9dfc38f07420ae43e781d307420e5c08382dd08de211240ec119277e207417c558187d23c2a7c7ce79088239fa7a2d45b1e21382e7a28f8f098a382a6e0d57f1b823bcc7778ea500b618cc0af557f84ee0a0475252e7a5ce0342aa9c4d124a95536366823aaa930e3c2c0954c9b7b00bc0158dbca6af1b143cc94c29e5f09dc1b94dab887a11043f58f3890371b2c4508e008f9f54a40d183a1071e0ae47978dab2aa6373408c802b2a8a3ce402d87cf0c964ec4333866b009a3dd476b8e2f04d64d5c0448e550f965524977851f2ac11f3eaa28f39023200ac348957500b602243e7881b0d920b1417c8e8707d23beaabac2811df5554e3a395290d2216241cb95350e9e1e4aa9ac65f0d8936ae0d19529071e0e8415c8f2f2a6a365a3a1c7431b5554d632f8641041e1a441cb839d0b1e11bc3a38689108a369c6c3835122ca554c6c14f2f83a60744956843d0fd63cbc6cb8f978e9e36aa797cf2f088254d479c4f2f9e361d3c79741a3874207441c781d303463e5caba956f2afb10f43f5957b088a110ca28557b9b1e10fc6c5557583460e840e8838f03a64c04ab7d2ad05714c066c984451e2d4a46aa18e2a9f2f0e841c78f9705712e2eaba8b8a9f2f068c9fc81d303a24ab42228f658daa3c8a793c3a1072e074c08392911d61068e0e881d303460a147b29315255a4c0401581191e4e55bc9c4865100b602243e687cb24da4bbcab0957b0daa049c7cb545b898a37d27cbcf230c4a4bc4244945b1f2d55ee2e581cb01e21b546b48f230c4a4c3c978888389c6122c441556f9e4e068c7b283a1072e074c22b956f252a19c416e8107024d54ee02a80570f6e378a9c4c6d51e813c9e7b281d303a24c549568f2728a2068c9808119005654a4142953b2a8a4e24325866b1d9e0164a90808928d637e29c4c6250d221b249938f490c9e4e240158fdb011237e402c82d71d9d54eeaa28f4ca8a355147884f2783463d9498a9301023200ac0e981d1255a0a1402d808926d622aca28934b0c463c9c3a58f2ea8a3068c7b2931526020464142802b2a294c060e981d1255a0a14a94869b1b8600c436a8dd32a8a5144a9d8dc50ca2016c9809560aa7700c4aa294511b8a016c6ad8285039602242e587cd2a7649b46d784bf287d55d69478294a8a3042492a956c9ecb372433a81d103a651449568f6508ee55ce3b78e829ecb164c2c081d303a2514495684b52a5219040d1802b2ae20a1420295770d221ac4ab987cd24da55d478b8f65260a1dc47ae5579aab23922abbc6d51eb151460d19571050a55e4abb800128a21b54404936b2ae63d62abcc28500b651940005577850a19d42c985890b02163c91294650daa016402a8f411d9e37e414d8512aaeb07440e9820f004e0134715557380564efc7ed8089034a016402b95591c82518c6f1557182323722ab7d25508ae0e841cb839d05c255b455e95270ce24a1c47087b72a5555b608981191b5d55ae0989254aac71dbc6be41a383464fe636a8d9e8347068c1418d86834754a46d595631b1635bc6c986910cea074caa28d8f0ca255a46d393f90346041c9cd8d710cd6018444b842f1af2147caa441a38346019c0308d8305ae35c20d1c1d1071e073c1cb8897085e35e428f819b0346070ca898d871aea35f41f68b9187d2075c5c853f9806e1894428885524da4a8c45592f12aca501c2448d7f1b4619049fc55698cce4c9aab3c7930d89559613c9450aac735bc0e881d3255a35fc13c94510daa4a8c6cf88a703a607449568d7f04f2189c9a58d8f1b26113c3f54f939f2619ac3338ee69f273e4c3378edeaac3016c217555f83a2073c0268176aabb) (ReplayFast.packedGroup 6 0x37440e78a8903ae38cc326800b2705550e4278f1f0c9a014c0059542ab4b4f247c0884f1e3e19340058f55012656d4ad25543810e550c0d293831c6556d6a1a81970c8e0a52ad2c64d2792024c0788126a7933d541d0838f2792366ca21d5a5288656ae09282bea88706047c08edb072e0e7477f834f288556964278f1f1eaa553608495b31ba2043474553c981e23e0476d83a1072e56927c0d547109e3c7c32680531eaa01cc03d806d00ee381479e8d9b1cb2110c7b494350c72199439093851ba238cc7c0802b021606a4344828b27923af2956c6cb0475213eaa3884f1b3611040188f3d0c9a01e472c801b001656a476d80751c0a014c77f829f84d60b240d88339053e4c2c11b484f8c9a0e841c7806900da01bc7028edb1e7a10fc7b495a7057e0a3c7aa8e8b024a3bfc134884e8c9b1934a944f7da4aa3812326d5ab1ed23d541d081d1071e074c32681251b363a2c3b784451e3e4ab415d464dab563da47aa95b31e3e193401f8d9b088a551a326d5ab1ed23d54ada8f3d0fd63df432684052b663c7c31281d103a64ec4ad480271d623b6c1078e051d7a017c169803d04ce5532adad5ab1ed256d4aa355b3809656caadacf55088610fc6cd8f1f007e56ce254932cab5f0e841c781cf03a603bc02482baab5754a47aa95ab1b364a7ca1a8f1f2b5e3cf2ad8c1171d1556be2209546ab5756aca9495ad824a00fc05755ab87420e3c14782baab5307440e9821100f6009aa11c633007a508aaa6d54d0431569e1d0838f0575569616d82c904d62fb2ad1c265011156863e582c92b3f1f7c07b45638ac615449ad559da7624a52acdc00b020d5556039810695c3073caaa81cf15c156667ac843b1da5565e2d583b50ed956560d68c72ab1f23f40378df5087e37e204fc1d103a61dbc04f80a5004e073c4bed58f12d2248c100897cab1f267c0f98926ab03563c4d1541380f6504aab7ce0104da37b2aaaca8903f62aba9c1c1d1039e4e0a3e7c2811d8d1d0e1c783a1057e55540d187cf1ae201d40398d8300e20e841cb95811b3e0b7416587432add5606aaa81a30f9e35c408d9580ab274c9c0bf55818d22197c36480711af201cc6c18d8706720e741cb834f01f62a8aaa7c6350032006c1ce858f0cbe553aaaac1a30f9e35c40398d83023655541658d9f058a365c13680711af201d400595810dae366aac0cd8f2b021a4444c86c90cce369aaaacd7100e6365c14c9554ab0355ecaab8d92aadf35e46c18d8f0b120e5c1ce858f1b4e0d642a18529068232caaaac0731b0609b45f680fb153935be1a78269067231c24afc66927352406aab82be8917122c41847cf81e2046c1c78397024e35f41f68d8707d22a9208dc7cf0346047408d81151ade01a46d747cf834636e408781191bce01a46be41a39202068c23895290346240447e87cf07420e3c1cb895f0572088c11086a7041e0a249d886190c3a5554a9481a3120223f43e7838f07420ae411093b10446083c30c895f0d4e1874202828f072e0fb4ab782f7143955bea8d811b26ad555647d812305b64e6ca93898eaa7b159426f54fd807a18ccac9837295c353f4570551b9b86373421f8dc492bf54a40d1895f120223f43e7809d09b5545e3038609004d257ea9481a3120223f43e783a1071e257c77bc28f057137ae75f84c51bd5257e0e981d11dee009c20293b12a52068c48088fd0f9e0e841c7839705720a244af953d1e22546c16e8f232a2e516a4afc3a1072e257c2028f3907420e5c16e8f6d2a2e1314700553d880a0e841cb953d05ba545ca9389f1087e4e22a9ed3b12a370e841cb895faa360b6c9cd48fd8c7e011423395548f9f0e841c7895f071e0e840d187cf11fa074c0e880271312101448081a308e20a0c739876f1ddf3bcc21f8eeea6af54f473c48fd91fa3bde1d0838f12bf083c15c48fd9dee373448081a32a520e841c7951b11fa3a1c4af82b9074207440e7839703a6190402182312762009c17482f312c625b416d852704b5257e0eb8e2f0082071c23880b091fb3bdc6e681a303a2074c74388fd03ae38bc0208989004d23f60d183a103a20e3c0e781d312be23f277bc901034654a41d0838f0c6a11cc34487cf276124060d195290b26160448082112a4a12d4ab7866b1dee3d44146935704b53bde0d18901042207440e99581262a010c013898905063bdaac0c1a32b022402ac9d25f25e14d5e33586910b120e5c31a93570d61564636a8dd2ab030e3c1d08289057155beab78f590daa3d42ab8c73306a555be1d08397120219940d1828d04b20b8410881d103a603fcab7809f014a009cac0957113463a0cac7c1f3125556061c7839707d955c60e7895aaadf240433281a3051a485ca94556bab023a72a9cce0105923b5a750cea1059237aaa92c1d103a6100c0228026a7ef1e643bc53f387420e5ca924dbd87d2268a480c1a303a2074c4808f35080a4c541078043004d24066e4890102363a0a480ced3120236f4797c2691ded36f60d181d103a63a0c98a820f255a010c0138f1713120a3c0538f51087e1dba480d2551da6068c1d081d1071e0e5c0e982db1bfa0b2448088ff11fb009c3e7c0430571068e1d0839703a61f3c9f98f3511fa3d640d182dd020e13146fe41a387420e3c15c87cf03463d4433288fd07420e5c14582592ad60b8247ec7cf1b26))) (q (ReplayFast.packedGroup 6 0x225c6d78dc304663e4c04f81371e2e3d647b086910dba501c7ae4dc384663e4c005801b026e555c7918f2b0d221b1439193109b5f027c81f4d5b8ca2110c04f81370396356c6d78e590f9a1f2c93692ef085e12fc2618dc92aae560ca1f8dc29be3068c00581371be2560c01595571b9137c61cb83a105b6068c22180530236027c09b85930b1216042c780890f961b2c7718ded08764aac3488df103ae38326f8c0890f961b2c0478df09dc7110c0d180530236027c04487cb26d622ac36587cd24da0e5c1d082db0016027c22181370b120e5c8b4958d1da61a4408281d70f26501c77187712aae1ac476584891e5f18949784f038346014c005811b013e04dc6e68e0100563bbc04487cb0d963c0c72a80771dae3c7e32e88a09e0738046e681a302364c54570807f030201f409b800b1dde13147b6866b00a6190400c801b026e1a4405c802b013e0e3c2c080890f9a1f2c3ed92ef01a2225c2448f752b261ac277fd3371ee13bbe7a88edb88861104aab8f1a9d8f113caad4ae1834601ec03f829915c13af676b86d51dbd3a962278d649d1701e403a8dfd1b923b4c72c80b92b4139660468fdb1b352b860d1839700ea0e8403d82db023601fc04f8ae12a4e55b26e8d27d0ed93596253853495c30e5c0d18075074201ec16d895f026d1f3e76982c91bf9027e09b87cf15c21f3c04f87431b2e0ad413c8d7e95c30a14aba47cf8c6a2b8410782b50346006c6b28661274a2b8415a809f0e861f3c1408f028f9f027c57082b50e86068c3e7807b1cb201cc2628dd09cb30a047794dd1850237c26b2cd65013e2b8415a8743034601dc3e74d659aca2b8415a809f0e8619943e74d6584be18d457082b50346002c118801b013e1d0c10783a1072e0e742c783530f9e01cc12b82e10d22187437c86e48f9f09ac3e74ae1813e55fc6bf809f2a7d222657088891ac92b866c38ae11b2d36e602793828aab155493f4129808e04a208ac1151e051eee3dd93e69b3736e40d68db49acb3bec13f8ea491130a1c4444ae184fa0a1c6bf48899b2e09ec75c454daa7a02ca08ac4c51be1027e57083a1072e027c034806d05b62224048854d1be23b1c08a82c9153d153604f888901220e741cb854d00da0d3c0348ae1071e0fb47458115154a0d845514889813e01bc03680691cb22224ab78d651b36131476f82711ed935966b28efa9113027c03780691cb222246f88ef3098a3c0a444c5890a9a027c037858f04be222423992170cc2150c5708dd10edd3a2e1348dec9cb31a444448ae1072e027c03483a100da0b6c037854d0b12163c36481d70cbe150c72c84710edd396604f888911fa01bc6e88eef1df5374604f806f00da15345708d9b1ba2108c0d78b1e9113027c0368f2f1da5027e5708397071e0fb412f81a3007e222405880ab087a158472c809e9113068c01f82cf2762097c15a81d103a6222401382112a3a11d43444e059bfa13147ac488995c20e5c1c783ed080a222447d80a50ede38142118e590aa226e2702ce051de522260e788888a9b2b841cb838f07da097c0e881d300d6068c01f82b51d1654741088027038a01ac0e8819b0162153472c4e8b80d6068c01f825f038a11d40584e59839e38ce4d1895b03f626fa570cae104be38cc3328475242d38ce73782691ce538162c985890b02163c0d18275056a48926e8c2691c81366e1348ece9acb0a0c1368ec695c339cc1418e869113268c0fb895a909f073c8dc8ae0906b12b499647b5801600fc0d1464da66229d2168c701065d0b3e0e881d32a2d07660e881d30c2a185c01341d78cce1b2209bcf55026e0b441678f3d00b6075c78f81d91d7a00f409b843d1eaa073c2378f6904fe193404580890f6a222474547b58ac204da326c1d91d7a04dc7aa846f1ed209fc1678f3d03ae3c7c319843d282d0b3e09b84571ea9076609b8f55059e07640eb8f1f026e3d542378f690c4a10f40218d9b0ca219349b588ab1dfe0a1c33e464d826e3d542378f690c9a07640218d9b00b600a421e8089050e3bfa326c1d90086366c00580491ba204240858f7c83b304dc7aa81d908de3da20ecc1371eaa0764168c4711b35076609b8f5503b20b3e22b8f3c83b30a1432881d71e3e189409b843d03b2511c063813703ae016c3288f1f00620fec21e8d650396381416781090112068c3e687cb00e201cc36592ef1cb23b6cab086d526ba148c2e58185255d0b3e02d81d71e3e00c409b843d059e1f2cad88088859f016c3659255020601cc162823b1db5076602d81d71e3e00c409b843d1eaa073c0e98dd103b2381409080ef2aa6122403992f102063b6c42181db858a4ab20ecc1d71e3e04dc21e8d650396044c02d803101121f343e584c3097e49b497794312ac1075e09b84631ea904de7aa864d109e3c7caa381371c0a01d403481d682b318c418b8158826f551c4278f1f0c9a3d5409b8e5900d601e40ebcd9b1e7a110c7b494352a51065e1c782be826f213c78f864d00163d5409b81d71b3600bc0158ebd1ba2191c0cb41d79eaa0e841c79442826f213c78f8f552a9a4f2412f8f811db6082c4278f1f0c9a014c7aa8d6503960e3c0e785812b4a56cc6e880b91d1623e454481d903ae076c71992a10efa2ac4ada80971b36550c3e687cb0f6a567c09b82d1059e20d446e876cab6b3d544278f1f2b66) (q (ReplayFast.packedGroup 6 0x1640c2875b026d155629187891dae01640c281370aaa002c3adc75b1ad917d624485f48aab1014291818503a2074c2aa8eb9041e01240134555830a1e242918ed7013e016436e8f1b006236bc04487cb0d9610ec7b686690f9a4a8c936807f039e085c319875b052a4c3c10d80471c5e054c0ab8afd0aaa2e4a3c4c523030a228c03d87891b5f042408992551c011e2629181850dba3c6c45184052b52012475c8633008e1e2471748a3826e3ce44518d6d856a3ae2451c05b0dba3c6c3ad80471c5e228c6b0c11d1d0d228e3198789813e083477d475b8dba3c6c04f81372846042441a8f508dbb027c09b81d103a6100c31f804b0962107c99682b502123ae401786dd1dae0844ad480271e72014c03980770112380472a87cd0f964a8c9778219098a225c3188f6d1eea3e4c77f46dd805e042402c80890f9a4a8c10c86310a2a3dc2291c18500fe04dc36e8523006200bc3ac8d6d056a10ca291c6dd030a04dc3ad87891146148c3c48405084256a402594511e2d228e0c286dd0eb6101445195a900963d92451c1850dba1d6c3c4809f026e228c6b6957691473b2c6b080591bea044c45180889adb18fca2048a3aa4e35b23c4c13715c2027c005805300f601d499688a302123b1c0448ecb28d637d23adc6dd030a027c09b83a1072e1e243ad800b00a601d416d88a312be20d408482b50112508c7508d6c9147228c769475b8f121b740c281370eb6148e2918ed300b236ba291c3a1072e257c29182da9b5f194c6d748a39bfa044ca8f88a29b5f027c09b83a1072e257ca9082da8eb71e240c2809f1ac2549c3ad80551ada366e08980889adb1f2c36584bd1d791e2636e81850f1235b403d81130eb535b603d94632a8a35a60898dfc8f13027c36e84052b520614024807b0f121f349518d692a8a222c0004d6980f61014ad4804900fe0e841cb8d6105c20a6ca094d6181e21d6a3c4c67100f6022402a878928c61d6e36a875a8f130154a9d8dfc8eb7164c2c485810b1e4aac2918f588eb30ad475446dd830a1b743ac8029006200bc03f8137056a35a4219475980fe027c09b81cf03a61d6c3ac810901de20d46b682b5109a1e2421947598eb61d646b04d6d89123cbc5704759813e016c04487cd254649b409b80c7056a222c3ac80011ad3555c7544d61813e04dc79a8835024237e415a80551d5a0224401c80311151d6e02480470096002c063809f0b2616242c0858f01c21d6c93692a3111648947548759023a39aa3adc75b03a21f3442880890116044c08e81a51cfe1944217851f24aa066c6ef81a91bc51d6e0e9805b00b201547678df901fb0b5c07e47598c4a0fec04f81cb00b6194404487cb25de10bc6ad87590eb63584104889c8f131efc44546dd830a1b7408481370b2616242c0858f02261b549558f59106a002c92a46dd830a1e249c4809f026e016c04487cd25461b5444586dc9ab7172c31292f108f250c2570c4ad09623c5a3c4c137005e1b5436ec2b51d7d148e090925483b7048408141d780b2002c0149520830b068c36e807303ae3af404f81a30dba01cc0eb813715c2076c3c48185005656420c2c1a300a6046c04f80890f961b2c25e86bb0346014c04f8653023602243e586cb25124bbc3e683a1072e01cc16e807101e2002c03f813703963d0472d8d6907fa10bc2e58523030a040c0989557255e3c8a3c4c1a300a6046c6e68ed71eda00ac94741db8346002c98a81db1dde3ce20edc4431ab5075e57081a3001604dc6cd81d7262a3b6c6ad8f3883af1b7409b8691034601c40398ae100a6046c04f81db0f1237147678e4d005602243e586cb097a4dd416281d71e911e2604f811b0346014c57086dd00e601c409b86911b36076c0058d6d0f12199c9938dda9adb04dc34880f1013e00ac04487cd0f961b2c9778d6d1c8212f416281d71cc2023c7224d6d8ca210bc2e583fd026e1a44359809f0396225c2918daf097a3acc162818503ae35b495795571e5536be35981371f263b9c9938eea83b73ce46e68ed71caa00ac32e889901123dd43e581db03ad366e09b869103461b74038807315c2027c6d78d9b1b6a3ce476b8e551132075c7ba4db595c236bc0d180530016046c04f8db5102a4dac044808d2b0600ac01681a5270636c26dac09f15c21b746d78d9b026e1a440d1807100e6075c6da8ecf1c9a4dd47a44db583461b740388073013e3b4c72888991ec1366e0d1807100e6014c1628db51e723b3c6cd84bc9b6b068c029811b1b6a373476b802b0cba507a6dac1a300a6046c6da4d9b8346014c08d881526d60224046802b1b3536d66e48ed30056547c25e4daf9ea2110c79a47899b9a36d46df8dd70886226236ecae1262a1b743c48f388fb716241cb839d0b1e1b943b887928f1337e404f8dc5026e356c7ed87cb0d9645a476787cd0fb600ac05c864103460064005801b02360e742c793890d2219ac98886c90d8a090c11880d109121ac43c48f4c9ab73cd421e84451aca3c4236ec137262a190457081a300a6002c08d809f1e06110c6f880771ab600ac04487cd0f964dac3ed92ef115636bc36e86d51c0d1b7603b8de30d661b726d7c1a300ee04dc32080190016006c08d839d0b1e02e426286dd1cb61a4433593110d921b14121823101a212243588e650f131bec3c486e48dbb014c09b86410032) (ReplayFast.packedGroup 6 0x7441c781d31b26549c01f83f32ad627ac4f68026805304dc21985f5030a00a421e8845262a0e3c1cb874f07de10f420e87d52b0e12b426b85651f1e55ac0dc8b16805304dc0c28433087a18d403f80290cbe11943448115034500a609b8029086617d436e83a1072e0b7421e818500fe027c0eb87d5083a1c840d1811b00a6116409580712b3220549b584c1005600b46d844c1a522394222cc1031bfa131479a41d7826e00a421985f50dba061404f81d709821d6422c84411d9e31cc7c781b91de51d660848835023511667a293f300e2116236ecf4108823c8caab8f588beb061420280292b5217d40d18075026e0e5c1d082db1142549c08d807f071e0e5c3a783ef024e55ac55d45f5886610f409b8405005256a40c286630c6a01fc22ec1150d1111667658e791e4656547244433805204dc0c2809f074207441cb81d308ba075c2608433080a56a422c941b05b61dbc4af952713de009c02985f5106a042415a8b928beb549c08d80890f961b2c3ef85f5087636fca368dec8beb164c2c485810b1e374ca3692aa886704dc0c2802908ba13040eb84330c6a027c78886dd0346046c00d801900a602243e687cb24da1b2c3ac80731d9e10ec7a086910cbe1b1430e86c90f120b1435885f504751d662198137030a00a422e81d71e221b746e284c10236027c0d1805301121f2c3ef8df90eb602e47a082cd01ed1b7604f8137106a04840848df9056a0154a118eac88bb10cc79a86dd0052061404f8137080a56a49d688a30eb24954084881d15c239e422e876e95c310140e981d1004e083ca118000903b016402b881c8eb3101401495a90eb2016402a8dec8eb30e5c20280292b520e8416d88a303b21b740c28137275a198c04f86c90eb1228e36e8185026e4eb420280292b52027c1d0839700a601d416d87591143198c9cd47599ad23c5cacc80312a3d1b7604f80290866068c08d805300363cd4ad48e8a88670614219802b005a1b74ac187211b611b7609b8185086600bc01886dd1d5211a420e46dd856a04da260c02f0062075c3ac95828867016c0148185013e04dc36e84330982075c41a812102120ad46f594231ac1130621986dd0052027c4508e05026e0ad410880c703a2074c0399329004e0424201805b013e02243e592ef0f9a49b40e58f591ac63c5c0008655285218cc2178479098250c2450c05b07420e5c16e88a30206042445048a39bfa228c76944338dba04dc0c286350d222e2c35884ad056a10cc09b84b1095a197c348805b013e1b241628ae105ae35a4a118f1695c304dc256848900b6027c7698ae1031a48d4a14443380fe10ca5c9ce79284639aa5c5d54903091f6e00d931e8f131a441c785810fb51b760d18137030a00a436e875b00e201cc00c86350cbe006c348861d00b6027c08d80890f964bbc36586c90d8a0b140c68e41112e1c8c773475b8cbe1a441d0839725d6068c00c86350cbe006c348861d073a163c3ad86e50df2517c98a475b803218d432f801b27491b7636e81850eb61e242378f588f1313142378dfc8eb7068c03983a1072e0b74081807f08de04c236ec05b013e046c04487cb0d96068c0c2807f026e1dbc232875b0dba046c0958aa68eb704dc0c281a308ca1dbc02d809f023602243e586cb0052075c3ad878900b602244228deb0f9a4a8c2108dc10d321d34705478988425634a93818c8eb7016c08d80890f961b2c0d186dd80e63a3c21d8e6e88cb006400d86350d22197c30e86c50b120e5c1ce858f2a310836978925f0431075e232955a822b0ad414840298016068c0248047009600a404f813703ae1d6c3c48b8b041a016c08a8b931ac21b746f54d61a8b63c8a5c9c00b0346011c71a84c51bbd1b7636e81b726da2022106cf111c4e3ab46fc8ef30c66044c1064b8b8016068c0709254903707ec57d47898016068c025843d0f121f523adc1851036199400581a3002604dc31a86910eb64c4240dc81b03ae002c0d18011002604dc0c286351726002c7678edf27e6562a40dc23303ae002c0d18011002604dc0c2863500fe027c40d87e517162e4e348865f0c3a1d6e3ad86910022004c1c785810d8a1f6eac987da971708cc014800b27e637f4451c0590466044c450c0890f961b2cacc47e58016068c02484ad08de1f9240dc00b03460124025807f087a1f5425687e5852256123c4c0e10f111f5678b84411e691e2625684da8eb703ac35841d783ae061236ec6330fa9148e2918a7902a22a32291c15702a629ca0ebc00b2725061603f809f026e0e840e78397030a075c21e841d0a46110c22293011e221b740058029008e0124abe8e231d523c8c79382e10c4e37d402a8113059a2e2c3ad808718e61f343e58ecb25461f9433888e10bee086c3db851f066605240c58e488eb706940d495788dbb101404f81372b5220d47658121056a194c6fa8ea91142155601786cd1115148e0eb8185026e10f420e807f013e0e841cb8f1b08823ce47a884050a4656a441a8121056a0b6ca9c829517d9148e7a884411e7200c421e83a1072e002c0238daf1b5638bc7b68f271c020b8402a8523010e31cc3e58ed70fca19c447085f70f6e147c19993b31ca9148e0d281a92ab239520ebc185013e148c36e8f1b00621e2476b85551e721d6c6b0865d00b202240eb881b0f951d6e29187891dae))))) (q (q (q (ReplayFast.packedGroup 6 0xcb271ac6c30d8238d20d0c7990e5a06843bc4f038e06089c1964eff818e078277dc5cf23ed3bde12083509de7377c4754495881a1252777c2151c893bae74e8e9f02993b9e46994729dc7490c3ac4edf91a61fcc2d587590eda031c34d940a9db715e4a4c4ed791a61fcc1df85ab17161d643b6839b23f13b4e3b182a7074d3b3e1df822d0e060ca2765c069015d3afe211911c9d7b16ac3b64eb991a61db275ac1d105fe488a754c5ab076a3aa40ef4ead852601b414d4ea9a48620ca750c07704b13a3e0b0816f004d3a2e2bc81ee9ccb0f3c6084e618c024ee272dc39b071a0ca272cc15d004d395618086e49ca309349a047bb8f76361a726c02d036e0a1c4654e498b4e16ac5ea47118e561c42722c2ff004d390638187509c6b0efc9119239060218726f3c2b5065d1cde39b8de69c5f0b7470682e09c570f346194e0b879e382a706c07304b5382e1e68cb49c0f0c041d34dc39b860cba702c22d05793806025841e9bfb00740cf4df989ba44ca256c4ad09b937d617b8c409be305cc0f74ded875e37326f5c6c30c39379e39a861c9bc70a9c2404ddf8f8e0faa6edc3c501da0afa6ebc6c10901360e1e08d829ba70efc0b980ed03dd373635094c69b9318746e0824f06a1371617e8d8e9b870e6c1604dc18e4e1cc430e4277843e0a6a0afc27702bd36fe45094a489f71d5c27d4db588e649da639c26b18e50a7e02c829e9b630ebca884daf84f251926d5c63327fd2e4e3828b929b4f0f5c8fb4da3877a534a6cfc09729e1365e0fa950a9b270ec48f24d8f877e519a6c5c05f25ad14960d58524954f0f5455347b587861ed23acc3b50eb1213e2eb884e831b019c0c648818b4622026c3c03b26090c260358308919b0f144664d838b7244fa6bfc04f25b935e613691689aeb10149a9489780ca225a6b8c3bb03d51176321845c9adb0ef4a644d698b7e53da6b1c46d259d238603d88e09ac30f8c36182452495356e2cd85de9ab305c40f74b9385fa05cc1954b8b876a16ac3f988d303be50e44194ae18b4605441da81de956b09049a24aa78b9a40124f7c5d107c21e4a30cc5a90c31228e2e485dc9143038ca66483581ca407a40ec72d06a51f962e288ce8fc70e541c482ba8fab08042b547cf87aa30aa3c1c5dd25921e0a28dc3df0a351ed638087768f630b7417080bd28491e261df918706511d6e1df821f230e519a3acc5ab03c11d0e2de81ec8dbb1abc1fa4619819a07822fac7292745164e31e955c898300bc31388ca897b016425e4465a4da4a8c75a445d809e4e2a22cc06d051a22ca219c03d0c664c3a1f7c06b027207040cf420d8cd21b120f2c2d305ca30120ecc4a70d61075e0388106839718cc0ec41158c6600f40f2402980520454037845f0f6a567208dc0e70d61027e14980ae80530454014809f08ae364a04fc0290e8604dc04f82b51afd027e08a80290236365c3f18029022a072c08d8d970e8635c49b28d7900ba04dc20e8d8b007a18cc202809f01c20864ad488011b061b2c96b843b0cb6367c6d3954f0f61046e0e5811b00521d0c09b841d1b160454202809f260204846b881d72b52360c15a91691afe203c01e92a31115075e0148743026e107408d930103ae04520e5c11b00521d0c09b841d022a072c6cb9301106a075e005954527f1072e3a184050c6a198c0e595a908b9072e005929c823700a4ab14115805204dc0e581d7022a1d0c20e957b2ac504560eb81cb026e045408d81a3083a55cc79a843f1e2d046e08a8f35022a01a46fe809f0396075c08a806d00d6014c3da8137039e074c2198bf507de024c08d841d01de0ad4106443387fa027c09b843f1e2e3b4c728863f25f6107410591690a2e372440792a71c550fbe5fa8093154d04563da81d70396045404f813707420e5c47e83ef0eb2068c036806905b6116403684331d9e3714329833688b301a4ac7876f1bcd10ce036843326ae39bca0282c901262af2219c6510ede10fca8d83371d95075e08a8029013e04dc6cb8f390f6a075c1f787590346373403680691dae380432e833683af04547a841cb822a072c23584710f6a3d4404f813707420e5c21981d7056a068c036806905b611620ebc09503ae068a22cc09f026e0ad40d1811b013201a43e78ab488674c5421e809f03ae073c0e980ef041b122478b86250002076601e820c83af029c08f8095059e18640ec93b10daa3d64a9189892621072e08a80291b1e365c6c9865100521d0c0638d59087a027c09b81cb08c6362c0eb81211ae2018415a8d7f007a0614400880925de4a946ad842e83cb4c1418b93fc83af189409b809f106a01246bf92a90309045608a8137005211d42348d8b0e8610f404f874d056a361c6bf803d0c660e942c981d1071e16241ce858f0652368c34c8809254a4c3c98284f303ca35d208ac1370c6a00a408a86650d120a347cb4115826e16241cb81150d22197c3a3874f2acd045604f83a1072e0b7408a805303ae01a4a93843308b2024c5f6445982360e841c78ef7156910ce09b81150016014c0eb83ef0866024c073958488673d641d0839705ba11621f7c1251069075e014809f026e1d0c6cf8d83083a10ec6c5880f25460ad46bf8185807a50da08ac029026e068c08a803f0fca364a08ac137034618d401481d92a921d3c35884ad27e60e841cb82dd0346) (ReplayFast.packedGroup 6 0x5be1e0816f0096079a7edcfdb1fc209b41418fde9fc33f6c7f082691fcd3d8617f839f06023d82abac20f04220a5a8a5c20f2295064617f8190aae7044c7e54af18b3a167c2cd8bd68a2316742cd8af08a1b1444286556f97e607ec5b9556d90e213fa8a9c1fb12ad2f7e2ce859f0b322f7a8a7c7f303c1452e10882909fbb30ec0fd8b7e9037206c58b81f516f5206e100881a9fb318fc20b4e018c7e380272cc0411cb202c2197c2ff065d1cd61f0873528cd3f5e81a901702163f2a143c06f008602ba131c263050e3f64133827f1fad0a1e131828704e23f5a7eccfd904e6452a131cfdd229e098c13d8fd6a29f45cc1328fe69fbb454c8a7826f1fb955ae1df804b009e370aab3d01702323f2aab1c60d09e13e0603880731f01556e8dc8aa503f62a22aacc59d0b363162aa9c59d0b3634b2722d2391c8a0e9aaa7c06f025d43fe16682c921fd1d0e0728742aa9b0d8c6d8554984da0632aa3cbed06c230126a3c59d0b3616646a355438bae4ccc53a8201154954fe432856a8893020c224553d8b8a14aa6fec0151bf954ee2dc88cca7670f446354ebd876a1fcc46987591d7a031c9d955399b4e48fe91f8dccaa53064c1268354aa4f05a40f7531fa63e30caa91c5b903d951ee1dd947aa7d301a49f455218482000c28d551f8ace137a98fd31f16410d761ae8c8b19020d6c64b551d81d205940f346fd8d561bf43bb551b839a2e12a8cc8e309c61eba7b8c2f71ee23102a8bc5670edd544620691c2956b063c55a550d988207dc5c24f71a8ba3dc2a85c70528594ebe1e293ae9ab316e41e280e91ab1514e0f79453057154261dc9394a87f053ca1f54f782a241e2a78c0c724a1534e1de83d929a50c6e17d831aa9ab0ef485054c984164fd411c54c79072530e46f935ca9570ebc3b652f78cda4bdaa52c15324515266a6d950902f552362a984e08dbb0f1c36e40eb844203aa9dfc3c7277d4c5600f801926294ec61e383a6a4434ec4910547385721a44a36c6410d610c6e1d8831b275951ae3d09394a7671a6c15e5393876a4e4a075c0eb057149661d893ad24b24eca9c1c3c70d5e4e0c2135467860a0d42a32c241261f0f7c9254ef387a23bca1a3c3d5261e1c540c18346a8c7137c899545f8dae44ea9e5d3cb05210c1e3b08307074d516e30886170d89514600e800f01dd472e37785a302a6472aa23c35f06314c3e2e6930ea8870ee49d454418dfe109aa1fc15317b950e61d98dcca86f4eb49218880a8530ed4a14543186d248bc6c9542991c623ac6efd3b91bbd50961078211052542862db90a0a8471adc35d8ccc8637055c18d5417807e03baa09c18327f94e5e18183529a430f341e88d208d5316ec35486fd0ee91ce61f0873887eb16ec1fa87790d461aa49cb54058cc618729ffc68705314bae97587f4a7730ed49dc4ab586062ad29fec3d50e2a0d1c5534155829205543de53d98c824f629fcc24d05b54fde18183a6a7e70a8c91b82bb00921bde31d823089cf1bdc27353d9808608c29e4c63b05794ee63f988d324420c5441953b382ae5352706c6651c194ec618b8832a75b0ec42d2815703bd4e962d5815729194e8e41d93a1879a0faa920c3b50b561fcc4699240a7273fc49218dcca4831d64920876c99ff2a9c67f538b80a24f629c4c7f510420c621aec35d19b20d9c686435d86ba0d84671431ba4b20c6a9c1c2bf05760124a0c536d803e004407750e187864382023c049008e0c9a9b2c1511f454d761e892989bd71b046f553538c4e086a99fc00b02ed4cf617082dd00e64ca299bc3c30e1216dc3be532d8b6a12ec2c5851ca64f06748524f2b9e5634345ac8365192d4c7e0c18c629de73bcc3c2531b8426084416e531581fe5432987c7150f0d381e3b08e06a60b16ec7e1c3c30e024fda7e0cfcd1f86099c7e053018e021e646b452eb8fde06ea527c6e7028a48a2525ca4b149e009a96ec5cd0e2a2a9c27181830a5d4b5e1f094c2a59f0c9c322832aa55f01e40cf52ad828a536a954c293053601b494352a78b7a12ea948c04102ed4a3e03480aaa4ff0f5c6354fd79fbe3f5c13e8fe09ebb3d747e290f504e6442a756c0d91d5a009a93bc3931b1d48be91783eaa4bf1384899525585460aea3f6c7ed037d47e62d291f8a46b4cfc005932ea34f173c8d352258b4a0eb48fcc15103bd47de034806d05b547960c994aaa30f05449145169883e513c02582b89e730efc1158f38a27f183c30a86c4a07f004c0128176a00b19ac3634f69819a07726facf691ee20f6c6fa4ff1876a18627edc281050a09ac8b94f97876a488272ac6e7065113ae27587250df239527c9d1030676443a7c7c43f1fe13b7e1da8ede9f030bf41a74f7d91be2a9a7bacd89050636627b8c2ef18213db61cd82b89ed30bdc1df83ed18813d9601f80ac9ba716e46e94f6189e216527aecf5d04e209bc7e64f5da1fa0a1c7e1431f863e0e9a7acc2fd0e5a0d4276bc3b51dad3d5611687889ea30b8416d866b1e9b01b412d4f4985360a4c036933c9e8b0a6c1498f4180da4e8279ec041065938d61f18e349e7303a415c4df18b7237c26e4c2fd1d9e05343b08dc89e6b0f341b183ea9e573cac1b6836319153cae5a6836116653c9e98d86f29e470e6c1974f1b875e1daa39cc7390f2d3c5e2e68da69b930bf40a683df0ec63722788c70502da)) (q (ReplayFast.packedGroup 6 0x1d843af8b37249a35e411d9289058a0ccc102830f0cda150439d430fa5de097c365843b25120ccc5b0823b058e0b146bc85910ec20e442c383990afe1d7c2c68bcf07de1cec3338f431ace4aac71b931d0b960fb474883e9036a588c1bb80a9061e413c6934bcf8ec61d7c28f842f2c512d863b0875f1e0a199c39d851f0a8210bc77a42058666097c22a92ef07220e642bf875f040a3c246f9847b07da39d477a931d0a3e1c541f781c5240e4c340538d2716c207cc5e7420584be115436592ef011e383c23d8f4b040a4c72b11d2ef263a147c12f930d014e2d42926cb37051211549778399073e11ec768842f0a3e588c92692c786a24b1a926c7630ebe4932963c1c50339103e29e840e9a0f0e7c1cc828906ae0d4420287630ec2083c30f861d1d9a19147728d871c3e14f41f74b379a0e4b1c683825f0512115436587630ebe58ac033962d166e0b2cb14c6571e852cde033962704be0e441cc823906660fb4b1483e9166e06d4714853f07dd58b61d1876107321d7c16282dd0472199c199853f0e7558ae1448d070ec60e8c1cc875f2c56493416e562b9da258a43b780611bde029c0814cb981521dba59bccb901522cda683c25f051211ac45492b108f6589c1cf839906a2097c1c8875f07da58a41f4962d1dd2341cb15876f01522d7438a855316ad58ae03581a5036a4a1470f4d079a0e0dd40da962b1c3d58b60338f4b0676341c1ba81b51c5258ae2a983eeac533a040338e70ac4f3bd40338ec8ac4b3b540338f36ac471b5477056218dce1a6c3b34cb188b622663b78e7088f7117c23d4455914a0a24147825f07320e7c2358efd1db2115479d806719621c3444c833b011e0d4472b8815038a215498e851f07de38c477e839107320fb47448ec787d206d45a44cb1851e097c14488a508d61b3e7bb87451ef5195e33386ce8c3f1d8c3b0820f0806191c30e4455851e11541ab8f7688ab0a3c14484551e3a0fec2028ed91dfa097c3b1876107321d7c1cf820f0e1a196c19d83511962187430f86410c8a3dac7b986db1d8e3dbc32b961b858a1b3a32bced90676196c037825f0472204c44386570e3d3b1e165868d299132c676c833b07460e6433482dd1ede0b2c22f8cb088ab101476c8efd0ec60e8c2c88761074a161c1cc857f073e083c323845525ee18747bb83510cd20cec16e8f6f059632c2235c0430ec61d84107846b080a4d7c323861d0cd21b5c36a8f7f1d8e3d6a9afc4050ec61d84107961b0c3a192c334935f2c3f1b54792561d8daa3dfab0dc6410c8a586c32986d71db9586e36b93091f0511ae23596172612586c7a3874b1e9d586e98496011e5258663a58f30ac2f19443298ed088d7010c3b18761041e100c323861d0c961b5c984846b26ee106c7c184a71ebd585636a8f429e033c0447e8ef8ac271b2c6bc8ee1098a3b42b08cf3b1e3a11046cc560f8c4a188c794560d8cba09846c5960b8d9a0612aecc3bd2bb158260368043051202bab03cb310b2958162f5853695d3055c57456038d425742b00c625087e4d2aaffc3bb03cd09ce7e0827f04e64392094c041025157f63bd93a0a5d7054497591f8abf707dc30c55f98d7213ea71ac75f1c694b461e185b125a1233e43288ceabef05440fa8f9724ce1f9210ec0390c620872afac39d072e0d3a408cd8b2a821f7440852e1a5c23acaaf9c4fd19a9274e4e989d506b62742af8c123020557be015826b165d568e01795a2abdb01641358088a63b197498e55eb807a0872af4c7f32bcf224490455e58776548a99fc017267d578e07382bcabc354040ee55df877a1ddaaeec5990b8a48a4aedd3730bb557663d487789b870efc10f8dc2a4cb16ac2ec92651065504e17d9412a85b0bf4a1655d78b3e2a22a6ac7a729a957561f187908d47198c9ad44818d461202a59c8810dde52caae9c3b103bd54b6039952ca8c30f5c3c152df84ae095430094609ed316a47b4500ba0164b7a260c27f09811bf61e386fc9baf0aac6eb4e498b3a392277dc3d71df52e4e1e08b929b2f0ec46cb4197874200a434d8196a63700bc000530d80e24c323d8d31b0f61567e02e959ea09f0f54827546f877e51baa40c3c529014eee0c093baa2cb1a048b2441180ce1042ae8c59d1ba156d61d695b4860f074418355cf92b607d449555cd9712572e0fa8b249eab18dc7aa55c9961e07d45b955c78a7a5662ae2c3d1079e0f3465b55c386524a8419355c18b3a167c4c055bf87960e9aadec5c9180156ee1c48352ab7330a45538c44a2a7454c4cf4eb9875e3ae2adbc5670aae10e2adad22f03c106460ae8190ab67268c0fd895aab6317242e28c66ab53145419555a58b922acaad0c077268156763f98759018e0efc15f839b1715484e5c587590736484aaccc07908715656338861c9c0312c47005573aae640d27f3cfe70831564e1c983890651405e2479016ab2304f40bb5583841e560aac7c5bf0ef956361e884fa9be30f046f8558b810606f27bacf7505020a1477e5587818e56161d681e0ab07084c15d557f8b361664694557d8d3600a20c8c4ed03212bbe2cd859915dd55ee31b863b065105be0b78418aaf318e49e055778b3a16646994d2f979634bc0668ae4aad7167c2cd859917a13f9e028956a9fc3175c1fb8a7503ea2a227efc59b0b32291237dc3c30df61df23c1c5c90f05) (q (ReplayFast.packedGroup 6 0x394a465cdfd033e040409c8de08ea736cc9598db68e631a0c2bb87630ec2191c20193110daa3c122bbc25f1a3615dc7788f07043e38ea2bbcd1b0886194412f87531abe00c44658d6b0e6206dc2bb48cb8c4a00c412f8e3b064a232c01884430ca21d4c0db8d5d0aef580445388a524da4bbc70a8f2f2ac21684271850308f2172c2bb4e3b8c8a1d843ae870b09e6580492b8e149abf346c79486450d061d843af86d71e421b54792913f2ab90d363b0875f0cde0d3439d4d1b8886194412f8d5f261222ac9b58d1b011a047473d4d1b9a363bc26afc25f1c76110c328805b0062385479784f5280e229445592ef26d655845b080891abe047473a4d5f837204646af84790b9616843a9883110ba1b5c24b4e3b8c46110c9fd4e37887e361a70ac625088a4e72693c4451e31240602883a307222402310c6210c463e0c7af8ea51e8d2406a1d89009a0f047474442398c3e19a47b78d071b9e0ad411c4d0787460e4406382bf1d4a3d4a341c0650d060a624f8c1390a7a070c957445583723a22043c06504be0224043843d2c2206dc22a46838d02083c31d8d671a0e1a0c3b187610c3e18744f88a178e9e3d3a4f8c399073e3854220874706a227c43438a1706761d3c77649f19dd20e8c1cc86871a4e0b747ca82cb13e138563a78f309a0f341c0328d990e9e36b26b3c7630ec21014a024d1b837239ea661c66305311a0e3418ef10c3e341c3408efc8d07019414c80651b12346c77a84411d920e8c1cc875f041e18ec6b386830cbe0b7478282cb0d6e330a6b3cec90ec60e8c3b083990ebe187469382dd1e0a0b2c35b89fa9a4f1d7c89f4d1b8ec61d8410784051a0e3bf431d94049a0f019433a829899af56a4a224caf891e4bc221ac00b009a38c421a9358979f3b547668ed11d4a3b72462c7630ebe0832336c66d11892d86222944c918b14ec39d48278886111478947318c4a231222ad4450a2e38c2208c3410a52209a1bbcf31088236b2187c33b0682391a11bc3391cc501961448065046e0ddc208835708aa187c1cf8399069e1cbc187447b9d923c14b13843a88ab11ec21f8454861f1d843af830f0e7510461bb823700ca10f4144825f07220e643ae875f0e62104429c8b611e9e17c41f687ac96c310fc5b08e7a976f3d2c21f8f2c8823161c2c685430086191ca22841b26ee13cc28b93af08223c247748e631c7614947cd441187220e7c195961707320d3c5e78ec91c8e3bd47108f07068214a409a841119ae053c5db4bcfac2e2f3c7218ed11c3e3b9419e8529062a335a5e7c33b179e397c70a8e4f0c460c5436d93df1d652f3e9b88813110e2f3c2948f470a4a38a25e7c33b0eba4d6468d8cd70e3e1bac71c4827859632ca398c377046e0a2412f87311d0a394c76a88271df12d867258ecd1de2209e9b88339035e0fa44134b378c8e35fa398c06f046e019421e80432a8a1cc40568b370daa3a4259bc39900de0e441f6857f087a4f3490388990aa24a6a44cd55b2a1a2aba398c06f080a0e7c1cc837700ca10f41478043074616441c8857f0eba1d7c2c6820f0146048c09283ed03da03140138143253615242a78179064a1eb43a8465790362c842a0cc4103e62e121bbc065087a103c1bb446b8daa3d6a1bbc28900ca08dc12f843d008611ac2a09445229a14fc28b83768a8301ac1c88399073e071429f835107da4a1432b843f1dea3b447a58e290a823a0232bc39107320fb41cf83511e5a3b347788e251cf6150619d8ec688d70e641cf846b258d14e679b843f1e310ddeb0b843d00860e8c1c88647288a106c9bb84f301ce0afc34d88fd1ec60ddc78096251daa38b47af833b0db64a2418a93de88d711ac23dc7451e9d11ae21f830f0c3e11563a28f30861f199c3a2830e86ef1884311960f1ebe23f47c1430f8daa3e6211bc06505120a3c12f8efd1db208dc187837706761b3a102ced907460e6416e8f6f059608121bbced91e763acc407806b00ce0ff41058efd087a010c1cc839f06ee0d4439887330c3e3c747a981c5229a048c0928e031b9e066c05c803722c10dde76c8f3b1d66204c9588e8907d20dd41b781a5036a0c2c71883ef027215240bd430f851e0a2476c82371e763bf412f8e57111a0ce440992b11dfa3a241f481af06e908de14782891db2019421e847b046e0b2c1648f6f256a380a11bced91dfa395c19c839f07320d3c21e83a3046e4ad416e8204846f3b6477e8e5706720e7c1cc834f07460b6c102cefd07220e641f68e8907d232ba032c28f00ca08141878f3a840b0194147825f08aa1b2c77e82891db208dc72b92ef0ebe019c32e818d1d664c7421d8d8b058a0ccc102851f0a723dba187c28f0512019412f84550d963bf476c823708f6395a11cc6d31ed508de3b1875f00c612bc19c843b0c9608dcb0d8f6e80cb115497786cb0512097c1cc839f061e0d3c0328d790ca60ddc7238de508d6398c19d8eb30472393c165845f256a3972235c75f06ae393c033818d263a10ec162851f0a7239721bbc6530ec61d7c03184af26ea08ec21d8f051e120b1432b406585120e7c1cc830f069e115497783a30ec21d7c72183772c2e3b440328897085e3ba428f873b0cce0b74b098def2be23b521bbc28908be2262187c25f051211ac453926d061e192c3298d072c2d0c3e12f828908aa11ac45492b10d96) (ReplayFast.packedGroup 6 0xad4259414387220e7c382832a811b050c057802d01190b364138d91087e363211fc3f71fc22aba11cd54326662aba0eccd9508863cda0a1c0af0286110c21f8d8d120236520a1c02d015e07646c840af805a00ac02180af02861bdc11c8f3b00da01ac727823f1da108e601581432716010c37b80af00d201ac0368239059a3c7211cc39907460b6c21f8238840b14e47a94143805a02bc0a1806900da3cdc1cc83a305b637fc3af8105098a3d6a0a1c0af00d201ac036802d087a00ac1d18391028602cc0928431040a10fc16688fd057d0b361cc83a305b63b346fb82c904da2fb2102c02d015e01a4036806b028600ac218839907460b6c00d87630ec2161c2c6820f040a395c31d82cd0c39081621887630ec2083c1028ed91bde18ec30e865f098a3b82102c43107320e8c16d87630ec2161c1cf858d041e0814701863b0c3a198432f83590a86383c2088e08840b0b24218839907460b6c588802b17da09a4102875f0732161c60a87630ec20e7c2c6820f0c76187433083590a86301460784c5067e0d1a218c39907460b6c6fd8ed11c9e3a041648b11035e3bd20a1c399015e01a4035806d003600b43b183a30ec20e7c10781431bf63b4472784311e7618ec30e82db0cc20b241ac8f4b06823012218c0af00d600b4727806d1da200ac11fc399073e3bd41388339069e2fc20a1c0af034a0c2c035806d028610fc21886210a2a0e441cf823f1c9518861c8839f1d9a08fe0e3823e8a2b0ce413892e088630e441cf81c71de208fe9bb832a828702bc1cc80690b0e01ac036802d00560e8c2c682db028608fc166c6610cbe150c1cc839f06b20b3472e84c51bc90b361668def1be610c470742cd8a2a3b247748ee10a520cf41668cb28a2b13147828f95086309a429493ba847f0e641d182db0473380c76c82c9040b395c76c8399073e35bc77e4143815e006c3b18761041e08b430e40af808600b421e802b016202bc0a186070462228421e83990806081490895ad07220e7c9f086450e961d347bd8239087e3bd46e38e811c520a0c5c84239880639ec6de8ef0840b10f41c8839f0a7219143a68f52828710f40158391073e050c102938a828700ac21e8043015e050c00e820f293e00ac021843d0b220e8c0578143047e4f843b183910afe1d741cf84b504724b3c35882be847f56b409180c4828700ac021843d073e16341078143004d08e601583a3072208c432082be82874da49f08142840b4ddc322402d805a11541028f1d08aa08e2102c02d087a081433d8405084200ac3b18591074a161c2bf820f047e191c9c5861f288a067c97b830b0cd213cc21886d51eb63e5428a8f910db61bcc45a86cb086b4dd444f8e5c88632f3c3688ee0847f2314b0f4205805a108421e82052c32583a102c02b271651143828620805b10143b183a30b221d841d28587073215fc3af839f041e0fec0168625088a08140cf92f70c3a192c334843500a601e403a806f086235ec1ac82e51ae636146d48da106820b4c1058cb3196e08fc35e870f27e910d60168445041e08140cf843d0caa36143b08763080a187433485870afe16441d292f71b5236540158399073e227c6bd8359068236846c283a307320b7413684348cab083c3b08763080a1874325819f00560e8c2c8839f0b1a010c143936927c2050c013949f018a048c94d8ed51ca638b477c851f04da4d62322d3e1065508160168445087a191432086010c4a0fec1cc839f1d625034029807900f601bc6bd8d851b3a36946b98653118a368434682d3040a36a41a78064840b082c36d83410bfe205c11f402d88aa10f40168d9900de50340158455005a366421e8043080a1d8c2c88761074a161c1cc857f073e083c0cf92f70c3a3ddc33493691cae0d4c77e833d040915de1d18591073e16340918125018a009c72c936902851156107863b1acd00b60168f52886b0b2c638402d887a227c77e802b07320e7c72b81b1005a3b641a7826f067201947bb865b086a09bc3ae802b191a2ca4457855f0616321ca0c86ef1ee501963b0875f0cd900b6935952b11c100ae341802d087a4dec016802b0d060a2c0328d911e7607662228f3712023c4a016c683051600ac0ec8f3b005a58521a6c05703622d820ecc20f0d06067c32086710ec61d7c0ec86830516083c0cf8641069a0dd622b876f1d110d367a982498dae3d5a0ecc6d70daa1b147bf419f8ec61d84202959481771d7c362402b80ca00ac341828b1b321d8c3af86d524f23682043d4450a2e56a2015c4210d060a2c032802b010e02360469610810f00ac341828b010e02364808f52810f1a0c145802b00b6108478e8031010e1f2c3e892ef256200b47b784c51c06023472b88970d9d023677e825f07220e643af845507da3a241f48375066602ec7b786552ac2147c1a68f770ede1c542b38b5c810f1a0c1458efd1a0e021a016c7630ebe49e2015c68304be1d8c3b08651088615dc2018647262200ac3b1875d26fe1b547ad81d91efd00ae39886830aee187c337824b0492091412f84430ca2229497795610a3e22ac9b5805b1aba00ac0168d1b0302232c04681a5033e1d4c09c943b1c59232e0848113023a232c6dd943b038638b268dcd1b1bb2225c6db4d1b9a36225ca1d8f629abb022c04481a5036e06c4084811902261d4c4658d1ba876)))) (q (q (ReplayFast.packedGroup 6 0x11a427b906d0ace40fa27bca5b02a2159c4a6446981e610b41378a5b286e187c23489a7076a16ac0ea81cd0eca1d5430a8607004a006c009802109a2292c2e086b108f2373435088d111b604dc74687c524563e5c2e1848d89ee20c2216c5131d063a142f6913284df15744d34155843e0af2079c5ab241217a42468469134e0fe4201888f112249cc3f988d30a9a3e5c3ac88332b2e0514063826f0dce1a6c421884d265a12dc47684d112221a7406485c701e61bac5048dc305ea277a079c62f0f7622740aa86b501e610b426645e988d217a444887f311a61d6424795968bd316ac904448d8ad611a44d388910a9a1912234c9a70aba17bc24684690bd2296a2f7c661134e12341da85ab03aa183c012801b0026101c201847108de159c2ae865b0ad605dc4a385c71122574493287f30d361b9c3ac8d93018e282425d8dc30afe16042f789de891b198423489a70b56183c00d8407080650dc24684d10c3e171c2ef88910fe6234c7cb875915c220ccacb8145018e1b9c34d84bb0afe1604238846f0ace24cc6e1892f0bdf51647ae448d934e16ac0e687550bde171c2ef888f11221fcc4698f970eb220ccacb84f91062123432345e98bd229122f7c9a7076a16ac32d45e9876a16acb018dcd0d4215cc7c344698cc211a420185e90bde39ec73c922a8cc3100c889465b8aa615842b3855d14ce253452d84e30cb517b62f685e72455196e8fc81510cab1fd4439850087e70edc1f9464795c2159c4a146458aba2912310c3d107d5187e48c8df5141d15de92195968a9b1fcc4698f9709fa20ca29cc6e7028a3aa228ac75f0ba248aa289c5f11d3a17c42f285eb1d3e48aa259cee32b2d11a6201911a88ab13f42094335888a189419a443182a6053c5ca441198fe2e340a88b2685cb015c17243758d964bbc9719288868f0c2c1b7433f814e1dba172c02f036209ec045428783e62c3a137c62b0a710836ab78bfc811b09e413a910a810f09d48cc402d8b625762015c02b011a4e2c1c8839f005a118c043402d841a00b47a9420d805602349c58391073e11a43908cd6805b08347af8623005908363a58f66805b3be4046861f00564e2c0168391073e1b9c1958b371e6e1b547ad866b0cce3b542088f628287039c09640af876a48c4acb408d811a0cfc057869b050e09bc0a18f3b1b321b4c1724143805618ec22a8d9108e64fb40a1820d1e8509be143833f011a0d1c79d808d04de19fc04680af0ec61d7c36986c51e8509be77a863b005a00ac3b18761041e09bc30e828113b109be77a8399073e19843328f4b04de3b421a3c33f050e1154016837485cb00b422d880d08610a1e19f86d7015d083602186b3005a00ac1d183992c123b2c7688dfb05ca0b4c604419f859612f2057c08d033e3c4c79f82b51b8e00dc0578f3b2c2a00ac15a8dc7006e02bc79d8625005a14542448f2f108e49b43ee88a72a8237ec2898ed104da22da057c2b51b8e190401687630ec21d7c10780af041a364408c82871da21994422861d09a244fc49086b71e850a1e08c87630ebe09ac02c95ed0f961b2c21d95351e850836016802b07460e643af84731b6a4fb47688f4305ba0d1c1348ef4833f00b401587630ec2083c2028455041a3c747b582b50c82373c0cf861d006e3b6432586691ede0b2c21a8d99008601bc22d82870aee08c221ac26b02320164a0f420d8ec61d7c106820f086a15340cf864126f6116c259454d805a09b41428cb11b0910d6016820f086a5874320819f26bd10d645286cb080a1d8c2c883a50b0e15fc10786d51efe19040cf92f71dc210d47ca433f8ec61d7419f8647011a3cdc22a8620811b02342a686451ea60a0c77c40bb8ec6197c05d454d811a153478c4645811a1912323d46d1ead1536046802d0a9a365402d80310c8e372c3228f532c0222ac9b58b2e8c8f023415a8f570c4219163a78f668c431b5c7a9454d811a0cfc28a802d04923d4c23a876f1d0914e601b8cae8a2b1d8c3ae946c89670a146ce43ef8666147c1f74335914e2294455926d25de4dac19a434da4d2176a19ac65100624e741a6956125e2138c2e584790b420cd223dc1ff0bb502361fb808c88631dbc748426f86a209bc976441180ce0972046c411011a3dec7cc8f3108621b5c7c644318c4a00b401587630eba1d7c15a86410d623774244803725e2210c42386cb0fba55047088513020a3bb4162954888231b540468f7b07ef1d7c3ae83598be21eb41c8839907d90236237808c823b09bc991408d811a0474015863b27da00b41d183990ebe211416e834706b20bd455e43598ebe1ae417a8aec868f327c35c8c74823b0d1c015863b27da0234016820f1d221d8c3b0811d156e242c135861d0cca3b82046c02b0c764fb41a3805b084200b41ac8121011a199433083f71dc23e546ea826b2bde1f2c365808f08f50fde1d18359005618ec9f68399011a199416e8347005a1dbc73882cb2a5a31d41358e7086b300ac31d93ed005a0fda1a3c63b005a00ac1a3847327da0d6409183f78ede3a442628de886b300ac1a384730a990d1e237863b005a00ac1d1839927da21146d08d8505ba0b2c63a82691b11050e1d183912b5502be3b1875d0d6102360159214805b0234016802b271610f4a228721028500b6046802d142e0234057874f06ed0cfe2c8857f096a) (q (ReplayFast.packedGroup 6 0xcac194955f043e4f6a4bdc79901e651e44a689428dff51e4079802500361bfc1f0819912ee24ac4a6801b004a06640a4c149216925de20284090ba61cac2a1494d925608044d141498292266a37fc0f3004a006c171819b0d6a51e4465894d2602206c37f494d804a006c0cd86150c0e250cae789c50e8626bc35886a12352438c1f481af1275250e2e389c50b3a177c44d87c71256266c33689a290ef165c43b81cf2455232e47d88cb05ee268a37fc0f31256256c010892f138a1bfc81f94f71369232e079892b07ba1e8417189b90b8a258c4ad859f11960fcc4cb4515925607fc47d4147aa024eb2079c51501e6250c2b3855f0aae175c0a387990cc3135c899461f8806198488d451581e6250c2ab861f28f2008428a897b12e60ebc4a6461f9286185430387650d6203cc2b3855f0aae258c30f83af137226bc4a6c5c52c05187e2018a1d1452288c20686a1222d03ce4a1861f0abe155c4a68963135e51244e2859b0d4226e44da89a30b8a03cc96a496387ba24424a6c5d71299250e30f85d70de6250c4a6d4791c65250e30f86f30abe24cc2ab85c70bb622443f9894314ae25ec9d68a0b00424c1453549438abe24cc2e385db11221fcc44788791285251e4b1802113f1250e2e385670abe10144da89a712b6108c271892f275a14b4a9e899703021ad44cd833d232d24ce2cf859912ed24be3cc89218042271248cc4431fd524463d09274908f1e6436e461f8aae26e442385670bae137c3bf8405134623ec4d387a10846187c0fc911c908f159c2eb84df0aae101447789b91d7e269a3f6d1f902a21fb237fc0250026100c20485b70dfe211a485c8631129051e202840314d6290421181472221240621184c691df080c47d486790ce17623bdc77b07d523b610081fb1249232e0fa88ae810f09e404348b98b3a166c52948af8bb6499c6cb489f83064baa43bc59f0b3625ca426c4791905212638087a71ad1211e42081750a39210e1208292904f4eb443b8502903b02140df48198dde41d23ddc02500260f143dd47d181ca12d23ddc0e32a7605ec0f347538baa19ba398c0c7260d1bce2de88cc8dd7530c3f846cf879207ba366c3b7293507a62de81e88d7b0f0c19546b585fa0f8440e468da20e3f14221910a8d0711047e6467f880e100c35780e724b919be3ae81cf0b7e48aa336c3af1e69198620291270b8610fc89d465b843e0cb2323d2670ad51916448885f291d18ae01089828c3f256ca3d89cc8bdf224446988808bdb0f847ac45e98b9252122bbc1f502a257822a6c1f90bb514564b695b30041144e1478230882707f44d143f9839e16cc28a436f898a414219bc28f0d11082e105837285f31a6495c836e8417206417c4209a6e614020a4c1831371051e52f840d14a503ce75c8890811b15844d34021885a03cc21e860f0c0e101400d80130806170c9ab80211cf64444889911508863f1c19b84130ad622443f988d31f2e20ccacb80330dce051c0d281c5220a429c29290f702924f6c7a690e906660234156414988060084202911101e6170c88a84130ad622443f98f9708863f1c21e9113066e234cacb88330dce051c88281c5214e149487b82891d79051e34d8033028a031c201840522220fe400d8013015a02c4091903100c202e42f482090f7205240a38dc31265082610582090a99104e19b80210806101488880f30b8644542218fc7222610f41fc801b002623bc209861f024640c403080b90a2602c44a685e90aee41a4019952e8aef004c00d80f3087a100c01084052222170c88a84431f8e104c30f85130162283c19b80c703aa40fc28c85768bd320544048d792aca153687b828921d1144e20180a3220a0a0c4f144138042100c202911101e6170c88a84431f8e0754185943714b6144c20990688a27009400981c702e9104e0a7855f12990cde0108403080a444407985c3222a110c7e39113087a006c3ac90130fe61fec092889111ba4f342b5883320d2187c18a9104804303cc2e1843d00360cdc220843f22523f348858021018e04943ac93cd0fe61fec837889111ba15ac41983150c3d00860798337087e170c21e84411f9a442c3b280250036004c0109019006e17a420993cd229a02b483790ad034a04d42a688910ad6187c48c8a4b286e144c52d454d8a9a4ee442485ec882703cc19b843f0b8611047e69129024640dc3b290190bd200dc30a860f2a821f7442385ed112222c42b584c5226e1b64364869b0c56502c2099437141d17b6469854d106618bc20945e98c2a181c244848f0d6244d219bc0f3087a101488e85c3223e449c2228fc9080a006c00987450e9644948839123066e02c49f0855f20d613f414189de866f1b6c327862503aa101412f85e921d60a2487c8337080a006c00993cd229a41ac29290a8866f101408481250246405419b90328bd310140128013007a0c4c34c880711724f9c379937d20d5170e20285c30e9e449a2e1c5c3087a183c30384410e9e3f543a3874d2292451c344910f04be0a3c14690f322063e4c01e8eb30d9a1a622e1c4030e9e446a2dac4451f1d144e289874b1ee115de2bb88db0f8a3e5c0a283bf043e3c8c9164577ab2e1a6c0aa4513880e100c20485b50a3a12ec0a2869b09ef15dc7cb446985fa0efca50426f8b563e1cacb40f384de03cc21689a703aa) (ReplayFast.packedGroup 6 0x1d7c047880f25461a647ce81e500e201e47088f4f0cde131430a8f992a6a0a5a0f2cf0d00563b1422c8dad04f600bc7768053011e203c95186991f3a20549b5833b1cce0b9433781e51e9d19be9c2837683cb3bb41d1839900ea384446281e51f311166786802b1d8a0e8c2c38399073e163413a845900d201b4037806b1c220b6c7768f4f1cce0d3c16483390cde3e7c2a18529196511660158ec51e1a09d41c883990afe0e7c2c6875311661eec3a3874d06a20d4c1948459051a07149b493e1164e00fc71e851d03de1042459c02b1d8a0c4c3a68f9c8f771d4c0158ec51e1a09d41c8857f073e16343a68f9d06521eec9f088b31c7a3cc428e93d08f77004c3a38f9f0ec60e7c2c6828d22ca554477647539e1a3dec3dd83570ea63d3a43bc02b1d8a0c4c3a08f9c8ea71d4c7b347bb9ef63c343a887bb26ee3cc40158ec504ea0e8c3b083910eba232c71e851910ee0c2c385863d057521de01588771d89232e0158ec504ea0c4443bcdab26f63d3a3ddcf9f00563b14786827507220e641cf8eed05260d4419d93e11c7a0c9c1888c788ea700ac76282750ea64a8c45396010dae3cc447e8f8c8ea700ac76295651526377471e8125279919be0158c710e8e3d22315c51702f51886020806b038202b230fc7471f3d18561cc839f0e1a0d4497641dd82a207722eac013057e0aec05e928c808f004c1ef82a305fa053475a81d3032e011c0138f8127f1170e1cd838d064d037e00980df22b110c621890a51f8a06a48334431a0ae3e9c0d38fb88253004c094802701a605d2208c431082116de218906320ea0c4c833451580261904aae41fd801e4d82079c0130e6a37aa00dcfdd18ad004e0fe89bf002603cc00d44098b32177a00dc5d503fa26fc4e6801b0041052636e874b084d006e0fe801b1372155c009401b937e145420489b50026006c3798fdf0b8a05244e285d9112222844698881132d05264df81490a3e1d4c28a401b803623ba28ac01b03fa38ca216d33b29b5104e43988608813157c00941fd8aca004e20489bf085a004c47d801b03fa104c49d41fd83fa24aa204c40900261452204c5d5004205244e64407914613ec44888d30da61db2202d379112102361d5836907d5004e00d808d080e26fc0a480130f5a253430f44038b9200966258da6802751240098407137e052400d95cf12da260c010c3d10ad652c44474013880e26fc0a4808d00361014201840903aa167cae785c30a92297c30f85dd0e961d3c447889126ae237c3f980130bc6051428e85b70f59004e01081d5003600940098403081228b451c8a350eba16dc28e8175154e3c5c50a814d13d9170e20389bf03aa573c046801b080a0094009840302ee185449d8a2902a241a4835843f0b8641ba30ac407137e0754ae781490ad6223c44888df0fe6178c9ae895502a22992203c01b085a520c4ad408d880e02344df46078ba21e3a203c4070bab006c4d144078c42269c203855d0f76154c0a485d70baa19bc43b89cc880f248447685790c56052400d89510c2a181c20386b11196038ca0548ed919a248243bc6b711d91eee7ef8407126519fe35b84fa8c57052433f888f1122237c469862b080e21dc3dd935d13f51eee77d8a71075e3c6c3b687bb0dce0b9c34d875b13cd18ae4a3862a8cff171c33f84072b82177a33fc8770bbd188600d8925129a26fa203c4d1080d0fe61d68620803745444df8149003645444df85c70cfd006e1fc801b14d919fe4c09151137e19fc2ec4981911e237c4e68da7131d25ce0788b2e8cff2bb48a889bf0b2e16742cf859b119a25cc33f8980928f3bec4a34b2f8d6e132a576caed11f52ca63d386dc95db0fe400d8a6d05de263a55ec3d9284d2ade2e48da68c1f0f5cafc401b915a183c00d9443250d29b61ed924a94d7038c15c437986f24a62533d0b704ea09e4130917294bf17242e28a6c94b71d3c14d4a5787ba1e42529c3bb275129167fb84410ede44aa520d1f50daa47aa35fc3d70d7e03d48d3499b8746266a511c55902f528762d184e302a652ca50bc3e9233d23b6476958c941f46648c5843f2325282e1db939494130f5427d49f983ea1f463238d96880f101c20187d093c71e7c2f949df881a24962b0876e87f344fc4ef83f91249277e89f8925227e45c4216856512b756044ad49d9a226405c89549afa29e22424cdc02b057526268e191db087e47ca4bdc145018e0772490c92112b525de1bc8dcc91730b34b08487790ee1d7445c462b8c5629c24a8c5c91399250e01583a307220aea477c8ef13451f462de87d0925f0eec1f64925829226fa37fc0a509ad052607986ff029251e44a6892b1336265c4d1835f075657f43ea46ffa8f203cc30a860f004a006c1f0872d0dfe0b8c3c8819b0d9253ac4d182f31311232e4a689c5132e00841d9895b2c0626bc4a68407080603942de84bb0d36574237fc5c70f3205240799479129a232c2038403138a265c49783b32ba2256cb01869b01c64a9c4d7414981e61d7c30a860f0c0e009400d80130dfe0e241c783c102921cb435a92bd0336174c3e985490f2e1d2c0bb832d271e4f6a0a4c0f328f2253437f83c307822494012801b033225dc4bd8148924b254401089248dff03cca3c894d0dfe1e644a1875f0c1e181c012801b00260f8439686b5257a0bf40cd85490e96))) (q (ReplayFast.packedGroup 6 0x9ec903818d171a32040fd840f04f909ee28b81c3257509265f88237861e09ec7644205873e0e641a8867500560a5c1c8832904ce3c24774825d040a31e42078236840b36a42218f4a80cb0814207874b1daa08141cc839f069e019413386750492130403782e5061e08dc78442e580560e7c1c8832907320d3c60b818d05264f82124c02b073e0e441948399069e019412482e5061e305c0c6804f0a2e22fc0bd8179002e1d0c9e6829717e10b96015839f07220ca47848e6304ba0ce40d78b3c849309240e48d7f0c02155c9ad425d80563c2476183131f350926037855f2b6e180497c42058cea0b9410241d980f21d14124805f00f60914133867500560e441cc839f06a20a4c12e8e7103b201a49f083271c3639b473a954b1d3507660ec92b508d509761fb8078849301ec12282670cea01e401583a307320e7c3a2874b06a20a4c16d8e711cea00ac1cf83910652092463882c91bd10926015833b1d863e6c7078313059231ba02fc24500f601e43b78249005639c47368e751bd2189c02f825d08b1092603d824504ce19d40158249052e1dbc03c8e711cea185422cc7451d350dde2ce85c91ba1092603d824504ce19d403c802b07220e7c034829327c209221acd21b16a22b6c0f88bbe84930c9c63e874b03190916124807b0cea1dbc22c824506ed09f6015827d08863bd475784651c5206e49f7427d805636046c48d7704fa06d49f7424986b201e403d937b0cea1d8c2f88559040a4bec31f82488ec70e441cc83ed0fb51d4e0f6865686ef1d8c3af900486b301e403d937b0eba1d7c1ac81d8848b01e403d937b0cea0e441cc875d0ebe09141f683771eea1eb4015839f072201e43a5832900f61d742f885650a9e15640ec8b2d1936326463e8a1d1939192627185918b4652ca1bbc39907220fb4122807900da00ac1d183910eba1d7c3d68565016200fc15c424580f201ec12182450ea60e8c1cc82e107ee19d4015829b04820e7c1c8874b065215fc1f68377038e4f3408f81ed02f215643ed437780260e641c883ed01e21d843b182110c3a00ac1cf80790e960ca403d937b0b2215fc0c692070fb615942ac86490c7e011405683770831192633a802b0eba1d7c32482050d3633b46778cd1174a0f541da85cf0f911f6e03c875d0ebe1eb23a9c0130ec21d8c10882450ea618723ddc04508311d4e3af924488cb00ac77a827d1d5d070609c81c10082119239fc33918f119be46d87c51b2d099e015866f04ce3a9a337c02b04fa09c475146378f8e18ae1ad93a084cf09f41338ec884f70cf4721407b84f601ea156c7630eba18d4358427b8e9e01e20c6c02b031a3a9c76083151c39063697f8313062e3882094c06d051a4f8208ec665051a3d32047c1ab162501ee03c807b011e00ac1cf8391064e3bf41cc8e8907da0fa460c408f811e00ac0c68293038e0e44036802b07460b9408e8efd1d120fa41cc839107da3a2477e8399073e1dbc10288e10a7614f47bb83531cae0cf4614407b80563aec77e808f031a5094149806d062238c41c8839907da071c74483e900563aec1888e3100820c2c056827b023e01ec09481391cae06bc58b427b80560e8c1c882b8831b00ac75d8efd04ea0e441cc839f1d120fb41f4874b06523dcc1898c7a811f00ac75d8efd04ea0e441cf8d99053600bc3a583291ee60c4c34c8c7d10021b2c04782e526f622e2047cd9900563aec77e82750ec61d7c76c8059011e10ec7bb8f6f04f6199c79d961b031909ee76c802b1d7600bc77e827b1056395c0d883390e7a0ab47b9461f809e18aa2c3c0592b4513066938d9488b33a4436a8e8886ef047c25c42e580560e8c1c882b9083a266a0f2c6bb0d6e332208ec2b900f704947b240799e1a11646d6807b03ca3dec03c82e500563b14313827b005e110c9a588a725460dda03cc02b1d8a07947bd862700f601e478684591b5a09ec7cf864f023a4dec7a7844309824d2c0d281b1036e22947338e3d25de04e443e9560823b07947cf87511ef63c340158ec508b236b413d8eed052e047430a880f088a4a8c7988a93254238f20f2c61f002601ec03c8f0d00563b1422c8dad04f600bc3b1839f0b1a1d347ce869910021b2c08e8eed042219948b2825a80f701ec0f28f4f11c219c41cc839f2b8e55c20f2c01300f60844015876307461d841c881e51ef6199430e863505750dde43b821a83cb00ac76284591b5a3c3426081b91d3d01ee1998f0d00563b1422c8dad04f600bc1cc839f1dda0d441a7882b06ed01e6786802b1d8a11646d6827b005e0e641cf81e50666161c03d8eed069e01e41bbcf4f1d66203c95186991f3a1cfc43b93531ef501ee0f28f0d00563b1422c8dad04f61d8c3b0824700f6094c7a787db06ee3dec2218bf486ef3c340158ec508b236b413d8391073e18dc31c957b1f3a0ddc1898c7c8b0f0e641cf835105a701dc1a941e59e1a00ac76284591b5a09ec3b187610b0e16340f2807b00ee3d3c73381b105a63e7c2a1833d0a523224687824b06ee110c3ed86391ef50b4e03d8f4f1b5a00ac762874709823dea0f2c1e51f3e0b4c172c0651e9d0b4e776865d03ca3e7c786802b1d8a11646d6827b005e1d843af87411f3a1a6440086cb031a12bc73380710a7e384439d82d30cce3e620f2ceed00a63c340158ec508b236b413d802f0ec6) (q (ReplayFast.packedGroup 6 0x20643f68a06903320640a98857829e25d240cd0750dde26c2055c5f50156072c48d88190ab217d40e587ed14b920662b28011004615640bd81e9039629445088565129e1824008841f14ba054c8348561081a28fa2fac5f51032255c0f9899e903315944934763841e3f1c7d1934f1fa213f450342658022008c0bd86090c361c2c49e8a3f140628ec0a98818815702ac084856526921594308821100220064011820f0a9e15843a2874f033602b421c835504ca55d44eb89d30d1902ae05585f58b661594008802301ff15640bd83c5240d02ae0558565266204240118565002205d40e586110c12006430d85590a9e158438585b70872270405693c101fe23c448190750dde280a07fca250ec6281a055c565266204240088019003e174405585f30ac216bc05680ef01fe3f5a2dbc5650bea2512055c56501564cc42e885590c12186c0e5870b0b6e042400880191266133c05688570e8e55d242bc6170c22215a499c109125b158426d45b7804600440ba820f125a16dc4e840ab8c22182412f80ab0ac21a22055c1090aca004400c825f01560844107933104c9215e3c989330f1d09ce5009439143d09961398fc121fa09948774311a1e6443c188885692b70d6c4ad49838c2e18243fc83c50d62560a4c0c211042a458a4b7c2f312ca26124b6c2ed05e6273c4b2c0a32295256e75e93a292ab2534496495191a61fcc1d993b92442455a4a6c2110022006410793cb28491d8e52e89750ec629824a4c3d11391251e17d925892770f44484493387c61b22484c881243e023242bc3131d511fb60e58957132650dc4e045f5839624c44a794371245072e30880190046186c2b285590a9e158427884391276072c2fa8857129224c4008802302f616c43ae94991246055c21187ec90af15942ac854f0ac224ec0e585f50c1200449e0861b004613c40bd85b10eba526442b88f182a2054c4b248578032184421c88570fdb389c8468617003e1fb242bc8570c2e007c4788e230fda4222478c0190046103447884d3033641740d7908091e3108c52348578c2e007c70c906d0fdb1794a5645f582120044011817b041e280c49e8a3d02a6138ca4c85f512de0ec43b786fb20c60c4c3f645f5947a138c49e8a030032184421c8011004605eca4c896f0ede0ec40a98211041e1bec831906520d60c4c2c3805904ca197442b92ea8397156430480110ac24f04011856502f61e9400c820f015a526449988f1127a17d4484896f03e241a48068fa320c6033404081ca91e31e942b280230ab25264499856100220064056893b0c22153c21c8609278205ec1078903126223c44918157128e25342209069022e403a4a6d06b022e4042481c20f1206054c4a3894d20d606e483f494d888241a40dc907c928f3eac7d48fa5087e3ebc3a68fa706263eca481c90312ca020c0f89364927715644d849338dba4db20cac195278d24ae4749298924b0ec40f99430924324841af835b126d24864988363140123ee0088023042a083c19483270e0a05da477c1cf0eba0f2491c410b82163f52476c94f14220da451948cb8e8e0d42462c211041e439c13090f486370d6c18d40a18142088414848b984824af2170c2e104ba0b6a1fbc33d07ed22ce00a800b01dd225e399952090fb1abc6ed48778eaa168c3d7484b892615d428044818b96108c26642ab85561202415c5d113c5209e2e28408902b17242cc927d1101145615185148fb70a8c940851585b648dc28a82b88f9317443d183dd0f251ec634d92d28ec70f443a9c1f3075616aca18473f8ba216c43c9817f0f291cde1e887828df716940ab88268ccf0abc15983a6811f0c44047461d8ef215e42c087932472099a30ac26b087503f603980fc8beb280c0a7896e8b270f1c9df86fd24de1a9403d417f8cce49bc348817e8a271cb44f744c180aa366a235c075252d1196348866900f511662d784d30be50fde44b852910950fd60258e01083e0e8e321877c873f1a4c05f84868027004c37d439980263bba1c8c0131c890d5e0098e8e869f004c1fa4339802637aa187c0131d590be60098e3485cb004c6e442cd80261cda13ec0130f61099e00985f484bb004caae42498026164a122c0131b8108de009949e840b004ca4341d9802636fa0e3c01326490636009931082ff004c0bf407b80261872013c013004d01e62e9872b0f1d0196021851280bf01e403d8675048a017c3a2874b049201940c68f09176e103c1ab806f1cc63ba419c82e4831b1d14102406580f201ec122805f03b2092413e80650be2071c0c68d89088a3bc20c6c24900be01ec12281d900f201942f8827d038e0b34133818d073e0e64386835117e227c411b41c784ce0e441cc857f05f206340e380b307da04943a9418d8e1a0e7c1cc835100560e4419482670afe481c0c6825d190207ec5c642f980560e7c1c883290afe16347838ef1087e3bd403793e10a3a06349e88e2084fb19d4015829284bb00ac1cf83910652099c2bf858d0a3a063412e8e1d1c3e38e4712803d06760be212ec02b036a4fbc7518eab1d820cecaf9424980f6091433a802b052609f4015839f07220ca403c807b048a099c1cc87b3069e09243a28e631e123ba412e873e84fb00ac1cf8391065201e403d824500be076403285f104ce19d41cc857f052e1d141a882050492) (ReplayFast.packedGroup 6 0x661e386af279d004601180190022260c04180ff015603bc4c5408387720efc4c18082803300640084083839616da011c3c7126a008a00cc019020e0b141768082815702ac49e41078032084c10786110b6e041cac180ff0d3600a40114107877e072a011c213042a099415b40198772560c34d802904e6529c07f89830422008cacb88d111be0bbc77d891c8023084c10a801900220ee4ac1869b0052065408382b6832b185c30483b92b06084c10782b90a7e0652139c213042a1d7c1ee83a6832b06544fb83cb04230bbc48d41958426083c1dc82b9018e560c34d84b312c203fc011c2ef11e9004600c8213041e008cac182bd241a0ea41e383c5002209cc041c98f120d00464c980c712ae24cc04182eb079e0b9c0ca80e7002208444f2896511d908460e680c70422083c3aa87590fe21fec46e8833061a0c4c41782c721c906564998957041e246c48a88c51209020e4998957041e020a011c01900460f9c083819487cf1a6c0148213042a0adc0cac19505da263c47f42b78eba4ec20cac0ff077e264c17680ff077e083c10986111266255c041c9f713ea23140ca89e880471a6c30b86090106008c51983e70d61008e15b869b0052084c10a802281071a6c00c8213041e0ae41e383c5077e28cc4b48a010b56565c46d87c51b2624dc4f5898f05d2241c4b289d48033084c107801901de186c30889690db217d40738a3305723af42d583bf01051b6613986170c12084c10786d905720f1c35846d9841e084c308896904e61a6c0148215018e0adc2598a3300471d740114273841e084c30889692b060af490683c7018e039c51987590ff62374139461b8426083c48388ef1466186cac1920d078a25a475e85ab010722440419209145d186e483869b11de28cc30b86090422084c10786b105ea27541f382b907120f1416e89690d663af445886d90cea50921f3c0c701da12cc4b443cb877203fa077c21114da186c3af945a8033084c107878d00320f2c1f380ef11ee255c1e2958305721a6c06380ed12121da446c886311f61d8c49f48fb8d360db44a689db0ec7169c98340ef879600640ea80ef0ec624c4484476393260d9c1b48954879700643b181d501de1d8c00c88fb07120f2cac1869b015e242247dc01926291d8e00c86170c12084c10788f712ae0f14ac182b90a7f03b435842d19d7220ea00cc213041e184400c89568047041c1d340198032084c10a820f00461d741e385f52b060ae44d5869b018e16a401495bf2b69008e10782130c2224cc4e089bb1d7a16acaf34019841e084c30883e504220064011821511f61d8c4c093450a7e066a00fc3e3074d004600880190046007cada82d10b3e292a3c6c96f0f1a03bc484893312ae083c4988993118a0bdc48a8905832a2412462c3ad12b51e36109820f078a0ae407695830c2e182447b86b08ed3004400c8023042a083c00f876929561b9c2ce85a70652072c5254611878a29aa165c5c92c05086601a92e70431099608394a7132e266a083c5f511ee529c1c488c504ca25f43c6810707be0b2c4d586112892255a308c3cb0712084c10782d1018e0ae2165c96d05961c044e942cb842a083c4b6832913a5041e30b86110d8a084400c801f020e262c87f9039059640ba3c6c97d04ca084400c801f07c60f843c68107129e43fc4ae494f84ca23141e58389294e23dc1088213041e40e4817894f059617d4a2482b912da25844f980c705a125f6a53899e92db084c10a896528de1d8a4aec3e31315253e4ea82ed139d0b462d495b484cb0e244cb88c5294e23dc132896513aa25744a7896513c207ec1c490a113ba16941d68213041e25b41f186dd057256f44ed80c7135e356a132d0a1129e265ca53801100460854107897d02ee41e416882649347440c13090f29337253c2db48c5a94e23dc108820f129e51242db88c504ea09a48724997a89223de47b88ef85ee23ba4a2c701084d23be4cf894511de0f6c177898a928b25143ae861b87b6186a4a2c94f1376265c6d183cb07ba262c4e4894512ad265e0fc8956931f0bdc17789ea930b1fcc4488d5a92eb0ec430c49518ba21e524a4c4f11f0903be008801f129217d4077494fa5a2072a4a4c213041e0f1c15c49458b3e57e249ec99f11ee080c4dd4927875a16a40ef419592ae264c0088023032a06941b4814f02ea419a0cac211127a0654493493d8422085449e872d07c20d4249ec99312ae2524ad8893307ca083c49e883b0f5a254249ec59f075a0fac9dc92f492630efc49846fb89c61bea49ad57d2b0524ce1f280ab8156159447dc3bf11f524c610a820f12470ca429c832692130bdc48d438192120e048e5492185f6472a481c59d1e3523c61d6922f2449215e0c0852c903317243c247ed8f3635a2132c7ed04ca25123f6c8f110ae281a367c5bf0d9d1d8e49089fd14260da449a461b842608541dc95832afa0e9a2fac6af078e560a2dbd1531375099649881571245072e8a880aa823706d47d040838156159400880230772020c2d98a23240d020e08d80230aca00440ba80ab0f56072c30480190c36083c2ac85610e1609949e080ad0ec623dc04193511261046e05583b9039603fe30b86090426083cac1811b057102ae2b28011004602ac2d980fe815702ac2fa85650396182400880230c3605d42ac870b0b6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44172413580220b3208cc01104cd0456008824482270044a92410f802208da085c011040901ee008807a804f0044013406380c64e62080c3e307c2095a07ec3c10e85027e1e480fe811702e410c40898d4202ba033c59d27d6220202ecc910b29016e1f1895080b340f4085901c80ab08ac1cc40518532010c149403d86960d241d34035826a0174004402f80b244e40179119006a11147e99131087e00f4892403580b6440402c91390daa45043358101016e1a4401a82d70d9100d602c9139006a44c422b91250ca245242f88101005e44640288fd30062015474a8e99207613043e687cb24da4bbc26184bf1c2a3cbcab084890b42138c26e942f018e049a02dd131006a016c22b912480b701447e98059227200bc88c80551d2a3a6402d83352219016e02c91390116015602c9139050a3f4c028c763006b00d47e9805100b20a1489c405180a222ac9b588a50d960154892802f223200d47e9803100b244e4260903b256a3ac48a08671033e440202ac02f223200d47e9803100b244e402d9601114e22ac936936b1e5e0224244810900cd0146017911900b244e4312934b0cfa449402c91390ca6014201ac09f220201b408793e120ee00d407e912500b244e401791192c02229c9368d8700a9043e01a80fd224a027c880828921e2016489c802f223258042c388a6806b016401a913881fb014404fc059227209b4017911900b244e404f903b0c4a35e436588a5116d027e898812309be17c48a4408b805e446431288b680cf136c898402f805e019c390913880cf44c4231802f009e145ca4b808a80ab45143a5914880a34dec880403585064432017d13100b244e401790f101160144aab402f80aa40ec02c8067013e02dc7e9802f220244e401a91250886016c8988daf0daa406c8a080bd024203f201ac02f220244e401a867105ae4e6a033d139011623f4898405580aa019c7e984672261019e02a843d00ce43c402c913904f241dc01c88030981040602c809f8dae44e202ac06721e2016489c809f1fa6015436b80b7083a406c6d781010daa110c00591410fd6449204fc0450202027c80d410184f2189c08780b904321b5c2449167016d027e20e808b8dae02da033c0592272014436b80b72aae44c202cc74f229100f610a80358daa4502017c035224a00bc7e9806f226208548a0929f0daa44e2017c035224a00bc02c9119011644e433191310f6e506c859903b00ce044c01e901a811700d489286d701161b5405b82c512be450202cc059006a4494130809f2272155421d8d79228240ec95a844f2261027e01a9125013e40eca0d9130813f00d489284530cc600bcae390b3053e4432033c035224a09840338184811709842aa84bc80cf0b2402c8e971d36200440486cb26d610ec11d84c12282192c21e91310cce4d6c29b96050956135a01ec2c904c20dcc05c959f100100d610b808b013e10f401a8fd3005e11048989119286a18e4390901b20ee04647e98233221a0a440db93ed18e6450201ac09f087a022c32e806704c2040488c803d226200d48868115101e4a8c34c83ee822b08ec6c584af058a40ec859806905424532080c101006a44c2080c08b0c72027c21e8045278213cc130914d26ee1c84859910d228a41dc01c81350356056204fc08b042e027c7e991310202446447e943505790406045809f1fa6108413081150ed1027e045865d00ce00bc898809f2036057c08c84350c5a0ea416280b72702450204fc02f01160984a1a91190c66504432e80670d9608ec6c582c503b640ea045c0672272189c04f81011fa6057c0459130820344e404f86d504c23a5474c91310202559440088090dae1b2c97792a5016e35e498e88fd0b964464a7e88830865027e89c865d04c2085c119843d088610fc7e99131223200d40808045013e5594034880120761b2c6c54101a272085c119901b011610f4221843f1fa6446401a803f0952027c45994550b720f1428b92068117406c313865d00ce09840e08fd3005e1dec3658f1f097a40ec1628121017a040403890b306ea084c045477b805e189ca0841c18c4e09849aa86cb275635e481d40358cba09840928123203640ec01a8d8b10225834407848922324a8c6b1888b227104560e09077022a0fbe3a691448383197403381c1101e214494483ef26391da689290b304c24434b05888c8b0f4a8c0c243a98b0e4c2c1d4476388e244c239fc36510391b6600592968ccf02fc24e8b308c370f24ac744a588364f04252849b0a16165230bc043280518565c38881170118260e88237032d17d66cb926708a916de5ff8bf70a7f169c350884d0ed90a1e5b9828717e5021e04380008a270f7c15182db049a1d741e38513046e07449fb4513878e1d741ef82a3032e4afc3ed44a38ba61cac3cc83e30f2511d6450948088b700ac333445583ea1f920eec5a503b900ee01d845487cf0d7ca0943cb80564f921d4c0590c290e7e0f9922486270f6495e412988ea04a2187c6332bd50c361d695fa843b0c5c10e42c78f3e144a139c4a3073d019631d806484cb1a9c6f1421588b62032109c261284103a6074830e84230f14a29420f9fb23f9a0e5c39d1ec1057e01a815e82df360c0b741958c6a3d52083d1b92a1903fe3cc90a081df05a49d740ab87ba1e8417140838ef61772011c79b0e7d) (ReplayFast.packedGroup 6 0x29321ccc3991419130e4d989c301c6533432a44bd8b32166c521445d88a210620f4c0db0b7a117441a80e5243a49440f48145138610044d985911329117606d845d01de26cc4e193b70ca90e662d1839888bb036c22e8d7129b6051425e85c5097f0fec2009409136512f601189170f4e3dc222ec02308ba28c425e855514dd12f601189170f323dc222ec0db034a117425e8599097e28dc2e285d9111e49cc28244bf8b3217141fd84010bb222443cc88710b2635a222ec0db097e4f8c22e44bf840623e222ec5550b8a0fec20082f7123e243c3cc8599081235a444886e72ad9036e06d8928883f0eeca3540db81b625621c2c40107fe17741c2888f06fe0df441840db8a3e07b42e2845d083e036c4d084c3136613cc10085c5097e166c4e189ad29be191a279cd831329130e10083fb08020ffc3aa859d075e4e441c286511cee06ac28b8e16897f0eac1b4838588020ffc0418383070a4e4206dc3bb01b6481c2dc89b281b717141fd83ff097e036c93189b3135a16e42cd9261018e119e23385d8897f05c44d940db828a06041dd81830b8a26cc47c89990b72360c99a81ff24c2265406384bf135a036c013856b03fe10041fe888f112621e43f7953d037e1c34a7c8986897f0fec1ff859b0bba119e485849288bb107c0f6895908ba07fc4d9953b11f111760f685c507fa100429687c1112615aa20fc02308ce26f21fac3c90b7e0fd4367804f08ba107c31f861a88cf166423385cd0eae0fec200867109861a6425f886f0a11130e279851f00460fec1fe84c31e2a3c3c22b8568898713cc28f802307fa19f42618f328cfb118c279851f004615a2338c4670b321734279851f0bb6223c34c865180460fec1fe8e7d098639da2eac59907f61004aff81452801119e01183fb07fe119c4de895903fe1714100859911f2268493189ad0baa124c24880c724a21a844e145d587f610041fe885d10c221e4439852d0a13069c280446792b2119c4e189cb0b46008c20083fd137a17141cc8827132a223c43c852d0302060c35a8998898711442b4446787f610042df83c903da17142cc95db0ba907b601189bc805b0fec20083ff0a11008e338802d0046272c24c867d0f9100b6011865107f610043ab86710b9a00b40e685a50d3221bc0f6850109fe1c540a281570dce26643668994805b256401685af08ce19c42e686bf0d7900b6233802d138626b423380230ca20fec20084c310c221cc4ac85b326764b12261c3fb07fe522a016c023005a1b9c6b6869b0ca20fec20083ff09fe21d443184911359119e33885cd07fa0ffc233886f24e6130a233c6710b9a0ff41ff846710fe1f0c26144678ca2168c2cb86710b9a1afc01183fb08020ff429587150d920ef401686e708ce0514962939512cd1b264bf94c114351afe3d580228d7b008c32883fb08020ff496283bb028a4e54280886f10f214ac38a89988cfb1acc386867c8d3310041ff87570b9a20c233ec40107fa0ffc2e584c72a0614aa0f6c40107fa07b2287c5e50b664b1423081cf0ebe1264333850e8ce3153c4db46518ab226ca2c3c7a90db914262d084138926104c28040238046268225fc40107fa1422011c5650c8e12fc3288555004616bc269882b1395008e01189710ab2161c52146518c8e008c4a084d30b5e20ac2aa8952897f1564328854f0ce2295453185cd097d19c601189ad29be1d0c4e183c10cab168c1cc89948ca3008c2e8879f08b226b2325c05f0b29191e17b88f88a271e9436e44bf87fa0ffc25f4507a6b64a5c300800b083512ae3e383f887330fec20088810dde4bf20f6c39928ad008e1fd83ff0046144c4e14023804625640f694fb136507b60118959079216cc903814503da031c1fd840107fe1684249885d10c2237c439935d0a0e272c37387ec8047008c2d481cd13960f443ab840107fe173c255463387a22492137c6d90831008e01183e305da2632011c26f13860f1c011426f87f60ffc137462d87c6008a30bcdcd2986234230ac6b71de518260f988f08bab4cec9034513875e169c2894537875e169c29b45938dce13fa2c3c3fb080216940a88655073d15561e8929910d6141229bc3fb07fe144e35094928a130e6443d852c8a0b173c1fe83ff09871adc26344c19492537c4bc44bfa6ba1adc90144bd9272289c9f1896a895f1a84acb426f8d4209ba255c7d7125506fe040836b037d129e1db931888cf14142b6850888cb0f0c38081a088a70454a13444fa66e1c246f3443b9a9e355c5f494371a0510d630a8b7688670bf435e44218c1e15bc35f43ef85ca0ea6933897487330ffc20087ae86eb0f7ca744373876a57421abc8810b22236c2b8886508110d3e882910b087e441a1a5c5b10ef90d263118e4c832b1a0410f920d032a1e2415386f900f50ce62538fd8866b191c57042e58b36228a166c2a9018905d6013817502f60364a9142a1809a1bda14fc3c503d90a261f1924a84cf1e8452b42618f3e181a122c7150e6d08ee11d8245160a055c5af4245829e054c5e6423b974a2d040a88cea846f0c5c793821a84330a2430b40118022144a109c0110c110816008846482ff00440bf41db8022164a011c0110045011e0088046838300442ea40df8022037a079c01101e5004e0088012833f00441ab418580220d3a0afc011067103a600880e882b3)) (q (ReplayFast.packedGroup 6 0x1c842ab823e8e43155c39088ad2a851c8637b8721153e1fe455480ab2b4a2acc2cd80248e4307fc2ab86f985de2c4237bc5572a851b6615c82bd0c6a1ffa366d23f156d1b2e1af89208d93170ca34832c8d7f087c91682bd0ee2396a35ed2c9156d1a6600b800b02f519f60d490848ce3197c16f46558b7e1852328c6b7234d191e12094668c7f0f1c85046378dfa0462132c26500f5186e08c95d48c2b1e6437e81db277e057c39495d48bff1c8c0af45fd8b3e166c5e945fb8b3606222eac6ab0d4a01ea2c9c7011b8916462e380f50aab1aec265454791360eac31b438587f622b41c243fb87f62ab2255c89111364ee4255453787620782272c3c52a3912fe25f84e48a3b1fcc9094515843e0a5c3a4832c84c702cc131450f8b9e3bca284c3d1079a3472282c761257d00d61e88c66800b001401a44ff800a5322279c0050f790026002800889cb001444244c3800a17fa260c005113912fe00287b8897b1b5c7bc4491829e054467b44678d42169c983885d10c6237c46c8977253111462d58d9288930ebc1a6440191a651d21ffc3b32c050ff62cf8be287f70bdc61f4399a48222421c2caad05de303a189c2fd17150c1691b82b90a2a0c1422d42d1a05611842d981cf0ebe174424c87c927ba199c28794c50b290b2e55e95a106250b0e1df821f05fa248a138c7ab28b907b636e82c3084d07a61b986d32b19062635b958c82cb0a8c43e40218f525172002c021059607b42cf81cd08020ffc00289b704e2270c3aa8398800b00840f489a105a20b2c0f6859f0bfa001420085fb07fa17143f28385111e224443c87f30a5a54f42f1833d02ca0622138c54905a2272c3cc82cb136609c44ca83c303da0fec2e3840887f707a44d082d113960b2c1388995004207b42cf83fb080222443f988710bc613fc0a286e706560e4c17141e988920f9416580ab03d226da224c2d113950d362e39602862f0f1c36e84171fb2190c3bb42d183da00842cf82cb08020ffca8395e685970b2c01081ed03f610041ff89a113961724a8388e31b4e22b44c642cb804207b40fd94791341099e38286cc83d32684165802103da167c16885db0e1a223c133927303d10b4601081ed0b3e10041fe834d2a790b2e2e381ec84e307b401093ad02ae1fd443984c284931cbc392807a82df0ef43ce877882d30f1407181ee805b0b44046402387660b2a010c02d12b2008c0f68021136e05a42ab892882d326dc2ce85c90eae0fec20083fd07fe05a412493910bba0df444888d30ed609c49318e771cfa11440b785351cd250f470b8317132909c62ce85dd112a216c1fd83fd11f211242a989a4849307fc47c80e324c216e42e4850482d305a42ce84010b920ffc3ab939106fa0ddc1c182098da613ea0b4c2011341008601681690042252c53481ed00462564124891303fe17241388a55255a0822124c02d12b2008c0f6802114d209242604271a9aa15545154249879217241fd83ff0b3609242ec849114a900860b4802303da256401089c304e224a423394d51365119e2e48849132a054c1044271a4a2031c2e483fb07fe24a40ff88f924c626b42cd84668043270c0b4802303da256425e84bf04e20084101820129be23ca261c3fb08021664280427187a205142e483fb07fe130c2cd85d91122217c138442d8d3610b2261c941040208242b58a43113611743e3808d140912fe01181ed12b212fc510859b079217241fd83ff0492176451384919122217c3d88490897f256492880ed12b112f6a6d895882d3008c0f689590b9212f40a28169097d12f6a6d89c284130fec200859904121022249c3ab0c29117627285b90a8e1c2499b81731be2107428e442da96a1d2c30d41e98d6607a2102c3cd0105008e4ac802d040a272c01189b701562682011c9c300460bdc4de85370b3a26dc47c89ad085a0e243a1442d8b8e1cac2e987970d66219c0f443998b8e4e42102c2050f32272a102c9cb136e35a4a5a83c92142081470092508493166c1fd83ff049209c6a78849284930fec200886110e610b2102c6f50c7a17f41fd80050bf60ff439582e300f20f8c1028249270246d48bb91af0e3223248c48817067609c494441e987fa0ffc263402d805a25620b2c7e9118e1c6a06dc2030ad500b60f680db03d2130c0b2802d29b617141fd8401028a05a425e9401148500b606d81e909860594a6d814502d24944063802d136505964e184f302ca0e6422e85c50b2224341fd83ff0a1116462e284f307f60ffc17b8a210a131764448885f078a535c249445d8732270c0118a4d0a6e28c21ccc165138613cc01183fb07fe57fc0638399149a124c0118d7114b20fec200885d10c2237c43984ff0dce1bbc4b18a0d14de1b345538a18873305944e184f3135a1714aff80c707f60ffc2334165938613cc1fd83ff028a05a40b28509018e0e642e2845d08ce290a22ec3990b8a13cc2c84399804629640168a4c82cb059c0b48023073205a40b2814509e61d541fd840107fa0ffc2e28593121e289c10193911cee117473e45938b8a16461fd8401280114264e1816702d2008c284839987322962284c1690b8a14162ea89b28987036c26180e3203d13ce011859d0b4e2932261c0db03d2130c25e81ed1366536c9288145018e0fec200850110ea218c96c89ac897b008c25e8a590b42) (q (ReplayFast.packedGroup 6 0xa4a01dc03b0e3e51742a4823e850300a438c8196847f00ec38f94cb00760c3c11f87a70f3a482444888d305011476469851c85031ee4558426b850245d41358fe885030a043fd471f90aa1c7a385c70b0ea11476a3a851c90bb166c30748558a9208fc187803b01561e9c3ce8a9f0c1e2aca33ec67d218520760e382b88d8f1a4432f86c681d70a8c07582a32492090c0af83070a951f3e62887cf25311c6634d95ae8aef167c2bb46c98c6a4f22341ccab17162e6a270c2a50189136610f86c888cf0afc32086b0861f154c187823f06790c3e01d88ad061e00ec3d3854917be1d3c2a9855701560ee411f85d72752119c05984d9299e207226ccf5d0e31119e11f830f0076155c2a984e107720fb41ca839327521e9c2a4874f0e9602ac2eb8d8f02f2119c075914d015a01b426f84d888cf0a6c14c94450bee1a0c233481183623e8a270c5d709c220449f492352acd01a603980690531161615183b928fe496a25dc5790b0a12ea428c601270d213652088358da61b5c8f6480b83a2202a40ec4df2ae5205e43682bc902b087c72d922c902355cc80588b31ec90c3e01d94a7061d20062ce859b16c9119e60d8c4918a22054627430f8ff2175c26e84670a92351c01d94cb0156041411f81032016411c063830e8ff709a47f147199802183c5f64641857e190415c44678ff200ec45684668e07171c1ff4467807602ac11f85d709ba040c81a80f5004730546098c030046302a187cc151826119c3fd429f8c1e31820a3c59f028d087610e913a841f0534569403b80761c7a029c739207900ee2a4820f0aa6175c01d87ad128a1c043b28052841f154c01d829f0e2213ac0af8703045a0a8c1df823f0bae137c000820f0d5a0aea107c72b0efe0c2c28f820f005e44bc88986db061e20049cf87190c9e1d3c894480d919e23a23b8c40924ce2b8214fc29f154a154c2eb829f047e040c26f90350e7303d4603462f876a0d32029c03b061608fc28f85d709c2083c89791130c5e1d143a7802f221244a436d864f00a61bc238fc23f0aa60cf214fc23f0aa60a7c19ec5d728c50a7e2a9829f007625142ab84eb05ee0efc11f85d70f5a174c26f8e83221229d41b18aa305fa1ce41f085ed1d9e3b4c0c6429f853e0bdc01d830b047e147c2eb85490aa61dc4270820f0e8a1d2c3a7856b225e444c01791092252224436d864f0fe6234c4068053916a22ec99592ef273e4a9445380530e3e447419e853d2155203631795d727ce1bc42f194ab0d422a52404c3af2c05200e2eb8df8841f105c321820e8fff0f441e68c368ff7302c3078c5a891b1ec470240cd8b3e07342e38619019a11e47b4837f091a4b6201dc55300751fb60c48b888fd3174c3cc92d683d3167c0f447db987a30649d68b7a8077152401d433b8b3a167c5e4403b8076175c14f823f0fb61e6419d47db8dba497a3dfc59f0b322e0210ec43f224d00ee2eb829f047e147c26f91330f5a1dfc395802f0f7e12242ab874f0e9605e4894912f20da188c32786db0e32230493692a300760874889944500011efe2eb829f047e137c89987ad0e5600bc3bf851f0aae1d3c3a58179225244bc884906d0c9e1b6c18a871911824a8c995821d27ce000429a91128f7b34146a893ad17d50cee2ab814906751ca63948af68f6f01148b347718bae497a397ca91275a2b1a394ca9b15a250dc57c468d851e0af2341c68d0e5210fc3414729a23e11147e4468da22244542218fc68ce719cc3d8465986b6251a19dc1790bae147c270872920da1d143d6874f0e9608ec0178765225244bc884864f0c461b6c18a86f1116a22f49cf87bf0e3e2a4c19e833b000242ac87d85352c1214f42da45f98d1a01141a7454b8ee2037401345238a462a5c541814f15991366899906d21f642ac3a7874b225244bc2929108803f1d7c151801e885f1a84a55442d8b8e132a1fbc2bf057a01340e3429f8a9210b4395877f078a08fc2eb851f0aa60a7c29e87f9005e1364899911d0e961d3c32c912f22521b6c38c88c1118e221c93688551152014c88988bf28aa079a029c43f2c0238dc217956104be41b402993e11f950a7e2a9842d0e561dfc11f85d70a3e0a7c9bd87f9005e136487d913321560d043a785f922524424464881726e10a7e2a9842d047e0a7c07694550bae154c26c872b0e5242ac889911d005e1d2c3a78659225e44a488486db087e0fda14fc5d30e560a7c2a1445d8d2a0304243442d8e5e2acc39787f90f6e10b43de845d0b9208fc2a581890b362b2c54087d787561adc1b48ef28f9b20f44328d5a8f972bbc0c447bd885a1cbc3fc8aef047e06223dbc72f0f6e2aca3dccaab11022a823dbc72f0ff208fc2168ab10b920ebcb018aa88e4b0ebc1e68724853f15ec14f47b18d5a1a9c03d47718ee2009a3cec59d0b322bd23c6c3d101191e2615182b88efb0df443b477b8e960caa39ec73d06550c7e015831e8b6b3fd42da891923591dde1b1836919b50d5e0a983568e1718043854771838e48ca06cc2a3245a025c79c80d8812f087c04b94f28c570eac315476986060ada06cc0d9004d1d8e6968d29110233723b0c35b169d1cbe17b842d988a1fe461d859b047e228c448885f0bae1ca43d69251018e30ec21687068e53523489947258b8e1c8e1b180828e4316642cd8c52846b08d41a1423f8bae) (ReplayFast.packedGroup 6 0x2dfc2eb801b0b3e316c2518c59121e1c94616490f8b3e175c00d8c5b0ebe011caf488fa921b05d45bf89090bae05d4476801b1217167c0c4490991da05d461d4907879a1822482c36319a523fe1ed892e810302041b281bc91fb1e9c87048fb96fe364c60e44978b362a6c24b8af691f30bcc55c47198b3608040c445fb86be06ea224c225053505d601d88ed004617ec0ba88f7103505d60ba85fb11da2c5c01184a308922c8a2a3c5c70a8e356a2fdc17511da23e438c817511da2c5c2fd8b2491f32c945918b170b9223d62cd8897a7d610ba0bac17500751e7635b88ee845f0f7c98c41758f3a225c3ce8175045e008c47a88f78e22128c36086b1878a038c91b88f30d6123d644d87c7111e237c10087ff011a23d42cd88f1043e0bcc0c48c0091eb4d7461348f3878a0a8c071864091e30a8c308479d8b361e7443ec5c70bb11e760ba88ed185208bc2cd8023111e237c47884a318861e7443e48f1a976311244bc2010ee105d6011822f07be073c1e282a301c60564308830503ce00ac02680fb101605d20b8c17102c6222e07c80fb004d0c161ef81cf078a0a8c0718305250119b612080a727fd10b61e282a301c6356430892370c8251f4358869128c90ade0788010845f23b4117881b0ee108be01182a30bae23b440d859b111e224493987f310be234c11794ef07c61c443cc86b30d8623c421680f105b60adc33680c72b0a1c1c3508b868cdb04b409384d7014e3d3215bc0f1112e0bcc45a422f91361f1c447927311be008c476881b11ea08bc3ff808d056e19b45c48b770b921e144b982f30e021acc940927716e519b644d87c711221fcc1d6839f07d60d8c2a48c2e856f226c3e387ff011a224446988b7056e2de43368b86856f226c3e3889111160fe41b18c16845f23d401182a311da206c1ef88f3078e004407880fb045e084c35982b70a0a492c181824f038d23ce44d87c71122234c2eb87ad116e23cc74f878d008e2dda47ac8910fe6223c46f802311da206c2cd8c4511e221bc3ae8047297630a2479c7f30b360e7c6c99585018e065c0ac8549183d23c63f98c4316f63b7c43748ef81e210b2476c8ad0045231e0fa8b888593364c66d4023859202ac01147f7963607d45bf40238fee231c0118c0a918f1fdc62d40238fee008c46388cf955207fc58d48c7918e1fdc58d48c78fee008c0fa8b7f0b922adc4748865289255642ec47f78fee231c60a48c9953e07fc58848c78fee2c4401187f7059207d45ba83bb0b92166c9d48c0507aa176444788df118b113c3c247f7918a008c43981ff15661fdc1648781a8921e0241bc59b10ca20dca5f47818776038ca9d93a90f0224bc1ca922d05d230023fbc0230fee23165928873956e166c92747f783ea166c2018b888feb2c340fc8a868f0331b46308c270d9630da2bbc5c918961e022a6d2670a99125e0a8857703ba15cc2b887f70fea218c43984970a061a6c37395de8047231401182c90156316a462c02318160b2430788bd8e425354aac40238076154c011473f8b8e2612117c88f24e610b2011c2c9045e22f4055856b11261fbc44888d318262c446048023095e1a845ba92f301c6149c37395ff102a30140a2873f17d922f616480ab0bae135c08286bb225922ee5c58b88915722ac59248b998da50e461348b1876a22c245bcb89095e31b234bc697090d22d65ff84af16e522c61d98b768cc32c8c61289f9170d08be16487a70aa6175c33041c7821e175415f82bd054e071c117807a91572e244fc8c2687af0f5c58846978d2e0e9a454c6b70d762cea3b8c5c71ab5113e35b8c1487df07d43b8433583ea0cd21e1c1f907dd0e061e1844e86470da41c0431f86460c7a31bc7990c6d191e1ef8646914f0efca3844a787b2129a3c6c2010f19229601d838491470edc9e1489d8546146a446c3df117118763cc861c81d30ad40744411834a1042023c3bf008d15362cf854c879f0f3c1e88c1490cf16741d780828fd30d8c43347b98b3e166c5ce42c9911a1fa416487b9181617ec60a488d8fd2301a445c3bf0fe60fe41cf85e306c6051428e8c3529361c1462f488797d62e6c5de8baf1e36087c17e83bf1ca91fa617687e8910b2e6c2c98bbc8fd31fa42cd8c3a8fd31ee416494ff0bbe223c46f8efb18890b2616487e905da302a3f4c2c90f7222143f4844918251fa658887e90f32301417183cd06c60e2407f8c0d11e215ac5ba889b26021f1c3158c02910b0bb41644883854a0a9c24342c985921ee443ed5530b8e30ec43dcc4309eb1d5423c85df1122234c42f86a11b9a12bc1ff8707291e4bcc1be8b7b1832031c3d78df109ea30f2164c03b180e1fa4164486f96f6364c60c42c99876171c3dc859b0bbe223c93986bb085a03c43dc8b171852175c16485bf0f323f0c60c855306be135c8cf42c98b8e166c2ef8b1711221fcc5bd8d931832166c2eb85df111e224493987f310be2dec35d82e9085a2fcc164886f09ae029c09380c70e0e077434d9337187921be097912d1e8243ea436c2ff01c205da435c59b0b322d8a433c3ad274121860a88cde8d7b1af496a47b98f72080442ac2ed16211fee087922c8f731c7c40d9543188630ecaa9879d8d421e74a9d8c3c8f3b171c2ec889110be523c20685530edd1c7eaa18719a892206a187d1d523da10fc8de423f8e9e)))) (q (q (ReplayFast.packedGroup 6 0x42411ac4dd0f3244ca114c047021208a445285c503fe166c43d422983fe042401a85d70f4237e20ddc2fd02e60e046f841a18452057a095c4911752054c5ed4047808e04ac0d08aa50046206c6c1859b289230fc61e8c430b8a138c2ec889111a637341be83648343011c095881b154a008ca9d9449183230fc61e8a1d188504aea3c8034808f011c09581a103762a9401180e3039e00d42cd8c3f0b8a177444788911046234c9808c43046a0a8c1f188f30d6248b417c860b1c5d08d62cd8c290306301c3508dcd0ece0dec3738235102a2fca11ac3d3046906ee023812b034206ea129c3bf0ebe1e6438087b50dfa1a9430e41bb806a008c0ce859b187e171461485dd0306224485a88d30f320d0a0d0c8a3006904ae02380230256068461f8aa501c6166c2e285dd11261fbc60c837f0d9e051461481830bf504ae01a8963006a51dc0118035025604d62cd85c50bba224446988ed0cc104ae1ee891128ee2e0c610866f11da3192023c035025604d43af8046826b04ac0dd82c9154a122c01a83e10ebe0efc17e81cf074e0a9409a86b50bda0c9c7508253033d04d624580e307c21d7c1df82fd039e0e9c1528ed3045a04d4a1392bd1d42094c335819f1d161e5a1b2c47910ed0b260dd812b006a008c164803508ca166c2e285dd1122234c1a1cc43095e2dea164cbc50c5e119469c41bb8a4e04aa0d0c1a10b360d0a0d0c59b0e7e06ea095c03500460b241b28c3f078a166c2e285dd112221c460c837f01fe0684373812a86ff166c2e285dd1122234ca1c8c4286cb06f401a42c9806a008c16441dd839a138c8fc81dd02a20dfa164c59b059206f41a1c5c50bba22443f9886e85931dc42cd88910fe606ec0dec3b928d506ee5e28d9319c105d6154822e806b05d417b8034811b0f3c046403585920d940ba8023006a08041f2859b0ffe10cc265851507f62b642e2836303061774041888f11260dec1d788230fde0d0c57c81bd03760bcc28445158546038c91682f31801142611985bf00fe051455c851521c1132e1768c1488671ffc3bb82010b3610cc2e28083075e0eac682944915a110ce1008aad1a025124a9d8d550646352a01ac02302ea0d9416482010b360f1401a85c50bba224443884330996360c57b88f905fa087c1938a4f1b1d132e0e7848b02b230541738c00886700d42cd85c50402177444888d31566512445c4035955a171c01a84331a02122c1798ca48917038c10f922d0b860a940cf8093048e5272219c2010f9a0232164c02302ea0d942cd848b0592132c2e28b8908661ffc1d682010bba226c3e388910fe60fac1b683630e0213d46474433875a08042ee8891077e10cc1e695c52482348a219c2010bba226c3e3889107d60db41b184331a45132e1008be51a3a0eb41b193a1092f20f44328770859308043bb84970b8a177444887f309960f341648bbc899708042ee889b0f8e023404183ad175d125e2848496891708042cd88ab18ce17142ee88910fe6132c2458b8889972e24100859b0b8a177444884cb077e31b49208c1489970bf419982e70996221410085dd11221fcc24544cb84021774173889111a60c2c44385dd11221fcc1df85e3028a0c9c10f8682892f34044928be48917178c0a2829e88f70804404443391a60ebc481876d0dce1a6c3ad959d171d0d9638c817582ea1df462242f5911e224446f92730a4105ee405817a853f1c04219417582ea1df414f81ff15650a7e01182f5070a2acc14f94cb05de305214fc59b0b8a177444888d311721e9ca6a8d6928ba1b9c60a829f0f02309a11ac365046902060c1808085eb122c0ff859b114a171423d888f112249cc3f9849729960bd42c88ba085eb3da47f8815105ea529c6558d510e0a13d224bc1ff0b36132c5c4448b8b36008c54d8aad039a07d422a85c5111e22443f9887111a612bc57c87a729aa2bdc24b84e302a247e41bfc50106fe122a3c0c1532bb914be38a852e8efb05d445285c90b360e0a290c59b056d05d601181750a421e04a828d3b0b361764448847911a65124a9d8d411a6a3734271877c8f0323fc3c08c148dc33df444745218a42008c2e4859b070630fa290c1750a4217242cd86e10bb2223c46f8ab7154e23fc60246e1804621cc47f8c0e8a43294c0ba44f5843e20544bd832c899722443f98d93184d0e0e2ec888f1122237c93982b78eae11e435b923d2532131c29083830f5d05d6011817518ce231c62295b10b36177444888d3056e067445b8c3703061e9c85a42b78a4e22aa0bac0232b62166c0ba881b0bbe223c46f9273187e2a9c6148ab709ea1adc6038c43056e132a0bac757004656c42cd86e10bb2223c46f9273247a4a6435b847902e923b64588dcc8dc3008c41895b10b361b842ee888f11be52ec618483183ea2e0a370c59b004656c42ee88910fe6149c5c18d931841128e1f38b788257529461e4095812a04aa0bac4c707061484418402382ea008c58d43a582b20e940234023804600ea016c3691209008e01184a311ee008c251890911da05d4a2482a301c60f1415f869b0bae1eb4370890d005a3162370c2a301c60f1415f86b10d22182c478802b039e0f7c399814d28ca0e9c21686e10ea2154c90b402d840216746d8802d06da0d8c669922d190924361e68c2c8e4b57a46cb44a39212008c0ba88ed121a) (q (ReplayFast.packedGroup 6 0x191c1ba80f90342009a290c52118d5028607d80f90142009a290c515097f0f8c3cc84be892f0a8c24b428987c60a8c1e3801101f6084c1bd8505038e093c36182888a2b0bb460845098d0e135a26ec56709ad132e051812682d705740b58026897f18542bc94e30f261b0431b4497812e1fea249c2f305da31da248c57b0d4a17543b986370dc9100620088e281eb03d4588402180424544590442d8456009a010cb21085a00820fbc1f715fd11ee23c865088af172ca76442d962e10b411b4433875e14fa216cb17085a2c6c1d78dcd11b2218c35085a70ab22c744ef948e885b2c5c5918b1b085a520c3d2854f0c7e2bec0e685a9164a2c7c58e847926ba173c3ab9518885b0f1c31688548853173ca9c441f85da2c5a202c21f24221f8cb10959287eb172c23c890087034c1c43188d92b2d0b461688b2486cb0f7c120811528cd08ee57e836715fd081610f922d102a14e42e140219642081411d80210f5253441b2437f86b62c0211dcb1b040a1e9411d42c1a89e0b0218dd2951d62553a11dc20504761584a4183c721420fd426d831b238610345aa82f715050dee15183df0ed10c6e5a882f714fd08ee18d8365040a0a8c2d883c721424b4493787790c7a45a42b0817920f2446c11d840d16390d9608288a922850d865818b5502ae2cfa18dc20529ba0c6ca41892c86370f1c2d8879b0ef21b9c08592d121422c4c58b8afb163a0c6c58a42059642454410242e784e21be453a42d18f92174424c875f039e16cc23082d127ba199ca7a420596462c8458d8205058e2c5c11b85a7075e373446d88dd0f8a1f1c1768b11162a4e841b09347161e0efc10f94830f123bfc57d429f839e0f1400f423785ee29d2102cb2516462c5c58d8183875e185a0b7d4bd095d00b6023802d02de4c04173816f82de00c40118135053e31542e28c3b121a30b41b1886718b105ceac493a0826b00b44518046805b05bc0238031004604d41c2802d03061e640b941838062233a0b9c19d046d00b60118135070a17140b78031040a0d940b98cd319e633742ce83af005905ce1b2838506f6060c1af81730c5654fc41e417386ca0e14aa9817315ba077444987ef2b161574692437b9a120bdc56a4365840207fc56e4205804604d41c2816f008e00c40ce82c9183a1e84616835f218500b60168204826b04d4a2482e782de008c0ce804700621fdc3cc8c55046f0b2485a42298c6208da09ac16f006204d46168c1d18b21b2c11442c9830630b209ac03100462bc43fb813482e734ac6968cdd143a34a20b7c2c902de05cc0e780470ebe00c461d82ed029a302a164c04702de05cc1e0946a82df05cc018802302de233c62a8c1d2892316450e8229aa76314a0b7c173006208a40b78c3b28920b9a0b7c8bd008e05cc1149449114a15ac44888710b7e05bc37383c900623074a5280ff18a508a60118031008e05cc62a841f18b2307461d8a1d05da0b9c629842d181505ce01887f702e508260a7815119e105ce0b9804708ca00c45bf80310046167c09a4173806205cc5bf41bb885210ac25f417395e2008c0188c5503ba22443f988fb03de316209acc5503ba22443f988fa808f00c462d80310046172409a8209037608a410081f51a5634245e083e7008e536c66e84e302e634a2114c031004608a41a18d0912162ecc1b281890b320b221b2c5c9005a124c66943438b920f5438a80470ada1e0a164cd831a2108a669583fb289208a20ddc031041206ec14fc201187506ee1048135053e00c461d83d1059206ec390873709f61c3435c8c0b05e622345fb42e785ee2aa2164c031183a17243eb429f8592082409a803105ce0a7c0a2834316fe07742028c3a85cf0b9c1a1c59f16fd0b9e5bf8c3b0c663072164c2090062008c69582298bfa0622104c031004608a462a85c900620b2410487f685931724164856d008e30b2164c1dd0dc230b2114d4d3026b00c409a8201187604d401885c900461fdc62a8a53041330b455383e703061c544728c1d0f82360c9138c52826b55640188229026a077462c889111a60b2461d83d1041252aa164c03103ba223c46f83c5154e4ea4616422995e200c409a8b7f03ba3164447889111be1fcc55388fb185a07be1df8312826b00c40118c54808f2a9c0c1852e806b1acc1ba40318062011c01a802303de08a40719251026908a60238201006a1dfc2cd85d709ba44cc3ea874f0e961d144489109225244bc01788d306d20d8c31186db0c9e1c6c460932b085e1bc20f7c201092d04d607183c5039e08042cd81ef0b8a177444888d305da08a400f86b111e248dc36094a30d3604d407d80f929560154612862b186908a62178c1283df038c1e282010b36171c6ad889111a60bb40f792370d3652ac63241358ebe0f84396830501f61e5c2bc813483df10bc66341dd8b8a177209ac2a3078a038c47880f903de01344058026806300d40238201026a175c3cc82f32266137426b847108c611bc22b8109087a3f5488d913b224e00c4a8a4049809209f209ac0470402166c01182290b8a177444887f311a60b2409a81dd05462e1cac282f3018e48b445a4135840204d2164c5c508f507762cd85c504021774447889110e21fcc6098b8705ce07742f18d9317fe317c0a28c250e0a196a114c2010b8e202463240478bae011c0ff80350452) (ReplayFast.packedGroup 6 0x2e2493193af01da2acc0a28081245230043738814810b03f409a8615010a107a0f0c68705350216176802d0bfa0cec0ee8c4316f6224444a95f7076a1fcc469885b187a077c0f0876d0ed60514063869b0dce370c9968bf30816105461c80850cf6113230ac1350c2a107a248cc290686311219ac831163d03f619a80fd026a185c30c8c55092222849088b8307ba319c55b88e311a612bca538c648c33185c0739211072a48b41748bfa8c2f0bbc55643358aae0cd22bccab103f22e1a19ac0fd026a008c1558579015600ec931833509ea573455b840591c6234c20282e92b910cd605580230556185c93185790c1e2c945c483350a92318230bc4c30af315240b744f5964607d45c344f38b8e2e2435e8b808987183c636449180622c7a232c59d0b3e2e1a1fec12d283a04c20b9c02d163d03f607e8173026906ee2ce83fc82e70bb461f40fd826a0bb407e416f8b3a166462f40fd826a03f40b78557004505be01d85d70aae170a07ec0fd16f605bc62181730c5e30ea0b9c16f188603f45bd803b01ce08141748bf282df03f45bd859f0c1e094c62240fd8076155c07e8022826b300c06dc13501b606ec0b9846511463054a218c0511422dd4248816f1815124607393d50d3652f4acb446582e6228c60a81bb05a64edc0b395ff1816031c01d8a53181e30143508464837706ec6094465954e20dc47441bba94e05ce603820303f62a7c4508b7481b704d406d8173182a17240dd83b708ca2284a218b75180a14741ea88e3118911962e4859d076e22942ef888f1122237c5538c0514a60c4c5ba41bba94e304a0b9c8a301b5052e271814b0dd206ec279953d0e2e130a0b6c55f1819036e09a80db180e0ebc1df859d08ca30340b68705285a196c602954702e5119660383af0aae303c2e288272c0622446058ed70ff22dd206dc13501b6304c450846484a71c043cc8fc304a61ed437e857907261a9424881190ea2197c3c74465928a1ee43808c0716ea302c2328c150b92356c179889109ea2fb2232c7010f3211941298393221e363caa3445b8312305206dc45b180e304c54f8b75128a0eb4605861924ce036a22dc13529c2304a169cb7503f22a7a09ac13518050586155802c826b185c588813502c2232407e85fa82c3228c60a81350556304c2ce83b702c22dd490485c907de303444883130a92303c1a18c0482c30edc0e79263114a374c9d780ed068630340a28161180a57741ec82fd0dce3b3c1948ed308b60c7c08a83f705a6000a30bcb110bfa185440d802d180e2dd4609861701ce08141798bec8c2f304c60383bf114a0a7c3ea8c050626224230ac945005917f63fc802c8bf707d45ba45c381fa195a2e0c529005d16fe9f584ae8b77171c9f545a9853201448a645938cfa06dc0d890608af73efc7f481ab1f691366420816d077e13622b6c891104d13d63f984f4839717040e54521954e2d22272c2a524651236246807a899716742cf8bac88eb14a489344298e2a1e0a18ccaf7154e2b5a17fc145275d0a7e2e283cd075e1674391413f84820f7c39687352a4253ac1ba835102be03e407d813f0d0a009c04e8298831f063c9cb424b876610a20e3c00d2b3504e609c9312830305240c080b50f4e060623a81c70302069417f82a30496210414f83191e561c042654319838e0bfc12582a3053e12fc42083190301132e916865b10da363a14fc0e30b7e35a491682108497071c17f944903020694125829f1881092e38082a3078e1d7410f922d0cb60384ac9880b049605da17fc345038e06040d287010cb6363c40a82ff01c603840bb884104974cdc38486bf1b1e043c18080930baa092ca4e4475838e125c2938474892f1d74008814d01f6084a23ac1c70b260d162498cbf05d2325a18ccc41170a31749d98608838f071ca5c81c7289206040d294d502f2308ca698c3329aa50fca3b810518d630441af86b92105071e62083190302512425f81c71a4211d41b183451a062eac0f987e90c1220e467c88df0a9233fa1a2c18128920c6425f81c71a420d1223acd2108e9071e1518181034a0f1c00883df01f203ec32b821306f614140878027038e0ae4021824f0442492c32f8f5d17f911d666c8bb905f2344a160cfd905810d964418594868b315c17c8b848633145462042f98b5224920c9c193031e043a0c0c149294e0602170c36500f50aae2dd88fc830b0f8c3cc86a905c206141c582f902be0aac03d42f98f321bd42c142e18c161b0c30d427d9b3e0a940b541a18726060e1cd830105c1056e151815b08e9060662b8c41034206040c18c6882b70f1427280e303ce132c0ad888a8467125c0ae88a683030604620422d905a130a0c0c29f0342008428a80a12892028c1e8822d0aae30cc5c28c2318c60eb417d835b0e2a2a9c9fe88e311ca060440f882503920d140a282330632085c148422d8e02025c24b865b003a05aa0d0c1a11881004e1e382a3057648dc1f1875f1d6a08b413e86c30d820be42c080128343008429081a10d4231a20d0c1a118d502861208ab5014222720d0c1a1053f0bcc5fe41a18a2a0a8c0d0829f18d230cc5c283af0b4e373446c8863260e031c9168c230a7f157c1ad82fb274a317214fc3c511421ac414f80e30c2604ec0f345398ace52a2297c3e9235106863969529014654841208ab50522))) (q (ReplayFast.packedGroup 6 0x11921fac30b07ea482444888d30abe10d21fac2a300322dfc0c48b890512151c5bc434d83422ddc1a682ed01b50d361fa8b87075e19041a68b7e8c830a8c073922d05e62dca1fac2a30032004c24687ec83430684a2480e311424a0c1e281e707ea30640a28c43187a192423dc557187d0fd60d08321a892038c0ad9283078a079c0a282a905da303460986490aae303a154c2ed026906865bd81a10aae2e0a0d0c3211fba0aa42e2859b03422dd435d85d9111e49cc1fa847a8343171425f88f5170d004e3af83e301fa3ad4009888b0d361aac0d0802924450aa61548b7a8c67049c37f812c85532e241908fdd0552166c625935c86431fe45bd87f90642164e1768b7488f7159c5be43218b2612243fc801b01ae11ec3fc861b0641164e3fc8b7b09121fe400d859d17120f4494c859311d10b06a2a82c08c630f7ca734521ab922ff203ec0fb00f913962d29186894b07cc3f440fd81c203f2231c86b00410dee0168520853f07441bd4251826a32b204ac1a5012900c6185803081bb037427240db8616036a023c1a5008d00b60d2802c81d70b5c07540cd83f20332114c463094900e601c82288037175c128801b03f6310c36e879903f61abc07385c7078e48dc603859f004a0a7a128c5d70036094407383c70d5e48dc5ba86dd25a61e64279462faa023fc22ddc5bb095d18b60918f5083bf11945c395e903bd188e1778c0c8c3b2bcc6d38abe8c37171c03346178c2e306a30cc76f188e314442e8c088c2f2df46278c490ede50da2b8c5c5187d104e61e84130ace30e2041c5c90105104e2cd840d0c2e22442ec85730ae2104a30bc85f10e2212a30acaab156217be2f788268a074ab4281408387a2020a2fec55f18bd17b61f1872d1ded178660688810269113e35d844e8b7b350469a943719cd164e432887c8af7061411a4577984e2adc09a4569977622045da449185ee2a22246c59f0b362dfa241cc45004a301a23dcc1903f62dda1d4c3a90bbd10be0fd862a883f2a9c905862a880f17141c143cb8d6e15da1a4cb1d03fe2aaa190c55f17010a7e14f8c4485531724a7f829f83f62e22128cc4303f62e1a124cc3b04062aa2115c7f503fe07d454d421187aa11ea0eec2fd23ca05d40b54183a32614a48ce417583a605d207ccd19154e3542040c30b01020e9407c8211061602040b080950306035c40085c703b9060e108830b0102058404a82a3049208ac071922d03050926185808102c20a8c073922d042202540c1cb1705e62c3a07cc30b0102058415180190422025425f822b1b0621ac0c180f8845703e4290818284230c2ca65808083bb177c44888d3162e06ee58d842f1645060e58b8b25048a2c520b0c30b0102532c04a8237162d02561858081005a025406b803b0ebe0efc0b082fd029a3a7435a85ed1ca21dea0b0c30b010200b404a80d70ff2058206bc75f07c63ad41df80e701ae065c00f416180760674452830b0102532c0dd8095005a0efc0b080c708ca077444887f3042256145c3829f16f105861f183bf0546065c91682bf0c820ae400f8e070f62060c0b0822b06420c7c949928f04a20f2c1a4421196f6490462140d7877e0a8c07380d701fa0afc320857b004d06ee04a830b097e020204ac02d128a0c2c04094cb0bae1eb47758094833f067485a41738a9206ea04ac02d128a0c2c04094cb012a124420f87ff053e16741d78407186d02561858081299600b44a283bf05462294073922d057e1a6c04a8d8302e61ffc1798bff2a9a2fc20b9d4ff18860dcc5bd4095805a0c2c04083bf0546039c15f86a70c8248b406b85d7299625143d68173055216f49d78211012a067c2b480fb09d60924246875104a219c2154c30b01020a8c01680e7245a25141798bff16e62fe4ade83ee82e70c2c04094cb02e5025606b93b501ca067c07d809482e730a46228c3d07aa166433f40f9804605ca04ac4d10129035e15480f90906035c062457b81f6060a2aec5e10d890a167dc8285217d01f6049824300f914862cf859b160d14762ae833c865b1d341964449813a1122202c5930af50d262188349076f06ac4084349a16242b48548fb70692415216ec52116b908961128f3c855743648cf81ab213105861cd830102be0b7207ec2a3077e4d0a018c0fd026a02040b08031076e228c5928f1711c623a44698865080a2bec1558b1b095e529c59142ab95f60aac591959701ce1a6c9ea44058b8a21246c1816f0bb10ede4518031164a3f844248d8302de0b2e2e28c4b1e2d058601885c50bae550c2e1871f10022c5c5918897163500c60188161059613d445181f5171211942028f16859700c4451804724c61fe47f040318402175caa185c3006230ea042c6050c021cea040c13501fa021404088a3076e0b2c133860f16490b2e6c182ca876f5354165cb1d104e223c46f8f17164903d607a8a7484cf16742cf8b0a8103021409a80fd0102147417e802d05560edc28f85fd04ce2e4c16584650e1a07742619461117622422fec51d05fa00b415583b70a3e05bc0ee84c3111e22445c588df0bfa3c5c5c445fd85fa3b3c1ec83b7039e4ebc7698115059514761db946a810300b4042813501fa0aac451841f0b3a077444883b70102183c6e9851d1711107e61a834318d902060b781dd0986183c448889318c230dc43887ef2bee) (q (ReplayFast.packedGroup 6 0x8d6077814703bf17d44524147a8f2027c5bd40ef813e51e42eb80ef0cae006444c40ef81de027c0ef8033028e167457d8855241222441fa9241079a0bcc1c58b150bda2c3a0a3c1df0066006c0778147030a21520a3c033013e099cac4814683bf22940ef80ef046e0bdc2f7855f1555077e04f80ef046a2c8c1d58b8703be055c2fe42358f32211c40140538206014a077c0ef28f212b445240ef81de17bca3c8b170377157c61e40efa8f212b4a3c80ef1886175c2bd40efa8f2310c0819479013e1e6481e863f0e72094c548409f898e08d404f80ef28f200ec1e287f907f600b42e281eb062e16742ef889111a6157c0dd4317846a027c18b41eb83d6550a11ac03b28f208d41fd43178aaa03ba11ac7f90b8a03bc2eb823504062aac0338ab10f3211fc50b42358b8a03bc1d582350aaa17bc18b455585ee2ac211ac5d7046903be26380ee895b00cc58b420d841a2d6a077d47901de1bdca3c83fb0b8a03bcaa187f9250655fc61e84e300ce176462188910f3212b2077c5550a9251e42b88555013e03bc3fc857481df51e42b88555013e03bc2b64575805a2d4c1ff8b5a8adb310c1ff8c3a8aab15543fc9479061655dc01d85710bbe2244469876307fe310a2aad4790caa040c3cc805380a62a922a6c7f90059151e3f9856c8a072ec44ba8d0889e72c0c4ba8b5282e31cbc56f416982d205c418244c78ff2006a19dd5532aee03bc19d433f867e04c2260d263003505860b08a78895b35a443886e70a05125e0fc854d2759120e2e285c916dd11fea5a84ad24a111ee2dc952688c74d6c902860d0e15116e54f8203180d11569c495d2888f1d0c32b42538b3e17142ed88910fe6094c3ed4425871656ea20fc36110c2054e0a7815317850c8694d929700eb01d4093430f8aea131a0a3c0330c560bb45a78b39027e051a160c0e70d5e0f1c91b42898066175c32b8b77115a00c2011c023171217142ee889b0f8e008c3c68b7a841b080462141a1a9be006a011c4550b3e499c6c9401b806600b40118b1f0b8a006c0408b1316360684019802d00462c7c2e28b1b00360204589820d15f6356c1ff889116461fcc9d694d516390836019801b0102008c016820d16362c7c58985c503430ffc0d0420d8066006c0408023005a0dec58d8b1f162e2c4c2e282ed16220ffc6ad8b2311361f1c3158b1505120624592414785e62cd207fc41f1601006e0198023005a051c231820d00360eec58f85c501fe4dbc2ec888f11be294c58a8aa70f422c9207fc033005a008c58f85c5163a03fc03381a080370834019802d028e118c0118b1b163e2bec2e2801b0bb22c8c447889128ee237c93982b716490836019802d0046175c58d8b1f0cae2c5c2e288f5034351245914147aa7600cc0a3802d15f6008c58f85c51636535400d8b22828f00cc2eb953b0cad03fe0188b12806700641dc83ed072a00cc07382bf0d36529ca3c93210342171c2cf80ff27d6565a07fc59f18da100c609403380660064a3c83b92642041422785670bae135c896403380320ee405a83ed072a51e49908105089e157c2b385d70ede135c16091bd0aae1d3c18791ed253611147fc401b8b3e16fa00cc0ff00660a8c00d80191886039c2e381a10abe30f496a80671122306446994752815006e01981a10b3e30ec00d85bb1885006e01980ff1876171c0d0859f097e311435b801b0bbe28244478c2924e623bc008401b806603fc25f8c450eae30ec23c85c70342167c0e6855f187a006c3d784e308f5006e47188692976006a019c0ff028e157c1518019041a12242b385c70eaa06840fd859f03aa073408485df112222543f988d32482216cac285e31066565c1df80330c52185c1908c1f13221ba427c84fd0d3a4e4423f80d10fb2130433b8425088d0c8644d87c7034207eca1b842f185e02841798bf8841b06840fd859f03124824636889b01ae1f1c1068c24828f068407f81470abe0eb40fd859f0b8e48244489241077e0c5ca1b88f518390c5eb018c52828f159c0a3420d834210bc61a80a102db0bcc5ff4147834207ec2cf855f02da31646278c5f0b8e4824190814711221a6c61287f32b0e502a0b6c3c7034207ec2cf84bf0b8e177c44887f32b0a031c91b869b0bc6223c46f816d02ae125c3e7832109e505b60c48c6081ff068422d816d180e171c07f80e7108e310c0ea85d70abe30f403392d51832224493286e71dae0ba440a820c81ff05b42e38c070342175c61d80ff188612bc35088d111b249cc43185470aa903fe22d816d0bae0f1c3cc80ff0ace30f461d84d718720c5ca88416d8b8e0bb40d081fb0b3e04d42ef88910fe64eb40b6445b8342167c2e384830342167c0fd82ed08b5151e38380f1018e18ca29cc1fb1122226c1fa87f30f8e4eb42178d18892f028424b82f317dd13ce0c48c5a87eb0ec44488ddf1135006e3b281a103aa07ec00d8c290f3a0042190d2d5081a19120d0c1a10bae0c841a6c1d924c6038c29c432189e60c841fa830b034251e41a68b87171222c436644f387ea0c2c19081a128f20d345c3846516fe2e2445880e7156e4f5477388e2869b0d345ba43f583420d3409a83b916ee484445183932a1613ca1a6c8ad03410c86a5381a183420d3445094490ff20c8460c8c430e0630ea190c321069b2dec0d0834d0b260a8c1fa848d0032) (ReplayFast.packedGroup 6 0x27c2e485dd111e237c06c83ab07a21cdc04184fb0e1a0d9c35988a5154e056400c81df05ee0c640658a8e83bf00b4029837500920bdc53b40498c62093c1ef818f078e0a8c14085050baa0afc02482ba81b322940ac956b013e17242ee88910fe6223c46f8aa701b208d41de81de846b140c0b840d9813e534c06c41ed915a014a06cc1592ad617242ee88910fe6223c93988df02e203bc06582b71781027e0ac802d012a052c06c81592ad600b404a814b0b8a177444887f30032027c62d41eb8032309a0efd4b700a505662a68158837f0f1491b41bb803231120acc7f9037e02045898159037e06ec2e48b2307fe2c6a0acc15905ee077a0e5c01905ba072c5a941df8792014ca5b8b17037f05640dd82f7037d059e15183c5039e294c60c8167271a00ac11741dd803230ecadc81cba5920b920dfc7f903ba06fc0e541dd8b361c846b88c3a8397052c2e280530032177c44788df115a56e20dfc14b0b8a294c61d82f50ee106ee00c805302b222b40c2c2f7188905660c281bf07a206ec2e481590066020402981cb0ade16745a283ab0ca21adc0788ef3060a1d820e5c1bf031206120dfc159098212b20ddc1a102b106160ac816f8066059600c8b2482b329d40e78053029622b40b7816502c62a941e88aa1156205642ce8429154505be0b2855f0c2a052a0b2c16f0abe014c0b287cb02c505bea538aa482c70064559414b806622920a3cb0b275a2daa077cd2907862f0a076c0190bae07b2075c2f71795036e00c801b0eca00ec1c285c50b3a3524394862f17c1036600c8af71536032e2a393ac812b025400c801b00762c345b38a8709060ea204ac0190b3e166c5ec408d8032006c5e58d2f0b3e540429b4053803202540198053026a305458885c9011a2dd42cf88ae811b00640298c150b9202540198b11026a130460383ab06d23bcc00c844e80a702340298efa811b0254019803100322c9461385c7011a31b42ce80d9115e2e22046c0190b8e02346308095006603645c4859f29aa032a06cc019012a13041768c44811b025401980310032309c59285990812224444d87f30f8e364c0468b8909823112065c03100322c946138c45079e2492064c42916f1025e45285c515122aac41385ef101a22445508aa7077e0c4c5514095914a032404b80950032036c0658421026a2c442fa83e716ea15ac60288911126226c46987ef0f8e023460383bb07b203ac609859d07661db434d80ed275e05140b181bf17da376c15e83f707360a9c11180d881d704d400c856b11361f1c04694d5180d036e00c8c1505de025206cc247022a0d42065c55f0193229404b809501b2036c06480eb02de183a064c3bf0102171400c89c718c2209c447889110f21fcc469894518da4edc5c48b8b24ca1d647cb959705fa1bb406580c90d3a03bc61b40d9812e025406c814702de183c09a8c130bde30320a3c095012e0364075c4270dce108409a8c0d0df6577417f8b7481b3171400c8c61184e125c3fc8b88812f025c00c803b2b6200b404a80eb18b6305459280d90b36051c261939305da2e246b88c44828f006426c8c0105e2535462240eb85de00b409a8b1118160f0c17b8b751ae2301a06cc02d0032309c62d8b251ab60bdc4488c450fe635c404fc9751711025e00c803b2b62025439085df111e224446f927311a6025c06d860f0b22316a04bc0190aee025c04f8da70bc2304a04fc01918b60ffc636409785ee025c6d394a7180d025e00c8c15294e0bac62240958032569454f8ab31b4e014ea9f88e88033006402994790bae025401985c30035025600c805328f2175c01d88992a860fec3fc94e1012a1714101824911ea2ac204ac5d71132550ca6680c700760fec2e294e10ff20efc0f58d47188630f461d86a10bb2224442f84952a2d014e0298033013e051c1008b1280a7027ca3c8c1904062a8200cc14b00a60254040818528f2006417b82f31539014e0298095010251e400c803b05460efc3af83e31d6a175c10f809701b248b492a81bb1e224ca499e869b04e60b6c3c5802901d6072c91141bba8f20254040801900a60a8c1df83e3012e48b499e9329100603ac16d41858ebe014c04a83e31d6a02040ba9479003222942e2818502960cec904888f112221e43f988d3133a2dec5528c4318520dcc3ac8f9710661a7c34e80cb019203bc0dd4175877e05d40ee82fd271a47942164185812a51e40408019114a17141df87f902960cec2ef888f1122217c621875518761a84b0184790e0e0df422b80c708f630f204ac09500a600cc04f814b030a132c0a38c25075e2c4c904889b0f8e0bcc79a8bef027e305a04ac09f012a051a0c3cacf19e60c345d64185898e052c0a3809f114a17143fc8c1d101230920a5c4bf00a5051e04f9479183103be2e384e3029610ac0c3852c80a7027c1548052812b0bdc5504053813e51e4029803300623062029c09f28f2014c04a8c1880a7027ca3c88a50b8a014c0778c431832177c44881470ff23b5c5bd4147914a1714a3c8053013e03bc55285df111e49cc09a8591187503be2ce833b16b5014e3cc947900a5027e07781a5013e51e42eb865701de1f440a381df046a06142ce809f2412226c3e3862b05e62de409f8b72830b03bc0168235030a027c5c34235828e027c2c941df81de077c11a809f0921))))) (q (q (q (ReplayFast.packedGroup 6 0x20402994cb006602344a2855518850236016859f011a0bdc0118081006600b4046803502960914551408d806a008c040814b00a6532c0ee402d80a6008c151808129960efc00c85d7005a1eb474e8e9f045d012601a80230102052c02994cb02b22e1c5bd802d128a0f4424680c8806b008c0408053299600cc00c8185156500b63ae829f02e9008e04f802d0036008c02980490196023461283b50069023601180cb0092027c2cf86b71412534c60b40498046027c0f5859f03123062016c09f00920234024859d0eca025401180190bae1eb406c80cb0b9203341da80eb005a17741bb88910d361fcc4698f970eb220cc0a280c70dce4cb420a833c81b3036401182f71831036602480cb019a052c2e280da8197008c0f540498046309404a94d501b202540118049019603ac01680ed01f100b601680ee81d7167c0118189158d032e00c8d05168e03b4023404981b20254011814b0fca223c44887f301d6012406580f985ee3392065d27311be052c2e2859f004603b417b82b719b90126011809501b2052c3f288910fe603ac44788df154e032c2cf8053158e2b3c1e8873701da012440c40eb80322b446828ce7061a03b467a40d9812a008c0ac8bad29aa03360ac802317460bdc5464095813e0334046809f019a02542e4802301b20fbc075816101df0bdc59f40eb819a027c2ce80950b92177444887f3076a0ddc7cb88d31066008c06c84f92a0e1a3c314888f11be052c55380eb01b21ba42e483ef0b3a1d9417b89ff079608ec389822d06e103ae04f80cd012a172406dc02303d22b1a06ccacd05ee337a066c09f0b3e02542e4802300321774447889111be1fcc43880cd008e036407588a50686036a075ccfb06f247e206dc42729a61b9c2728cd481b3027c06680d90b3e02542e485dd11221fcc011839f05ee2b3206cc019008e008c0a48ce4819b033404f859f012a17242ee888f11be008c5a2816105ee2cfc4528aa729a62cf2066c09f0b3e02542e485dd004603640668b29184903361dc888f11be052c553889110be1fcc01193a919a62b140668cd481b3025404f859f0b92177444788df02962a9c01180cb01b2036c11a82f7159d036e0118c1881b3167c2e485dd11221fcc44788df0046056402980d9030e17a4024958c81b3224442f87f3111e008c0ac817119be033466e40cb999e0bdc562409f804605645bb40958046056400c8ad1175e0254682808d05ee339a04ac019004605645d78cfd012a2d1c023856b112221c445284270dce139204ac023003233f4568809505ee2ca4673409582b200640118baf02961f94448885f0fe6223c56880cd19e9020e1ea84288047020c04f85c901b2027c041801b02b2014c0658095010600cc011809f019603ac2e483d501b60d7c0ac8b8710ce2dea06dc1591616036c58140eb8b9205645dd8bb107a2036e11b88668047020c04f85c9004603662cf83b10bba22443f98d9701b2036c00d803300a600d459140db91221fcc6cb8033162e12ac5914023813e020c06c8023003605640298095970e0ecc01ac3770d36039c92d4023810600cc0ac802301b6036404f80ef02e600d2011c09501b2056400c84650045025606c809f010600cc0ac82670129036e04f8083006605643df803516f5036604180cb80a60b0400d409f8106036c2cf872502dd023602988a507720e643f2408383da023404180190bae1eb428e408d8106535404f808d0b92020c2af80cb0b3e177444788911136237c3f987c71b2e03641e188a5154e03b45a540d994fa18ac53d40cb811a020c04f855f114a51040ac802d01fe072a04fc08329aa032c04685c901060564076802d06f6177444887f3013e0bdc279409f805a05641bd8a7d0e6e5634179870d0d66077a04ac0351605012638686b30091023604194d50106027c06c8095029617143f2889111361fcc3e394d502b20064076808d085e34541868ad881b3027c04180cb29a602560ac88a50bea03b404a40cb8abe020a04fc08329aa00640ac80eb1535020e0ac80530032027c5ef8083019617242ee888f1122226c46f87f30f8e03641d888a50a6e4eb455380c701f20ddc9dc869b07f2496c685408382b2027c5ef8053019617242ee889111361fcc3e380d90762365c29b95d3018e020c0a3837727721a6c1fc925b06c1020e0ac809f17be032c2e485dd11221fcc06c93ad0762014c0f6824f07a2020c27d83f506ce1acca328ca2849f056404f8bdf019617242ee88910fe603649d68d33277208ee00c85d70f5a547c8cf40d9813e05645ef80cb0b92177444888d30869032e04f815900321ca411d80d901960bdc2de40d9813e08ec06c88a4819708ec029801902960ee406587e50732354211dc15900322f845f583570bde052c586423786d20dfa01ac3d1075605640298737010613ec3868369006a08ea11ac05305460f4427d86b328ca4e0a04fc149013d03be0ac8b7a81b300642fa80d881b7056400c8b8881b3032c5b6409f82b2014c01d956b013e0e142e285dd111e224446f87f311a6036455380db07560f4404184fb06ce1acc07794650a7215a2077c0ef01960fd465140ef82b22e542f78b9881b7027c0ac956b00760e142e285dd11221fcc0f6803b070a03640ac817101de032c2f78bc881b3056400c87bd0bde036a04fc1592ad6) (ReplayFast.packedGroup 6 0x96604880a304b10bc69ad88e119850bbe23680452781006600c8e6485d70064a1f42e58032508a16ec0190689060600c818085a70064249402180320082165c01908750ade00c85408563006498f42a980320d7214fc01927650a5600c951a851300647954281803237d213ec01924fd099e00c8e2a84a70064705424f80322c82124c0191995091600c8be68477006465a423780322ee211ac01919b108be00c8d0c845b006468f422b80323512111c01918b9083e00c8b68841b006468b4209803234c2103c0191a99080e00c8c628403006469b41ff8032354a0fdc019040d07e600c8c3283eb00645ac41ed803234f20f5c019168507a600c8cf883bf006467141dd80322d320edc0191611072e00c8b708383006459941bb803232020d0c01918ed062600c8c8a830f006464b41858032329a0bac019178d05ce00c8bd482e300645d5416780322f720b2c019195103ce00c8b96817b006465040a980323312050c019173d026600c8cbe80d3006469f40518032355a012c0191999007ea32801f00a205841c5889d048219b43438069053202a40124051803e51940288161071602f2028c01f28ca05841c5805110a217b49454051803e51940b0838b0482014405085a92689014600c82a328ca007c916816107720f1404c816500a20af4111853500420e2c12080f3268a27649a6906d02ce15640b7c01918ad059e1048bd917822f5c5d3893b17a10146a32801f04420af4120871d0c6a01420b2c89d28ca136c091801f02c20e2c1208299017b09041ef88ca8133007ca328161071609041ef88cb02ca2274a32801f02c20ee41e28167017a1dbc04c84d50cad059e44e8241087a136c091829882cb007ca328161078a0ee41c582a3245a227412088430442059421e92b50a6a16d49a28a0f038a0064010934d036a4224849843f2119059619f80bd06b202661c5824105320264012c241268a0f7c01292b6817b32e4a89401f803e038c44e932900e201a43a394ea803f2274120801f05620a4405e811f282d058e62181f3170d007ea32889d04820a8c1ef816301f6084c0878303003e0e9c922871d1285058e05e88b328a24cbca0b81c104421c7431a829482c30a8ca39923682b3172c3c388e511ce1f043e1830f0a55052e31a871c826b1e7c09a8148808f16c4023414987c6503a0a3c01917f904d62ff94e481ff087c1df922d04fa4e3207cc38927a503b6037843881d722b4177802c81b718ec19b40d98032310404fc0190aca060404f8c68819700646318c6b1e2e304204fc0190aca027c61180cb019b00645c240cb803214fc619409f813e025a064c019253231aa04fc01905e602845fe40978032145204ac0a3292102362549454810700646264053a8fe4f5201dc565007623fc029408180323dc2033d35b0cc6118a029c01b00930bdc01140478f4a076a01dc565003230441778022806b006463540338032308a018c01918d100b600c8c1080470064557401b98820066011801b03f6080400c8afb098e0064011801b0402080c53a40198046006c1f285d700662264011801b040600cc01d8aad2506006455983e50ff209245778406804b1ccc77b401b803622b4018401b8046006c0fa8025162200b42cf840280630094011801b03aa206a016c019004a008cae5801a804b00cc00d81d50046175c44c8025115a0b4a012c023003607e4019859f0032100c559401b803600b401a8047115a008c012828900462bec01885fb00920cd400c8b890b921d946d388e311a6152421a404980322e24a2184a2804b008c57d81ff003208ac54585c90b3a0092023c035005a206c0114035805a006c02480350032011c03387f900a5019ea658b1280a7130401188cf0d421674a1c861b11b20d2443187312bc90126016801b006a006402480478ff2011a024c4c1004600c400c8b1100761fe424188cf02ca0bbca9c83b314f100d60168023098e550a016c01b005a00d4456803300460b4c00c8b8900760e142ce82ca806b00b4456801b006a1fe4019803b070a167400c804918b60b2c6054049a506188c2ce803300760e142e285d9111e237c00c861b0aee5334063889110be1fe435084950ace186201ac7f90066006c01d83850b8a167400c80351896187201ac01b250600d409a803300760e142e2859d0bb2223c46f8da70066058a01ac03300760e142e280190766186c57b9539158100b6019801b0046175c0168107152100b6019803b070a17142ce8019250600b461e861b0bb2059c44788df2b7100b6016803300460bbc22d402d80464a0c019884f00760e142e2859d00322b9456f80670bb22b1c447921d11be15fc6d38aa7041e2aea00dc01b005a00d402481090af2008a024c02303fe2c8c08492830ff200ec6a38385188622b41658c12806b529c00d80230bae041c01181092a86536c0a29251018e4a0c3fc84131875006e0168023006a006c54c803309e9006e016803500922a24594801a809300b401a80230bae2a440198656806b00d402484c10b921fe44568511004a2b0a024c03500462b8c019820c806b529c01181a12a8606842e492830ff200ec5778add07060e12016c01918da529c0dd4023809200d4011808102b200cc016855f05ee025a016c0230102014ca65802d0092167401a814b010630a2024c0490046)) (q (ReplayFast.packedGroup 6 0x134c1e183c70eba17c42f2926f0ef21a6c35280290182165428692e5192213c409e81c902360082139c54f0301030613984870182049a190c00f002e02c2087c10f10390c4e0bc959106b248b2178c3a9010506ee0c087a90169011e0c092d10f4a18fc2b2851300420f1c2a794950dfa011c178874d29060dd40d28179064249ec2b0808325360c4c0dd43219312158404142f183020f0c340854f0f4a158404183a313124a6c17843178dae44a2189cfdb08210c168b3834b08350be60c080fc85eb06043d682eb80260b7210ec083043a446a16dd27b274e0b6a160c21f07260e543f18ecf079d0afe211808284630ba401641c1850200ca0a9c1a502a5061e0c381c103e907860ee835b03d5061623b85b5010505d615d8022815f1034041c0af22a2020a057cc39015e3144041876f0aca061458c40af85e62fd4057817516fa078404182f726ba08c42898aea8463238c0f083d10ede50a476b8ac882eb1fe4057c231015e2df417b81e107a21dbc0418aeb15ce0ebc6e688dd24a61f1c0ba801f07d600841b18c2a815f08c40f082bf015e30ac00f9252815f0bdc3b783d103c22b9c35084b3015e031c1ad820515910afe0f082f715d507861608c47057e0754041935d11c6234c25781e1189d0b0615f83ad0ede1adc9ae82f30a1e238c1768bf51812039c16082a3189e48b49dc8c1a857f020ca418b7c846308c404142bb8f32020212bc5d10f461162118c2570aca00820f0cb7d25a21e943b2876f0c7e08c401083650dd60aec17b892715d2078215dcce9275a350a118c3d104620be41b486091a85095e11883d107561dbc1b494c707d508c69688c1a83c32bac9688ac883434d6c306860b034106ee7d69089088a424a0d0d297002a005c4a4411b8862046c0d783b6833f41ac81684c520e506468c7907d231242ec294812a830f061c1b6836b03bd061e0c383690375055e0c881db03d6055c107419185d60d9c0b841858f3e1594163854f2606067a0bad483007505ce0f98a8882db151420c416b825e2264ab9802281fb0a04011405380a603ac01140f38f4200d205ec02d1df600d2029c0bd0146014ca65944301220954052809b24220f741ca8393016a0ee408280f3024a048c26b82bf2466152c0b5819106560bd439e83210e9219ca079c0bd00a648441ee94cb05ca041405194430122095418b918104d2051a05ec05324220e54a659443016a02f40a380fd299e035c09380e709b902f610f922d293a078407384d701ad014e05e805307724c84a2180b501e64b7c0a380fd8e9e3f6a079c3b9264202d4029874f0532035c18984dc81af04c409780d52aa902f602980b514b648ec0c0839507720ae407382bb10a24c84063944301ae095c2b380bc80a748ec1ca83b92642510c0c080d70122026c05280a304aa014c06380e7024a03cc15d80bd860a299c05e40f380ca4f641188e61109902f60798185034202f206bc34d007501562d2892480271d7c07e83e301ae004c75a888b25021b043588055170e035c00983e301fa1d7c75a888b25021b04358805516fe035c00983e301fa1d7c75a888b25021b0435883bf02e609c402a8161018e10cc5bd405582e609c407e875f07c63ad444582a305b6004c06b83bf018a0154121817502da310a0bac17304e203f43af83e31d6a222c15182db0026035c1df80c500aa090c9408161018e0ed42db817505e630ea0bac0d7077e004c1f180fd0ebe3ad4445928102c2031c0d0417381fa1d7c1f18eb51116004c06b83bf2502058406386c10d6205cc0188e4906e205ba0b9c0fd0ebe0f8c75a888b0026035c1df928102c2031c36086b102e609142d386a1260e218c46c8ded299605d202ac21300a90f4e14682de869f0d3c2fc883e874f030c1d343cf8e3a039c91641ed943a07b21e5c03b26650f260d68fb0878716c40c0427983fa02c213ac27904ea0a0c8b64279a34209e48aa4153883e054c5d143bda00e1b4480443a3882e3f641d143a9a316464c2208fe484c7097c131439f86c60da411a4399a86e076c11bc6cb046d0d9e0a881e884a3077c0ba8209286e07b20d0c5a706e1053e2d583af0eda13dc0a788dd028a1f1c17684a505e608ec23481a0829f13dc0a782ed04a107060f5836703810e4634a84b887070604018438183ea0bcc0e0437f86fe1aec5ba437f83e61aec603437d987a07cc5c0437b96fe07cc61d43798a9e4a6a1bbc45f25350dd62b084168273145c09c4373a15e3f3c0d4907085930b2462a43718d420e021a5c64306950d96968809e86bb1adc35d8cc086b30e841b243578afa4b32062c2a501aa0314242846684c34d6c902866904c1094e3d290a081430bb412980a10ea609421a4c10f0d910d1638a8158849307b41768248868752ec117433f87a21942194c63d06510cf60408022867743448cc81ab21250cde84f90df0356468a08dc431066e046c7db4337836e415c82a4335a516157218cc28d2a5906267098e191afa06a471f416582ca02f41088188862f22b408282e523350c4ea5788ad005a510c0fc83d324c60334594803107721a6cacb88d111be4f0c064430f85f6053ca23419383aa22640118281286e00ca07fc19301fd01561df83a7072201540708300861b025c00d430590a2485a180c38b1ed90bfe07384b7288a578a17ac3012a65) (q (ReplayFast.packedGroup 6 0x12600c81670abe064a00cc01b0092006c09f81670062057c12780cd02ce006432b801b06da0b0c0a341718302008a0afc15f02e21d9400cc01b0032094a0b8c03102cf06040ba415f819a0be432b803100360ed400c83eb03de20ea0abd19923160b5c8c94151a5ca1d42064c1e1045e07d205ec8df019102069d481f880a303340c08031076a0694158808100a202240a891f909ee1fc434d86a111be00ec0b780e7281602f2040c1a50a920ac202ac3b30eaa0bec32b8295019a51e401a83d50192238c40f838704c20a741dc80e723fd01460bd805500a20204019808902ae08dc122415783e2008c1c186cb03f102060ab813503b6077410781eb03961d5c1ea81cd0b560ec417d86ef1102234446b88db105e20843e2829d063a078c10b80c7278901460bd805103b6083c0f5943703950146019815702f601540408399045a09141af83b1113e47e40ff87f10076237ca5d80508103081c0b3820d03d2057c22884f705f60d7c16687f10d361a8410b88df0456578c01180810f4252ec16540558cae09440f081c300aa081c0b3820d03d20f343a9405580aa08d4483817080ab0c8c1168245079a01520e1c1db03ba083c0f58659039505ee0c0802301021e9c32b817902ae060401180810f4e05ec17b81f482f7060401180810f4e08bc833413b8c2604ec769414da23a444c16b912882073ff416d91da81cb093c07280210b5e040c2698257164a2bec2c3827101ce2c8c1eb83fd25321004414410385ce093a07ac2a307be05340bd40ef812a2c942e780ef28ba041407a81030d6e414a077c0210ff21b741b18b25162e2c8c35b8b2507a21e14471836101de0bdc76b8a72826b2c9404ac24f007600842b0879f012a04d435682ff070a070ca2e836306c90bfe269855905fd02562e8879f0042116401d83850f3e158408180f501290d9615f912686c700843fc864c81df03bc53c436180420bdc0118a8707a24d742898a8528521fe4539422f83c208bc1af81de86b749149e0434f80a60d621a6d1c123b20b6c7fd40bf817e0d3214dd12905de444a14cc29905362384a22831f869e0c7a1acc2f700350c7e7e38fcd05ae3f220bec31f02f90d3e1a7911505b6447a1a7c2e305de44421a6c49d090d09be2ab826e8697002c9e042f3a53611ac097423f8ab21584a4b4223815e022610280891879081600f82f7155502560e182bf208902268a88222803f022460f8223290600445c08c5f0b56007c8b88c3d058e30bc04f83cd124a2c7200fcc6104460044a418b81003e0252044c223011202568a88c3c811308fc11194831702007c630801305da303200fc34b18be0f441768c0d05460bdc1798aab17f20254629801f0d42022461784b306b6031c1028c1e812b088c07384d3245a307c3a9809516390d2e0f98b1d0aca088a19bc657221d071e0e393c0864b0b5c8df4083889a020a189c44b01050c3e33d808285df111404142e38886020a16dc44101050b5e21f808285ab19e404142d18cee020a166c3b108a90b0694982da85770bf4ae14239888e08e20a9c15306c10a2600886b084c30ec418741c3807609820b4c5b902d102c60d280b08273070c09c41bf81c606fa139c63905dd08fe96882f8844f069c0da90bc815716cc8768041118500ee2a78549007501e62668573099100ee113823f00460aec03c80ab007608e40198031049e0c8c111403b847e008c15d80ab0076064e01880cd0326088a129c03304e600c211fc0790156060411f82530aae195c2a4825084a7094c144813f827e03f2144c0ab00f208fc1c1855704cf006c019826704e7093c3a980cc847f094c38886c103021bcc35841e1873e07820afc5a30b56059a07ec2f3028d01e62a780fd04e6153c03c84eb015653bc388815f1e060bd2113c0ab003501e62a9854f01fa01e43a7855704e61c4411382d505ae02ac2a7807926f6174c3958549047e146c17a423f85ea112412192850a86162c2769591004e037c166422784e6153c38884eb02be02ac03c82f5044e08fa139c54f04a702ac18640798a9e0be4395807905c60e4c1c4827304a60a249f682c109bd0a2603c872b29de1f4c2a780ab0ea20c947a282dc84e755ec72042538aae0b8c03c87d30a9e02ac040919f00460a2417c82c0839315642f585e5289506ee26884cf004506466eb8d6100f505fe34b859481cb153c0bf82d107aa118401080e5070a1c542b080830d6e108c0ac417f87761eac9ca8b1482e7120404140a9a99602a2058c1cf008f4cc40b98aa48023060402384d503920de40c08565078e0f0c02381810be21de42f281c9024a135426994830eba004428c933f016100461e3818104a60604968801082170274049802680230f1c1e18181008e134c0e481250be21de43a6802109aa09cc09180832906042c15180110572086416f817f0a9e067419b834b032210fc8cb410b8302011c269802107860f1c2f8926f0d4a1de426a81c904e606ec04194830626042c31b854f033a0cdc1a6834b869606d40d7905b087e41621a6c083069e06441bd840d06f90d2e1959069087e41aa195c1ab21690c4e18991a3020a0cac89b81b521390cae1bf913a8627041418986d5228606d4851431381060d3c1bf91aa8163010418980b0860b0ba465d427980d609e2139c045060907261398181008e) (ReplayFast.packedGroup 6 0x3e2401e80cb004605c41dc94cb267216149f980e7029500f616e8069014a061c00186650196008c0b887470e9e0cdc1e280e3007a1bcc0b081010f2100f605280cb00460b740348187066e23c41508065078a0a8c7868f0b0006027c01e84050701029616e80918196008c1d28013013d01a62b3809100d2000ca9685670d0a1d3c3a6855f038e032c01180b50aae000c470952d05160c6408181210322205406c40698006029406580230cca09642b3812700d204ba052c5670123000c0488241049a0f7c06580230cca1a243a3818f069102463a780b50196008c04f809102b6004c04dc0cb01b2008a048c0cb0046000c08e8665250e01cc06b812708de01a607384d680074b0c034809100ca000c04d83a505b9026e00180cb00460bac04f4091800601a406580230322024404d8019015202947c5930f05b902a6065817100321eb432b89a3028d026ea218091a586064400180690196008c054809b012203641df810f02ba1d3419740a9813e032c011817100620b740098266800701a4065802301460a3c001824f023251e40c880cd056e02a40098195003603cc34d814e8323032c0118171078a038c3fc86d8800701a4147868500064b0c04f40038196008c05181710006184406694430f5a03cc32b8311058600ca08cc72d07c200ec1aa8351060645aa07fc0cb02e200643d640998e9e430a034c0692586032c01181910522046431a86870d020ad415782b3044204c4093888b09ae1a9c3d882e1060e0f8c04f4069a5860644148811903761a1c15a86c7019605c43d680230262049ca0d8d65041e03fc0ea80990d7201a20ddd2c30196008c0c8829102320ad4a4e81310d0e07e426b419183b2051a08cc1d902320a440a3411983b204640ca8146823307640a381d903c2032c01180e7026206ec0f893d501f218ec1108681038248dc1c582011bae06442c1811909ce20fc25d87928403232c04f41c183f2027c08281c104c907e63fc80cb004600640fc41f18196008c07393d50ff205c43d68749003207c40fcc0d9049e07d632b80a883e31d6c0a341e183b2051c34385350196008c34386810a1204bc75881df8e9e040a054c0cb0046027c064805100764c9a012c25f0196008c17482f50f420f6c0549443004a084411d41d98e9e09aa0dfd53b037d07063939466837f032c0b881f503be0802083c0330646081207ec0e303b204c204fc01b012e041c065802301fa006c0ad8233013d03f607e801a820f006c07983af0196008c1768035005a085c47188eb11a61f1c08381bf0d360782083c0cd0cae49041fc83bf019103ce0658171006103aeabc8045808a0822065c0cb069e093a065c35902120cf43d3810901d6041c07981f10382033401884510fe2237c45680ca83e31e8419e40f381d6294c1408109067a0e1401981f907ce03ca083c1f1019a041c52981f1019a041c084833d01d60e140fc80f325ba0f9c0448d830065041e0848106842f4d741a140eb82120cf407587a706b103ae084833d007603ac3d642159f9606bc7f2420ba48a2132104c04b0261080e0dc81b5035e3fcc8488621219d045699f93cc820f008c08383cb0045000e1538115000507b60ce82b1215242b416b90a683c31db42cb88cc81ff465c07f919083bf08240f681de83ab0fa40e541938112080c50e803282ff064c0bf4181a38e0784800414190a21f8a003c007024a11cc32f80cf81b60af204ec65f0d123e2c8ae874703dd022e2a785e50bd645ac00e81412c0d001e2388007042a08d4045809d038a033c035812503aa46840da909b268206042a784d683ab071410a812505ae479c2f884d70303134c9ea87f90cad033e01084d3049d027609281230459022e0038215038a08d409281230212086413a8217013a4104810915b0c4e022c24495372399027610c866b04ea01ac10a81250246042431282d7208640948af9195006e02e4ab2808b07d22014403848904161f749588021058a033c0da907b25520754847809d06660d1c9a64007842a04940918109045619ac2388235046e091482490db04a206940c080a304b217c47a6852f058a0ccc00342518432085a122c2d704a108de09181252082432411b8109034a028c12c8f4d048a4632128c1092086433411b81a5014609647a69195048b0b1419983e9000d08de10c82bc846b445c89a82d7224108ae092812308e208b4084823505ae410c812917d0172194c11542358212409c82491dd230602e432e87e104d24682116c109208240848d89179238a02e432e822b84da1f820c0c125234247ec051818127aa07643d682f500320aa210bd415042e578c01042179ffe44d40dc91a0841f473c8f482db2011076e0ed8ff88207040c8e1420d83fa4532103c02109a629d20ffc1ff2375076e0ed91bc83ff29148e941fb8be207ba0f9d0d3225606b47fb41ef8c0e052473041eb8be205320f4cc3f03e62e0a0f1d18b1fca0bbc8cc41e185b647820eed0db035a44d20edc2db23a9001e00387fd03f507361778ff683973f5488d82db224d070e80391e705b647320c9c3a70b2905ee15f91e682eb0dcc0ba81b3034e3ef20bac3c920bd059e14d8fca82bf51543dd8130827f282c06686570586092207fc2db1fd10126883910505ae442a00cc01b009204fc00c80d90d6a03fc169413f827e)))) (q (q (ReplayFast.packedGroup 6 0xdec1bf809c81c30384009814303a6073c0e88027024a01e402881770312050403b8397073a00b43a3835103390506051814300a2050497441478142028ca1994550a6a107430180a7017e031428595a7028700c42ca41418dae00a4325413fa0020b6c8e3413b803e0dec0b1812d015e1a848d8412d857e07a208fd13323b60afc06a81e8820f076c36981fe81db06d47d640d3803a034c05540e9825a424a04fd1ef064a475a020d0c5034e421a01ec041013e214401e811f0f6e01e4009802d0e9e008405980ed020e03a49e680ad243204ea074c01700d604ec94880e90155047e04f8851012e01e4009874f00423f640c2816703c6571c0dc81af1f75010626d803d812e027c428831b023e00b403c874f0042041c0c2803d001e01048b5813a807b047c3a781070e8a004c03c802d01aa00f4010837b03d2007c05791c1235a462c29481b5218e4b6c844413b8676089c096d08d05ae422208fc04522cd011e023864c80eb01cc1f48075015e324c18282df108a0af204ec0af2365000e04e8002823b081c001411983f6000a087c1ef0005041e0f580028117022c0014101847e000a055c0ab000503fe0e4800281fb49c400140f582da000a079c357000503c60a4800281cf20ac00140e58c0e000a071d40f0005016e02d800281bb0b1c00140d98ac6000a06bc43700050356a418002819b454400140cba1da000a064c4990005031e2f38002818b179400140c18a8a000a05ec55b000502a62a88002814f16b400140a58ba2000a051c4d5000502862698002813f1e94001409b8f3e000a04cc5f30005025e2f88002812317ac00140818b66000a03ec5af000501e62b2800280eb32541748cbd01f24a02039d21700d3004442840658d26030202ac0030cd616bc12e839100f50146001802109a60144a4840538d6e04d2028c033005a4a6c02982d5061e0b4436b86d50006039401084d30b5e2c7c02a91d323aa476c41581350d2255a40829245248e4764162818d01ce1c54387917b025a13fc078847d00a1014e001802d2536008426980530d361b4c02a91d123aa476c8ae828f2bc5015615f8b1e80a7000c014802d253600842698b1f057e47448e9805316224e0435d91d480a7000c016929b0042134c58f82bf23a2017c03f85af00a6102c02284b104e6127c189812d10b203c4445927309d201e42ca86b70ba22c92029c0030042134c2d78053023e12d43a7835680a7000c01084d30285014619f8b16809b000c2d7865f066900f63d58002806b47047fd82ef23e100ce2b080028063000c2b0805e805b153c001402383be061200dd489000500664968002802b431c86582d721a1004e2ac8003803222b401680cb02e200c4001827d003600d400a80330032032c01192630772004c0d28055010100d600a80330032032c0119263019a000c0098451017a1fc200dc003002a00d4019824b02dd00661868013034a006432b83c50196008c07181e7119a15fc0e7953b0006027c478804d01e9006600d830d00060a7c04f80f3002a004c0d280cb02e2008c083816904a5000e00a80130196008c00181bd003200ec079953b032500ae334802580a24a52001d4790026069401d819d0562005400180cb004608bc01282a307c600ac85e862d050a051a015c025054600ec065802307c60b0400981a5002a067403e821303ea0f8c00a80cb00460f1407186f3051204ec0f340258076025c01280cb002a004c0d281bf0045009606581710492005400980a10035005601e801505ba005400981a50006032c0118171043e09dc01280c701c604940668657062e12cc0184015807a0054015405180de01d200ac0cb0a4e05c49088015007a000c10f8141255100ae01682e9028d009600a83bf019605c415e83010652205a00ac0cb0046039c00a922d072a484400a803d00260694065802302e2009404f87ad01ad009600981a5077e08e4065802301ce0054916839b043e00f4001802504ee00ec05382932b8617dc0f640258196008c2458018802b00f416e8015007a00940eb80cb0046039c00981a528864d8c1fe812709a24d9a012c0cb0046498c015839b072a0a9c1f98ecf0f42114c012402b8196008c93180e7032e0efc15c802b094e51e4012c03d020a0b9401e80690026000c065802300a2051c86e82832181005601e83bf0026069400180cb0046003400a801d03a60a9406a810f245a00ac0128053094e498c12a819900ca0414172806900a2051c85c826d21b901a600981a504621482032d47900a70a94065802301aa48b40524025854a032c01180d5245a00f416e83bf07da005400e83bf0196008c006810f0056074c15284a701aa48b402980f107ba059401280b480a7032c011817101ba031201ed4cb0121004e12780130ff2004c065802309ba03f2009c24f00a6032c01180130006028c13b80d88027014c00980910135004e02982dc80074b0c032809f00d2000c064803b0562067404c400380ca4b0c04f8003007a0a2c14686650196008c009928700e606440b5812701ce1422032c0650a4e019401e8003048201a4065802302e202a406bc48b027d02a603282fd000600f41458749241e03fa032c03d00060a2c0c892c3007a000c1458069019a195c07f80f3062200ca01ec03d00ca1d3ca8440658006199412d800b1c1a) (q (ReplayFast.packedGroup 6 0x9ec1e082ba8083037401fc02d00f20672003c00d0f66004c098804b278218146489455007e04bc02f8071059e128405280c7083a001a01fc53d2b32180401b400d808207149b38049007e004c13c853d001a0c849b38043007e05340558056801b003445683fc80af021c1434049a62e01062078184807b3eec86882ef218d00ee0588e72806f000c02293c080533f940768fca803f007c84081b920d9007e0d981b7221100160148005003e07fc009885300fa55e40258edb01321d3c014c01f000a3fdc8f582e323a5007e0028097000600b40bd8384803b00c404880c5287a013c28b84a9093608a40a18605003a04f405484f0803b013c09e88c32b21001601b8005003a007c7ff8097077a00b475b401f881e0bbc89a8003003e044408b904927e2409a00fc2ef03ba01e408e401d806e00140e691ea800b007400f803b005204dc00291ea805300a401dc01f238a00de01686a2803b007c01b91c50d4650ac00e40378a0e03d400592950c02030420b401d8152007401040298c721a8c94e800b01824f0200fc01f1fda00b401d401f803e00a401b8507026e00140158517212a06a420790d2806f00a409b853d006e00140f94037a87a05d2014c1370052001401b803b0a3e030429d853d288a02dc869800126364dec02b862704fe45fc1a08063101e204c95187e7043654c40c5830b212a04cc30f403b802600ae94b802b26b500de05480bd01b24a5c015c601069500a601080bd04dd001604880c5093600140a18531004b4a5c9ad80172ac5007e8dd8097239900768649117035a3fb2008c397071e0fc4058400980f20144016800305e6000c08f4007800649140038639020d001e922803b0082016a002c0a7018a142c0a14003802601e406a80a3000a001c001801f00220194004815502f100260038051000a02840328009003a049c22e80710346024406280970e8e050c0a080e5248d007600380a3000a000c05d80a100ca024c0d1808a8013028c00280070cbe007c0088065019e046a003c007014201a400f800900f61a4c051800500e6033434d8029055a00f420b80d5004a0244062874700f200b4028814301fe0504648812301b602fc196809d033e00bc195812b220e14a4852400981420522003c097000e028c050801f082e001403280090da6083c8a191cf024602d48d5868d00e9002600380a30142007c20b80090386479c091836e8013001c05180a1003e105c002806523c6472489e82db2006048c82680b5234a01d4146828f230a58348b74007800a01949de941b024d0016024809b000a025c015803a800b026c02480a30142007c20b8097007600140a78fff238a0b6c8ee40058246025c06280910146028400f8417013601240328109000e517c25e9029238e4784825848f006e02e403080d10fb200240a1950f1662037c00e80c30192437c4d4800501aa0af407c817d213d0026032809720520424091904b017203443ec87df0142162c4d480f700121384174813302162fda064c0970142071402880d3016a0dea04dc0a100d2009405180a1003e105c008803d0092026c8fe40498146028400f8417019200f40348011004a1b5402440118142004438e40c98146032436b8007012e00ac09040c98192025c02040c9812e016e36a9200807701048fd401f803e491404b803b00821804051805b23fa47ec19c8025013704848f08123098a412a02dc6d5003e491404b803b00821804051920106720094024d1cf05ae47a2020c6d70da647f201dc0650d91007e00f809b021e0194052879507120104051874700b6032405080d7007601e4198805100921eec45f811a8093028c04e821c8083028c6ba401f812e0244730801f01f60284087801707c602943af860500ca049c8fb839b071a0e840bf853309e1007e05187eb00ca068c0788e610ebe180c30280a1012e0464a2e802d00f21d1c1988051024a01042c5848701be00740698177003d0106302875f00ca068c05187eb0232398403c833100a21d1c016809728ba03c407f80cb003f007c024832b01c241ba00fc0510142028c00f837b025a02bc020412580f2014401680650142049c08d845d01fd03c6052875f00ca02840518419001a002c59881a301e202442ca40f18146028420c800f0c0a00ec278402b80ca028c015402580ca028c01240e1a0d60b5c83440df818a0244006800b090e068c0a140bf82460f4a032c0c50122028c06f80bf0c160194016935a80cb025c09281470146072c06f80a3024a051c04b80a100ca03840a780f0824304fc8f091b705de3fca078c1250142037c0328097028e056a070c097028e0494051874d019a01e43ba805102ba070a06fc0e1029603c40b08147024a028c04b802d00f2004c3a3874d0d46014405a877502821814306861309de039434486c501be083c05a8147024a028c1ae81e503aa0afc8cb40df828e048405080a305be04ec12180de82c300b40788147024a028c3518097039503c601680f082bb028406a837b0d42058a0adc0a3038503c607880970296051c09280a30386028c0928147029f1b5c0c040f181c2028c9ad92970c1a005c00984f081cb039407893d6827f04fc16b82e31fdd052e07080a1024a01e40288141029300443454141802600b42c7858d01fe324408d409d80a20284051801f025a) (ReplayFast.packedGroup 6 0x1e40168033019a001c000800b0012000c1fd8097000a04d43bf85cf020a003c53e8a8307a20afc9ae84e302420d140ac88e5016629ec38687c110ae53aa007c079019a0bdc58b400d819a00b4000800307f600cc15f801300f200b401980cd000e00040058009012e0014006800f002300cc0008003012e004c03c802d019a001c0058203232d003e03c8052801b003c006400b818a000c03e929726b6011c00b800b0c1a073c46184f1093a050a007d1df05de46ca006d1e906ee4022004c747005a00cc00380010d46033400183fb012e001403c8009005e072c10680388013000c3fc80468003004403c8001001a1d3c0774001801a1d3c0048033000a00b400686a30e9e00040818033005a01e41064001805a00cc00686a30e8e033400883fb0002060c85e4001800a0034007803300f2004405987470026005400c828f04be033401683fb0d461d3400081ab211a14a484b40198d324f3200ac00d0e8e003c0198079002202cc3408685051e1d3c3a68007000a004c1968e5b2b26045407181cf078201347038264802300343a7800980660334004400f805a00cc00686a30e9e0014081400d800a00cc0068185081e00f40078033005a00140068079007a061447081e3240a00d41aa92ca801b01e40168033000a0ddc0ab800d002a004411e801c802301e40168033000a0ddc0a68135019a00445ab85cd00262d54271800d002a01ac15f852d10fe1f0c02886b71eca29f4811810d02e50046019800502ae0fa40a6400d802201bc019800500f20034066814d00a20d8a008c079001a00cc00880511ec900460068007000a0334019802d00f2004c07e929702ae03cc0a6874b00a2027c9e680b3015a03a49608225062a054c0fb8522801b0014019802d06ee055c0d7814c800f0014019802d00f20084003802300320034048801f06ee003e0f181b104290036003802d06ee00340628097000600c40118019000e01e401080cd006600b400981a1007600440d88d7c801b001c019802d240a00340118019006600b400388e100f200840028013001e078c0d883550592088c7f540238066103c003401f806600b400388d505b201e4009808101224cfc0144019805a006401986a3000d003600680068033001c03c8021000a00cc0168013001e00f40018097018a024401880190341006e07f813d0dc6054200cc0111c7d003e003802d06ed001e0078007003600643a790d8803700640198005000e1d3c081801900f2008400d874f000e003c06680330026002408a82aa803700643a787470e9a001c0078079004200140668033005a004c6b4801f0112006c05782c918b20d542128103143a04a4a4d8c1c803700643a78007002601e4010802d019a007c044874d1ad21d1c00780050066008c1648c590b46006a011c0050e8e00b4066801f00460514009808909c619d401985a10a0221d442d802700fe020a011c0230a5246240d590868047463c0d5908a8037138c33a8355084a008c280887510b6009c094801a804f0bc41a681b10a520c4a011c1450035007e06a83fa8033001c0028033029a00cc002800702ae003c03c8021035e0052007c00700f200cc016800f0032083200ec0e9036a053200cc00f005a0c2400280cd0066007400c8156803b00140668033003a00640a6401d80f2008400280cd006606d407480198e9e00cc004400f8066008c002c01f00320334019802d00f2004c0028003012e023400e83fb0196011c0138037001e1d1c017803988ea42d201bc0210f76046a007c005006202440628097003e00b4009849b0b2a00dc00784f10dc61b7c3a84037800a00c400f80c50122126c2ca801300f200b40198027003a000c04b93c10c0a13c400b80ad023603ba013c031012203140fe93c10832181424d805c800b00cc00980050102039c01395792782525c105402b826a1c5453d40278096013c065400580f203340138047005a0fec0198019002600ac3a78745006e07f4002914d053100de01790ab0a524472015c079019a009c023802d07f600640198364804f00cc009815f00fa039c0229497006e03ac105401f8066004ca2280cd005a01e40e981cf03a236e4015819d003e00fc0238003008a009c036818900a1007e0168079005606742c485810032033400f803900821d3c04c4041805601e46dc81cf0066004ca2280cd005a00fc5338293050d00fe0ce838f073a0c9c71f8e191cd6023c7394039839e000c1fd80471c7e170473f401f8066004ca228079039e03343a387450072044c4448297003d00e63a287410e8e00b403c802b033a36e42c48581019a00cc009800b2782021404a8099039e000c02392e9007638fc70c8e930a4a39ba015c1d1039e0e5c1ce803300265114066802d00f200ac0fe916b033655e44448077052e0d4414387451d3900ae03c81d1072e0e740e980cd0066004cafa83530e8e1d1401580270096068a015c1cf288a01b41238889003f0a1c74e4019805a004c019802a801b00b401986a28003435482e90c70002435c36d84fd0071001e0018018800b00b40098005001a0104003804b06b5001e00687b3000e00fc0098043000a01e4a218041288a00a49239245003e01541318a7705ee2caa002c079001a1ecc0248835000900a6010801f803e00a2024c00d03fa0402021d4450272))) (q (ReplayFast.packedGroup 2 0x3e0058009000e0004062809700fa0014019802d0026050c012821c801b003c0038001012e53640e7800b0012000c0028033005a01e4009800d093a035c1e0806700320c7a007d3af000d003600080c5000e01f40a180090062025c01680130035002e0008003019a00b41fd8033057e004400686b30026) (q (ReplayFast.packedGroup 1 0x240058011001e127400680cd00060fec04b8079002623841bb840f252e11ac902933f06aa00bc08d8059005500467438e7905ae0bbc73f83771af9) (ReplayFast.packedGroup 0 0xcc0028001012e0024005821d0002001c0168033000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37909 : (runProg 6 (evenMask 217) (s37909,get4 s37909 0) p37909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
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
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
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
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h40 h56 h64 h79 h80 h86 h92 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R Z6873 u64 64),(R u1 Z3 1)⟩,⟨Z796,Z4426,(R Z7845 u64 64),Z796⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5207 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6146,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z158,Z3722,(R (R Z7240 u40 40) u92 92),Z158⟩,⟨(R u24 Z1006 24),Z4742,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z1905 109),Z5347,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2663 124),(R Z6316 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z349 u103 103),Z3996,(R Z7421 u80 80),(R Z349 u103 103)⟩,⟨(R u93 Z1287 93),Z4909,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u44 44),Z5642,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z2985 124),(R Z6516 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z512,Z4184,(R Z7608 u40 40),Z512⟩,⟨(R u29 Z1473 29),(R (R Z5066 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z5976,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3232 u64 64),Z6678,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z6996,(R u65 Z30 65)⟩,⟨(R u86 Z921 86),Z4519,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1765,(R (R Z5241 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u49 Z2523 49),(R Z6192 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z181,Z3773,Z7285,Z181⟩,⟨(R u29 Z1062 29),(R (R Z4771 u15 15) u79 79),(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1957,Z5385,Z1957,Z1957⟩,⟨(R u56 Z2748 56),Z6350,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z383,Z4048,(R Z7456 u80 80),Z383⟩,⟨Z1342,(R (R Z4932 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2203,Z5701,Z2203,Z2203⟩,⟨(R Z3024 u60 60),Z6552,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4211 u15 15) u79 79),(R Z7718 u92 92),(R Z563 u79 79)⟩,⟨(R u93 Z1496 93),Z5114,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z6016,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3297 124),Z6748,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7132,(R u65 Z63 65)⟩,⟨Z967,Z4584,Z967,Z967⟩,⟨Z1822,(R (R Z5263 u15 15) u79 79),Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6242,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3852,(R Z7349 u92 92),(R u65 Z233 65)⟩,⟨(R u86 Z1146 86),Z4819,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u39 Z1994 39),Z5541,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2828,Z6392,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),Z4087,(R Z7484 u80 80),(R u65 Z447 65)⟩,⟨Z1380,Z4981,Z1380,Z1380⟩,⟨Z2235,Z5752,Z2235,Z2235⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6586,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z593,(R (R Z4246 u15 15) u79 79),(R Z7746 u40 40),Z593⟩,⟨(R u93 Z1532 93),Z5139,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2381,(R Z6058 u92 92),Z2381,Z2381⟩,⟨Z3333,(R Z6779 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3674,(R Z7187 u64 64),(R u1 Z101 1)⟩,⟨(R u24 Z990 24),Z4670,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1854,(R (R Z5297 u15 15) u79 79),Z1854,Z1854⟩,⟨(R u113 Z2603 113),Z6286,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3881,Z7390,(R u86 Z285 86)⟩,⟨(R Z1198 u88 88),Z4854,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2082 u120 120),Z5602,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2928 113),Z6436,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z491,Z4134,(R Z7540 u40 40),Z491⟩,⟨Z1418,Z5020,Z1418,Z1418⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5899,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6622 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z695,Z4294,(R Z7786 u64 64),Z695⟩,⟨(R u93 Z1592 93),Z5177,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),Z6104,(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3385,Z6812,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z6880 u64 64),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4444,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5225 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6156,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z164,Z3738,(R Z7249 u40 40),Z164⟩,⟨Z1018,(R (R Z4751 u15 15) u79 79),Z1018,Z1018⟩,⟨Z1924,Z5357,Z1924,Z1924⟩,⟨(R Z2677 u120 120),(R Z6328 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z353,Z4010,(R (R (R Z7436 u40 40) u80 80) u92 92),Z353⟩,⟨Z1304,Z4916,Z1304,Z1304⟩,⟨(R Z2162 u44 44),Z5654,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2991,(R Z6528 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4192 u15 15) u79 79),(R Z7688 u92 92),(R Z533 u15 15)⟩,⟨(R u93 Z1484 93),(R (R Z5072 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R Z5988 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3242,Z6683,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z35,Z3582,(R Z7026 u64 64),Z35⟩,⟨Z925,Z4528,Z925,Z925⟩,⟨(R u39 Z1782 39),(R (R Z5247 u15 15) u79 79),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2527 49),Z6200,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z187,Z3797,(R Z7298 u80 80),Z187⟩,⟨(R u93 Z1082 93),(R (R Z4775 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1963,Z5411,Z1963,Z1963⟩,⟨Z2777,Z6362,Z2777,Z2777⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4055 u15 15) u79 79),(R (R Z7462 u40 40) u80 80),(R Z401 u80 80)⟩,⟨(R Z1355 u92 92),Z4940,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2209,Z5718,Z2209,Z2209⟩,⟨(R u124 Z3030 124),Z6560,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z567,(R (R Z4217 u15 15) u79 79),(R (R Z7726 u64 64) u92 92),Z567⟩,⟨Z1500,Z5121,Z1500,Z1500⟩,⟨(R u45 Z2338 45),Z6024,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3306,Z6754,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,Z7158,(R u65 Z67 65)⟩,⟨Z971,Z4599,Z971,Z971⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5270 u15 15) u79 79),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2574,Z6254,Z2574,Z2574⟩⟩,⟨⟨Z249,Z3857,Z7357,Z249⟩,⟨(R u24 Z1154 24),Z4828,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u39 Z2000 39) u40 40),Z5576,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6408 u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z465,Z4098,(R (R Z7488 u64 64) u80 80),Z465⟩,⟨Z1400,Z4991,Z1400,Z1400⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5801,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3089 124),Z6594,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4250 u15 15) u79 79),Z7759,(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1536 93),Z5146,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2385 45),(R Z6070 u40 40),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3341,(R Z6784 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R Z7192 u80 80),(R u65 Z115 65)⟩,⟨(R u24 Z994 24),Z4687,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u108 Z1858 108),(R (R Z5305 u15 15) u79 79),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2613 113),(R Z6293 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3885,(R Z7401 u80 80),(R u86 Z290 86)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4861,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2116 109),Z5608,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2952,Z6444,Z2952,Z2952⟩⟩,⟨⟨Z498,Z4146,(R Z7544 u40 40),Z498⟩,⟨Z1425,Z5037,Z1425,Z1425⟩,⟨(R u108 Z2290 108),Z5939,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R Z3180 u64 64),Z6654,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4374,(R Z7793 u64 64),(R Z719 u80 80)⟩,⟨(R u24 Z1623 24),Z5186,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2469,(R Z6112 u80 80),Z2469,Z2469⟩,⟨Z3428,(R (R Z6838 u64 64) u92 92),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z6908,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4462,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R (R Z5230 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u113 Z2514 113),(R Z6168 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z172,Z3759,(R Z7264 u64 64),Z172⟩,⟨(R (R Z1036 u88 88) u92 92),Z4757,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1945 u40 40),Z5363,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2708 113),(R Z6336 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z358,Z4024,(R Z7444 u80 80),Z358⟩,⟨Z1321,(R (R Z4923 u15 15) u79 79),Z1321,Z1321⟩,⟨(R u108 Z2174 108),Z5673,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3015,Z6534,Z3015,Z3015⟩⟩,⟨⟨Z542,(R (R Z4201 u15 15) u79 79),(R (R Z7696 u64 64) u92 92),Z542⟩,⟨(R u93 Z1488 93),Z5077,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z5996,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3259,Z6692,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z7072 u80 80),(R u1 Z39 1)⟩,⟨Z933,Z4535,Z933,Z933⟩,⟨Z1811,(R (R Z5252 u15 15) u79 79),Z1811,Z1811⟩,⟨(R u49 Z2531 49),Z6212,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z191,Z3827,(R Z7304 u80 80),Z191⟩,⟨(R u86 Z1138 86),(R (R Z4782 u15 15) u79 79),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1969,Z5522,Z1969,Z1969⟩,⟨(R Z2781 u120 120),(R Z6369 u40 40),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4070,(R (R Z7466 u40 40) u80 80),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1359 u92 92),Z4946,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u108 Z2217 108),Z5733,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3034 124),(R Z6568 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z573,(R (R Z4226 u15 15) u79 79),Z7736,Z573⟩,⟨(R u29 Z1506 29),Z5127,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),Z6034,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,Z6759,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R Z7166 u64 64),(R u65 Z71 65)⟩,⟨Z981,Z4614,Z981,Z981⟩,⟨(R u108 Z1846 108),(R (R Z5276 u15 15) u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2578 49),(R Z6262 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3873,(R Z7371 u40 40),(R Z270 u22 22)⟩,⟨Z1165,Z4837,Z1165,Z1165⟩,⟨Z2069,Z5588,Z2069,Z2069⟩,⟨(R u56 Z2841 56),Z6416,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z472,Z4116,(R (R Z7514 u40 40) u92 92),Z472⟩,⟨(R Z1408 u92 92),Z5002,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 Z2275 108),Z5852,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6606 u40 40),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4262,(R Z7770 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z5158,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z6082,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3355,(R Z6790 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R Z7197 u80 80),(R u65 Z125 65)⟩,⟨Z998,Z4732,Z998,Z998⟩,⟨(R u108 Z1862 108),Z5328,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2617 113),(R Z6300 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3974,(R Z7409 u80 80),Z300⟩,⟨(R u24 Z1218 24),Z4874,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2133,Z5618,Z2133,Z2133⟩,⟨(R Z2968 u60 60),(R Z6496 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z503,Z4155,Z7559,Z503⟩,⟨(R Z1436 u60 60),Z5049,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2302 45),Z5958,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3195,Z6662,Z3195,Z3195⟩⟩,⟨⟨Z788,Z4384,(R Z7806 u40 40),Z788⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5196 u15 15) u79 79),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u108 Z2478 108),(R Z6126 u92 92),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3451,(R Z6848 u40 40),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R Z6940 u80 80),(R u65 Z26 65)⟩,⟨(R Z906 u22 22),Z4495,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1760,(R (R Z5236 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u113 Z2518 113),(R Z6174 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z177,Z3763,(R (R Z7271 u40 40) u64 64),Z177⟩,⟨(R (R Z1040 u88 88) u92 92),Z4766,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1950 u40 40),Z5375,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2731,(R Z6343 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u24 Z365 24),Z4032,(R Z7451 u80 80),(R u24 Z365 24)⟩,⟨Z1328,(R (R Z4927 u15 15) u79 79),Z1328,Z1328⟩,⟨(R u108 Z2178 108),Z5691,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3020 u60 60),(R Z6540 u40 40),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4207 u15 15) u79 79),(R (R Z7706 u40 40) u92 92),(R Z559 u79 79)⟩,⟨(R u93 Z1492 93),Z5086,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6008,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3291 124),(R Z6700 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R Z7078 u80 80),(R u1 Z43 1)⟩,⟨Z958,Z4552,Z958,Z958⟩,⟨Z1815,(R (R Z5258 u15 15) u79 79),Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z6224,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,Z7328,(R u1 Z195 1)⟩,⟨(R (R u86 Z1142 86) u88 88),Z4798,(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨Z1974,Z5532,Z1974,Z1974⟩,⟨(R u56 Z2796 56),Z6378,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4079,(R Z7477 u80 80),(R u65 Z434 65)⟩,⟨Z1368,Z4977,Z1368,Z1368⟩,⟨(R u108 Z2222 108),Z5741,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3044,Z6578,Z3044,Z3044⟩⟩,⟨⟨Z582,(R (R Z4232 u15 15) u79 79),(R Z7742 u40 40),Z582⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5133,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u109 Z2362 109),(R Z6042 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,(R Z6768 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,Z7178,(R u1 Z91 1)⟩,⟨Z985,Z4655,Z985,Z985⟩,⟨Z1850,(R (R Z5283 u15 15) u79 79),Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z6274,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3877,(R (R Z7376 u40 40) u64 64),(R u86 Z281 86)⟩,⟨Z1194,Z4848,Z1194,Z1194⟩,⟨(R Z2078 u103 103),Z5593,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6428,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4123 u15 15) u79 79),(R Z7523 u40 40),Z483⟩,⟨Z1412,Z5007,Z1412,Z1412⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5875,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6614 u40 40),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z685,Z4276,(R Z7774 u40 40),Z685⟩,⟨(R u93 Z1580 93),Z5164,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6096,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3372,(R Z6795 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R (R Z7201 u64 64) u80 80),(R u65 Z129 65)⟩,⟨(R u24 Z1002 24),Z4738,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5340,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2640 56),(R Z6310 u80 80),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z329,(R (R Z3983 u15 15) u79 79),(R Z7414 u80 80),Z329⟩,⟨(R u24 (R Z1222 u22 22) 24),Z4903,(R u24 (R Z1222 u22 22) 24),(R u24 (R Z1222 u22 22) 24)⟩,⟨Z2146,Z5633,Z2146,Z2146⟩,⟨(R u124 Z2976 124),(R (R Z6504 u40 40) u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z508,Z4167,Z7592,Z508⟩,⟨(R u29 Z1468 29),(R (R Z5061 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z5966,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3207,(R Z6670 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z792,Z4416,Z7835,Z792⟩,⟨Z1659,(R (R Z5201 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u49 Z2496 49),Z6134,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3456,(R Z6859 u40 40),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,Z6874,(R u1 Z6 1)⟩,⟨Z797,Z4430,Z7846,Z797⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5222 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z6148,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z159,Z3733,(R Z7244 u92 92),Z159⟩,⟨(R u24 Z1007 24),Z4744,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1906 109),Z5353,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2664,(R (R Z6318 u40 40) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3998,(R (R Z7422 u64 64) u80 80),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1292 93),Z4910,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2159 u44 44),Z5646,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z2987 124),(R Z6518 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z522,Z4188,Z7618,Z522⟩,⟨(R u29 Z1475 29),(R (R Z5067 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z5978,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3234 u64 64),Z6680,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7001 u40 40),(R u65 Z31 65)⟩,⟨(R u86 Z922 86),Z4520,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u39 Z1770 39),(R (R Z5242 u15 15) u79 79),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2524 49),Z6194,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z184,Z3774,(R Z7289 u64 64),Z184⟩,⟨(R u93 (R u86 Z1070 86) 93),(R (R Z4772 u15 15) u79 79),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1960,Z5401,Z1960,Z1960⟩,⟨Z2768,Z6352,Z2768,Z2768⟩⟩,⟨⟨Z386,Z4050,(R Z7458 u80 80),Z386⟩,⟨Z1350,(R (R Z4935 u15 15) u79 79),Z1350,Z1350⟩,⟨Z2204,Z5707,Z2204,Z2204⟩,⟨(R u124 Z3026 124),Z6554,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4212 u15 15) u79 79),(R (R Z7722 u64 64) u92 92),(R Z564 u79 79)⟩,⟨(R u93 Z1497 93),Z5116,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z6018,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3300,(R Z6749 u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,Z7140,(R u65 Z64 65)⟩,⟨Z968,Z4595,Z968,Z968⟩,⟨Z1828,(R (R Z5266 u15 15) u79 79),Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z6244,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R (R Z7352 u64 64) u92 92),(R u65 Z239 65)⟩,⟨(R (R u86 Z1147 86) u88 88),Z4824,(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨(R u39 Z1995 39),Z5550,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2831,Z6396,Z2831,Z2831⟩⟩,⟨⟨Z455,Z4088,(R (R Z7485 u64 64) u80 80),Z455⟩,⟨Z1381,Z4986,Z1381,Z1381⟩,⟨Z2241,Z5754,Z2241,Z2241⟩,⟨(R u124 Z3083 124),Z6588,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4247 u15 15) u79 79),(R (R Z7747 u40 40) u64 64),(R u108 Z595 108)⟩,⟨(R u93 Z1533 93),Z5141,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z6062,Z2382,Z2382⟩,⟨Z3335,(R Z6780 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R Z7188 u80 80),(R u1 Z102 1)⟩,⟨Z991,Z4671,Z991,Z991⟩,⟨(R u108 Z1855 108),(R (R Z5298 u15 15) u79 79),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2604 113),Z6288,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3882,(R Z7391 u64 64),(R u86 Z287 86)⟩,⟨(R Z1199 u88 88),Z4857,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z5603,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z6438,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z492,Z4136,(R Z7541 u40 40),Z492⟩,⟨Z1419,Z5022,Z1419,Z1419⟩,⟨(R u108 Z2286 108),(R Z5923 u40 40),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6624 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,Z4296,Z7787,Z696⟩,⟨(R u93 Z1594 93),Z5181,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),Z6106,(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3417,(R Z6817 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R Z6893 u40 40),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4448,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R (R Z5226 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6158,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z165,Z3739,Z7255,Z165⟩,⟨Z1019,Z4754,Z1019,Z1019⟩,⟨Z1931,Z5358,Z1931,Z1931⟩,⟨Z2681,(R Z6330 u80 80),Z2681,Z2681⟩⟩,⟨⟨Z354,Z4012,(R (R Z7438 u80 80) u92 92),Z354⟩,⟨Z1307,Z4919,Z1307,Z1307⟩,⟨(R u108 Z2164 108),Z5656,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2997,(R (R Z6530 u64 64) u92 92),Z2997,Z2997⟩⟩,⟨⟨Z536,(R (R Z4198 u15 15) u79 79),(R (R Z7689 u40 40) u92 92),Z536⟩,⟨(R u93 Z1485 93),Z5074,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z5990,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3245,Z6684,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,Z7029,(R u1 Z36 1)⟩,⟨(R u86 Z926 86),Z4531,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u39 Z1783 39),(R (R Z5248 u15 15) u79 79),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2528 49),(R Z6202 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z188,Z3799,(R (R Z7299 u40 40) u80 80),Z188⟩,⟨(R u93 Z1083 93),(R (R Z4777 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1965,Z5417,Z1965,Z1965⟩,⟨(R u86 Z2778 86),Z6364,(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4056 u15 15) u79 79),(R (R Z7463 u40 40) u80 80),(R Z402 u88 88)⟩,⟨(R Z1356 u92 92),Z4941,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2210 u44 44),Z5719,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3031 124),Z6562,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z568,(R (R Z4218 u15 15) u79 79),(R (R Z7729 u64 64) u92 92),Z568⟩,⟨(R u29 Z1501 29),Z5122,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),(R Z6026 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3309 124),Z6755,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7162 u64 64),(R u65 Z68 65)⟩,⟨Z972,Z4602,Z972,Z972⟩,⟨(R Z1841 u40 40),(R (R Z5271 u15 15) u79 79),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2575,Z6256,Z2575,Z2575⟩⟩,⟨⟨Z258,Z3861,(R Z7362 u40 40),Z258⟩,⟨(R u24 Z1155 24),Z4829,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u39 Z2001 39) u40 40),Z5579,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6410,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z466,Z4099,(R Z7490 u92 92),Z466⟩,⟨Z1403,Z4993,Z1403,Z1403⟩,⟨(R u108 Z2272 108),Z5842,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6596,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z618,(R (R Z4251 u15 15) u79 79),Z7761,Z618⟩,⟨Z1553,Z5147,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6072 u40 40),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3351,(R (R Z6785 u40 40) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R Z7193 u80 80),(R u65 Z116 65)⟩,⟨(R u24 Z995 24),Z4688,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u108 Z1859 108),(R (R Z5306 u15 15) u79 79),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2614 113),(R Z6294 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3886,(R Z7402 u80 80),(R u86 Z292 86)⟩,⟨(R u24 Z1209 24),Z4866,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2121 109),Z5610,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,(R Z6446 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z499,Z4147,(R (R Z7545 u40 40) u64 64),Z499⟩,⟨Z1427,Z5040,Z1427,Z1427⟩,⟨(R u45 Z2297 45),Z5942,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3181 u64 64),Z6656,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4378,(R Z7803 u40 40),(R Z720 u80 80)⟩,⟨(R Z1629 u64 64),Z5192,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u108 Z2472 108),Z6114,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3430,(R Z6840 u40 40),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R Z6936 u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4470,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,(R (R Z5233 u15 15) u79 79),Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z6170,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z173,Z3760,(R Z7266 u40 40),Z173⟩,⟨(R (R Z1037 u88 88) u92 92),Z4758,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1946 u40 40),Z5364,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2713 113),(R Z6338 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4027,(R (R Z7445 u40 40) u80 80),(R u24 Z359 24)⟩,⟨Z1322,(R (R Z4924 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u108 Z2175 108),Z5675,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3016,Z6536,Z3016,Z3016⟩⟩,⟨⟨Z546,(R (R Z4202 u15 15) u79 79),(R (R Z7697 u40 40) u92 92),Z546⟩,⟨(R u93 Z1489 93),Z5078,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),(R Z5998 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,Z6694,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R Z7073 u80 80),(R u1 Z40 1)⟩,⟨Z936,Z4546,Z936,Z936⟩,⟨(R Z1812 u103 103),(R (R Z5253 u15 15) u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2532 49),Z6214,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z192,Z3830,(R Z7305 u80 80),Z192⟩,⟨(R u86 Z1139 86),(R (R Z4783 u15 15) u79 79),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1971,Z5526,Z1971,Z1971⟩,⟨Z2787,(R Z6370 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z406,Z4072,(R (R (R Z7467 u40 40) u64 64) u80 80),Z406⟩,⟨Z1360,Z4947,Z1360,Z1360⟩,⟨(R u108 Z2218 108),Z5736,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z3035 124),(R Z6569 u40 40),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z576,(R (R Z4227 u15 15) u79 79),Z7737,Z576⟩,⟨(R u29 Z1507 29),Z5129,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z6036,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3319,Z6761,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R Z7169 u64 64),Z88⟩,⟨Z982,Z4616,Z982,Z982⟩,⟨Z1847,(R (R Z5278 u15 15) u79 79),Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R Z6264 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z275,Z3874,(R Z7372 u40 40),Z275⟩,⟨Z1167,Z4838,Z1167,Z1167⟩,⟨Z2071,Z5589,Z2071,Z2071⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6418 u40 40),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z475,Z4119,(R Z7516 u92 92),Z475⟩,⟨(R Z1409 u92 92),Z5003,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5855,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3105,(R Z6608 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4266,(R Z7771 u40 40),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5159,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z6086,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,(R Z6791 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R Z7198 u80 80),(R u65 Z126 65)⟩,⟨Z999,Z4733,Z999,Z999⟩,⟨Z1863,Z5329,Z1863,Z1863⟩,⟨Z2626,(R (R Z6306 u80 80) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u39 Z307 39),Z3975,(R (R Z7410 u64 64) u80 80),(R u39 Z307 39)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4875,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2136,Z5623,Z2136,Z2136⟩,⟨(R Z2970 u60 60),(R Z6498 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z504,Z4156,(R Z7582 u92 92),Z504⟩,⟨(R Z1437 u60 60),(R (R Z5057 u15 15) u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2303 45),Z5960,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3201,Z6664,Z3201,Z3201⟩⟩,⟨⟨Z789,Z4386,(R (R Z7807 u40 40) u64 64),Z789⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5197 u15 15) u79 79),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2485 u80 80),(R Z6128 u92 92),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3452,(R Z6855 u64 64),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R Z6944 u80 80),(R u65 Z27 65)⟩,⟨Z907,Z4507,Z907,Z907⟩,⟨Z1761,(R (R Z5237 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R Z6176 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3764,Z7278,Z178⟩,⟨(R (R Z1041 u88 88) u92 92),Z4767,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1951,Z5376,Z1951,Z1951⟩,⟨Z2734,(R Z6344 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u24 Z367 24),Z4042,(R (R Z7452 u64 64) u80 80),(R u24 Z367 24)⟩,⟨Z1330,(R (R Z4928 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2182,Z5696,Z2182,Z2182⟩,⟨(R Z3021 u60 60),Z6546,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4208 u15 15) u79 79),(R (R Z7708 u40 40) u92 92),(R Z560 u79 79)⟩,⟨(R u93 Z1493 93),Z5087,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6010,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3293,Z6704,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R Z7080 u80 80),(R u1 Z44 1)⟩,⟨Z959,Z4562,Z959,Z959⟩,⟨(R Z1817 u103 103),(R (R Z5259 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),Z6228,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z218,Z3848,(R Z7343 u92 92),Z218⟩,⟨(R (R u86 Z1143 86) u88 88),Z4815,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨Z1975,Z5533,Z1975,Z1975⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6380,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4080,(R (R Z7478 u64 64) u80 80),(R u65 Z440 65)⟩,⟨Z1369,Z4978,Z1369,Z1369⟩,⟨(R u108 Z2223 108),Z5742,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3051,Z6580,Z3051,Z3051⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4234 u15 15) u79 79),(R Z7743 u40 40),(R Z588 u44 44)⟩,⟨(R u93 Z1529 93),Z5136,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),(R Z6044 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3326,(R Z6771 u40 40),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,Z7179,(R u1 Z92 1)⟩,⟨Z986,Z4656,Z986,Z986⟩,⟨Z1851,(R (R Z5284 u15 15) u79 79),Z1851,Z1851⟩,⟨(R u49 Z2590 49),Z6278,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z282,Z3878,Z7383,Z282⟩,⟨(R Z1195 u88 88),Z4849,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2079 u103 103) u120 120),Z5597,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u49 Z2895 49),Z6430,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z486,(R (R Z4124 u15 15) u79 79),Z7526,Z486⟩,⟨Z1414,Z5010,Z1414,Z1414⟩,⟨(R u108 Z2281 108),Z5879,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6616 u40 40),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z686,Z4278,(R (R Z7775 u40 40) u64 64),Z686⟩,⟨(R u93 Z1581 93),Z5172,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2457 u40 40) u44 44),(R Z6098 u64 64),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3373,(R Z6798 u40 40),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R Z7207 u40 40),(R u65 Z130 65)⟩,⟨Z1003,Z4739,Z1003,Z1003⟩,⟨(R u45 Z1880 45),Z5341,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2647 56),(R Z6312 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z332,(R (R Z3984 u15 15) u79 79),(R (R Z7415 u40 40) u80 80),Z332⟩,⟨(R u29 Z1255 29),(R (R Z4904 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2154,Z5636,Z2154,Z2154⟩,⟨Z2979,(R Z6510 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z509,Z4168,(R Z7597 u40 40),Z509⟩,⟨(R u29 Z1469 29),(R (R Z5062 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z5968,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3208,(R Z6672 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z793,Z4420,(R Z7836 u64 64),Z793⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5202 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z6136,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3458,(R Z6861 u40 40),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,Z6876,(R u1 Z11 1)⟩,⟨(R Z798 u15 15),Z4435,(R Z7848 u64 64),(R Z798 u15 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5223 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z6150,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z161,Z3735,(R (R Z7247 u64 64) u92 92),Z161⟩,⟨(R u24 Z1008 24),Z4749,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1917 109),Z5354,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2669 124),(R (R Z6320 u40 40) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4002,(R (R Z7434 u80 80) u92 92),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1293 93),Z4911,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2160 u44 44),Z5652,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z2988 124),(R Z6520 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z528,(R (R Z4190 u15 15) u79 79),Z7623,Z528⟩,⟨(R u29 Z1476 29),(R (R Z5068 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z5980,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3235 u64 64),Z6681,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7004,(R u65 Z32 65)⟩,⟨Z923,Z4526,Z923,Z923⟩,⟨(R u39 Z1771 39),(R (R Z5245 u15 15) u79 79),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2525 49),Z6196,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z185,Z3793,(R (R Z7296 u80 80) u92 92),Z185⟩,⟨(R u93 (R u86 Z1076 86) 93),(R (R Z4773 u15 15) u79 79),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1961,Z5407,Z1961,Z1961⟩,⟨(R u86 Z2769 86),(R Z6358 u92 92),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨Z392,Z4052,(R Z7459 u80 80),Z392⟩,⟨Z1353,(R (R Z4936 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2206,Z5708,Z2206,Z2206⟩,⟨(R u124 Z3028 124),Z6556,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z565,(R (R Z4215 u15 15) u79 79),(R Z7723 u92 92),Z565⟩,⟨(R u93 Z1498 93),Z5117,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z6020,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3302 124),Z6750,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7144 u64 64),(R u65 Z65 65)⟩,⟨Z969,Z4596,Z969,Z969⟩,⟨Z1834,(R (R Z5267 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R Z6250 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3855,Z7353,Z244⟩,⟨Z1148,Z4826,Z1148,Z1148⟩,⟨(R u39 Z1996 39),Z5554,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6400 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4094,(R Z7486 u80 80),Z459⟩,⟨Z1382,Z4989,Z1382,Z1382⟩,⟨(R u108 Z2269 108),Z5797,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6590,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4248 u15 15) u79 79),Z7754,(R u108 Z600 108)⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5142,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u45 Z2383 45),Z6066,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,(R (R Z6782 u80 80) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3677,(R Z7189 u80 80),(R u1 Z103 1)⟩,⟨Z992,Z4672,Z992,Z992⟩,⟨Z1856,(R (R Z5301 u15 15) u79 79),Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z6290 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z288,Z3883,(R Z7398 u80 80),Z288⟩,⟨Z1200,Z4858,Z1200,Z1200⟩,⟨(R u109 Z2110 109),Z5606,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,Z6440,Z2942,Z2942⟩⟩,⟨⟨Z496,Z4138,(R Z7542 u40 40),Z496⟩,⟨Z1421,Z5027,Z1421,Z1421⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5935,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3158,(R (R Z6626 u40 40) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z715,Z4306,Z7789,Z715⟩,⟨Z1606,Z5182,Z1606,Z1606⟩,⟨(R u108 Z2466 108),Z6108,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3422,(R (R Z6831 u40 40) u92 92),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z6902 u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4451,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,(R (R Z5228 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z6162,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z166,Z3756,(R Z7257 u40 40),Z166⟩,⟨Z1025,Z4755,Z1025,Z1025⟩,⟨Z1934,Z5361,Z1934,Z1934⟩,⟨(R u49 Z2682 49),(R Z6332 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z355,Z4015,(R (R Z7442 u80 80) u92 92),Z355⟩,⟨Z1311,Z4920,Z1311,Z1311⟩,⟨(R u108 Z2165 108),Z5658,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2999,(R (R Z6532 u64 64) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4199 u15 15) u79 79),(R Z7692 u92 92),(R Z537 u15 15)⟩,⟨(R u93 Z1486 93),Z5075,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z5992,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3246,(R Z6688 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3587,(R Z7038 u80 80),(R u1 Z37 1)⟩,⟨(R u86 Z927 86),Z4532,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u39 Z1784 39),(R (R Z5249 u15 15) u79 79),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2529 49),(R Z6204 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z189,Z3800,(R Z7301 u80 80),Z189⟩,⟨(R u86 Z1127 86),(R (R Z4778 u15 15) u79 79),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1966,Z5516,Z1966,Z1966⟩,⟨(R u86 Z2779 86),Z6366,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4058,(R (R Z7464 u40 40) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1357 u92 92),Z4942,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2211 u44 44),Z5723,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3032 124),Z6564,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z570,(R (R Z4219 u15 15) u79 79),(R Z7733 u40 40),Z570⟩,⟨(R u29 Z1503 29),Z5125,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),(R Z6028 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3314 u120 120),(R Z6756 u40 40),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7163,(R u65 Z69 65)⟩,⟨Z979,Z4603,Z979,Z979⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5272 u15 15) u79 79),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2576 49),Z6258,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z262,Z3866,Z7365,Z262⟩,⟨(R u24 Z1158 24),Z4831,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5580,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6412,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z469,Z4104,(R Z7493 u40 40),Z469⟩,⟨Z1406,Z4997,Z1406,Z1406⟩,⟨(R u108 Z2273 108),Z5845,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z6598 u64 64),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4252 u15 15) u79 79),(R Z7762 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),Z5150,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6078,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,(R Z6787 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R (R Z7194 u40 40) u80 80),(R u65 Z117 65)⟩,⟨(R u24 Z996 24),Z4692,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1860,(R (R Z5312 u15 15) u79 79),Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R Z6296 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3946,(R (R Z7403 u40 40) u80 80),(R u86 Z293 86)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4867,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2122 109),Z5615,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2963,(R Z6448 u64 64),Z2963,Z2963⟩⟩,⟨⟨Z501,Z4148,Z7552,Z501⟩,⟨Z1430,Z5041,Z1430,Z1430⟩,⟨(R u45 Z2298 45),Z5947,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3182 u64 64),Z6658,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4380,(R Z7804 u40 40),(R Z721 u80 80)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R Z5194 u15 15) u79 79),(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u108 Z2473 108),Z6118,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3433,Z6843,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R Z6937 u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,(R (R Z5234 u15 15) u79 79),Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z6172,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z174,Z3761,(R Z7267 u40 40),Z174⟩,⟨(R Z1038 u88 88),Z4759,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1947 u40 40),Z5366,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2719 113),(R Z6341 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 Z361 24),Z4030,(R Z7447 u80 80),(R u24 Z361 24)⟩,⟨Z1323,(R (R Z4925 u15 15) u79 79),Z1323,Z1323⟩,⟨(R u108 Z2176 108),Z5679,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3018,(R Z6537 u40 40),Z3018,Z3018⟩⟩,⟨⟨Z548,(R (R Z4203 u15 15) u79 79),(R Z7700 u92 92),Z548⟩,⟨(R u93 Z1490 93),Z5081,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),(R Z6000 u40 40),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3261,Z6696,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R (R Z7074 u40 40) u80 80),(R u1 Z41 1)⟩,⟨Z941,Z4548,Z941,Z941⟩,⟨(R Z1813 u103 103),(R (R Z5256 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2549 113),Z6218,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z193,Z3842,(R (R Z7306 u64 64) u80 80),Z193⟩,⟨(R u86 Z1140 86),Z4785,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1972,Z5527,Z1972,Z1972⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z6371 u40 40),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4074,(R Z7474 u80 80),(R u1 Z408 1)⟩,⟨Z1364,Z4950,Z1364,Z1364⟩,⟨(R u108 Z2219 108),Z5737,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3038,(R Z6570 u40 40),Z3038,Z3038⟩⟩,⟨⟨Z577,(R (R Z4228 u15 15) u79 79),Z7739,Z577⟩,⟨(R u29 Z1510 29),Z5131,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z6038,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,(R Z6763 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R Z7173 u80 80),(R u1 Z89 1)⟩,⟨Z983,Z4651,Z983,Z983⟩,⟨Z1848,(R (R Z5279 u15 15) u79 79),Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z6270,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3875,(R Z7374 u40 40),(R u86 Z276 86)⟩,⟨Z1187,Z4840,Z1187,Z1187⟩,⟨Z2074,Z5591,Z2074,Z2074⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6420 u40 40),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z476,Z4120,(R Z7517 u92 92),Z476⟩,⟨(R Z1410 u92 92),Z5005,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u108 Z2277 108),Z5862,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6610 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z671,Z4270,(R Z7772 u40 40),Z671⟩,⟨(R u29 Z1566 29),Z5160,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6088,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3359,(R (R Z6792 u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R Z7199 u80 80),(R u65 Z127 65)⟩,⟨(R u24 Z1000 24),(R (R Z4734 u15 15) u79 79),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u108 Z1864 108),Z5330,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2628,(R (R Z6308 u80 80) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u39 Z310 39),Z3978,(R (R Z7412 u80 80) u92 92),(R u39 Z310 39)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4887,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2144,Z5624,Z2144,Z2144⟩,⟨(R u124 Z2973 124),(R Z6500 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z506,Z4162,(R (R Z7587 u64 64) u92 92),Z506⟩,⟨(R Z1438 u60 60),(R (R Z5059 u15 15) u79 79),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2306 45),Z5962,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3205,Z6666,Z3205,Z3205⟩⟩,⟨⟨Z790,Z4402,(R Z7808 u40 40),Z790⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R Z5198 u15 15) u79 79),(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2490 49),Z6130,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3454,(R Z6857 u40 40),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R (R Z6945 u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R Z908 u22 22),Z4516,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1762,(R (R Z5238 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z6180,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z179,Z3765,Z7279,Z179⟩,⟨Z1042,(R (R Z4768 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1954,Z5380,Z1954,Z1954⟩,⟨(R u56 Z2736 56),(R (R Z6346 u64 64) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u24 Z370 24),Z4046,(R (R Z7453 u40 40) u80 80),(R u24 Z370 24)⟩,⟨Z1332,(R (R Z4930 u15 15) u79 79),Z1332,Z1332⟩,⟨Z2187,Z5697,Z2187,Z2187⟩,⟨(R Z3022 u60 60),Z6548,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4209 u15 15) u79 79),(R (R Z7710 u40 40) u92 92),(R Z561 u79 79)⟩,⟨(R u93 Z1494 93),Z5106,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z6012,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3294,(R Z6708 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R (R Z7081 u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z960,Z4566,Z960,Z960⟩,⟨Z1818,(R (R Z5261 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u113 Z2553 113),(R Z6232 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3849,(R (R Z7345 u40 40) u92 92),(R u65 Z221 65)⟩,⟨(R (R u86 Z1144 86) u88 88),Z4816,(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨Z1976,Z5535,Z1976,Z1976⟩,⟨(R u39 Z2801 39),Z6382,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z441 65),Z4082,(R Z7479 u80 80),(R u65 Z441 65)⟩,⟨Z1370,Z4979,Z1370,Z1370⟩,⟨(R u108 Z2224 108),Z5745,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3079 124),Z6582,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4235 u15 15) u79 79),(R Z7744 u40 40),(R Z590 u44 44)⟩,⟨(R u93 Z1530 93),Z5137,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z6046,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3327,Z6774,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,(R Z7180 u40 40),(R u1 Z99 1)⟩,⟨Z988,Z4666,Z988,Z988⟩,⟨(R u108 Z1852 108),(R (R Z5293 u15 15) u79 79),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2591 49),Z6280,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u86 Z283 86),Z3879,Z7384,(R u86 Z283 86)⟩,⟨(R Z1196 u88 88),Z4850,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5599,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2921 113),Z6432,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,Z4126,(R Z7531 u40 40),Z488⟩,⟨Z1415,Z5011,Z1415,Z1415⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5886,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6618 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z693,Z4286,Z7782,Z693⟩,⟨(R u93 Z1583 93),Z5173,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6100 u64 64),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3375,Z6800,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3719,(R Z7238 u92 92),Z139⟩,⟨Z1004,Z4740,Z1004,Z1004⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5342,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2652 u60 60),(R Z6313 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z347 u79 79),Z3988,(R Z7417 u80 80),(R Z347 u79 79)⟩,⟨(R u93 Z1281 93),Z4905,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z5637,Z2156,Z2156⟩,⟨(R u124 Z2983 124),(R Z6512 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z510,Z4170,Z7600,Z510⟩,⟨(R u29 Z1471 29),(R (R Z5063 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),(R Z5970 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,Z6674,Z3209,Z3209⟩⟩,⟨⟨Z794,Z4422,(R Z7839 u64 64),Z794⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5203 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),(R Z6138 u40 40),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3469,(R (R Z6862 u40 40) u64 64),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R Z6877 u64 64),(R u1 Z12 1)⟩,⟨(R Z802 u15 15),Z4442,(R Z802 u15 15),(R Z802 u15 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5224 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z6154,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z162,Z3737,Z7248,Z162⟩,⟨Z1009,Z4750,Z1009,Z1009⟩,⟨(R Z1920 u103 103),Z5356,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2674 124),(R Z6326 u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4006,(R (R Z7435 u80 80) u92 92),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1299 93),Z4912,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,Z5653,Z2161,Z2161⟩,⟨Z2990,(R Z6524 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z532,(R (R Z4191 u15 15) u79 79),Z7625,Z532⟩,⟨(R u29 Z1483 29),(R (R Z5071 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),(R Z5986 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z6682,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,Z7022,(R u65 Z34 65)⟩,⟨Z924,Z4527,Z924,Z924⟩,⟨(R u39 Z1772 39),(R (R Z5246 u15 15) u79 79),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u49 Z2526 49),Z6198,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z186,Z3794,(R Z7297 u80 80),Z186⟩,⟨(R u93 (R u86 Z1077 86) 93),(R (R Z4774 u15 15) u79 79),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1962,Z5410,Z1962,Z1962⟩,⟨(R u86 Z2770 86),(R Z6360 u92 92),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4054 u15 15) u79 79),(R (R Z7460 u64 64) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1354 u92 92),Z4939,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2207,Z5716,Z2207,Z2207⟩,⟨(R u124 Z3029 124),Z6558,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z566,(R (R Z4216 u15 15) u79 79),(R Z7725 u92 92),Z566⟩,⟨(R u93 Z1499 93),Z5118,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z6022,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3303 124),(R Z6753 u92 92),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7148 u40 40),(R u65 Z66 65)⟩,⟨Z970,Z4598,Z970,Z970⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5268 u15 15) u79 79),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2558 113),(R Z6252 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3856,(R Z7354 u40 40),Z247⟩,⟨(R u24 Z1149 24),Z4827,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5575,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R Z2835 u120 120),(R Z6406 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z460,Z4096,(R (R Z7487 u64 64) u80 80),Z460⟩,⟨Z1383,Z4990,Z1383,Z1383⟩,⟨(R u108 Z2270 108),Z5800,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6592,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4249 u15 15) u79 79),(R Z7758 u64 64),(R u108 Z606 108)⟩,⟨(R u93 (R u86 Z1535 86) 93),Z5143,(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6068,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3339,(R Z6783 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R (R Z7191 u80 80) u92 92),(R u1 Z104 1)⟩,⟨Z993,Z4676,Z993,Z993⟩,⟨Z1857,(R (R Z5302 u15 15) u79 79),Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R Z6292 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3884,(R (R Z7400 u80 80) u92 92),(R u86 Z289 86)⟩,⟨(R u24 Z1206 24),Z4859,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2115 109),Z5607,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z6442,Z2946,Z2946⟩⟩,⟨⟨Z497,Z4143,(R Z7543 u40 40),Z497⟩,⟨Z1424,Z5028,Z1424,Z1424⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5938,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R Z3179 u64 64),(R (R Z6628 u40 40) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4312,(R Z7790 u64 64),(R Z718 u80 80)⟩,⟨(R u24 Z1617 24),Z5185,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u108 Z2467 108),(R Z6110 u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3427,(R Z6833 u92 92),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z6907,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4452,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R (R Z5229 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z6164,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z167,Z3758,Z7260,Z167⟩,⟨Z1031,Z4756,Z1031,Z1031⟩,⟨Z1943,Z5362,Z1943,Z1943⟩,⟨(R u49 Z2687 49),(R Z6334 u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4023,(R (R (R Z7443 u64 64) u80 80) u92 92),(R u24 Z356 24)⟩,⟨Z1319,(R (R Z4921 u15 15) u79 79),Z1319,Z1319⟩,⟨(R u108 Z2166 108),Z5666,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3011,Z6533,Z3011,Z3011⟩⟩,⟨⟨Z541,(R (R Z4200 u15 15) u79 79),(R Z7695 u92 92),Z541⟩,⟨(R u93 Z1487 93),Z5076,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z5994,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,Z6690,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R Z7069 u80 80),(R u1 Z38 1)⟩,⟨(R u86 Z928 86),Z4534,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1789,(R (R Z5251 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6210,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z190,Z3823,(R Z7302 u80 80),Z190⟩,⟨(R u86 Z1128 86),(R (R Z4779 u15 15) u79 79),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1968,Z5521,Z1968,Z1968⟩,⟨(R u86 Z2780 86),Z6368,(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4060,(R (R Z7465 u40 40) u80 80),(R (R Z404 u80 80) u88 88)⟩,⟨Z1358,Z4945,Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z5724,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3033 124),(R Z6566 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z571,(R (R Z4220 u15 15) u79 79),Z7735,Z571⟩,⟨(R u29 Z1504 29),Z5126,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z6030,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,Z6758,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7165,(R u65 Z70 65)⟩,⟨Z980,Z4604,Z980,Z980⟩,⟨Z1845,(R (R Z5275 u15 15) u79 79),Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z6260,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3868,(R Z7369 u64 64),(R Z268 u22 22)⟩,⟨Z1160,Z4836,Z1160,Z1160⟩,⟨Z2067,Z5587,Z2067,Z2067⟩,⟨(R Z2839 u103 103),Z6414,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z471,Z4114,Z7495,Z471⟩,⟨(R Z1407 u92 92),Z5000,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5846,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z6600 u64 64),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4258,(R Z7765 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z5156,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6080,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3353,(R Z6788 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R Z7196 u80 80),(R u65 Z118 65)⟩,⟨Z997,Z4707,Z997,Z997⟩,⟨(R u108 Z1861 108),Z5327,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2616 113),(R Z6298 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z295,Z3954,(R Z7405 u80 80),Z295⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4869,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u109 Z2128 109),Z5616,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,(R Z6494 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z502,Z4150,Z7557,Z502⟩,⟨(R Z1435 u60 60),Z5046,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2299 45),Z5954,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3183,Z6660,Z3183,Z3183⟩⟩,⟨⟨Z722,Z4382,(R Z7805 u40 40),Z722⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5195 u15 15) u79 79),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2475,Z6120,Z2475,Z2475⟩,⟨Z3434,(R Z6847 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R (R Z6938 u40 40) u80 80),(R u65 Z25 65)⟩,⟨Z883,Z4476,Z883,Z883⟩,⟨Z1759,(R (R Z5235 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u113 Z2517 113),(R Z6173 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z175,Z3762,(R Z7270 u40 40),Z175⟩,⟨(R Z1039 u92 92),Z4761,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1948 u40 40),Z5368,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2726 113),(R Z6342 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z364,Z4031,(R Z7448 u80 80),Z364⟩,⟨Z1327,(R (R Z4926 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u108 Z2177 108),Z5688,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3019,(R Z6538 u40 40),Z3019,Z3019⟩⟩,⟨⟨Z554,(R (R Z4204 u15 15) u79 79),(R (R Z7704 u64 64) u92 92),Z554⟩,⟨(R u93 Z1491 93),Z5083,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6006,Z2329,Z2329⟩,⟨Z3263,(R Z6698 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7076 u80 80),(R u1 Z42 1)⟩,⟨Z957,Z4551,Z957,Z957⟩,⟨(R Z1814 u103 103),(R (R Z5257 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2550 113),Z6220,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3843,(R Z7312 u40 40),Z194⟩,⟨(R u86 Z1141 86),Z4789,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1973,Z5531,Z1973,Z1973⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6372 u40 40),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4078,(R Z7475 u80 80),(R u1 Z420 1)⟩,⟨Z1367,Z4968,Z1367,Z1367⟩,⟨(R u108 Z2220 108),Z5738,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3043,(R Z6572 u40 40),Z3043,Z3043⟩⟩,⟨⟨Z579,(R (R Z4231 u15 15) u79 79),(R Z7740 u64 64),Z579⟩,⟨(R u93 Z1527 93),Z5132,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z6040,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,(R Z6764 u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R Z7177 u92 92),(R u1 Z90 1)⟩,⟨Z984,Z4652,Z984,Z984⟩,⟨(R u108 Z1849 108),(R (R Z5280 u15 15) u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2588 49),Z6272,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z3876,(R Z7375 u40 40),Z277⟩,⟨Z1193,Z4842,Z1193,Z1193⟩,⟨(R (R Z2077 u103 103) u120 120),Z5592,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6426,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z478,(R (R Z4122 u15 15) u79 79),(R (R Z7521 u64 64) u92 92),Z478⟩,⟨(R Z1411 u92 92),Z5006,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5868,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6612 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z682,Z4274,(R Z7773 u40 40),Z682⟩,⟨(R u29 Z1568 29),Z5163,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6094,Z2435,Z2435⟩,⟨Z3370,Z6793,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R Z7200 u80 80),(R u65 Z128 65)⟩,⟨(R u24 Z1001 24),Z4735,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1867,Z5335,Z1867,Z1867⟩,⟨(R u56 Z2634 56),(R Z6309 u80 80),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z3982 u15 15) u79 79),(R Z7413 u80 80),(R Z321 u15 15)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4888,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2145,Z5632,Z2145,Z2145⟩,⟨(R u124 Z2975 124),(R (R Z6502 u40 40) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z507,Z4164,Z7588,Z507⟩,⟨(R Z1439 u60 60),(R (R Z5060 u15 15) u79 79),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2312 45),Z5964,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3206,Z6668,Z3206,Z3206⟩⟩,⟨⟨Z791,Z4414,(R Z7810 u40 40),Z791⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R Z5199 u15 15) u79 79),(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2492 49),Z6132,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3455,(R Z6858 u40 40),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,(R Z6951 u40 40),(R u65 Z29 65)⟩,⟨(R u86 Z920 86),Z4518,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1763,(R (R Z5240 u15 15) u79 79),Z1763,Z1763⟩,⟨Z2522,Z6184,Z2522,Z2522⟩⟩,⟨⟨Z180,Z3767,(R Z7282 u64 64),Z180⟩,⟨(R u29 Z1056 29),(R (R Z4770 u15 15) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1956,Z5381,Z1956,Z1956⟩,⟨(R u56 Z2745 56),(R (R Z6348 u64 64) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z380,Z4047,(R Z7455 u80 80),Z380⟩,⟨Z1341,(R (R Z4931 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2189,Z5700,Z2189,Z2189⟩,⟨(R Z3023 u60 60),Z6550,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z562,(R (R Z4210 u15 15) u79 79),(R (R (R Z7711 u40 40) u64 64) u92 92),Z562⟩,⟨(R u93 Z1495 93),Z5110,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z6014,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3296 124),(R Z6712 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R Z7087 u40 40),(R u65 Z62 65)⟩,⟨Z962,Z4582,Z962,Z962⟩,⟨Z1821,(R (R Z5262 u15 15) u79 79),Z1821,Z1821⟩,⟨(R u113 Z2554 113),(R Z6234 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3850,(R Z7347 u92 92),(R u65 Z227 65)⟩,⟨(R (R u86 Z1145 86) u88 88),Z4817,(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨(R u39 Z1990 39),Z5537,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u39 Z2807 39),Z6386,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z446 65),Z4086,(R Z7481 u80 80),(R u65 Z446 65)⟩,⟨Z1374,Z4980,Z1374,Z1374⟩,⟨(R u108 Z2225 108),Z5746,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3080 124),Z6584,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4236 u15 15) u79 79),(R Z7745 u40 40),(R Z591 u44 44)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5138,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u109 Z2365 109),Z6050,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3328,(R Z6778 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,Z7183,(R u1 Z100 1)⟩,⟨Z989,Z4668,Z989,Z989⟩,⟨(R u108 Z1853 108),(R (R Z5296 u15 15) u79 79),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2602 113),Z6284,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z284,Z3880,(R Z7387 u64 64),Z284⟩,⟨(R Z1197 u88 88),Z4852,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5601,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2927 113),Z6434,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z489,Z4128,Z7534,Z489⟩,⟨Z1416,Z5014,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z5894 u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6620 u40 40),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z694,Z4288,Z7783,Z694⟩,⟨(R u93 Z1590 93),Z5176,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6102,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3382,(R Z6807 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3721,(R Z7239 u92 92),Z141⟩,⟨Z1005,Z4741,Z1005,Z1005⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5345,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u124 Z2662 124),(R Z6314 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3994,(R Z7419 u80 80),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1286 93),Z4908,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u44 44),Z5638,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2984 124),(R Z6514 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z511,Z4183,(R Z7607 u40 40),Z511⟩,⟨(R u29 Z1472 29),(R (R Z5064 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z5974,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,Z6676,Z3211,Z3211⟩⟩,⟨⟨Z795,Z4425,Z7844,Z795⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5206 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6140 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3471,Z6869,Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37909 ok37909)
