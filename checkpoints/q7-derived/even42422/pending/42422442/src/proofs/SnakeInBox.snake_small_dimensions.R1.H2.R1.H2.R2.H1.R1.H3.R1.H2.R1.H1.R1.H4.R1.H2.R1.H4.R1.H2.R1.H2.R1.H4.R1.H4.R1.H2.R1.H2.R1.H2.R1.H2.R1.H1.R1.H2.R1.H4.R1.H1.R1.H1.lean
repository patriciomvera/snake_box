import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s34922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 7969876246530466807864) (lf 57349)) (node (lf 31337759285257) (lf 14362001475) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 8265105202209998159902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 2097307) (lf 6510288983) (lf 6510288983))) (node (node (lf 79791760533807327459983364) (lf 3244369) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88255274378863047984037892) (lf 783705505637187600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559221) (lf 7896125292435443646508) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441489) (lf 1099008061853302892) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112710479093893) (lf 900827137522073616) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716168319113) (lf 7379508360984463310872) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 112162400469046) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 8781388847497343172622) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (node (lf 4362412049) (lf 8265006121918684200988) (lf 4362412049) (lf 4362412049)) (node (lf 16040730767) (lf 882790748511567884) (lf 16040730767) (lf 16040730767)) (node (lf 13798700558169410289718) (lf 129754720993336) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335435) (lf 3522847) (lf 1044953867785797702) (lf 1335435)) (node (lf 119309428007061) (lf 8264825971336519286800) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542169) (lf 7527055300772736909352) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441666201) (lf 972868789379727398) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110512261111941) (lf 3375457) (lf 110512261111941) (lf 110512261111941)) (node (lf 8412526040113556504708) (lf 7527136352371890192400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 7527136368864564609070) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 17180983304) (lf 1925349) (lf 1925349))) (node (node (lf 9961448981879765196806) (lf 819738699561877528) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11745452171) (lf 109961363914776) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 12885590080) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108407095464) (lf 134150351650836) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 99516339658901) (lf 878307492130979886) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864357) (lf 6420223629252828135454) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432081) (lf 882790748645785614) (lf 14027432081) (lf 14027432081)) (node (lf 7047159865) (lf 16509747270) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 10000343173) (lf 10000343173)) (node (lf 1286173) (lf 6715326490739862650896) (lf 1286173) (lf 1286173)) (node (lf 106115288604825) (lf 8265006128515753967656) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810587) (lf 936856485035114564) (lf 1810587) (lf 1810587))) (node (node (lf 11476770955) (lf 3342701) (lf 11476770955) (lf 11476770955)) (node (lf 6715398561535624495238) (lf 5829873772398985314328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441922744) (lf 7379517383576880857140) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852597349) (lf 1044909887320539144) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745353871) (lf 810733699330375708) (lf 11745353871) (lf 11745353871)) (node (lf 1062952877763674252) (lf 6346436651858344083484) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296242312) (lf 123158993305676) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726061) (lf 135249997512726) (lf 15906726061) (lf 15906726061))) (node (node (lf 84022336846697872777953286) (lf 12215148598) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025301) (lf 7527055295275178770462) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 1044920335634071572) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248936127) (lf 135255500439656) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 10551960982613777399830) (lf 92368640737296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 95669054717996) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 135250333057094) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825541157) (lf 6346436649659320827928) (lf 3825541157) (lf 3825541157)) (node (lf 125907840344261) (lf 963869282075836468) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 129751768203276) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 86867056287774) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384938639) (lf 783712102706954268) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 85221278531592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 127554355527716) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532423) (lf 963880284506996808) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 100066161770526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 11141341222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 7969822192339821985828) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3277079) (lf 8781623057767711047736) (lf 155659)) (node (lf 10330573011789929414664) (lf 15033983072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653868811560468630) (lf 6641602578033813061672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 90170355925028) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 79791760605869320014209028) (lf 3490133) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 95119098552453) (lf 6715425569931664982032) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058221) (lf 117659287601196) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652176) (lf 9076428662987640897544) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 7526974222789667537028) (lf 963849490866397200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 828755251310133384) (lf 7527091320773662916632) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874311) (lf 117659958689846) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 140747018387470) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801122323) (lf 819749693805658147) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 130855844003982) (lf 1044920335097200652) (lf 130855844003982) (lf 130855844003982)) (node (lf 16577781943) (lf 17181376568) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1089541) (lf 3309861) (lf 140753998102598) (lf 1089541)) (node (lf 972878684850667668) (lf 6346382602065745772560) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953443865) (lf 7379508369780556333096) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311374549144) (lf 1098969578946330662) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 7527172381168909221904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 105564793733166) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 8560027915313891016712) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365063) (lf 107212584943640) (lf 87420906365063) (lf 87420906365063)) (node (lf 3020201997) (lf 1008889885857841176) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035269) (lf 918844280784126024) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 1153035863748902932) (lf 15906726091) (lf 15906726091))) (node (node (lf 702645114753925252) (lf 95663149309998) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93091568025198314593337364) (lf 7379454321087469649950) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 1044920335231418382) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693417238545760312) (lf 129756331606096) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 11074117765) (lf 11074117765)) (node (lf 10478164998020038606868) (lf 711647911599128592) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845361676440) (lf 7896107275837910876200) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 120960373571738) (lf 1044942876092203076) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 7453250302387237781643) (lf 3309935) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 7526974227183351070744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 100067638165556) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 8560262102494514708488) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973581) (lf 85767544659996) (lf 1140973581) (lf 1140973581)) (node (lf 3154468903) (lf 92369446043676) (lf 3154468903) (lf 3154468903)) (node (lf 15772262603) (lf 123159664394326) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 7231862349700968775702) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615582834835) (lf 105558753960000) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 95668115193886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 10403102742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17181819070) (lf 135256305746036) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 4765048839) (lf 4765048839)) (node (lf 104464276209814) (lf 7084324422609508073488) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564827) (lf 98967589650476) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1044949473161969744) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743115) (lf 878285499884830736) (lf 95117487743115) (lf 95117487743115)) (node (lf 57728185999397) (lf 8264898033328603856920) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026932878649893058) (lf 123157382692916) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 90169483231246) (lf 1892455) (lf 1892455))) (node (node (lf 936828446616682632) (lf 10603749406) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071961176664260750) (lf 7379508363183486566428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 1062934733338279944) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662547) (lf 17181212708) (lf 16443662547) (lf 16443662547))) (node (node (lf 7895918115861830975622) (lf 112163272949836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669491) (lf 7896071241543333707806) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 13154345028) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 972867685371658276) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1044942872669372484) (lf 1204357)) (node (lf 84122774184073) (lf 6346364587667236257808) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655861) (lf 7527046293573482151976) (lf 3825655861) (lf 3825655861)) (node (lf 48933972287513) (lf 1071946881670430756) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 92919001325703) (lf 3424599) (lf 92919001325703) (lf 92919001325703)) (node (lf 99517413499013) (lf 8264952072126085890064) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548461) (lf 810743596075876398) (lf 1548461) (lf 1548461)) (node (lf 942181) (lf 91268592222216) (lf 942181) (lf 942181))) (node (node (lf 7527046286980976582788) (lf 9664225296) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1044936279962468488) (lf 7527136356769936703512) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 8265042170506912530496) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 90169885884436) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004465157) (lf 918828892922937388) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282405043) (lf 112160655638556) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1107970729880502284) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913369) (lf 127556503011396) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 1153049062452035672) (lf 4630585349)) (node (lf 1269787) (lf 7379400270195359711248) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 98967321215016) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 101165472202808) (lf 761939) (lf 761939))) (node (node (lf 7379454317793297612932) (lf 3178857) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 96218610196615) (lf 109960827043856) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819226783) (lf 7896125293534955274286) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 8560117987306438590472) (lf 1990891) (lf 1990891))) (node (node (lf 10671497359) (lf 10201096216) (lf 10671497359) (lf 10671497359)) (node (lf 95119232770189) (lf 123155503644696) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 13422461000) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 91269531746326) (lf 1941613) (lf 1941613))) (node (node (lf 810733705035423876) (lf 13087653934) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702591025331) (lf 6641602572536254922782) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 10403086356) (lf 1728595) (lf 1728595)) (node (lf 17248919773) (lf 17181573200) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 121506572181645) (lf 6420223621556246741008) (lf 121506572181645) (lf 121506572181645)) (node (lf 1007677) (lf 112161460944936) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 1107993270875504708) (lf 6510321693) (lf 6510321693))) (node (node (lf 42333143932939) (lf 3277175) (lf 42333143932939) (lf 42333143932939)) (node (lf 22542605918217) (lf 6641539518842936737816) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 7896071253637961613364) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 81373255860236) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435957263) (lf 10469531676) (lf 5435957263) (lf 5435957263)) (node (lf 7449600047) (lf 7379472334386467536924) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 698136016694919176) (lf 1679437) (lf 1679437)) (node (lf 1648378493627318318) (lf 140747555258390) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118208171548823) (lf 1008911876090257472) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 810734799982854174) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 85222218055702) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 7231871364596804927524) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 10134610055) (lf 10134610055)) (node (lf 1351843) (lf 7895981161854204739600) (lf 1351843) (lf 1351843)) (node (lf 855787295240175770) (lf 100067101294636) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12986944728738600517712) (lf 1107999867945271376) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835723) (lf 774698303698001936) (lf 112711552835723) (lf 112711552835723)) (node (lf 7046766601) (lf 7527046284777389129752) (lf 7046766601) (lf 7046766601)) (node (lf 1026932878448541828) (lf 7896071254737473241142) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 127552879132686) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 783718705078321192) (lf 1543675923) (lf 1543675923)) (node (lf 4362461229) (lf 98966515908636) (lf 4362461229) (lf 4362461229)) (node (lf 130306155323533) (lf 140747891343368) (lf 130306155323533) (lf 130306155323533)) (node (lf 1108019665060905138) (lf 118758396592166) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7896026205551422750854) (lf 13691805772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 7896107270340352737310) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068054) (lf 14496784472) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326217) (lf 8560262117887677497380) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 8560262135479863541828) (lf 1204359)) (node (lf 119307280507017) (lf 7084234350616960499728) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772715033) (lf 94569274638376) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 828753601303609382) (lf 6510288921) (lf 6510288921))) (node (node (lf 92918464454789) (lf 3440987) (lf 92918464454789) (lf 92918464454789)) (node (lf 6641602578041397330052) (lf 819734302656217104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 7527091332868290822190) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 114358336749576) (lf 843811) (lf 843811))) (node (node (lf 25840603766799) (lf 756688304778575896) (lf 25840603766799) (lf 25840603766799)) (node (lf 90068884478223274941366282) (lf 105563317338136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745221) (lf 8265060184905422045248) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108541542568) (lf 114359142055956) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 86321931657363) (lf 11544059948) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308953267) (lf 8265105201110486532124) (lf 16308953267) (lf 16308953267)) (node (lf 1513254010118275088) (lf 10403037198) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986683961) (lf 17181474884) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (node (lf 1286299) (lf 6198817656675055681552) (lf 1286299) (lf 1286299)) (node (lf 101717107875993) (lf 100066832859176) (lf 101717107875993) (lf 101717107875993)) (node (lf 680011) (lf 1098979474550980664) (lf 680011) (lf 680011))) (node (node (lf 1006739467) (lf 3178861) (lf 1006739467) (lf 1006739467)) (node (lf 127004935774343) (lf 1008885487811330064) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047702584) (lf 11677630510) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 8560172030501967134728) (lf 1990819) (lf 1990819))) (node (node (lf 11745222795) (lf 878294296783290396) (lf 11745222795) (lf 11745222795)) (node (lf 130303739076749) (lf 7526983236581629083676) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 1008918473160163404) (lf 128107668906121) (lf 128107668906121)) (node (lf 1639370194860736556) (lf 118757322850326) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 47832447000599) (lf 12080144436) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447589) (lf 94568603549726) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771729391762) (lf 882790749048438804) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753327849660) (lf 134154915053656) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1543577607) (lf 1543577607)) (node (lf 8117414155484147122316) (lf 7527028265980833103888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417819) (lf 6641611587432091074604) (lf 417819) (lf 417819)) (node (lf 15101305037) (lf 127553751547974) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957888517) (lf 3506553) (lf 24740957888517) (lf 24740957888517)) (node (lf 7046766631) (lf 7526983234382605828120) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 900818887158333492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 101164465455116) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435957257) (lf 878297595452440606) (lf 5435957257) (lf 5435957257)) (node (lf 131403384971431) (lf 94568469331996) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 738675560167014408) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 107763145932836) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488019) (lf 12885450816) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508519) (lf 7379517371482252951582) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 1071941933532561430) (lf 65426915254295) (lf 65426915254295)) (node (lf 3195139) (lf 9076545771971115532324) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3440973) (lf 1122313) (lf 1122313)) (node (lf 1351717) (lf 6715398548333900709904) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 7527172396562072010796) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323098192) (lf 1071984265065775208) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 95118293082253) (lf 878297594512916496) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447402149) (lf 783709903683698712) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821732469624815622) (lf 109963377180726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 6789140487533087719438) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 92369916166184) (lf 14161191059) (lf 14161191059)) (node (lf 4362461201) (lf 100066027552796) (lf 4362461201) (lf 4362461201)) (node (lf 8707854109071898132620) (lf 10403020812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547829) (lf 12348604472) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945346069) (lf 123158389325908) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 112160789856286) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 16375832692) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293453) (lf 8560172046994641551398) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3490067) (lf 8560172056890246201400) (lf 90117)) (node (lf 48929945329673) (lf 15033172003) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 117658348077086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 747687708499165220) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88255274414891845003001860) (lf 7895990169053459496976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559213) (lf 112161729380396) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214430691536) (lf 1099009161364930670) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112711552835717) (lf 918813493921603600) (lf 112711552835717) (lf 112711552835717)) (node (lf 128105521160357) (lf 8264952076524132401176) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 1008906378532257846) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 9002749776382260445198) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944596496403) (lf 783720904101576748) (lf 15944596496403) (lf 15944596496403)) (node (lf 11215908652483279650832) (lf 105563585773596) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16040681615) (lf 85221546967052) (lf 16040681615) (lf 16040681615)) (node (lf 16577880279) (lf 130854232637496) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597579) (lf 3178789) (lf 140751984590918) (lf 1597579)) (node (lf 119309428007049) (lf 83572547584016) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543157) (lf 7895990182247599030312) (lf 4362543157) (lf 4362543157)) (node (lf 123709622395033) (lf 1044926383417786406) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 92919001391241) (lf 3408225) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368103) (lf 864770298930003984) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 864786791604420654) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 6125057697579801018376) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 878307490654584856) (lf 87420906365067) (lf 87420906365067)) (node (lf 15772016811) (lf 8265060162915189489688) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 8265105220901695832128) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 135249863294996) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190661) (lf 900815587817930787) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 6641584558137745408030) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 85221681184782) (lf 15101206729) (lf 15101206729)) (node (lf 1693418338862825560) (lf 2097222) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 33537050976269) (lf 7084261372214724771856) (lf 33537050976269) (lf 33537050976269)) (node (lf 864792845495992488) (lf 105564391079976) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728715) (lf 972885277557686299) (lf 1728715) (lf 1728715))) (node (node (lf 13624254603) (lf 3162479) (lf 13624254603) (lf 13624254603)) (node (lf 8486322024707362447522) (lf 6346382606463792283672) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140750441906360) (lf 7527091336166825705524) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258181) (lf 140746615734280) (lf 7047258181) (lf 7047258181))) (node (node (lf 6420178585566483398790) (lf 819740898585133084) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 6715371533333206204444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874766045320) (lf 1008923970718318676) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 130307900154029) (lf 17181098006) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84023517438318590189256710) (lf 900827140743299136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702322458773) (lf 783713202218582046) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 1062934734143586324) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577847487) (lf 17181769832) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (node (lf 10551960982613777399822) (lf 6420241635954756255760) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 7084360466799689891884) (lf 1548443) (lf 1548443)) (node (lf 1810589) (lf 17181139014) (lf 1810589) (lf 1810589))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751766537) (lf 7379454317788934766616) (lf 2751766537) (lf 2751766537)) (node (lf 112713432342661) (lf 1008905279020630068) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 135249326424076) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697043081) (lf 107212987596830) (lf 114908697043081) (lf 114908697043081)) (node (lf 855780147877691534) (lf 8264925057125391384604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947084) (lf 936833943771676680) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958063) (lf 130852890460196) (lf 1958063) (lf 1958063))) (node (node (lf 118209782210711) (lf 13423370312) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 7379562407478526738462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 12349300792) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3350935) (lf 8560118002699601379364) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 8707908139066776682552) (lf 77978150488493595035746308)) (node (lf 10330573028832560988180) (lf 5756068777307456864272) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1515577) (lf 6715389554328785485864) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 972867689868099620) (lf 6510288981) (lf 6510288981))) (node (node (lf 84122371432583) (lf 3539285) (lf 84122371432583) (lf 84122371432583)) (node (lf 125905692598437) (lf 7084360451406527102992) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058205) (lf 123156845821996) (lf 12685058205) (lf 12685058205)) (node (lf 140752589619408) (lf 78074452492296) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 7527046280383705464964) (lf 963877532305375248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044936279962468516) (lf 8264961083723387158552) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453641) (lf 123157516910646) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365787996326) (lf 1153035863346249742) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 29139004497941) (lf 900814494413422636) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 918820091528314908) (lf 3691421747) (lf 3691421747)) (node (lf 15973613710) (lf 1062934733606715404) (lf 15973613710) (lf 15973613710)) (node (lf 16577650871) (lf 13153910852) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 872488965) (lf 3326245) (lf 1153040265822011472) (lf 872488965)) (node (lf 7969822186296669536392) (lf 6420169578360718196752) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543145) (lf 7527082322370501181480) (lf 4362543145) (lf 4362543145)) (node (lf 1008925627905540248) (lf 1107976778201088038) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120682653817520134) (lf 900799095949033488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 900815588623450158) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 6789149491433807593480) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387271) (lf 963853888912908312) (lf 96216999387271) (lf 96216999387271)) (node (lf 7315234853) (lf 10201235480) (lf 7315234853) (lf 7315234853)) (node (lf 114912455598217) (lf 112163608428616) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 1153040261795479572) (lf 15906726059) (lf 15906726059))) (node (node (lf 810733705035423890) (lf 963877534318641198) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93091568025198314593222676) (lf 756691604454309918) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912724066449) (lf 1062934733740933134) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007731) (lf 130855843250256) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (node (lf 10478164998020038606860) (lf 8264852992934283558928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516157) (lf 109962437656616) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1062957274601717828) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 1384489) (lf 702645110390882328) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 7379562419573154644020) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1153040260990173192) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 107212853379100) (lf 44531361898509) (lf 44531361898509)) (node (lf 3154468879) (lf 6420241642551826022428) (lf 3154468879) (lf 3154468879)) (node (lf 13758980235) (lf 85221278965768) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 738672806958759958) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118207768879251) (lf 107215269298240) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 7084360459103108497438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 738675561106538518) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16510730430) (lf 17181868148) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (node (lf 104464276209806) (lf 7379472327789397770256) (lf 104464276209806) (lf 104464276209806)) (node (lf 1466539) (lf 7084369473998944649260) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 1062963871671484496) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787531) (lf 878287698908119056) (lf 112709673787531) (lf 112709673787531)) (node (lf 57727112224777) (lf 92369177608216) (lf 57727112224777) (lf 57727112224777)) (node (lf 918844288368394372) (lf 7379562420672666271798) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449944167) (lf 101164599672846) (lf 7449944167) (lf 7449944167))) (node (node (lf 114358941237388) (lf 13087522846) (lf 114358941237388) (lf 114358941237388)) (node (lf 1071961176664227982) (lf 7527082315773431414812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301381) (lf 1071941932593037320) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577880275) (lf 101166210285606) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900690) (lf 1008918473160097859) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 8265006123018195828766) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 1269830) (lf 135804116164759) (lf 135804116164759)) (node (lf 3211529) (lf 1044925280483328036) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 140750642266180) (lf 1335429)) (node (lf 101715094462613) (lf 6420151563962208682000) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558569) (lf 774711500521963560) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385241) (lf 1098968479434702884) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187370119) (lf 3539287) (lf 110511187370119) (lf 110511187370119)) (node (lf 125906229502117) (lf 98965710602256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548445) (lf 8264952088618760306734) (lf 1548445) (lf 1548445)) (node (lf 827427) (lf 101164197019656) (lf 827427) (lf 827427))) (node (node (lf 1171471) (lf 13087408144) (lf 1171471) (lf 1171471)) (node (lf 1044936279962452104) (lf 864774696976515096) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933703852101) (lf 109964048269376) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608430249) (lf 101165002326036) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46731190509573) (lf 918841537910636588) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170899) (lf 963856087936303132) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 140747891376140) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986913337) (lf 129755526299716) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1153056759033544792) (lf 1409392645)) (node (lf 237595) (lf 7526974222785304559632) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 7084369471799921393704) (lf 101717107974313) (lf 101717107974313)) (node (lf 778323) (lf 936849887965347896) (lf 778323) (lf 778323))) (node (node (lf 7379454317793767399558) (lf 3211625) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 127005338443943) (lf 918813494458548240) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564847) (lf 112161863598126) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 882780298453483528) (lf 1925315) (lf 1925315))) (node (node (lf 11745239183) (lf 13087473688) (lf 11745239183) (lf 11745239183)) (node (lf 130303739125925) (lf 6198817663272125448220) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 117661166649416) (lf 128107668971721) (lf 128107668971721)) (node (lf 1639370194860933196) (lf 101165136543766) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1237015) (lf 963869282075697204) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 7084324430306089467934) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 738675560972320788) (lf 5839167571) (lf 5839167571)) (node (lf 140753864851676) (lf 127557845188696) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 990878240020267148) (lf 6715371526736136437776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516147) (lf 11274977320) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 140750642962500) (lf 6241820749) (lf 6241820749))) (node (node (lf 24740957921293) (lf 3342711) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727112241189) (lf 6715326495137909162008) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 6051207673089068548108) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140957193) (lf 13087506460) (lf 1140957193) (lf 1140957193)) (node (lf 7449468943) (lf 7527046286976412385308) (lf 7449468943) (lf 7449468943)) (node (lf 59928551710789) (lf 698139315229851656) (lf 59928551710789) (lf 59928551710789)) (node (lf 201218077802542) (lf 1153040261929697302) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 100615582834823) (lf 1008913531800387648) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772796967) (lf 8264952079822667284510) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 936833944711200790) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248821441) (lf 747687702794911780) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (node (lf 1368227) (lf 8264916043329066860560) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 7527136367765052981292) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 1044953871208480856) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 86321394720901) (lf 774708755769425936) (lf 86321394720901) (lf 86321394720901)) (node (lf 57728185999369) (lf 94568200896536) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736550504451858498) (lf 8265006136212335362102) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986864231) (lf 135249460641806) (lf 7986864231) (lf 7986864231))) (node (node (lf 82814444134824463330082835) (lf 900827139132686376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154485265) (lf 7084369465202851627036) (lf 3154485265) (lf 3154485265)) (node (lf 130305886822541) (lf 698136016963354636) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 127554489745446) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 117653516222531) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 109961766567966) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254427492502) (lf 15570526312) (lf 135254427492502) (lf 135254427492502)) (node (lf 3178765) (lf 1153049058962374692) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1153049061109858372) (lf 1335431)) (node (lf 119309428007063) (lf 7379382255796850196496) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655849) (lf 6715398561528040243240) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 882796796832153638) (lf 5973286937) (lf 5973286937))) (node (node (lf 110510650499205) (lf 3490139) (lf 110510650499205) (lf 110510650499205)) (node (lf 8412526040113757855906) (lf 8264961079325340647440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 819750795330633774) (lf 4362592287) (lf 4362592287)) (node (lf 942187) (lf 118756383326216) (lf 942187) (lf 942187))) (node (node (lf 25840603750411) (lf 878294296514854936) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745468587) (lf 900803493995544600) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 112163071557696) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 118757188632596) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516071190675) (lf 11543273516) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 117658213859356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513262256791027728) (lf 738675560569667598) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7852597337) (lf 13959299142) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 4630683653) (lf 4630683653)) (node (lf 1302683) (lf 6346391609265000529936) (lf 1302683) (lf 1302683)) (node (lf 106115288703145) (lf 7379562412976084877352) (lf 106115288703145) (lf 106115288703145)) (node (lf 104576584825608356753915930) (lf 107756837699611) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 2885787659) (lf 3195245) (lf 2885787659) (lf 2885787659)) (node (lf 100617059360903) (lf 9664364560) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304824) (lf 117659421818926) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 1153029265873731592) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 774708756574732316) (lf 96217938911367) (lf 96217938911367)) (node (lf 846771849111306380) (lf 711654508668895260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874766045380) (lf 13690896460) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13429720636300764741676) (lf 129752439291926) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 47830836371475) (lf 900827140072210486) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447573) (lf 6641611579735509680158) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 85222083837972) (lf 46734814781461) (lf 46734814781461)) (node (lf 134156258083004) (lf 135254426697816) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (node (lf 1302559) (lf 756683907872915472) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 7084333445201925619756) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843421) (lf 129752774836294) (lf 1843421) (lf 1843421))) (node (node (lf 42333143932933) (lf 3539321) (lf 42333143932933) (lf 42333143932933)) (node (lf 31338833174537) (lf 711652309645639704) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 109963242962996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 107761535320076) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389073414974177288) (lf 810734798842003486) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403384971407) (lf 6641611578635998052380) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 747682759421771784) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 11006427172) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532435) (lf 13087801408) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508503) (lf 7527091324072197799966) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 1098963531296833558) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 1153012775078117412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140078370853) (lf 7084333429808762830864) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074925) (lf 900814489111822380) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 1099005862830047336) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112710479126669) (lf 819734300642795536) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716168335497) (lf 95667712540696) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736550504384708614) (lf 918834385179476022) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 7231862345302922264590) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 107213658685480) (lf 12013723795) (lf 12013723795)) (node (lf 4362444841) (lf 7527136358968959959068) (lf 4362444841) (lf 4362444841)) (node (lf 8707854107422429315212) (lf 738675560435449868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 134706416615604) (lf 114361557975096) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31337759301641) (lf 688195) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802505322663) (lf 963857187447930910) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 16509747227) (lf 5973401685) (lf 5973401685)) (node (lf 3162383) (lf 140748629000230) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 972878680487936056) (lf 90119)) (node (lf 48932092846101) (lf 15033720928) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076626847213796245654) (lf 123155906297886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 828752501791981604) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 79791760605869319544422404) (lf 3391829) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88255274414894044026257412) (lf 8264925050528321617936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559197) (lf 963864884029325356) (lf 12953559197) (lf 12953559197)) (node (lf 123709823844560) (lf 140753461534830) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 112711552966797) (lf 918841536031588368) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104447385737) (lf 98966247473176) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 12214501430) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 9076536752677232869390) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465171) (lf 878297596391964716) (lf 29139004465171) (lf 29139004465171)) (node (lf 1369119578441187344) (lf 7527172387765978988572) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 15973613770) (lf 936833944040112140) (lf 15973613770) (lf 15973613770)) (node (lf 16577880247) (lf 134152767569976) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3195173) (lf 140753058463814) (lf 1597587)) (node (lf 828746454143238280) (lf 5829873768000938803216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639465) (lf 8264925063722461151272) (lf 3825639465) (lf 3825639465)) (node (lf 123159866687688) (lf 1062940781927301158) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 110511187435657) (lf 3440993) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239724216359) (lf 8265006115321614434320) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575599) (lf 7896071250339426730030) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 6789140484234552836104) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 918817891968114712) (lf 96216999387275) (lf 96216999387275)) (node (lf 8633859947400709554314) (lf 112160387203096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 117660629778496) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 17181081620) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 900827139535339566) (lf 99516339626117) (lf 99516339626117)) (node (lf 64324987297813) (lf 6715371534432717832222) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 936833944174329870) (lf 14027399313) (lf 14027399313)) (node (lf 1693418338862694456) (lf 118761215164496) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 10478020865789331144716) (lf 7379409277394614468624) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845495992472) (lf 7527172394363048755240) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 972885282054144068) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3244399) (lf 11476787339) (lf 11476787339)) (node (lf 8486285992611741450374) (lf 7084252369413516525592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 819754093865517108) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 8560226073697495678984) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 864776894858919964) (lf 1187857) (lf 1187857)) (node (lf 1062952877763625100) (lf 7084306414808068325404) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 14362001492) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 6125057705276382412822) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 918839882200645667) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 7895990176750040891422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 1071941933398343700) (lf 64327135043605) (lf 64327135043605)) (node (lf 17181884654) (lf 135255768875116) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (node (lf 855771350710796430) (lf 6641602564839673528336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 17180876870) (lf 6510338135) (lf 6510338135))) (node (node (lf 81000834017453136398098436) (lf 107214463729699) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7046766629) (lf 756688305919426584) (lf 7046766629) (lf 7046766629)) (node (lf 125907571875973) (lf 12080283700) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 17181016076) (lf 15369543845) (lf 15369543845))) (node (node (lf 79724123619464) (lf 963857187447791646) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664260774) (lf 95667980976156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082885) (lf 972862740790706184) (lf 114912724082885) (lf 114912724082885)) (node (lf 1990771) (lf 134151425392676) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145159) (lf 112155823800355) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 7527136360068471586846) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 12349038648) (lf 135804250415315) (lf 135804250415315)) (node (lf 3449251) (lf 882795691616272420) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 936856480001867844) (lf 1106053)) (node (lf 10330573028832560988168) (lf 5829855753602429288464) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558581) (lf 7084324435803647606824) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332377) (lf 1044925283906158628) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 92918464454791) (lf 3359063) (lf 92918464454791) (lf 92918464454791)) (node (lf 99517145063557) (lf 7379508356586416799760) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548469) (lf 7084360467899201519662) (lf 1548469) (lf 1548469)) (node (lf 843877) (lf 82472499068936) (lf 843877) (lf 843877))) (node (node (lf 7527046286980976582794) (lf 1008885487811190800) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044928033423917192) (lf 100065759117336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745223) (lf 900825484228100160) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 1153040261392826382) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 900827139401121836) (lf 46731190542357) (lf 46731190542357)) (node (lf 7717969971) (lf 7896125283639350624284) (lf 7717969971) (lf 7717969971)) (node (lf 15973564558) (lf 1071941932861472780) (lf 15973564558) (lf 15973564558)) (node (lf 1112522164304265398) (lf 114362363281476) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1153049061915164752) (lf 1409359877)) (node (lf 972878684850667656) (lf 6641530507245635469328) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543129) (lf 810740297540993064) (lf 4362543129) (lf 4362543129)) (node (lf 123159866572952) (lf 140748629696550) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 7896107262643771342864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 109962840309806) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547))) (node (node (lf 9731956871) (lf 963877532842246168) (lf 9731956871) (lf 9731956871)) (node (lf 7315234829) (lf 8265105198911463276568) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906181) (lf 963880277192114248) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 1153049057888632852) (lf 16040943787) (lf 16040943787))) (node (node (lf 810731505810817156) (lf 11678277678) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 92369580261406) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 1071941932995690510) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248985325) (lf 134154378182736) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 11074183301) (lf 11074183301)) (node (lf 85837127663780156267462668) (lf 86871082516496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499763) (lf 918826688598081576) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1071964473856475204) (lf 6510321749) (lf 6510321749))) (node (node (lf 42332338626571) (lf 3482023) (lf 42332338626571) (lf 42332338626571)) (node (lf 2751782949) (lf 85772107743256) (lf 2751782949) (lf 2751782949)) (node (lf 1614019) (lf 7527136372163099492404) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1153049057083326472) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973577) (lf 1008892084880957468) (lf 1140973577) (lf 1140973577)) (node (lf 3154436111) (lf 6641602571436743295004) (lf 3154436111) (lf 3154436111)) (node (lf 1925323) (lf 10402881606) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 7969732112650693017622) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301511) (lf 963875879145463872) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 7379508364282998194206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 747682760361295894) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105569) (lf 17181884534) (lf 2105569) (lf 2105569)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (node (lf 303139) (lf 7527046280379342618640) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 7527091331768779194412) (lf 1466523) (lf 1466523)) (node (lf 53332555800657) (lf 1071971070926241872) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 95118293049483) (lf 756694357259911184) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825541129) (lf 6641602569237720039448) (lf 3825541129) (lf 3825541129)) (node (lf 8412634141899923931268) (lf 7527136373262611120182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 114358739402766) (lf 7986815079) (lf 7986815079))) (node (node (lf 114358941237384) (lf 774711505823563816) (lf 114358941237384) (lf 114358941237384)) (node (lf 8781505959233624260750) (lf 7896017197248293535772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 1098963530357309448) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880243) (lf 107763280150566) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 13691543628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 105563719991326) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254427492562) (lf 1007686) (lf 135254427492562) (lf 135254427492562)) (node (lf 3227913) (lf 1107975676206039076) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 7969930296323065118788) (lf 1597573)) (node (lf 119307280507029) (lf 6641512492847125954576) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558553) (lf 7895981175048344272936) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 1107975678689460260) (lf 6510288969) (lf 6510288969))) (node (node (lf 110512261111943) (lf 3359067) (lf 110512261111943) (lf 110512261111943)) (node (lf 125905692565637) (lf 7084369458605781860368) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564735) (lf 98967723868206) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 107761266884616) (lf 876647) (lf 876647))) (node (node (lf 17043571204107) (lf 702645109250031640) (lf 17043571204107) (lf 17043571204107)) (node (lf 1400875) (lf 7896071238244798824472) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 918839882737614912) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 107762072190996) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801187861) (lf 94568939421740) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308936883) (lf 1008892084881096732) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 698139315632504846) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986815065) (lf 134153572876356) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 1153055660595642472) (lf 2483134469)) (node (lf 253979) (lf 702640712344371216) (lf 253979) (lf 253979)) (node (lf 101717107974297) (lf 7379517376979811090472) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 1044936279022436408) (lf 778315) (lf 778315))) (node (node (lf 7379454317793767399556) (lf 3309929) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 100616656707719) (lf 112159850332176) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564831) (lf 963865983540953134) (lf 1564831) (lf 1564831)) (node (lf 1925283) (lf 7674728314962298044424) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911371) (lf 711654507528044572) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915460010125) (lf 6346391615862070296604) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013001) (lf 123158724870216) (lf 119311039013001) (lf 119311039013001)) (node (lf 1639370194860933164) (lf 10066903062) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 30238650343447) (lf 1008905279020490804) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573477) (lf 7527046288075924013086) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 747682760227078164) (lf 16309215443) (lf 16309215443)) (node (lf 140753864851644) (lf 129756868477016) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 990895282651873428) (lf 7084306408210998558736) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516123) (lf 117659019165736) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 114359611818054) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143965709) (lf 3424633) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825541159) (lf 7084261376612771282968) (lf 3825541159) (lf 3825541159)) (node (lf 46734412161093) (lf 105565196386356) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 7969669056758351577100) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361882121) (lf 756694358199435294) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026049777679) (lf 774704903452196892) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 698140414741495816) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493627318318) (lf 91270471270436) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118207768879239) (lf 12885426211) (lf 118207768879239) (lf 118207768879239)) (node (lf 34638441930791) (lf 98966650126366) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426915254343) (lf 972862741730230294) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162371) (lf 7969741127546529169444) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 1400995) (lf 94567664025616) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 864785692092792876) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 140751984877656) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95117487743109) (lf 878296495001272336) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716168335525) (lf 7084333434206809341976) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027664485213765386246) (lf 105565330604086) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 17181032462) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 918826693899681832) (lf 10134659219) (lf 10134659219)) (node (lf 4362461225) (lf 7527091322972686172188) (lf 4362461225) (lf 4362461225)) (node (lf 8707854109071898132676) (lf 698139315498287116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852433461) (lf 135251071254566) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 117660831105108) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 918821191039942686) (lf 135801968418983) (lf 135801968418983)) (node (lf 135254360342678) (lf 15838961772) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195149) (lf 7969822193439333613606) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 1044949469739221062) (lf 1597575)) (node (lf 101715094446217) (lf 684626313834856464) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655833) (lf 7084333443002902364200) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509769) (lf 91269867552806) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 92919001325701) (lf 3539291) (lf 92919001325701) (lf 92919001325701)) (node (lf 8412490009117514285188) (lf 100065222246416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309039) (lf 100067235512366) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 127552476479496) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603750407) (lf 878297595049787416) (lf 25840603750407) (lf 25840603750407)) (node (lf 11611234443) (lf 7896107267041817853976) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 963875879145603136) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 127553281785876) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516339626131) (lf 13087637548) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 123155772080156) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 747682759824424974) (lf 14027432137) (lf 14027432137)) (node (lf 7852597305) (lf 14496235590) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 4630814725) (lf 4630814725)) (node (lf 1269907) (lf 6420178585559972954128) (lf 1269907) (lf 1269907)) (node (lf 106115288703129) (lf 7527136365566029725736) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 107762541969476) (lf 1810643) (lf 1810643))) (node (node (lf 5033271307) (lf 3244397) (lf 5033271307) (lf 5033271307)) (node (lf 127005875364007) (lf 117657408552976) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 123156980039726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 936823494653034504) (lf 1876069) (lf 1876069))) (node (node (lf 10671480967) (lf 878296495806578716) (lf 10671480967) (lf 10671480967)) (node (lf 1062952877763674276) (lf 8264852999531353325596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 972891882211803272) (lf 8265105227498765598796) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1639370194458083372) (lf 130851950936086) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 47830836371463) (lf 1008906378532118582) (lf 47830836371463) (lf 47830836371463)) (node (lf 101716973625493) (lf 6715398556030482104350) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 936833944576983060) (lf 64327403610181) (lf 64327403610181)) (node (lf 17249001711) (lf 17181638744) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (node (lf 10551816850382935736334) (lf 7895963147455695224848) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 7527055302971760164908) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 130852286480454) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 57728185999399) (lf 8264852997332330070040) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 7896125296833490157620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 114358605185036) (lf 15906676933) (lf 15906676933))) (node (node (lf 79724190736521) (lf 900827138461597726) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015105872015) (lf 7084333436405832597532) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 828747552714588168) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958119) (lf 114360215797796) (lf 1958119) (lf 1958119))) (node (node (lf 118209782145171) (lf 918844280247222307) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424633159703) (lf 819741999237611550) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 140747555692566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 7231952429390097743908) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852274697) (lf 3178833) (lf 40133852274697) (lf 40133852274697)) (node (lf 88253503491431971867082756) (lf 7379481334988652527632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074909) (lf 109962706092076) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474265) (lf 1108013062084804712) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112711552868493) (lf 878307490117713936) (lf 112711552868493) (lf 112711552868493)) (node (lf 128105521160359) (lf 6715425574329711493144) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 7896125297933001785398) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 738668408912248846) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 1008898686447255592) (lf 14161207443) (lf 14161207443)) (node (lf 3020234769) (lf 864776895999770652) (lf 3020234769) (lf 3020234769)) (node (lf 16040730827) (lf 747682759690207244) (lf 16040730827) (lf 16040730827)) (node (lf 2023543) (lf 118759604551736) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 1597524) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 1008893184392724510) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 16510050422) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211535) (lf 1153035864956862502) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548871) (lf 3211543) (lf 8560226100085774745656) (lf 548871)) (node (lf 48932092846089) (lf 15033172035) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651826838) (lf 6420241649148895789096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 882795697320525860) (lf 5973401625) (lf 5973401625))) (node (node (lf 79791760605869320014209030) (lf 3424597) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 99517413531813) (lf 95667175669776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581245) (lf 11543412780) (lf 1581245) (lf 1581245)) (node (lf 140752589652184) (lf 76974940848136) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 6346382602072256233604) (lf 79170474893328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128105521160329) (lf 7084369463003828371480) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852103) (lf 8265105215404137693238) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 1153011674090078222) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509587) (lf 810742495423397932) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369129474180087824) (lf 900805693018800156) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 13960298638) (lf 972862741059141644) (lf 13960298638) (lf 13960298638)) (node (lf 16577781975) (lf 135252279214136) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 140753863868486) (lf 7158066364012550996100)) (node (lf 972861642219094152) (lf 6198808649475800924176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825639449) (lf 95668786282536) (lf 3825639449) (lf 3825639449)) (node (lf 123159866687640) (lf 1071947981182058534) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 110512261177481) (lf 3473761) (lf 110512261177481) (lf 110512261177481)) (node (lf 88859811120685952419553314) (lf 105562780467216) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 7969732104954111623176) (lf 1876131) (lf 1876131))) (node (node (lf 9731956875) (lf 83568521404440) (lf 9731956875) (lf 9731956875)) (node (lf 1417261) (lf 963853888913047576) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 123158187999296) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 140747421040660) (lf 16040960235) (lf 16040960235))) (node (node (lf 6641530511650192507012) (lf 918841538044854318) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 7084306415907579953182) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206673) (lf 972862741193359374) (lf 15101206673) (lf 15101206673)) (node (lf 1693418338057388088) (lf 127557308317776) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 10000375941) (lf 10000375941)) (node (lf 10478164980977407000588) (lf 7526983229984559317008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845495894168) (lf 900812290088566824) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1663131) (lf 972885279906660420) (lf 1663131) (lf 1663131))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 8486322021408760414342) (lf 7379400274593406222360) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 581699) (lf 8264961099116549947444) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1153035862943596552) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 900827138327379996) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 7527028272577902870556) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 15033172052) (lf 1679563) (lf 1679563)) (node (lf 15906676909) (lf 6789140491931134230550) (lf 15906676909) (lf 15906676909))) (node (node (lf 87421443301523) (lf 918841539252813888) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 8264925058224903012382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 1107970730417373204) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17181884606) (lf 135255903092846) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 4764917767) (lf 4764917767)) (node (lf 87421510402190) (lf 6715389541134645952528) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564843) (lf 810742496564248620) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 972891879123910736) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321394720907) (lf 684626312694005776) (lf 86321394720907) (lf 86321394720907)) (node (lf 31338833158153) (lf 7895963151853741735960) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840311429) (lf 117659824472116) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 1153040261258608652) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 936828446616682632) (lf 1008893184392585246) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1071952929991475342) (lf 7084360458003596869660) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082829) (lf 1044920334828765192) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577896691) (lf 135250937036836) (lf 16577896691) (lf 16577896691))) (node (node (lf 6715326495144419672198) (lf 112155823800387) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 864777995511398430) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 13154607172) (lf 119311441748119) (lf 119311441748119)) (node (lf 3547567) (lf 7969876235535350530084) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 972885277557702724) (lf 1138821)) (node (lf 10330573028832560971784) (lf 6198790635077291409424) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813337) (lf 7379472340983537303592) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385289) (lf 1062939682415673380) (lf 5973385289) (lf 5973385289))) (node (node (lf 110510650499207) (lf 3408215) (lf 110510650499207) (lf 110510650499207)) (node (lf 125906229469349) (lf 810727103401459728) (lf 125906229469349) (lf 125906229469349)) (node (lf 12684992669) (lf 7527082325669036064814) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 90169080578056) (lf 876645) (lf 876645))) (node (node (lf 7527046286980775231620) (lf 10939924496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8560118005452542083208) (lf 7379562404179991855128) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 7896107289032050409536) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047028777) (lf 1153049057485979662) (lf 7047028777) (lf 7047028777))) (node (node (lf 46732801155093) (lf 918828887084204067) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 8265060165114212745244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 1098963530625744908) (lf 1712209) (lf 1712209)) (node (lf 7986913385) (lf 118760409858116) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 1153055658985029712) (lf 2483101701)) (node (lf 972878684850651272) (lf 7084252365015470014480) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825541145) (lf 8264952085320225423400) (lf 3825541145) (lf 3825541145)) (node (lf 778333) (lf 882806692436803640) (lf 778333) (lf 778333))) (node (node (lf 7379454313395251101828) (lf 3162467) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 8265042144118633463824) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564855) (lf 918829987132964910) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 7969822176946659196936) (lf 1892515) (lf 1892515))) (node (node (lf 96217938927759) (lf 1008889885857701912) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403915789) (lf 117657945423896) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 1008916274136907848) (lf 119310502109321) (lf 119310502109321)) (node (lf 1071986469458493610) (lf 90170020102166) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 810733704834072708) (lf 11677491246) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740181) (lf 6420241643651337650206) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229187940496) (lf 1098963530759962638) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248985309) (lf 135253889826896) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 103914386137229) (lf 6346436645261274316816) (lf 103914386137229) (lf 103914386137229)) (node (lf 499739) (lf 8265060171711282511912) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 1098986071620747332) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957888523) (lf 3252619) (lf 24740957888523) (lf 24740957888523)) (node (lf 31338833174565) (lf 6346391613663047041048) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 864790090139303988) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 78074720927756) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 10940022812) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449468967) (lf 7084324429206577840156) (lf 7449468967) (lf 7449468967)) (node (lf 1663115) (lf 698134917183275016) (lf 1663115) (lf 1663115)) (node (lf 201218077835366) (lf 8560027923010472411158) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 100615985504407) (lf 1008911880586788928) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 7527082316872943042590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 882790749182656534) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105537) (lf 6789149506826970382372) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 774698306382430224) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 819749695819005996) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 1098992668690514000) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479093899) (lf 878294295977984016) (lf 112710479093899) (lf 112710479093899)) (node (lf 7046897705) (lf 7084324427007554584600) (lf 7046897705) (lf 7046897705)) (node (lf 1026930679425286276) (lf 864791189650931766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 118756785979406) (lf 7047274567) (lf 7047274567))) (node (node (lf 114358941221000) (lf 878296496611885096) (lf 114358941221000) (lf 114358941221000)) (node (lf 3154485289) (lf 8264952078723155656732) (lf 3154485289) (lf 3154485289)) (node (lf 114912724033677) (lf 1107970729612066824) (lf 114912724033677) (lf 114912724033677)) (node (lf 16309182643) (lf 114360350015526) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900678) (lf 13690830915) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 900806792530427934) (lf 135802102669479) (lf 135802102669479)) (node (lf 118761685926038) (lf 13959913552) (lf 118761685926038) (lf 118761685926038)) (node (lf 3293449) (lf 140748494782500) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 8560226106682844512324) (lf 1138823)) (node (lf 101715094462601) (lf 6715299469142098378768) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543159) (lf 8264916056523206393896) (lf 4362543159) (lf 4362543159)) (node (lf 53332287234073) (lf 140748495478820) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 84122371432581) (lf 3391835) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229436549) (lf 7527091316375616405520) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592311) (lf 7084369475098456277038) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 9127378952) (lf 843843) (lf 843843))) (node (node (lf 17043571204103) (lf 711652308504789016) (lf 17043571204103) (lf 17043571204103)) (node (lf 3154485291) (lf 8265006119719660945432) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 7896125303430559924288) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 9932685332) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801122309) (lf 963877534184423468) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388627) (lf 10469670940) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 698140415144149006) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986815033) (lf 135253084520516) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 4630618117) (lf 4630618117)) (node (lf 221203) (lf 85771570872336) (lf 221203) (lf 221203)) (node (lf 106115288719513) (lf 7896026211044618059816) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007711) (lf 1071957876786708536) (lf 1007711) (lf 1007711))) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 127005875314855) (lf 963849490866536464) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581121) (lf 1008901980485746734) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 7969876220142187741192) (lf 1990851) (lf 1990851))) (node (node (lf 10671480971) (lf 756694358065217564) (lf 10671480971) (lf 10671480971)) (node (lf 130304812884133) (lf 7084261378811794538524) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 963882476215369804) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 114359276273686) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 47830836387863) (lf 12080021539) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573461) (lf 774706002963824670) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 828747553519894548) (lf 14430134419) (lf 14430134419)) (node (lf 140753864720572) (lf 130856380121176) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 990895282651873420) (lf 7379454313390888255504) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1007679) (lf 123156577386536) (lf 1007679) (lf 1007679)) (node (lf 6241755165) (lf 118757658394694) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 2751782921) (lf 7379409281792660979736) (lf 2751782921) (lf 2751782921)) (node (lf 46734412128261) (lf 7527172400960118521908) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 90169349013516) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435957261) (lf 783713201077731358) (lf 5435957261) (lf 5435957261)) (node (lf 96218744414351) (lf 7895981168451274506268) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 10402988040) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958123) (lf 101166076067876) (lf 1958123) (lf 1958123))) (node (node (lf 118209782161559) (lf 12886237248) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 7084369466302363254814) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1044920335768289302) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 8560036937906308562980) (lf 3187075) (lf 3187075)))) (node (node (node (lf 747680011046158471) (lf 3391821) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1466531) (lf 6641611572038928285712) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 105564659515436) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315920) (lf 1062977065811017832) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112709673787525) (lf 783715955024183312) (lf 112709673787525) (lf 112709673787525)) (node (lf 92919941079177) (lf 7527055291976643887128) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736542807803314182) (lf 7896107283534492270646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 6125057700878335901710) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 918841537642201128) (lf 12013707411) (lf 12013707411)) (node (lf 3154452497) (lf 8264961085922410414108) (lf 3154452497) (lf 3154452497)) (node (lf 8117504253868195217548) (lf 698140415009931276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662517) (lf 107764488110136) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301653) (lf 123151745450051) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968418967) (lf 7896125284738862252062) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 15973179502) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 8560118003799113007142) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 140751447654470) (lf 1204363)) (node (lf 119307280490633) (lf 7895891089861657165840) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542185) (lf 7379481348182792060968) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509721) (lf 936839992360697894) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (node (lf 8412526037914533249156) (lf 7379562399781945344016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309023) (lf 7379562416274619760686) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 135249057988616) (lf 1892581) (lf 1892581))) (node (node (lf 9961448974183116652550) (lf 810731500307120152) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 15772000427) (lf 8265042148516679974936) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 1008911876090396736) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541313192) (lf 129752305074196) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 86321931657349) (lf 878301994572759086) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 6346436652957855711262) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 828747553117241358) (lf 15101206733) (lf 15101206733)) (node (lf 7852466233) (lf 15570108486) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (node (lf 1269899) (lf 6641539514444890226704) (lf 1269899) (lf 1269899)) (node (lf 101716973658265) (lf 864783493069537320) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810635) (lf 107760394485828) (lf 1810635) (lf 1810635))) (node (node (lf 9597722763) (lf 3309933) (lf 9597722763) (lf 9597722763)) (node (lf 127005875298439) (lf 123154966773776) (lf 127005875298439) (lf 127005875298439)) (node (lf 140750441922748) (lf 7084369478396991160372) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 972852292208869384) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222791) (lf 878297595318222876) (lf 11745222791) (lf 11745222791)) (node (lf 1062944631225090188) (lf 86871887822876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044949476249731208) (lf 117661435084876) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726093) (lf 134150485868566) (lf 15906726093) (lf 15906726093))) (node (node (lf 47832447049751) (lf 12214255651) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 7084333437505344225310) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 972862741596012564) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001663) (lf 134155988795496) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (node (lf 10551960965571011592206) (lf 8264898028930557345808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 783720898799976492) (lf 1548467) (lf 1548467)) (node (lf 1810637) (lf 134150821412934) (lf 1810637) (lf 1810637))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112241161) (lf 86871619387416) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 112162266251316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 118756651761676) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 918821190502998046) (lf 114908697059469) (lf 114908697059469)) (node (lf 131404458746023) (lf 7527055294175667142684) (lf 131404458746023) (lf 131404458746023)) (node (lf 59929625468941) (lf 882790748243132424) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 118758262374436) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488007) (lf 918844288233209928) (lf 100615985488007) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 8264961087021922041886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 11007123492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3260675) (lf 828752496087728164) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274414894044227608610) (lf 7527055287578597376016) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094009373) (lf 918828887621337132) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474257) (lf 1071986464089030764) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95118293049477) (lf 900809545336029200) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104447402121) (lf 7084360455804573614104) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 8265060179407863906358) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 7969732108252646506510) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362444817) (lf 7896071240443822080028) (lf 4362444817) (lf 4362444817)) (node (lf 14027415695) (lf 828747552983023628) (lf 14027415695) (lf 14027415695)) (node (lf 7986667575) (lf 127555697705016) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846103) (lf 1008923970718318659) (lf 48932092846103) (lf 48932092846103)) (node (lf 7010591510958326464662) (lf 10603888670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 16509788278) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 1153049059096592422) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p34922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dea1ecc6fb07b10226393874a810f021c0008088a35f0fbc16351a1899a46828d6c6fd224146ae40a881ca24f0c8c2384863a24e218a8d4c24f035d469e0189186a343013c8d051a58df244828d1c26f0dfa0aaa868c70321a1468629684eea26709bc0fd83d72266021a8cfc34d055146763f8919b90a621d489d5199808e43b28cbc4c70df2175427c5195896a09a28c9d09310d946168c28834a323227c419518f8fae21828c6c5e70c91462e88688b0a3130d3c1545187898a1b342de84dca30b214c43a84f6a3071d9c37086baa30316fc26e517d898a019c28185db22f645f40e2517f8dc24462829c4cd20a501961ee8064a2fb2024438517b8df2176c27c5179810a1fbe44f87ee880f086403680b0880b10142328406a2ef00fc0ae914ea2eb1b5438e50f384da43ca032c26f00c945ce254907aa2e320c43ffc8cf0ffd45be008800d03cd45b600681e8a2d709bc16d82a922620212032c6f100ca0aaa404c8c710110f3e183853901650f2e1e7845f0795428625990a083df14a436b871683d707bc00c81eaa2d345a48b58f6105ce3dfa8b5c2eb05e63d5a8b4ce9d1d260ba474751678a8e161a0d3c175034d459600f80ef20b1458e34385350d11031e2c58585018e050a8b0c3fd07e20c2a8afc0bf020d457609b80268e9b1d342c2515b89560ffa8acc6b9004d455e0ba81e8916f214c45b51558fae22c2140c26d006a0cbc140515382ea06b28a8c0bf0285453e05f810aa29b1d9c3bd506b847641ac324514b899a1b742b984f0a29309cc164c7090591451e32c868491af18fc2c2484b91ae212a8a2c33d068a0c74084426b896209aa12bc23904ad450e05f8108a28308fc11c8108a27f09d418e8026a243017489043d987b20aaa435c7e90faf1f5c43584f6a27b006c35d513b8dfa13de26384f689d313342745139898e01a427c5137872211c289ac2730e0e1aea899c2ab226322bc3f4512f8a621c5a896c2fb0e0e01bc162512b80d643c2744c15702b23a22894c083104b2094893c8df0fd520f6467883ca24b1c4415488af116120e646e8838a247443443e5121898e13dc88fc083223b21ac46e87e8910f235c443511b8ec6050c2c35119899a14bc02284eea22f1aec3b58648a22b1bfc38c5113885a107467a5111914619ca46ac47909711f963f288d489b7131426d44f3898e13ca887c823221b2374435510ba2163dcc1668f60a2170b9416c8f54a21319043238576a20f0014071510584da0a02881c06d015944060358586a1ff1bfc38b50fd9bfa37c43ca8df2a1f71314361851509b543e63fb8826a1ef151c2bb50f58ed21922879c39f0d8a00e414150f1863603140a150efa1de055c0a48eeca1df3b3c0a88edca1db05d40d44111896a1f22086c10d001e044282ac4ad20a943ae3c587c6a1d308d424f81b504c1439e45488ab10b509a611d8268a1cb12a43e887c70e0a121c32d87b90e4e06c2871c64d0c1219ba870c7d121bf12a43e450dd8bc2436e448881ea1b3197c3dc44c38a9a1d5c3e484670e5d06c63db87b90ece1b6c35d41ab835600440d844c184e2010c37183bf06020a7a05ac4c308ba1302059c0b5001a02ca86bc04f09d51f6e3f587d980161f6c3ec45678186159c085481191ae204286ac4b30f95434e36b84e8a1a309cc1f682fd058d433e3628280a19b03141ab8142a1970e6423850c987221002863c04f0359430626690c0a18b13341388051004d430e356869f218313c42ce84ee9187237446150bf9b5a192285ed0b9116542ee372805109d9219e44f8866a173237c41250b78ece1e32415c04d078606b23f1c7e31055032611f80c8a16b19642a3859f0aed42a614480268fcf208433a87e71159206e854881aa1670b2438387090f9542c638482c6a15f09cc16450ad82f6079a855c17503cd42a647188a0a14f0a2419d50a586360da2851c5811f3509ae11d814104d5423611c908ca1431d8c3e4509f890a12fa84ec8650fef233c3fb509b890e12fa84cc2390cc6096245ec8cf1179425e3a48c8aa12b196c24687b8a127237c431509191422236471888ca11f205445148918fca2242842c23921094236330848504ad422e433889f1051422632f857aa07f198481f4845908a235c40b50858cc64212843c86311be22ca842c49304ad420e18d8364a1031c0438b47218e421e6c3ce8f7c8e433dfc3cf8fb28e3f1c7c34f87209f7f3e147dc87a11f7d41fe24184baa0fb110425d507b887a410a1b6c46b06d941e60808256a0ef09d413b8470a0eb0c6c1a0507395620dfc63e507189221d243dd506f8f221e3c7d9483790ae2056470881486331f5c41b8318a0db0a1c244833aa0d705f4134506990ae210e47088429203133c268864891ff240447f8026a0cf10441c583a8a0cb17ec2d985caa0c716cc2f0506182060a441a1505f8722417618d848908e1416e24581a104a9416612b8253091606b282bc38b07c5415611d81cf04d1414e37084eea0a3208c457c8dd105921763f3885c8d3b1f5c457869ca09f05d4013504d847609aa187c28d061d412e42a904991c6206a823c0cb0681411621d9043890212ea820c489067940fe11c8105091e095a12ac23904a940f6119865108f2092281dc2350cce126c1304679815208ba33bc6790c5e19da81cc72f08de192281bc54d0b09) (ReplayFast.packedGroup 6 0x2ab48678aaf155617e47af5203a10e48f27f8d23d0d8600ec459909309b93f76901806d246e3fc49018f5d05960bfc1838fcf1df23f7c03091d709fe3f7436b916709d9448e9218efd1dee448c89d52438b3621f4457910d24863fac89d8fd6a48749047e9923324194906030834d0de20aa291ec6c30e213fc6915920300da3fc491b52398dde13dc891d1230b353fc67ae8ff105963d5c17d923ca46f02c410b8f56a2e301841a682a922e20482918c55921f5480e0368f5d246202c42038211246e162c90186ff0e363c447af840b0dae1b547ac83cb1eca16fc1d18cd8a4630b2c918923905fe48f291fd2331dfe475c7ea523d9dd23d6c7aa923b80c6475a8cfd19f227548e6918806d1eba48dc10c80ad028a45ee7748f611eb6018c377917aa46f3d7c3d08f60a463487c915c2190c5148863218586a43f3d74901cf5f0a0e3d6a8f1c0e7004d475e89d86fd069a467a8e7c65d04a5438608f917105513fc68708fe90a123fc28ded13b0dfa0d3416a919f90ea20d4154519185de0b547eb51838e0e0b127f3d1831fd213fc7f351838a26141c7f2517b89ee21bc428862b8b3619ac315516b87a207aa899c4b5209943960f481ed095a4132870c51f0a0e3faa867d2290d0942ce0fc91cea0f301a490f417d920205f282cc05b22d53efe16d913291c708e482c48d38de2234a470c6bf2441237e30d91d691bb01a48c848d184e642ca390c7211f7d233e2669230919b015c90148c780b6467a455c4cd230522a603491bc913f131c8bd489d80d2478a44cc26d219d225e87290e0849308cc124425d846a0972131c23504c52256330907884ff09b413f428584da0a1213ec26d04f90a0e1368282849708cc125424d84660932122c2330489091e119824689b3131426c44df898a137a130c23504c1097e11a825e855b09bc15644f9898e13e2154c26f05510a9e13782a689f7131c27d485f8a3248aa426c85f1099208642f88209033217c40c4173915605ca444c8ab1151214e45588888fc3214c3f047f190a61fc2439c89f10e51fe644f87f890f7233443d4801919a2002401c8e110051f7e47087de90ef238443b484191c62102423c8e3108d220646388d090a3233c44047f591be1fd21c7c8dd071d1f5646e87d48c77227431d484f913218ea420c8950c75200e44b863a88b7214422d47df909e116a1c7c841071d05ce401817280171f7c00547dd8fba002a3eac7d500151f863f0800aa36f018c8db43cf84460f3a8d1c069234544b6139912c85031b2c140513b80d244ea879c2e921e5435e26690d6a46b129483f50d3899a434a866c073219905fe11e817e864b09d419242c584e60b12161c2730585094e11c825284b308e412c42a184e20a8214fc271053d0a6e138829a853b09c414e42c184e60b02275c4cd09d513c626684f0873709dc1cd45b989a216e214cc2710531099e11d826684cb08ec13244ed899a13b2858c0752161434603a90d0a1d712bc87550bb899a42ea838c65f20e148ce03180691ded48c62b784eca45f11ac2338400a45b071c01341238246009a1a2c54f0c910cfe19f84610689226e0c0822886bf18ec22d835f1135460628c9180a45700ec8c048d385b2234a914c63f0b0d46ee36e91baa0bf12ac82f522782f607b21afc8ab10a10b1e17d806f04e644b4383835906be0b1a912c39d0359488e03782fb235d20d64298834a4430bbc38842c7858e0f961f28470a43f09bc37782d9069e234c154868f119544962a3857891a709bc1a791249017234c40550b184e60ff4858521da3161c4290dc6430be9486613983ef0e120b0a90bc5470b0945963309164a35f09cc8d752158b8e484e451888591c222128c0c4c50d864602902c4c7240905f687a864902fa16e2908c1790c91137626284dc855709bc155520f828e020a164c07504e60ff4164520d8dde13da905c68f0e21482601682030109481e09c8026a40b175c27c518984de4622901c6f1233d480636186eb0e2147fe0a980828df71d9c37086faa35f1c248d748b78fe222dc38851fd916e1fc28fdc76321a947e64318084a3df08748f740098012047a8fbc7250ea122ee46f88baa3eb151c32447fb91ba1fea462c8cf1189471e19686c90aba471a8f9c82d0709472e10d91caa3e3087c8f7c0410161232e3a8883510a6232a8d0c6d7234147b60f98628a33f09bc16b919ea3d71c9439a51918bae46428f4c6d30111479e34684f6a3cb1fc4429887509eb131c27a5191898e0b6c37e919123c70f5c8d151e1843e010405651df8f1a0f448cdc0692336468a8eec2110161465e0349196a337466c41a51db8daa44528ecc701216d13be26684eea3af1bf403484c7083a181c8d19191a32213e28eac4f723a7047c3ff886ea3a31b5441cc7010e3120b641c882ca30b1bf40349184a3631c0c17f85312361473e01d85bf02e213740e28861100b237440251cd8c8617b28ddc4cd009646ea8e5c5e907e207aa1ddc3bb075e11c28cbd19723220f628ced19d010947262a3858887b309bc1ec51c78e4a1cda8e2c3c10355470e3b68470a3831b5c38c51bf8d5a1abc01351bd898e0f748bd91a32323464443951bb8ae613b28dcc6f50ea146de37a84f687f7017427b43f587ea0fec23851b58d1a4482469c85311a546ce13982c6a3631b5c38e46fb8782)) (q (ReplayFast.packedGroup 6 0x48e60368217016148ce182804300de4642918c6d90539489685c88b30e21487e01e86d124060e7c90ec8690fc60a0a902c5bf0652464a901c5bf09b9477e6998822a3b33b4c388433585ca14648c94299866a0a628c9c6d1220a422c26e51918e061b648c7d1b3058a0a7c82f829c955b2ab450d81b71489460e372829ca2f70114275516ba17210441415161808a14c40574c37881610141eb8c36a2470684245866104a942762b784eaa0f300f436287111166424c85c84db220a154419391769fdb15bc2d74feb807a48941414f4d8de23d327f4c6f105be0aa27f2c6fd00d20d3c8cf4f0580763c127efc3611fbb1c1c857412382ea048c8ab4fdb86c2460a0ecc02703b2050a7ecd20317e13f5603392049dd310dc25d412182423ba27e9c0370ab23d927e8c6731006228a7b2c59910fe21f4849910d1fcd3d8e03191b706a6474a7a7c39107893c1e38482c499ef424c26d475386461aea315c6430b110486090862b1eba3d6c3a982fb24463d9c67b85390e063d7c3c88f651df31b5438c4cf780c613f47b08cf71ebe088c0a88f0724711d4e7ad8063024218ac7ab87530a723d7c3cc8ef88ea73d5c03784fd1ec2492437787971ebe13dc7b38f690a5e21bc88687090f7a3d6446288b11ec61b0c388875305960d1c1624f478c8e161a7a2d193236d33de7b092490f2a488c7b347139da648f22cdc4a9097d0f7625384be855b18643008b2e82433ba47aa8f5d02a23d6c2cd862b09fa1c4c29c85311eb23d7c031913b10ea20d437e834d055a0f4443787ff0242047c001886d2126461c79783dd1e891c4e31584fd1eb648ec16c8f6082431c4c0904bd98d9202e401b832d01c6427426d471384b645ac156459b9eaa3d740a8862b014a13f438982231eb63d7c89d886f10a2166a55bc6ff14b71b4c38c47138c561c4c27e8a5b0a723d1c5ec4a5b80c213f48c891d7232201847ae8151014a13f452d8f4f09a6463c7f58cf7249d166e7ae859b0c02182c55b4ef99df23da27a2cf6723b23d92783c66b0c4d296e52e85fb14b53be677c858a9e0b16fc26c4f03895e11c2780d05f088d3bfe32d87b28d0748a43414efd902a40f277cc7bd1ecd3bde36e84f0943f0f9c0f647138c5613f41658a1f0a721c4c1838ef71f9e3f543cc8fd91df63f6a77bcbd91df23bfc77e879f0f323c0c782876723bd2f660308bd923ae3fa25ecd23b1fbe1e647808fdc943f3d8431582cb09fa2f6450f8ef71dfa22a47828efb1e0d287e7ae862b17b202a405382cb09fa017c7a28fd302a21bbc27b886f221a2144458859b247a3f44297923f0bae186450f4f458c560b2c27e86f11e8a490441988af10e622c489d923d1e9f3fa42978fe49e8b13f43ca8fdd248220cc439913b1e033fbc77dc7bd0b152f6631582cb09fa2f6477b8efd0de248cc7808eff0a5e3bec8aa923c9e031e547828f070f7a41e47804bd99eba18ac05480a7059613f49288bd91fa6054403186ef09ee448c88688b1247a3f44297923f0c32180450f4bd99eba13f40548f4f00c21bc41658bd907a23d125ecc6f109fa0aac8cd88af1fd222c42978bd89e9f1bc416587951e9e3d160f5825b1e893f7603091d71fd93d3e16583d122c2466c7f64f4d8d861c4445888af24813d2e90e84f69da722c4699d10d227533de41988af10e622c489d8bd9a47a3f9258ec727115518ae7748bd900de34cc31582ff163918ae5ec806f1a6618ac58ec0b3016200fc0b5462b9eba3f74699921f17b218ac17d8f5b1eba054458e917b1eae07fc7af4b1d82a22c742eb917b1ebd2fc601b92308c5701bc31580b1008a00fc769462b9e9e3d2c377806309ee21bc42882fb1e9a05443154bd99dd23d547ad8d331fba487c797913b10ea20d437e806319ee099c5ec83d117e1494e36684dc99ef2c7492981bf17e30d341564bd997b22fc40da8cf697b306e40db8bd8a4a7099c56b4ba995c631240db8ba8a49f0d34154520b855220c445788c51162482c3a847dd8fba047a91bc0450dae13b290fcd330c52487a8c7c6f10dfa3faa8b8c34d21c13d160a891709a673ba4699918f246e00fc7ee924f1e8a028c38f4f45844649647ad8f451eae3d5416a925a9e8b088c7a28f5aa49f088c01f8f5b249e49740518f5724a63d8292ec06f00c63d7405782cb1ec21bbc0a884f710de443442888b10b3248f4388855124ba3d62927c223249d46f624282549e8f0b547ab4f4580c63d1c8de8f44a4bb1af42764f4d9e9a3d1c3d08f4e9a67463c7ee8d32a4a33d140308f4b1e9e0b648eb4d33a4a234ca92dc3d7233549360618108a31f49348c78f5ca4b30bfc03780aea4af2a740df8abca49b48dc01f916709d546468c88fe305b23f3a91bced71eba49348c78f590ab23d7491b922921ee05ac55452558d1a136a8c7cf5b09fe3d623eec7ff0fb93d268c984f89da73b4c7a78f4b1e921bbc0318037231e48c2929c2ef189549467ad8f5f0bae3cba927cf551eae493c1eb8f2ea49f493c16e8f60a49f466c7ad524d808a48a427784eb24971b7489252499ec21e847ab5247808a491636b84eea48712b413251e78a960322872ce090c91433e2ac84da9fcf479c26d4fdda4863f9c7ee803f219e3d727f3c06d1fba01140088f5d1fce0864872524380da3f7400890e4a19f086404b90cf246f3ba40a58ed6a19f) (q (ReplayFast.packedGroup 6 0x35a473b81530a3a4f5e3779120927b133472580370d4a1c1c11c8329132624f42ac80d51cd64f7473b93d705960b8c38d85371ad14f5e2668e4b0da20ca401b8e5b12de0bfc6b4850527ad4f7647a8e5b099a392c28182e5113226344b78829014e1fbc6b4805d01054f569ea8984a7b70b949ecd22511314f5e02e92f0a7ab0cac4ce49858d4a13344c2832d1339261611e82391b02360c6bd86c9053a0b2c17a82f705f235fc6a78d890062147402e86ef0e2222d43f7808503e608040d48d74930708f411f89851306009a9e9c32b1af54f46139823d047e4f4416582f11a9e010c01386a505394f4611f823d218a360437582731fe2009c3528d83053a140c17b83fb1a9d3fc611f823d218a36040148043009a353c6ba851d1fe21c442e288b51b1e1fbc37193d1040235fc17a829aa7a3021402e8d82a79f06dc12f429b877e0a6a9e6c0dd04954f2e3058abaa793212c42c53c784ea09cc1b153c58ca24c829e1d085008e4e0a9e0c1db03c2009a9dfc62d0be54e561e19394a77b0c841b453bb8eee1de435d53b9895a078c13446ab8d561a7c3bd53b7895a073c13253b583a209a20efc4ad03be09929d9c651273d4ec6328939f211e19ca9d7c651273e423c33a53ad8dc24a5c27793ab820209629d4c6430be14e9e13193a5903619ca9d1c1130b194e8690d858ca73f11fc069824aa03b151c2bd4ec5a02e3b14282901ca73b04b42c5539b89261eda9ccc5e50c914e5e2d985fd0b954d76331935ca707198c9c153958dc60a829c9c66320b54e4621c82b506110dae3b1836786d6119c1b3536d89164db29c7c2af08094dd63c593749983108c20b8cc0a71b0754116532988464ca29c5c70d0f454e2632e905aa70f03ec84253858cb61f343445383892609529c0c493210a15c486c537f81f6094a9b4c4a90fa24de2982c65b26d10b0e38482c28fa7121c3e99304a6fb167c342537b8c7a17c29bcc481087a12f29bbc07305814c9e32d9326a6eb075c201537389521f3c25e537188f609ec21283aaa6df153c064536d834242629b5c4a520f54b6636d92d90e954da63e987b88ed71dac2dc53678c162c6a9b2c3ed00ea42aa976c76d25d921263ef884907bd4d8e2d0816aa6c31b8c36f87baa11b03ec846535f8c16172a9aec4930f714d6e2a38574a6b306042e453578b6617ec2f0534b8a9e4d2a774c2bb22b5128e2518ee8a6ab0a1c1c983c4a66f123c07c90990332067c04580a3227e4cda99dc65b09221f3425787b90f8e1f243a0933aa28f16b48a3534d81ea4d329a9c31b02661d8c2598368a6a30a1c1e2534f8e061c5a9a6c0e9004d4d2e09380c8a6930a1c18453478dba13ba9a2c65b0f6d4d0e3e68686a6830a8c1f0533f9096207a99ec70705854cee38281b091b3214c46c48199032222a99cc60b170d4cde07c909906820cec0cf86df053d4cd6254933389061f3c25f5331850e4cb4997c7ad06794cb614383c6a65703e484253298eea1e92993c5a70d114c960398026a62712c498953238c0219da990c18b04914c7e1e6931d88d60cf298dc4a926331f4425f5317894a12fa98ac1b907c54c4e097904ca13f1f44254909ea62303e412b530f902a203a986c4a30862410a985c2af06c54c2636c829aa60f197412b5305894610dc25e530380b6143c37e8085223a13e2980c6d124c94bfe1089156a5fb010c14e52fb85c2499297cc057029a01fa97bc20124c620940434251808e06bc11c82510c91413e038904ea5eb056404352f38dfa0aa2978d26502a644a2977c7ef010d4bb60bb839aa5d70a8408281aaa5d301cc7ef52e7805e054c89492c0a5cb054c04352e38de24b86362871099ef33dc3f552df8dfe1b6438d51f98062081c8fc9186a5bb05bc52c52538b8a494a96dc6e50a4e233a7edc0731fb546a602391a9035e41dc8f152d98d621dea96bc02d0a36480a96ac04905394b4e1cf827c9fdb149c7f652d185c61b3c1d2807f259f2094141528d809a4a327f5c6d11fd54b3636a82fd22294b2e27e8716a353011c8d452c980ea0fb48d952c7809a1b8c1e1829ea58b012c27552c3829a4482960c6c524c94afe372805109e14af6251907aa5771f7c42b84b8a5731bbc288802f256f1b1495252b580564482959c32508e14ac63968324a55f00c404252ad8d621a843bd52ab8d8a1bac9129264a41f00ac02b920ea55305d41de81aca54f149c27752a5916e020a951c6e500a213ba84ec04b21394a862a884daa53f1bac7a5529d8da2136c8828551064e453a94dc6d70a52233a94cc05123214a5e0279052919f012c46752958aa2434a949c6cf24c9464617c9190a3131bdc8c452918b3221443f6528f8652038a946c3030db24a2e1de829ea50b0e8494252898daa1c5a943c6d109b54a163678282a19f1b4486752838dea00ac0aa9120a5031524397527f8722100a93ec5bf232549ee36b852d0e3949e6299871ea4ef1c0c38e527580ea4642939c02b028e49c21dcc6f500ba00ac0aa83b909ed49c602b91b707734474040429987720a62937c5090e2149b62ac8c44a4d70184828924ea10f136c8438710a4d301848b852678ba21892932c03506524412931c03b24c30e7c14144078a72010c1828406a2e302e40a49170a4bf1b8c14f525d872212ac2015251891241d2924c1cb02fd48fe16c834d183d) (ReplayFast.packedGroup 6 0x54c6c693d10e4a360c37a805d0ea213dc43988c8907f013411f823d218a0d1c014823b1d0242fc96b93d1065a0e1441d883f11761fbc8e3807f1b7207cc0fa82011b9e38bc9efc3ed22dd4f466c085051b054b5e11f823d218a020c3f587e90fda424c886883d070a0cb46c08d750d924b5c92984db1b0e363c73593d11b120be4381853322e942fe6c68e4d065a1574608828d055e0bd46328c6d082238da740c23f047a43147404ff183ce0fb46dd82011c613a0602e8d831cba0cb41c2883b1176471c71e4e778052191c3208645130635ec7088153070a20ec41f88bb0fde471c703804f1b6639dc465c23d047607cc10081f51c0a372c1f681e686a3232c1a88dde9b17054c01486470c8219147408d8b01053a060a980290c8e190432289871cef01fc6c5c05d21c9261e1008db3009e381c2828e088abf013c6d943519b16232c1a882cb1b860b8c17282c50e06359a1a8cd8b1aae261c4658df70e4a260c3658281104e22f439b855f107a392c0a9838506a2054c4c186470b0a118c237834114ea08ec5dc85a50b4e37ac63e8c8b0a1e396e33393a6930f362c231846f06821f5c4658df7130619043238645207200a46bd8d4f0d960b8c8828823115e396c4c38d7d00b646224c3c7251af61b2c01482e3220a42e4459882304da004c00a846308da39dc6c4870305fa42bc6bf89871b02131473f869d0eca1aec36a8d8f078e0e846344e7f8dea360a4c3cd7f1af609b4009801508c611b402786d71aea0f1435d839f0eca261c34e86f30f0a364273bc6eb0e2214446c14e5b88c611bc1a08c189b17362c6bc4e25847e08ec7404d8b8c82191c3eb80450af6118c2378341119637dc3928983047e08ec6c58e250d960a0441388bd107a471c39b8e6b1c963a046d04e4b86a605241c24e25808a08fc11d8e070aba317460883530132050c6cd4d8b808a362c4d38e069b170b2c02282e5059a320c2ae8e49127e386a6b4c09d1b8a26160c68af09197232c6fb493f8e060b12465c6410c8e08fc11e90c50af61f5c021846308de0d04392893f130a36046a786c9119635f416287031b063624282805d05e24a7a465c2d7119526161968985134f15746414985865a357c4c28e1b058a1c0c72482f1183126161a782d7180d24fe0268043047e08f4862802905960a3449f832d130a357c6dc8153134e386c1a786f700b60e1441682a8934f0b2c11f823d218a0bd417c8e2f1c920804375899d11c247f4972499d8a2238f24c2c32d0472157436491c718ba2d4c63288bf069e219c26d84df032a36d46a982f90a3a370249fc2cb0e4a010c11f823d218a36046a786c9119635f417c8d890dd63fc2465c34f0dee016c46582a88faf118c2378341047a11a411f87d7217e09c413c90c527aa009c4ce893f065a26146c68d7d06ca0d3c4d8493f8c82191c2bd846f047211a46c58e7f1c96396c6b483651c4a0d3c4d380dd127d35a637a803705960bdc17c8d691cee054c28293dd80ba4f4e04191d7a3fa48f24cec46308de0d044ce50bf88c611bc1a089831339383e323858c933b08f411f899c9307260c9e98d8a93070ca41968e0e927b24f41a9834d1c4d24f632386410c8a36741a790be927708fc11d85a102851f5e231846f0682191c11e84690c8208fc49e893b0fae0d8c9ee93df218a4f542bd89831afa35cc6c08d8300c2475c28185051b120c146a74983865a4f8c4c153df88d2118c2378341127a1f5c1b1893b0c8e08f4320823f27c20cb49ef8983004e13342bd93e39322157470d834d1b414f866be8d731af60d341958982a7bf118c237834112760cb44cc53dd927a08f411f93dd065a26764ce93dea7ab08f411f93d4a7bb0b2c9f047d79276118c2378341127a191c32085810af21f5c16593dd27c335f416682d91af648c46c453dd847a08fc19689911cd6156c8628e1f059a3d723ebc581047a08fc9ee832d132239ac2ad84cd218a387c72a80271eba1bf403486a7050213b441184fd0fad4f762c0823d047e4f746bd832b132239ac26693df9332009a9eec581047a08fc13890c5004e39ac4f853d5853a09c435280269327126c25c4991847a08fc4c88993004d39ae735855b0aae3602735cd850aba39026e1cdc3059a0b8c6ad4dc39c060b5c6ac4dab9b560b9416c8e029b5738341668e229277118c2378341127a08f411f8e251b86009c1388e0f059a39ac7258e5b0dfa362c1388e0f065225b411c893b006a1a9c6d5899109da035427e88f32242029c6b44dab9b1609c470783290c8e19042bc85a10b0223cc0a48daa9cd7118c23783411c4a09c470782cd1b160ca4323864109a64c042bd8823132222bc2ac8e6b1cb61bf403493d49b87118c2378341127a38946c586470c8213342bd8e4b1cb600dc37e80691b86383c19486d1059a264c8828559104639ac45793d5a49e16046d54dc39c4a396c37e84cd1c9600dc352829d05420b2c6e18e77060a35a40a985052241370e1658e251cb601a437e84cd1c96140c3618dc327aa21cc27b53d580d21bf411f823b106622d492082a924de36ac1a38e6b1d0305840a14dc3899a392c72d85030e1a0b2c7128069006e35a41888153077a0efc0418dc31d021fac8499252927b191c11e8641047e09cc01384cd0d4a15ec9ea8d8b1c96396c01b893d1c1e0a7416582f705f2)))) (q (q (ReplayFast.packedGroup 6 0x376a73fc23d047201340d44e2d8db61d9c3d68e851c5a39de39391349cd7398c3d68e5e9b8f08f411c81a89b6f1b746044db38ada13a26c5c291067535a611e823f0d6e456267bc6dd0a4e30262b684ec97b313f42774b5780ba0b9c103808495e308f411f91be934f191c37f8584931f1b4c2998716930b1b5c29692769307209403f483f907e0a02460c2f127ad0d461a88df48faf01640fa807e8de7118c11c846d16a631fc60881950de6319421f83c48de726145a943b981720524071435188c611bc1a087d706a20ee46ab86f3008a379c3208647008a15ec19689a6907737ac2818df28de700a432384630c8211b46a78045008601042bd8d81130635ec3798d890dfe20ec4608e6b131e14e48ba809d060e2bc46bf83c5084e31924c7cd751b02361c2df8c7e91831bfc29b9288907735d46bd8d8108c611b446046f38d920b9444c90b91166360c28186ef0e210ee61dc8d7887b305642c08d8487730d443eb802908c611bc1a0815307720f64379883b116e16046d448b780ba1afc17885110dde4a9241dc05d098e054c1968029017220ec45b8e4900a2013c7068dc104da0b8c1408823104e20a43ea87f70fde037c0c1807e916f054c282875090771afc17885110dde22dc90746f38052054c1968e5905e21bcc3f5882f10760e141a3898f009e36ec2c08da324824be470e81f504021c1c8578dd107da38c24c7c6470c8215ec4d38e3c8de71afc323823d0c82191411f909321720a0487290c51c7a157428e84da87b30f64379855b1ca91bce32386410af2054c196807908c611bc1a086f2930f148c72c483f90521fbc97243d98c8e19042bc83b902a60cb403c87d708c611bc1a083d90de705bc53643d980ba054c2ad8e6b1cd2014417892b91eb90ee61dc83510fae1bcc17186cb24ca209c3fb8153065a00a41ec80e3000a4bc427e86d521fd0f6617186cb0052156c1ec929509fa14a4978805d1ca91e4637f81ee87b3157436a86cb0dfe1c5c17184fd25e2017471e43b986a2054c19687d70052118c23783410c8e08f4320823f07721e44165883f218a013436c828d060615ec37989870aba38bc70d8db90402016c03f87e9115e0f648a68e50930f0b2c37f8c65251213f44c38db51b7236dc02d86c9084e33dc03f498784722d4c0ca8c7e907f00a423186411c06016c3dd82cb02a60cb4231846f0682191c32086d5107e261c2bc8c82930f1bfc0f787171c0e13f436484db10c6020a41fc6ff0aba156c70381ef1eb91e461a891db0de7118c32087ba87730d443eb846308de0d0437983b90f221b6488a47918dfe0b141a382ed0816054c196846308da362c3f691db107a0f1c1c1842318110ee637983510dfe054c19680790fae00a417c83b905da054c6c587ed0b0221447ae8e090ab6142c2cc43b99b360ee405c87910fd61fd4071855d03de381a3c8c05705da00a4041898725f11bce37982f905fa3812379c3510dfe054c19686f30db21c623a8c55d17b11bce7ed80791c0a46bc70a83b924f24b3470587911c250ee6231846f0682191c320857902d23d742ad8a6c86a31f5c009801508c611bc1a0864708d21904236864520720d441b2883f05961bcc17182f105da263c1dc8e111cf21d4471b498f88da19146bd8d891afe1d4636c8703235e2d5a1dcc6410c8e1f5c322903908de11a41a88365107e0b2c37982e305e20bb41dc857b06d200a4009801508c60d040a98751131e157471e498f865a04cc53647518ea2392436491c70aba141445cc8bf10ce136a3a8c6f5098e0cb439287030ea2381471786d90d92471c2ae86bb1172263c3b2869c8ea31c0c236864521a246bc3a886d916af1aec14d87708ea319142fa8e071b9638542ae85db19010ee6009801508da1914028804f1af638347028db30e061b5c8d788cb0d761dc48ba84fd0a5238241dc8f5c8de720fc165846f08d20d441b286410c8e191481c87d70026005423686f30ea2134c73b82e505c2359c6ae87030dae46bc35d877122ea14a42c247518de6353c1a88df70e4a0d1c8dc8d5e8de711bc234835106d204cc3eb80431306190432380450af6118c237834108d20d441b2883f1bee08e432286f31cee360417282e11c9238bc91190d1079e39446e78e450be217645ab8c8101aa29c2379c46f08d20d443eb80431306190432380450af60104392883f06ca0d1c0148463068219143798d7b238e22e446187510dea4392379c2cb08c611b417282e10de615747358d891aea14dc38191751183363c1e685c5074a319a379c6c90e4a08e45a98737117222fc46088c310ce1f8c3a884df050a1ba43798195236636dc1f78dc6907f0d443eb8029107e35a473b832b0d96441441188c31cfe35ac0228e4c9cff0d1c39287510dea35840228e3c9ad3118c2378341068e191c32084d30af635a473f8725217e353c8dcd1c71172230c8dc8d60a17f010c6ef4e7f9ad6010c7084d698d9200a411c832b220a208c4138829118622f44338e7f1b1a35ac2ae804116a630446b484de9cff1c943a891c71cfd3a0685c883a9cef39dc02880451ab139de6af80431c0d20fe237846906a20d941a387d7005220fc4c18e770d9644144118827118620f41c2834702a636343928e7f0ea120fe237846906a20d941a387d708c60d04323823d0c8208fc862857b107e) (ReplayFast.packedGroup 6 0x24ec70742a7950e2a9c136c37114e9014e1a886d311ca191c23784690e961aa402987190e2e0bf41b281ef87461632029c38d06a207bc136805305960c6460a405386a20e3411f823d0da61d2c35986b5004e00a435481ef04da2394237846900a60a9c02683650e2e13f429983a3237232446a587eb0fd2424c8868d93070638b47224d939cbe3a0c8db8dae9a97020c6c9805d1c61324604387eb212632446c083831b1d324664883831c9a38f49398da09923397c74192731b5d0e0e92991a71b7d014e1a88463071a08fc11e86d30e961acc35a8027005207bc136823908da014c1e38383035607cc27e8533192235ec7038e0b1c264b9443191a69923476c2998c911b261fac85c92851c9e4c046c7438d847e08f41a886d30e961acc35a802700521aa40f7826d11ca11bc23487ad070613f4299838d07460d94153869d182a32447f891db1a96364a7f8cd7b1c2238240a98db38dea44826c9c083010e01741038e569a97364c3f590b9223e394a648cc151afe38c47178e0500ba1b449784c1585c60bb4702469d85fa1c621d1c23f047616940a1438d91ca383a1c1c3510da61d2c354871683df1b4c2b6874b0d5207ba136c8e51a9e09b41a8429ba1f2038a136cd5f1ad61b4c237846904da0a9c6ad8365069e0e0c181829b251a35b46a985c519710e0e36982a71ab60d3c6b887ad1aba09c46af8d6d06320e0c026828d1aa617141d18c90870708f411f89b1004d0c66231846d26124f5402683c8854f1c0c70b426d9ad61b4c6ac91971fe215443a5872304da36cc6ac919706520c641538d708633191417e91af259249e46b78d550be235942ec8c14854f35743d68d6d131e1e7c6b2426d9ab21b44194826d098a35ac6a5846f046208e4234823b1ab60d946e1834f0dee4c045d78c071696208c413830901aa0344457869d107a102c1c18319054e0e3424d84792575465e6ac86e90e06356c6e18d61069e01a4980905105513fc67f88db326013fc636880371052219c96584da91cb0d4447291971fe14b06960850f0a0a3912960ce3d0a36395a8ebc02f005635ea8cbc6d301121bfc2ce8716a23f0b8c9804ff181be37ca7efc04d2729239606f88e51be536ce165871891cb1bfc472835108c611bc19d86df047e08f413887190e2e0a2401385810b4a46e448948e581be0d44231846f06761b7c4728d670dfe1b7c6d98d5b1c2f0be438c4db39ac21bfc36f87191b66359416583031aba465c6b787bd1ae136ce37f898e91cb08fc11e90c509fa230487f8d66918313f4460850521fe3962460c4fd21fe392206fc35108de08f4231823f01be23946d988c1218a0cec70b48c187de23026d9c0df1b66358c2848d609b6736cc06f48e581be08f411f88e51fbe43147f8851d0a4639027f8cd630a2a357a7efc8e501be08fc11d8db31a9e35ac6ac8d6306520b949608157104e20f472583851aa20d1c0b781429b67148c622c5111ca9239606f84fd06a2239428e8511133b233471e48e581be13f41a88d610a06357c466c6dd1b6523066af85031ac10fbe28e899c87b31fac03f40df9aae0bc41f783d90056054c06f93d702a600ac11f823d218a0bc411d8e5d1c7a480445a87ef25ca020c0f9805b00b239fc70e8ff11ba1037e6ab8c4507de0f640a9802b047e08f486283510dbe09c417882390e4e230471e84c50d8616046d180b900ae483c3f587e921261fd445787fb09ba136c466811f0aa238741a3874b0e0e0b141938289050e037c01381af1b76061c0ca88e50fb123066ab83ef07b2054c8eb43d9847e08f48628d8111820f646c64f4ba23e376a460c23f047a43146c082f10dd648044588d83221a0fea1ecc0311b060f644604e178dba385a1ecc3d923710fbe6228d5705e20fbc1a88f4b0056054c7ef86ef00ba47140418e0b0fde22d4388923d0d7a381c8eac5271b653d2e1788d7b0d8a360c377805d1e9531166ab82f1244647540158c4527ae3f7a95cc3611c053f7e178870d0c8e190432290e525ce4aac02d805700b2397470e8da31ba23f6c7ef83ed06254a5671e91c51c0d3116015922305e21c34323823d0c8208fc86285770a7e31149eb8e3c988b00ac6228e550dde4f72622c271047a08e411f8bf10ab23f6443489df188a2e1437787f1004e0a34972804d19ae062c6dd51d5a4460bc411e823f1b064754377805d218a360401893d2a44705640a98d84a3b7054c6bc51d7805623028eacd7b1b06471602e92b8a37f020c02e8deaa37305340a98d72a30f191c2c248d380d2234a8acc0b902923d8a71cc06323a9217e17292c087df0d4442f83ef0f363a12716c1f3040639fc6dc4e178ada02221f7c2f106a208f411f87a10f361e548ac90c51c5a385c6c78e391c264b9c955805b00ae3a0c7148daf07de3f7a716c2f11b223854973805d1cc1385e11f823d218a133417887ad1b26385c97392ab00b638b28acce4f0f5a394a42fc3510f363a14178885e9d0b35b43d68d7090bf0d443d08e8510be424c459923d0f361bbc8ac4e639cc21ef473151599cd60d42742c79b23ae1bbc7354ddb80ba13e242fc2f10062217c8c38de31d0a054c972808303e6376c02d82391c5247146da4ddb9bb63a1611c8d751b1e0f040d581f30426021402c8d769bb708e411d815325ca020c0f981fd00ba36ec9b281ab0782)) (q (ReplayFast.packedGroup 6 0x2ec2a880df00a603941a8864708de08f4231823f1a9e15646af90c506760d7a05dc35101be014c0728647047a08fc05d8d4f1ac207046ac90c51abe00dc27f91870b0e35c43d68d6d0d9a136c430910d2276356c121c2f91fb5001627f80370b323f4c43f80050fea038a0e0c0bb1a9e055c6b080df00a6039423784630c8a09e4194833b03820b2c1708dc31aba1c0c16290d1235e35542fa8d6f0bb629c409981688383118c2378279067602ec6a7832906a2037c02980e50da608f411c823f0382354c8c391e922120e3c266804f004e25b40d481af046310fc18441c180a6191c2c2846308de09e419d8d4f06520d4406f805301ca1b4c11e823f0dfe47a488484cd0e2e14b42718d65004e26542e08e8483071b4c87f40bb86a2037c02980e50da602ec27e850b030643fc72e41838c8e1d3205dc053244608f411f80bb1b0601740c182e31af643141fd8f651b01060e02e823d047e060c6bd90c507f6360404187eb212646d426d418380ba00bc94880828177037c02980e506a2191c23784630c8200ac05d827905c6324419d81830aee38f48f492831c99060e029818301760b8c231846f04f20cec91182311322013c37981c11b7508c6266846308de09e419d8053244608f411f8231004e05bc479423188c611bc13c833b05c600ac02992230472013c2718b5118f607046dd818d032a021c412827c83830b8c015805d017902ee0c1802b00a6488c06f80e506a2191c237823d08c61904322823f01760cec872805d03820b2c1768dc3182a090c13990d1235e21d46e585f51c2a1fc42ed8081132e320446580270abe44220e0c05d0056488c3699283010638443f491e9221a136205dc1830056014c911835101be0394323823d0c8208fc8628577038238f405d82cb05f2387402d80830fd6424c26d86cd1cd502ee11f823d04e208e405d8c11168e25dc013804d052236ec6158195189902ee11f823d218a38f46a6802b04620b5c1768e1d1c621c0c16291b321a24a341a383d11ba202ec6dd41c180a600ac91180df01ca0d4402e81c110ea1fc404182cb070f191c55b858483830174029823f047a4314015922301be03941a881c105da020c3f59093070e0be434943878c8e014c320857714b205a4323913b09ee1a342c284db1fb6386a0e0c05d047e08f4862802b03820e1c2dd85c30d2744ec27b92551c35170e36983a28b774a340e0805d047e08f486288690fe2020c04082d70b8643448d785bb1b9e227c72845c383e608f411d8db503ea080c6e68e21239607a471585d10df2376a2ddc05d1ec90e8e3818718870f017411f823d218a00ac717838710fe16621c3d0931fcd070617c8303227638620c1c05306a2037c072832903061fa488681c1070e090e32386410c8a4394702805d07460bf486891af1b96227c70a41c183061fa488688af0fd60ca4193802b00a60d4406f80e50da60bb40e0824325060e1c70891e909b344241c783a3a276380a1c7c4cd0dfe08f411f8273004e138c38b4387864e191c11e8641047e43142bb835fa3d21612121d09306520c9c323823d0472190411f8e09218a15dc71e91e9098a136c72e86930d9a462472f8e1d1fbe0be46dd8b47019e090a0e0c2ed00a6488c06f80e50c8e08f4320823f00ba016c70e8e09218a0be42bb92dc83070ca419380532446037c072818300ba016c02c8e1d1c12374417c93d521a201347188dbb05da08040434183865200ac029922301be0394041808105ae0bb40c18e1d1c1238c4868928d1ba207d46dd418385da0b5c19480532446037c0728351047a08fc263859910fa443427b86f5030643147018e111aa238120c1c329064e037c02980e506a2191c320857723d239340c18e111c6e4a346e24183805608e45c880cf031a060c26c886113ca1f52072c647047a08e4320823f047636246b38e691cb200ac911850b098e01740e080e50652383413890c50aee14fc7248b8513ba277c0678027009a370412187eb0106020416b82ed03e607d471183a31c69090e84987d9030e1362072cd891ace39a472c922303820174285802b0c8e08f411c8641047e03947068271218a15dc29f8e49170a31e44ef8027009a0a446e08cd703160654040886309b1039602e850b005603920e0c05d0a1600ac11e823f0ab239248628e0d01cb0b8c05ed1b525e102ee02c817103ea02043f587e90fda424c3fa8805107a136c26c80e301ca07140e083870d221a4c2e185bb032a02f405d82430cd2126c1c7835e9923145c648911e9aa30bf455b4d4b810644c48c44c91a116433a472c2ed1c690e8e9ef8dd680a7037c0298df28633149c274405391ca0d44237823d08c611a411f86d300a60cec13883191a9e35ac6488d610e320a2417c80271ab60d941a792cb22b226941d18d50992335ac11f823d218a11bc23487030e022bc46ad8365051201341a792791aa635bc6b08d5f0c8a35942f685bf0baa32d249dcd7d1c4e38748ac8d9c8633118c237805306760d44369831909fa1c7c144869d95e21c5a1fdc02b0062360218cc23f047a118c2378053067643141a886d311ca379c6f58d79006201740a9831910ea1fc404182d705da37846f1838d8e061a7218ccdf71bd61bd41fd405391ca0d44029859d0da611bc2348319269e0d921c1cde70a0a37aa18cc8e500a6) (q (ReplayFast.packedGroup 6 0x217c35ace8107091ace8fe88e08b770bb470c45558a164a0a1a8c34f23e64622144c5551081039628788dc817b07f42eb93028113014c6bc814902a636640358d5680a70d44029809b0382039404484fd0a6e02f414482f71af2379c6f98deb1bc2052436188d31b3216046fb42898136014c044853506a2070407280a9014213f41658dc71af2379c6f88ddf1b6200dc90240bd86a2014c04d81c101ca022405380a108de08f4231823f017a009c138833b0b7623ca05ec09b00a6022429a83510382039405480a709fa0b2c2378463047223a44758d791bd637c405e833b0d66037447a40bd85960bdc1808de111be378a044c35100a6026c0e080e508c611bc05e833b05122bc414582711ad202243a186bb060a1f544f140bd86a2014c04d81c101ca08f4234823f017a09c436f804305ee0c1415080270d6a41143ea89c306fe263235ac1c1047a08fc35a87d511fd1ad6237846902c236641b187d51bc20d3465640bd86a2014c04d81c11bce014c04d83510382039416580891af21ad42a8846f08d200dc6ef83292602209c3fb83b901791ad62a886b39bbe379c121c03d0da2241498040bd9b3238942c0836505fe20ea04cc4bb054d022604d835108c611bc02980bd00860cec04c80890382039416584691af237dc121836505fe1f5435942438086377c1948e251b3205241a982428d6737cc6bc8ddf255637da04cc3510db6118c02980bd0136070407280990c8216bc3e687b681bf1acc06f85030a32395a359ce3d1c92143472240df8e26396205ec23d047e02f435286a7004d02f61a8805301360704072846f047a118c11f86b5004e1acc06f83050179037e11f823d0d6a009c35983510e9635e411f823d0d6a009c1a880530136070407282cb0c8e11bc2318469064e0cec17b882d0f1e38f470d86ef00d2037c0e08e1b0b0245c46d0482d9c46396437e8069105a16048b88da8905b191c237846901bd1e3e23784690f1e0d94712893d134a140c70e8da31cba49044168e4a8f1f16044f185031c3a368c37892688d6b0d44237846304e21ad405e41c18dba01142958c0881cb039404d805308de118c23481c104e209cc19d8dab12da1e3c19488cb1c4a16041b248cb84e635f423493c71ae60d344b8478f847224dc1388d7b01ba034c4ba85a111d90706465846308de014c3c780430676010401481c101ca026c85f8d791bce36c4194885f1052219c8c08df10a6a20ec60748cb80a61e3c02181c105ca377a3c7c1c100a608f411f802713020bbc17282d90f1e02ac35288ca8f1f070411f823d004e260417786a50136014c1a8846f08c6246c29a878f0676378c2608df10f3637e248dc2d905ca0bbc05888cb95e2377c6f08de3053e10d48d947d59076379a3c7c6b30d4a16ac3a547138a0239ca0e0cdf301cb026c02983510c8e11bc23486d30a6e1c6c37f870301bf0d94712858c8137014c1a880e5230e1f5404d8e6905fe2ada04dc05301ca09cc0e087d51c8236148c3823d047e232c7ed8da50292026c02180271caa140c06f82ef1c6646bc2608e710f1e39ba06fc239127223bc4b980a5123625ec0c68e7f1b79026e3ea8d8501ca461c4658fdb1b4a052402982730382390432386410aee11bc231823906761c4c7ae82e501be304404d8c0f09aa304a465c05301ca09cc0e087d51c821b0c6c282cb05f60bdc7198f5d25f642e44598e550a061bbc91e47d580a6039413981c11af21f5416582ff05ee232c7248e0d1cb2156401b83290da2441427f8905a116136a465c6470c82191443f88cb17e23f6443486ef0fc6217c87248cb9c7a381c37788c190be1b14912487f8a12145471e47d581ca461c7ed8f468e9b010c9ea47139b0a0ca47ae40058ab20012379cddf05c2378a2ddc5bb1af11a4e32386410c8a360c19490e48abf36a41a68e22871f380c1a68d9a8487298c04c8c06838308f411f84cd008a009a072cdeb0382118c23780e5067637bc02983510c8e19041219187071e157c2bb86930a1213fc72446939b56055c11c869301361bcc04c926d1bcd1bce5548a3101ba29aa04dc0a10136289c52c80dd149d1a4e6d58157047a08fc34980268abf36ac0ab823d047e0114013855f0d271a4c6ef832901be029c4794693931616ee1948dde8abf13f49a3438f86a2118c23780e50676014c36989a723d244bc88442438c8e35f46bd82cd048644241c78d890a62060c2c2438f859a14241afced325c5090e11e823f0486360436e8045004e1ad43a5424389fe1bf47f28d8d23d21c4c6c441c18d66118c23780e506760d4435286470c8213342bb874a81cb37bc11f823d218a191c320857700a637ac6bc823f047a09c40218027218a379c0ab855909fe24144ef80a712ee378416c82d51be6378c29c928d1be236c42df89e881bf08f411f896d12de009a05ec33b0e9502ee4c192d280a7014c05d8d631caa01741c792231b0a037c07286470b0a161c0e084d91c3e3f6c12182cb017a3d720e0c05301be03941a884fd030502ee1a880df00a60394369864708de08f4231823f017615440e09223071e16142c391e906764314460824306be156471e8e1b09b30b5c8d6435f9b0635f437e835e871f08f411f91d7218a0fea1afc05d224213dc16b82e305da21d46be8d7b1afe1fc494690d1010235d40fa8d768383) (ReplayFast.packedGroup 6 0x38746e886c325ee4f7c71846fb83d24a5485c909303d237d436184dd107236ec70492530506397c1ce818f0db6021c3bd87ef0ece22d473086ed24791a663f188988d270194349814503d237d411c81590d32017437786fb1cda15c4416810d005201241938e111132443c27b46fb8dde07a46fa82390df61e3c8a0810d0052012c02483271c0e1b149ec46fb8dde01740f4915524011a660f48df50472397472a8571105a23cc0868029009238f41938e09240242f444c469380ca07a411e823904761a6413986931072397437586fb240222d43f78083010e015402c81f31ba2079c1f68e31040246646dd46fb83d237d411e823f1c7a133402580270df6015495b483983d24f5a3c7c5710ae63902349c27303d237d411e823f000200a40018031005e00b441c86fb1ec61e3c0398027099a4a546dc8339272a1a4c72746fb8c8e08e43208645047e439437d8e3c907308e411f8e4d0df638423c7c239047e36846cd86fb8ae60ce408746998d3237dc378805b03d20d3c905469980ca01e40f48df51c3a389c02e91c51c061b7c1c3833900920c4415083bf1c521a4e360929e80cb07a46fa80530112003402a869300e601c4032890510721a646be8e1d1b9a389c01586ef2506020c70f87e90fde443445a8fd50f1e33dc710469983d2014c349807300ca37d4482883900e2015404486f110d60fec015802d1b0635dc34c8d8d1aea234c7df86c11afe1bec6c7486b80a6015404481e901061fa44578fe9069e07a437880892242397241cc05300aa02246c48e231cf200ac6a540658d261604029869300e6022443580651cb23624711802b09b10196435805300aa003404481e900ca20cc3f78083010e00ac01681f31b8e35d2032c1e90d2621ac6fa872700a601c4039801b003a0224231864100ca1bbc890802b0d321c1441c406583d21a4c029807100e638746e880651cc521ae46e8c451cd11a666c48d771afa364428888a88d27014c02a801d011207a46fa86930dbe1a6472c8da31b0602e4435920f0fd222bc3fd92411c3a047c1a98e5d0e4e1c1c89a8727003600744b9c4630c82227e41c846d88d211b432287710f5a1f1a435c5231caa13f428e85c31c791a660298055011207a444f85110dde4ad4377851103d235cc435869891ff1b0c26d489f80a60154006808903d237d46c48da9005623fc04187e9115e227c6eb80751c46231e37e88c6913f37d46d48d8900a6003447f91591cf21c9c044805503d200ac04187e9221a006c00e807908c619040d9889f00ee39f438388398f7a06c2349c05300aa02240f48df523ae241404187eb217220e472c86931132382241cc839011207a48eb8df5120a4f5c0298079061a0ae403a808900aa07a48eb8df5120a020c3f4910d0fd642e400d8e0d1b1236a46eb930125e2456444f8e490d9e39e473e8b1d1cf52416029800d120a144447fc8ff0a1639a2482c4fd1cb2148c28e899d1ca923fe288850f0a0a39cc67b8e4891cb366c8db8e10907307a4044807902ca29823fec78b0be91e3e7118e272402386a34cd20f1af1170e2b690ba8b77387c1a68da483d337d416581e912e623fc1c380530f1e01cc4b986470b1a1c9c0f482cb08da19143c787070b764b2417882e31cb236a46eb8e0d098e01740a686df070e014c6c4801d001a00ac05c9135053e0a741de83bf064e37043b881f502e248641a3811f0ffa1ffc3fa87d910de1fb41dc869911d602042a88e4909fa42ea2ddc2f111c907a60f482cb0da620e20f4c1e90596170c1c38ab700a6191c038858c83d307a416585c3070e355c02985bb1aee0b5c6e68ab70e0601cc6ec89811ba2365c6ea850f22b116ee165864713061bfc2dd92790b0916ee4c1846d08d21c0c20485c305961b4c1c38053001a0a7c0f48d570b760efc9469231130e10f483892bf05ae24124c3c227088d16ee16b85ba93070b2c52d49818596191c55b898f0b090e1e02483868b8707a46e182cb0b851d564628754801300240e24977809e371a4b9c1e91aad23fe6ef82eb1be51d3636e84e88de7084405543878dbe0ce414e41e9870e378403781e90596014c3a686f2870f07a416a8de283d30b2c0f4822312ee0e1c8d785c321f920b62b89140870f20b44bb88ff12f60b2c1c3897292f70574029497392e602ba1c3c2cb0a6e0e1a47fc2cb11fd25de165806b00de23fe416864712f507a6165864711fe07a4035806f00da373416c898083d323fc165823d0476014c01f80b115e21d344c18dc903d2079c1f8897693070b2c6d592c91b960b946eb474d86721d324c0cdd712f72adc2c649778c8a14e42f648ff91fe25d60068973807e014a4b8cde105a637ca47fc8ff127223fc16580ab0137026c4b7c15d1e8d24e632391009237191c880805291ff23fc0b18053011e01bc165871f105923fe0e081b30596191405980ab0a6a14dc03785ef1b8e241416c8e491b82396447f8e72920b19140d985ef1c42387470d8db511ff175c2df81f9164d23d60b881f522f90c66370831891e7012c2b7914091db11bc2318239047e04240868049067923ae28284f691d3058c01f80ae91c31b4401e88dfa252441237bc2f303f6021a1aac3550dee438246ec50b130d232e35f82df0e2120ee82584b88c0b18140db8dd4905b37cc16c8de08f1f0b5c1788e228e27))))) (q (q (q (ReplayFast.packedGroup 6 0x191403685ef1bea08ec2af891b1272295c0488aac927337341a68d969237037c0e085bb0a12147c72b46058c8a01b42f7823b14fa29445418a3d0122181450948ff90fe014c6fa838383060e0a46ec23f0472041c19391410aa207a434e893c90ff37d44ba893a8df745046fa823f0472041c193855112e602640f480df11fe3834724869d8da22372154c6d1007a0aa204dc0ad015e088c185409980ca355c34e809b1bea25d404c86fb00a646ec48d887f00a607a46fa86470b0e04cc4b988fe923708ec323823f0b0e25ec0a1487f90fe39542818e408df724e404cc9750d3a026c04c8df508de11a40e0878f0ece014c037806b06c61bec0358d988df701bc3ea8de1247e0d340468a7c8d3b02646f9409b813207a432384fd0d3a14bc29a89750136396448d86fb1c46161c4b7c64712f6262c2c246fb923608fc11d8069247636a44bd86fb0285246e037806b1c4648ec6d4409b92de026c48d4973847208fc4b9409b811e026a48dcdf5047208fc48d89738672041a4b7c91b09fa07a4323896f220223fa49ece3d1c3648ec6d048ff847208fc0848551020e0c9c323823d0c82191411d88ff004e24f436188dd21ca3d74377926f1162244c41691511a664ae42c2493d8c8e08ec71e8e070dde1b1438889131162227c69991511c360d842c248ff847609cc7a39151068e23cc36288dd11cb38f44728e1a91e7191c320864521ca380c472c0691305237601e88dc8553494c1d2921c8133019404c85391aad02666fa86d3269e37d40c181e908de11a41b282a90d3a01ac49e88e5013223cc046871e91e70224237846314c62944182833a813302242318469064e1c7c0468307013123966fa82a9001a1a743c79186913f39040a88da0905b3d740a88d9a8f1f058c416469d80ca355a1fdc03d0da24412154c1e900ca37d402991bb07f600fc47f82a887f737d4369869c8707191c035858c855335846b18d6b1abe356c27f8fe480cb37d403283fb09fa060c8c38df505520fec032889f07051d9e0a2882d01110fee6f582a900ca08f411c88e5005600b43b383fb23ae35d48d0928d1b0e35fc0d783c30f3e363a3b3cdf500ca0aa4472802f00621b4c3c787671c0d1e3e6fa82a911ca00c411c823f06721e3c08748e580ba0aa403281e91bea08e411f88f312e6263c44f8571105a057c0878145064e0ce404187e9221a23944708da1236e39324c7c973230d263617c8386931708fc11d836100e6050a4b9c2a911e637d449d805d03d2051404187eb2172424c11c823f22421a3437c8973021e15442b984db1ca21ef472949739bea07a41938339220a377a49dc239047e04243a48106920b007489e48f39bea01943698053003a006c47987270dfe1aec393897291e701740f4808901061fa488688af1bea019436988f3120a1c0c890868d0dea36349788e1711c9241649d893d25e523ce02e808901061fa4457805300e637dc8c48de091bb136c8459104913f14a46db46fb868e260a154c00d00a60124023804b005201940f48df508de11a41548703113e23744798369058a0bf4482805d13161bec100898d010a26043f4910d11c926367268da1029a49c237dc00d00a6011c0148dc50df636ca4c5ce371b3e261e37a92c293031a4c10091791051241671e8dbb1c12368c71886d1029a4bda479c239001a014c0258047113e37d403282a911ba23cc48286470b0a15c40868327009200a40f48df11b62377c93e8de6920b191c0af858491e737d403282a9113e191c2c28703131d2376381800d00a6012c960898f11e5227e6fa806505521c0c44f42a9855237d403281e9130e0034029804b1c36387428280291c4e237437a92c31b390aa60068053009601940f48df50546016c48292c1130e237449e89810fd222bc8c482a90dfa39724c0c00d00a6011c0148083010a053437d82031b4d24161518df500ca07a44828981130f1bfc44f49838dfa467a4c0c2a30052003446e89811b463f946d6498180b6053404187e9115e44348c4913b1cb923fe006864711fd241600680530096191c47988ff931e1bfc46e858c91e723cc28285171ca923ce71e850b1c812376237846906ca014c11f823b230e057c0a1489f8026005436984630c821c9c44f86ba8d271b4493143ef87de28540c68a2c87df06540c78a0a80cb37d4032869309fa46ec1f78df2915309c402480268d271a4c6f9486ba1264a8408748398dba012c3b347e3829a020a37dc14d1b291a660c782828d2701946fa86930d3200a4018802f0df61e3e2b98de68df708e411f810f06723bdc703469983d237d411c823f0df61f8c41c8145021220b4083878f064e0ce443486991eb920e63f186fb107221aa3c7c55111fe1e3a435c1e91bea08e411f8e550ae220b40af810f1b460c9c19c80571c12020c41288988fc71bec0f481590fc61fac8df47e382b207a46fa864704721904322823f212642e43f18de721f6154408783270672226441c90e48fc7452c6fa47678ae613c237dcdf503d2003402580490fc61bec2a880f70ece424c47f8e3d0f1e381c0ac91c48fc7012400681e9064e03d43b390b91132377a3b3c76710da48346f54767847e08ec02e805b00ae38746d1836102851bee0248047009607a411c823b021a051437d87eb0106021c02e805b00b207cc71e8dbb1c12) (ReplayFast.packedGroup 6 0x119c3e5472f8a9a1d5c3974e21822212d482685811f61387e24693309c1f24040d84a059c1e281270ed1fb0a921c241b24a05940a35fa70dc28d07893866259875f06ca1c246bc4a059b72428418d84891aea35ec4d293310e821d1c1ca8a049c2f1df48fd4e158caa364a709c4790abd38463be8d789c1f10fc6ba4e0d80d601c41134e0b83aa17ca4bac46508d625d2704c63d0c8615ea6d3c2771b4d381e0e889829c0b06cc2014dab8ec636aa701c31f08e137e60e6922c9bef01ac0574df5827a41326d1c1051b453786133813d827a45726ecc4a104c5375e09f92069bab08f41c9905c826b04ec09a4dd38522068c1e54dd1834a4eaa6e7c30b00de0c4a6e6c119094235b26e5cb0b1f11371e8a8800d229d37160ce81a5004d2c2e2168417161537063b987a49b7f126c216883b11f12ba6215842d15d136f6393833c9b772344039904c9b730de465e4db78372082a6dac46b08c211bc3a94add965a06fc56e4d0788d611841e34135826a009a5efcb0b1a0e06dc5ef4daf872a1dc26d6c3c70792013414e4a05940a282435d4dab896605048524da98a9a1cba6d3c393004d3696244905d20ee0e5435d4da38cc209626b9c7891ae5152e32185848a930d946cf8368864b15242a583248ea741dc3a984709b43126c24b8bde9b3f01cc8d94d9d84ae0954023914e982f0e041bf8c169b3731041bb8ca69b330a1c1864d97896642926cac39508e1364e5ca855f1a713646351869f0f1935766ae83cc9b1f11c483b831f0d75363626785849afb12246be4d89907643a23a7c8c30e9d361e00f81ec984b0e041bc8c249b0b19847d8857104ad360e03782c09b0303141924d7f86fe322a6bec33d075a11c26bdc48906f235d465e82871aa535e625a87ca9aef1d7c35d4d758702315a6b9c7850d7535c618f92809adf217425c4d6d8cd2098a6b5c59d224935a624781050681359e3ac92809acb12b42384d63837e358633482609abf1224143845f0799357623583429ab70e241e44d59891609526aac2870625354e18d833c9aa30b8c9784d4f808e4baa6a6c973266d352e01c92d09387269c4e143838a060e0a465c6f111952d5e2878b5699af19349af4c9185ca4b9a19ac03d06693206284929e98f31bbc9374c4d85f249d2622c5151fb130ae28a8f4c9847003c8b2498b8dc2262a4bdc54712f523ce33288f2812b1b3c04a426d86f209b2475c05d11d530562579374982702449c84c118cd24f3a3ebc02d0fad1d460a48750981f11f49904c0989124cb25f8c03925a52ea617591c4970b00d48674b51807a464a50fc03b240508de0bd8a1e80c301849274173846e05ca4cec47f133920b632c882c968f00f49434b2780d24bca58ec48726e52bc628d91a6956f00ec9294aad80da4bfa554c48f26212a0e32d93428533012414c4a7185b24902535c6f506a647da44ac2391129060e370818294bb01448c14a59890e4c124f2c6632735277e298923693bb08e424987bb0e8a1cfc32485b50d75270e08888e520aa1c143c649a7894e4ed24d2c4b30ebe0acc841499d8cae4f324cbc657097220dc9e649958ca211f430c8673211e4f124c8c2572786042a4c7c2af22b5262e27486612759157e32b855e930712c40a0826492f7492c2bb49758726227a4b9c0f926d925be4508672927b06d481d493b8cca1944339493983c6490a48dd0dd04c123fe233845d067923e633481b704c123de098904c91e717e483148ef89564c2a472c4b50f8d23760e784ad07fd117e235845f11530a1c19e489f86ca0da405f932490ff122498e83c6905b151c2cf85788f1f01cc8a44767809e4d1a37dc66104ad18163a490d88b771f9c131455f81aa092a1c7c60b1a190e0e01886c30dde0e0c04287eb0fd2424c88684dd0bf6376a1c1c6ef00621b0c30986071e9213721aac6df066e0a720f4d0b91fd5060e02784f0824301b40ba821103d9026611e823f115102561d2828281131b748ea40658b3a459a02ac0651aae022402a806b12f5015604c8df5012a13f42af805509a60e0c06f40559bea026432380551c8a07042c340559bea026404480950abe01bc046806d028a01540e0812080ab191404c85ef08d211bc1b184fd03d237d41c791bb00aa39542dd8dd30bae308a02ac05509fa07a46fa85070a3e368c6c18e1d1cb202e40c183551cb9157e27e897500a61e3c8dd838f871e395c72a85131c790e3e1c78e450a0e39021c7c50109fe399a090cde71be214046f54095811225d404c81e91bea191c04a80530f1e161a04ac46f08d2191411d808f00de01b4046808b06c617bc60f8ba9127102264ba81e91bea08f411c823f0abe13f404480530f1e450408389730aa215cc193812104e6009c37d896f05fe0254477412192ea08fc11c808900a6041c1938df5228215cc2a889730abe13f40f4823b024245441a388f30d3a2392090c08900a625d46fa89730abe13f48a08573047e08e408383270aa21e3c0f4846f047a11a41b1809502420e3c47b88f9004d04862af84fd1bea25d40448053228215cc46e4095913e1a7441640898abe13f44ba809903d237d4322806f012a024c035806d0bde18140448767228225cc2b988dd02411816234846f06c608ec5288a0f147229740db89388abf07a404c887f00a60224234806f08de01ac1b1860511fe)) (q (ReplayFast.packedGroup 6 0xe2c2078e409beb4e0c9e181ac912b08e483b8661112a151c8358df48c0b124430252238716125c8aa93c907c1431685090c4a43b124423852198b024492907c6e10ef543164e790c4908b11f4422915ca41703c41a152078042006c0a15205895e47cc3ab87caa4071dfc2fd87a4a3fb1d043a38d72a33f12a48cf49cf89524ccc4e751f7881e0f8a6dbc6071b6d47ce35d8d730eba1f2a3b7c76f0b6e0e6a8edc40d22a946068ed918119a5476e211841119e510061cc8400a3af0abc2559082930706cc4c151d58b5e161a8e5ce27068547160c78b94a37f108441b8c0ea36b09c4139830aa35f16041324845832a21128d6c1ab031a3c4a8d3c03f021141f6253907ca33f120c25f5109831a338a4e7c9cf221146663c591faa32f06dc10550598a1e1bf482c51938846109c58b49cf8f9e42844e74739895e1ce28b2c77322c9461e2d985c8a307334c2168b02a303105c66348ef91de11ac4c74f4d9e9a205a8bec4230971433e1cb898e86b70d6c86751798efa4d028b8c39708e1459613c83a6a2bb11f432a81950491456e40a885722ab125c25c4d63893e358a8a5c815049145060df866907c64cfc1304845908a0ea289ec341067a012492f4dcf8092011c1e243af9b9e0ebc8844dcf9b9e44d63e790a0a26300340d44dad891a36b43dd512f879201341e34ead802e00340854e578cbe151c6b584ef21112c2e585912e9653122c5944d2fa1ca010c1e24b2983423ab49b64b1f963e186c3098d2e963f2ca43078b1e96172c2c72b50438966410a897cb0b19e544a60a087631cf1447e36c86d5079544266bf8d26980306e40da8c008d631ac4354878c91b7213446d51018e121e3287dc32126dd43e613a827306c943961e28e71053935de3ad8d76a1c305044c187618ec2437603a83628ec31d841b450d98a9e2642867c0c52561422e3098d429fd3198c11c935d1fd21c9c0884dd18cc2122c6e85063962e181c6914ff18efe4c527f5c5b70c91386e24581a51c3537d64808df49fbb207c7a6c81104153bde9dc86269d5b39c496a83c49d57151c2b885849d4707ac3138f389ce30f1437183c89acb0e446b24e5f841639160c093829b5b0f1c36f8dac9b9f0ebc4e7c9cf1979372e0f18ef683cf01c40f3442f885e01ec1074da58096457a6bdc3911c892ba632a8ae89647155c5a34ae9831a184c2e74a05885e08324e9c39118291f6e3ed8084939f0dcc6454975894e41ea2cdceab1d460ba475643b19cbe3d3474943af876208e4867859b096641741d793828b3712248678ae90762198c2cd87bb0e821d1c6048a090726119413b831b1c961224143833b0472273c4ba86ff1b49273e0768dcf004d166e1d88b2309122ba414390cf1aa61eb43a083b10472417c3bc87770b36273c5028dca939f274c4e789a50d75357e37f8e7096470f049c143b1973a433c6af873115d2015482f848906360a1c19d8feb076241c47f88b23102e20446bd840b1662351c6858fdd0c26082c0da826b180935ee1438c0907960e4c02381a89abf051457483b120e20a1c2448d5f20c638b21d8cb9d219e35ec398805520be1eb43a4859b1fe2349c5858f890762417424a908aa19f166c862cdb91a4d42fe2b186390b9542f62f58d789af735ec7f5508b88f22c8c41bc8370971418e02391449fa716bc7d84f018efe3ba62d9891b8cd2246a742c7571fa53856987820e9aeb19546ba4b2388f238545914c25a2a200348a14ae9984a3fc4574859b1d0a1cc402a8f009d0b309418d8ff115d2166c74284ab088d39fe331938307821eea6c9c1cd04cd2c8e23c8d930492157c0c68b229cd7195423c8d75831a0922574c59b028a30947748ff11cfe35d482f8de31aae0bb45748c409aeb05146128ee91fe239fc2cd8d7518822c5c7358cf29cff0c6c73f806b00de0d8a7f8ca051fd51d863b091b306c53fae2cd8d269dd312cc61241d383a63ba2612c59b18490ed623583b506793fa647281110e0a383a6cdcae9188210bc58b4c25984a366a742c4891afa0cf432083bf0f75166e3e784890b350eb624483ad1d093f9e0c693969c9712241488e4a9fbb2e740c68d469fb31f243e387571ae53f4e3ae93ba9f7f12243bc87470f693dce06a82469ecb03b40644f6385da3d3617882d71fed3d266d486ba9cff122473f8f488a931d8c8fd87090a913af62818ebc9e93362c0554ef787220ffa748c4331b753a1619984709d0709a4038904c9d0312240d280ff213139fe01f80aa9cfb04f41324e7b8c7e163273cc5470b1939ce03681e69ce31c043e54e6fa1e245441a04e6d807e02b2735c07b08323a4a734c00f0285399e29b871e9cc745bc03680aa9cc3398417382db1ea9398674882cf1d1d397e72f82dd05b63a7272fcf7305e63a4272ec31f1b5139660c0822a9c5309a4714904c8e7b1cf403681ec9caf107458b44bd895212f272ac07121e1394e149887e9ca301bc8d94e4f80de3f72715c4b31c553936258905c9c9703fc19d4e498bfa418a722c1e3080539060da83e29c7b06cc1344e3780ea4e8271ac661224938ce91085ee9c630b0c16080750be538be24b8415097136ee25a8dba8e7b0e4c0ba83c48e731e2c3e5468f8e7a1a3c39c4e2d850e0cfa715c75f0eb23692714c1c70279389e2a3857b1ad64a8a712c3231b51152e2a585ee9c47) (q (ReplayFast.packedGroup 6 0x22ec3995391a3ca0212954c04d25514dd6439920c99833304675841119954dce015815501054d962ae84daa55f1474957535f8dfa0b34030905107f54d0e03782fb015d4d061959104a67f01bc02182f7015d4ce637f870706194cde03385db09f54cce27f85570d9213dc00084da9e9b06347a68d74a663105c8aa428580721b3c142482586560b8c41251dd80da01048ee483180c20ee43fb8830a20f441c03f532d80d602b28ffc02b05ae47fa992c05b05ae020a89cc6fd22714c8618283869173157401b88b9238d34ae01e8284956334ac5588591156934ae2cb85951a5544c600c91309897312c575807d14c14c7e24387b4a63b186433b5319836a127c7545315890e4c62988c5a30d094c3e25c90e70ced4c2e3ae8584a5031cfc940517d88ea45f2984c7cf21d54c1633286010ce543ee039893e9ee7195c7b9438380ba0e0a5abc02f16ad308e11c8c22a19f10e48674d678646359a04ac03901290f7624183dc871b1b541c64e2588fa4f1209cc13921f51d6e3ad8e2488c711bc02a873108c60d024eec66313b94a7601e929c913f43e444f4c37836630da091c0710245076603881d8a167131485952fd88f24bf2980c53f0c59394e36a8e52a5ff11fc12552fd906e092a924c19b2491455e08c926e9e93126c47c4eed80ea455a46ac49b11a9376608c8dd89d93005c00681069d7f3c0c33a4e8b8cce204c40a90491146098c0a886749d0f09dc75f4a559d0e3a2c0a98ece941f29542168a0e9d7f11ac1ca8f48987730ec74581591dd92ece5d984ea9d6f403c75b8ebf1d914bee23f8248a5ef12343dd52f3a39a1632978c01f0022042a975c55d1db94b9e0bc81a8a4eb09c493a52e38cc61eea783c0731e0d359611d8d64932f11fc4cb52dd9b8a0952810c4890522374c1da83c4a03311e4125500fa01e40642829020a4eb09d419e4ebf8a063afa807c5110a3a403a939c64f0c9a345260fc64f0c9a32ba54fd27324ea0e0460f4a45948a298c54f52d7836617ca96ac73100a949262db924896974b545a7837916954b561bf837316b9251e30a89469e0f4ddc783927ea5a7193c3268ab29b3b198c6ce4a4f949e2a8273fc48d1cfd34769698b130c063472969c60d0bf22c52429c85310b52e2e328864f0c9a2e2a5d9c05117652fee300860b17f50ed624483b493d3193c32689e8a5a312349dd87baa59b19443268a348aeb197c2ba42c9859217b2965c1b31d511ade25a86b704d14b2623283cca5874b0c51d52b584e24ad2961ca25133a291a3c6c0d51669097e33387e704bd1ade25a8d79276a41543c686b681ef03dc01343ff872212bc1ff52c18942307295dc2d71fc94ae636f92fca4930e4c9244c3b829a054474c4c1f94760dec9394143801e00340a14a7d983e29f41c08377193d29f654f837514f9307e52b8c1f06f230ea3c6c6b90d5e1e326c7c4891b1d3d5e44285c69cc3398474982e31ead30ae7d28f711f663bbc6158f8ea56f185499c52b584e60c22936c81513393fde2508ca09fc7122498f4fd7a4da10ac20b8ba4880312bc3c284009d0f05340a48e869f9f3bac7bd814b1db13ac67588fcf1dba051c74c4fcf8296053c7434f0390360982758ceed1d9e05547454ea98cce4e941304ea587223c0a2cdcc6b152a4ec45b942dd9d520b7475282d305d6166a16ecea905e60b742cd4ea59d4a0b7c7e74ea99d523ac416782e70b353ac67fb82d11d613aa67f18fd705b63aa2837c1a3033604f25d9c4890096013c6ae4baf975e2eca7dcd06f1f714ac69588edd02a63a62958c15702b23a1a955c6010c163472929c19b0346375a536c1d12485293e53f837114d90dbe527836e980f182c30a8aaa97672ecc5df837314850dbe603925306de3032603cc5b183a0df453d4a4f980e293a6e0c40b1b814a8630c860b15b508c61438230a53f128494ac49f192d4a4694a929106f20e045d05295947a290c1ba8a38a5232efc1bb8ba68df703ec37d4bafa5222ebc1bc8a3aa5230dc41bf8a3c95cb182c57252878cce126c2dd52839036098a93ec60b149149d651c837f173d49ce5d38bb306fa290a1f0c49707c1495630c9254a4e320ec131526f8942396a936cba708362f5a804cff5069e40221c7c615071d0dbe1b7837314a949a63058a6ea4c703fc19f52558c162c4a531c66709364e9a528c6430b1910a6214841514a5293e5278a6306f62942603c37f06f20e0460345dd8cca17726c3c0171b0d293e1b88375149d1ade0e88e290d6e1ab43c6525386ee0dbc5345207826244ca84dc4a9213521163ba88449cd3129c47b4bdf847239a256ecadd17bd39a63318e0e930300c44c04825810a209488244bd890a12f2482d207120a1aea600c06b1cd202b20f3d24103cd2b766008adc9fd312d411c849320ee3fa2927c0ff033e42628c9c4451f1105ee1fb817aa307464c8c1524ba4be0a7c36f87b4a48718842f75241803e00640a151179202445a8a6d14d0f8d24164828023028548fe2c0853a82f705ec91bc76d0735450624f9140827f04fc1b352318cc2067c91850cf8392433a6d1c48f1b4542b603a90aca38b06649c14d8183164712395c72b1b010ea623a83a8a463040412943dfa10a4f0c4c8914f27790d261a483de9b2704f46c98026a45b1df43d25225831e4e5a85fc653217d41ae24283dc9c83) (ReplayFast.packedGroup 6 0x19fe41c920f0f75134668e9062899f005436f8e768133005404c8052800738e40019120880300448b640df802a10046bb4025974e2e8c5d58b330846211200ec1a126a1005600a867f1412009400e84cf01be13449d18a6289a31adc4b540df8cfe28244f493ef1295005633f8a090d6e00543058962802b19fc50493cf0cfe282433385f7002a009426893f50bde06cc81d904910aa22849be80df123a163c4a5867481bf17dc06f867f141200944dd8901128d24a62ed8f9c9247108c873490b90ba240623c93308d6f1adc00a48fd825e4eda43cc88710f100964cf89da802b278c00a937d12a5008e3be88f2802b24cc00a818d13f9005600a8929003a133c81e88151146363433b40158482009400a81a9133e242c0118923139623f40c68db11202197c08489c701aa3b42767cefd11453af623a84210971242e48589e38cfe2822485c66b27ce278c2d2890a93030b9c4c04d8d8b1e16124fcc4a5210527c607c833a936311fc6ba4237846e11c24cfc7cf133d268630093b08d6f007400a86b6933f007486f495d8f9e437a489c6190ce5128e24284a291731b2445c490b803a3632356c05d11c119fe00e84cf150619fc34085848cff007454184cf268219ec2c244cd9d7619fc761401d8d5a282400e858f121617dc26784cd0ca2244c2c392070226426c4b58a6313b525662ac85571dc1244e504895d133d13363568a09003a13344cf93ef12a5133600e858f1226254c26784cd12b1244e3568a09003a163c48585f7099e1d8c2c3920713d2044c4b5926f13611ab600e858f27091a963bf88f28cff140c766401da6fa007233ec483263512fe3e78604803b19f425f895312260054011867f003a27e432f810913e2035476e467f8ec6254c489801500461604352859d021227c406a91330cfe3b3a352c6ad0d4a13342d789e30e2e197c3ea8900897f19f45048953121617dc3b189b1097e16042d28a090ca2242c2fb913312d6199c9f88a091362199c25082610366278c48584d11d7a1ef44d044bf92a619442678587097e044c88d896a8cfb19f44854ebf9f1a4bac7d449f5814a05b24f0c1810196091a4d5c18d1ee526862fa8624923b133448e499f922616544f849598cc24f92496c4850975242e35686a5121624b438b89590cbe2402496c90b0b3a24b24acce010f7a43f2496c90b12b224b47d2495da7a6197c4fc49598b1e133c266865f0aea4b54480490b81be242c4f1858f1506282435686a5099a14f429d8719014e4a0c9e9490b9342242c2c0892d9506282406f84cd0c023ec43de93d7125a278448ed3fb0a79242e4d08a831412037c899890b12ba180430589f492171d8c5418a0913d22684899891d099e161c06f86670942256433a88a12092098c08c8601121525663b19133123a12845418a090cce13442f781b31d7d24765418a0909a225643008619135624749fa85ef133e06cc9ea49a1950628243b18fa51f3a16048998eef0cee3ef445087bd20924f5c7dd93fd12b226ac2ed87cf13414ff65418a090cee2284824896b1506282406f86670942046413085db121727842d2890a8cff19fc48953fb8d5a1a94266853b01521c62825cf492096264a4d0c6672076098425089a0a7f3140c7d353d38b1e0072941c9f10b2a4f4c4894ebd899a3af47cc511b8cce1284941867092971944326894a803b007426780232236161275ac5111d6938566ba818d1c2921ee43d88a6a7cf13f49f350e7a1ce12e29fbc4910f714fd626881d70ff94fce3138fbc925318643058928a7e3206c33853ef8472198448053ed8316082a9f5d0e910364c72496c6190c0224b29f4c3050e3941963ba90649033457440c85caa7cf18b406f53e581f615da84dc7cf21354f8e33080fb04b14f8625a93b4a6ff19849bf53df891a0f229ecc5051d3945061c584110efe45029bec2390cc6240275ecfa31d7a140c7e153419c02240280bc65926f927e626784d10476192233fc96b023226c228fc5c11e71037e9ec934101be3af428f40dfa02e133475e80df0cfe4f6430a860f13f14d069ec85010a323af47cf5017a7b213347d185011f31404636593408a3f133480b90110a3e403280bc50d0a0e405a9eec32b07f54f669ec8ebd1f654f667ce8503099a3e3a99bc6f9266d403e807850f0a4a146c8084eb98a02143475c53d789a217b2760c5191d814f56333849f1d7d496e92d8f86a79b12c4826467f899e134433f86489d7b13f435686a50e2d209628e8ebc8cfb20946f7867d1f6127d6268896313ea29b49e653d38b4a12fa33ec67d120112fe26784bea7a3205c44385c8897f04c42c34481890212fa7c9c55b1f254f3e305860113e94f3630c8928904b1a04700867b1201137e2e284de87d71b2c41243e587d60f92354c69f0d521d2a8f7c06f23dd4d9602c936491bf017401788dea6cb00bc0fd82e701093e5674d814d1ddd090e2ac82429e431b249b245c18b823cd42ec8fa08b83175c2ea8f408b7b170478a85bd1e4117062e085bf1f294f1636593c494bb42ec07e8a5ca7931b141728c78a78f315c3878d3489bb00f426e53c586560b8488253ad8a5a4a8a9d5c05b05ae0d42379c223016101b603686f2a74f018c9065365806e4d92090c3d10ba204829d2c05d005a0804042528b809a4a2a9cdc6ff0e354e560ac85988e67)))) (q (q (ReplayFast.packedGroup 6 0x5140098021020e4fc408452758436111a7a3c217044617c2780c4790cae09222ffc5ff1275372e2568dca9daf16cc40c4dc3a5aa49d252cc43325012666196832b1dad0cd6194833492fb199c87449798c0e1dfc3d2496d837e3c0249bc479126d255623c9282926f199c32884b925fa215442d80cb2092222413186750226163c0b446b98f9a279225dc60d22d9094e3318252821f275c9f7890e80a726b44cc837113ad006e254801304ea006c13b8021090e4c6c238864100aa014c9fa8731021e29643dd86b927fa24dc25d8955087610f405849558036014c0ae85ab1e8d24de00d8053019608ec13982711b860c3449b895512f225f44b686670c161954339908f25fd4ff635786a70e324a2421d80a725691ae613a8277090e11c432080550e621eec35386b90ef54fee35786a70e314fd6009801b004208e40838052a7e31d242489274a7b719649ed53ef86fe26629bec669036e4d029a6cfbb0bb63ce28dfc47d237d16a62d4868aa63708e413a8277092611c298bc76306c947de1c591f6a62b1e1c3e25281855e432273bc3691cee0d8a759ceb91d6543e61b490f90269129e2539314a0af06fc208877f093e415a780c5fb1e0120ee41d826087930e4421a83c8a497195c06a92fc9ad31d246b446398ac218e42e450df86464a026cbc4992626327225ec4bd210933e62d09124955306dc3018ea8938304c41334727896204bc13244bd8e4e2f849a684bd19ea0de41b88a9d01f231c2393c4bd19ea1c9c9be84bd19ea03e463883710e4f198c2498c9d155233e454e80fb1a02039c25e8cf518e211dc3938d0b0cce126c6cb88a1115a412442e82631326044c1bd8c39097a33d44e0876306ce0ac487e9045884633226cbc7271a16193c33386751b0b163c3b181330b1533e663884bd06fe33d2554cc9d097a33d43938d0b155240fc54e8d010b2a2ba632792870226365a393ca8313822ba45f084b50e4d2ba69e18d05092612f467a938515d21f342c78b0d26ba36143118cf71a0233e426a8f989f97182c8b644bd8f9e12f230bc4a5208912f625e84850c2e2c3421e84411a0a332461c87751f961aac9ae93832786492c36d821d1ed21c6475082eb1f85185e24286172636342a30bc1f30cd6437c98b8a9d1f62169467c86170c5a3ef298bd06b17c2199c86f931d114241246ec90a11939437e11c89c10b1e4c5c54e85951a0219842a384a921be1d7485087c70eae327488b837312f6041463853178b1e41ac5f08667211a34043279317209222844895317a0d62f842429317193a128433389c104c623e413081131a1206cc2c5922924421a642fa53e78c0619ca9f2c6990f8d4f6e2cf8688a0d71f3c83553d78cca45b29e9c665114645b29e7c7750b954f063c387830d754eee301893aa747199c6ec4895894e22529bec3791539133e18d90a506c641d4267833aa677160408850bf8c2610b47a64ae98bee42fc407881d1e92342430e8cf9085a196c3e6933b26fa2de423c8e6b1c2a205c443807d15d22a7426a85ad1a014df69c293830302083c03e85a7153942fe2fb881510ee22147358b790f9a4e14842938313ca4d742c780cb0ae206043b98731217e34029b9c7d109521f1a6cbc7631b2d4d46824903aa69b09ac64e534189363f767ee8260a6771dcc3ba8cc9260f1f34975c48d0f6d4b7632d87c70d321f22968c479085a4a0e41b8d74903319540ca8818a4df1d743ab86baa4a7145c4dd433786660cdc2384f4b805e05642858f4aa41f1c043b686baa40b027c0498026a3fb0b5c8c451f3865a038a8f1c0bf008e0052393c65b0926095498393c3209a09a405f80148d331c143dc87270361137601c909321721a6426e47e380ae1f8a431c6d113d2218c26e51a99f5e3bcc0a78e9ea2db193433944e389c604042bb45ad8cb216b43444f038cce3c0c338516b8a9a1d5c2c4514f8da61c6a89fc15f229d446e025883909e21b843dd504f8a164bd200ac015209d43f600a92dc9b1f00546c750a9802a4b42743c0151d0d369e00a8da6a0df00548375063802a494a6e2c0151b89416600a91fc9b2700546c94df9802a37e2825c01523e53f6600a92049bc300546f04d77802a35da742c0151d0939f600a8e7c9c5300547144f73802a3f626ebc0151bad04f600a813c826b005409a4e2b802a38aa3a9c0150ea536d600a8db49ae700546b9489f802a227a73bc0151ced277600a89dc9dfb00549e04ee1802a4eea768c01523513a2e00a934c9c73005499d4d4d802a3532091c0150245076600a81d89b63005489f4897802a225a0d8c01503611aee00a86ba804f00540134d8d8a2e2c8a141c6f100b60b9c01782830556363420e80849b1b1b148b587ea8507016c36282e7005e20bc41990b90fde0a0c2138084974705846fb4a09829e44824fec04d232127a601780590109278e0ba8211008207a208fc151023d276e023929c9397081c82c49c780de0bfc8f849bb970a218c9b9499f85f61bca4b5c6ef25c1237e28588de92c705645d446c98d9200f419593da92a7443c88240f7829203da4a5c01527864f024a3c49b08f21944745824a926710848254247831a091a3b3c5790ece43da48ec01506820cf405f90a88e2711ac23083c481ef0b94194871281d7005407580f681e7005407991e28d6f3ccc74981f51e25) (ReplayFast.packedGroup 6 0xbc497c87e9221a015c906407f9f42021c7798f2302c23ebc94d85291dc600cc1018f7505ae277c85d8e9f1ece02ec03f8fba85af080c7ba929b1dc602e40a485290dae15442b68fc523e61fcc3fc88c3105229ac7e3939b05960be41408f6684074a6c77180b9029214a436b86fd006a3d9c2e190bb1f8a154419691f310621fcc16588c3273629ac7e34161810e3bcc03186d71e4605441a886ff09ee05841018f75006a4fa47b342038dae0b5a0b0cf23010e3bcc031815109ee0d4437f858f1d3e05b4016850b09b23dd410185211f0e0bb40b093a5017a286c3f5868d044a42e41f5452185fa49ea1f5cdfd0a41080e043858f02da3a7c77981511e4637f47dd820307d6286c7b3822700a2313227bcdfd09fa14c42968e9f1f7600b426c82031eea02043f587e92172443427b84f50d1a1704290c07521a24a647c38f6705c249821a8c0870b1e162a16bc2ff24ed02f62858a08810f3c8c043807100d601cc7a08e9f1f423dd401a8f67005a0b5c05e8520810f021c7b383510a434eb47dd439f8de63e1a1a8cfa1010e3d9c1a88e9f1bfa4a647ba82d71e46080c016805b0a1e46721a8c5312545021e79180351eea021c7d7929b0a523b8c7d080bb1f7601fc74f82ff008a2e8a03fc32900720b8c0a9820300ba352c03f8fc90fd642e45f8838d1f0d02ee194803923623a7c171815300ba261417e8f8702c202ea043cf23006a3dd401c86d7010e3eec29691b11d3e0b8c0ac898505fa3e1c0b0839f09d213bc2a8804b1dc60ca413e882710521fdc3f79106810f3c8c01a8f75010e0d441f58e9f05fe011405743eb8bee01e417181590a42080c52b8a1b05fa08ba1a8c5f71e46021c01c84fd0a623a7c7d082e302b2080c6d98fc71fb60bf433c8a22810f163c01c83511f76021c27e85311d3e05bc7d0820300ba0fac3c8c8391f89021e1a88fbb010e3a7c17f813321f5021e0a2858f007201e41718521040605bc04391bb0fd63f1485c901086a305142c7852d23623a7c0b782e323763f147d086cb0656237a0b0c20704023eec8d08f22824301847c340699f7645fc030c79d1f9100d67d082cd00d23b4c09080351d3e142c2828faf1f2e4a6c771832902a61e441a88fc6806b048427e8ed30dfa01a416681611f2e00f436884ff0a023ebc7dd8035079e3e1c030882f2172499480883fb250a3b8c7e283271f9215c4354928880c346240308fc70b023bca0b0c12109fa491c76941219da609e44308e9f02c23ebc29b81211f2e070494d8fc5067e266463e41219da6218474f81611f5e14dc01a82cd24b604847c38307042e02ca430c02f22723ebc4308ee302a6136289cc02f213b056426c4861805e3b4c166929b1f2e1b4469987e9104621843f19105168e3bcc193855125813b4e7e08ed31f821bf41668279054613f428885090a06143474f8faf1f2e3eec01a909d008a026c42f806b10463bcc4578060a13b3f047718ed309fa140c84e8f969da71b1437e82cd23b10d7e3d68fc882c30b340b0835f1f810aae7698c7882c30b3491d8ef300d60584771803f1a6605744118861253a3e5c29891bb22c23f1418386cb20220cac7c3803904fe3c8c1d092971f9105861668fe51f8e090c7cb853123be1bfc94992891f9100d637e82cd02c605847718ef3065200d4030883126be20bc2a88f972172277c44c8fc0824304847918693243e208c7dd910d2272174491541218dfa01a44f1882f10da0aac0909138a4b73e84166925b060e0f3c7dd8c498be61704624525b9e820b3492d52c1a27e057c9e1810c8e9f1e747c347338aae1c9437586c30e9e4ccc399886c8e9f1c943a78860a56b1e847dd52a98f423e1a4ddc9bb13023b8c8f18f22a507124c971525f8daa1b4c3d943bf877e497a8fcc51b23f14a06008800d03d9488e0b883db03ee0712460c2e51181483e11e8e8b08c545c6712908f2775133e255831b06c60aec24884cf1d1608f48b844cf892212ac18d84632196133a8ffc113036638ca8fec423129d07e623c885510ae412440a903b03f20922873c47521cd138e33084e292db127c4b6493388ea24ca123c655048d393611d8e4c89bf00ec26f4eb98a1e3ae2412c515104947be02d91fea36b016c8fe427784ee483a036c04100d9271e29c89c6a1fb0bec8f74db584264aa2695c509274d0e963688d2a850b0e941424d7188ce36d25bcc4bd16f11d0e3a18d70a1cf103491145498966152261bc2a3186d40860d1902097671d345d950e1891643f2825c4af20953fc620e8ff09b6f10746db4f73896243826a8c0351aa1394e3698e529c83127c7204dc3895e3dca4f8d0d521be4f022c4c5470b4216224f6c4870952275e3e793e512b925fe3268c52929f439c33946af89364b0213ac7cd25b9004e2488dc304ea09dc009921c8d4f123c4f8405384e609d402984b3262d0a6e01a829b2209004e357849508ba243c009827504e212cc02993f126560cec065897f0d4e102c4eb894f13da41de32b92fc9c03188c34546af84e209cc16593fb22151a9e35786a7236a4ad40538716921f121c25487cf1c0241da009c90f2136004c4eb49ad881a0e2c1d4401380264c6c1bc84b31359043e2598470820f11f42af40218782111200dc48d1ac9004e0a2801304ea09c400d810f09220cea00dc27504e2121c19d801a8027)) (q (ReplayFast.packedGroup 6 0xc5c22d4161810e3d9c0308fc11bfa000402780e51e8231347ba91a11f76143c9468f8705b6081c463814d25de20ca072c00100c23f048d08fbb010e3d9c9468f87040e01e40d9822d1f4217cc2e080e51eea0be41768ae6817b1e7c7e440879f420b8c00080611f8246847dd850f00ba00bc0438f410b8207f49c84087806a3dd4139800100c23f048d08fbb0a1e02f42a8802f00f2013c0ba90d100ea3e1c0138b57010e02dc3f587ed1f921fd442892970a523ebc0b091a90b31058613991e31dc63a2494740bd80fe00040308fc123423eec0278fa103063f240438f870dae13b427e90d11e82170417181fd00ba47944f440878d9e00bc5ab83a105ce4b3a030c001005a01840c18fc9010e149c101408780c23ebc05e92bf1ecd01860308f751f4200b427e8079000213840438faf017a3d9c16b816100e601d47c38ef323523d04695911d0ded02f64b18fa0810f00b427e80010a4e15bc2b68fbb1dc63f140438f6705d620fc0f981fd017a3d02043c56b0ade00b429384e100c23dd403c8001009e0b5c0b0801900ea08b447181a880c300b427e80010de20b7c03080870fd61fa485c910d058a0ba4293856f0ada3eec7d08ee31f8a3f541408f411b6a3d9a174c02d058a154404387ed10a213f49ca8fae858b4afc1414087810e0a0e01a8f66817b05d4027856f0ad6238c876408780c20b7c01684fd00021b941de91ef1dc64afc2b78d4f1f5e07cc97a4061805a13f47c3870d00f2000405e8ee300c200ac01684fd1f4201746488f6705ae01cc03a8ef31e8207ec04340bd805a13f400080bd0e1a01e47c380619eea0c441418f67258e018207bcf4123c63bca05ecfa11f0e02f416b807505d102f67d08f8701ee3f1c37782f3005a1c3403c8f67062600bc7ed8ef3017a0b147d785271f750b5e1788fa10dde09cc01684fd00021b940b08f8705ae3b8c015815322410b5e7d082d705d33d040fd92b505e21bbc01684fd0a4e20e47d78fc50d66413a16bc001009e05d401382c51f76085416b92be858b01e4016870d000217dc2a1856f0306018207bc2f101ee4ad20b0c2f5251503de02e802d0a4e3ebc64085550d7e03da034d1e31dc500b600092971f921e740168f8700d2000494b8fc90d82013c0b082c5006a3dd417d8e9f005e435c9a385511f8a40441958827217222f445987370d2a1c4216bcc2321d90b160b0807f05f60b5c74f416182c23a7c16282d78a223e82162c0351eea09cc0348001252e3f2402782c505ae435c2779347188e1a7c350862d0cb21dd48548c2885af000494b82031f910b1611082038f363eea0b0c00121fa01fe01a8f7480d3000416580691f0e01fc7b382eb05a63a7c87e8f7480ff1b94945406985d200b69518f6680070b2c177839e8003000c7b386e50002446403f8fc100023eec0018f6700d2130401640bba2763dd2034c0bb1f8100b63cd8fc880033e8474f80011eea01fc7e08f23005a1444034909d1f5d01a603f8fc10a2200047ba805b05e23c8c01680031ece01a47e288cb116e22d40a9820280d3014403f8fc119ee3eec3cd8160800301fc7e082f11e4600b40018f6700d23f1435f80011f8e1bac7d08511116e0174388815902a622d47d782039dc61fbc96d92091f7500060348fc500fe3f040018f6700023bcc7918fdb05ea3e1c7d082f10a221bbc35993a480d3000c7b380011de601fc7e080691f8e3f6c17a81c19f0e1e740b0c35f1f9901a603f8fc105e23c8c01680031ece01a47d78523024305646d98fa080d3014467b8fbb0f361e847e48f8705ea0efa001c0011de601fc7e08f230072000c0908fc500d222cc85c885f10723b8a034ce9f1f820b9403441219d3e3f041728039202242e445980699f4214444b54003806a3dd47e082e5008a000c85c88b31f421bbc9e4806925c23ebc7c384fd05f62e8a001c2e510be22648088ee3064e3f142b99176800301fc7e080011ece1b14172800302423a7c2958fa11f5e34ac8c58c7881ef1e44771400380023d9c01a8f7500fe3f041728f230072000c1a383531f8e03dc7e29011217222cc0b08e9f02430534090416180fe3f048968f871f4201a637792e10a1a01a2090c07f1f8200047b38ba91f4103de0008f67006a3dd403f8fc11e4600e400183531f8e1c1c1a382e50d8a1b748dd8ee3029202e442f8329053620a42a887ef09da003402282c5215e3a7c18987d707da3d02001c0031d3e05340908fc5237603dc771412185ca404419586b4800703dc7718fa1008a00d47ba82e523763f14808832b1046209c886883d1a560e147d78145119e4d0c3708120800301fc7e08f230dca000c0008033005a3b8c74f81611eea29c441988731f4234ac7d7852b119d05863728051022637f417b806f070e463c7d08fc50e0e3f1c53581c1119213f49ba40038dca0144089807f1f8237f40018e9f02c20bdc037918f1f421c1c0318fc7038213f4906915910de3b8c462838714d63f120e0c2f721764cfc52e936282c3000c74f86e500fe3f047ba8a71105e20cc3fa88731f4234ac7d7852b038242ec4678fc50aa23b8c0a480b923e5000e372805100fe3f04791814d05e2021c10081f51f0e3d040018f7514e220cc3f78bd92649000e1f682f500ea0b048d98fa1068e1ba42888002810f021c7d040bba5523eea043d2a309fa) (q (ReplayFast.packedGroup 6 0x3d9c13880051eea0b6c02d80011f2e00c444e8b2723463d041a383d100c221d43f8802d010a020c79181f3028a01340ba806d027a079a036c14d1de5018600280ba808f44ec7d0403580fe00160008f97000a0bfc74f8069006a3c8c0008f97000a0be47b386d105fe3a7c01882fd1f0e0b2c1398fa100ba3544771806d0fd6424c85c8b47278a0fec02385511f8a0c9c03091e91b663f1a036c0011f2e00c43f1936501ed011e0008f97000a0be47b386d105fe3a7c7d0805d1aa23b8c01882fd1f0e0b2c9e283fb1f8a0c9c2b891e925823f1c4c38ef2806b00047cb800505fe3a7c17e8f8705f23d9c165806d10521fbc7d0802d8a0a4e92002c0351ece001474f80011f2e00b479182e31f42141402e89810552011c7c34035806a001474f8dfd02a605347718ef3009201cc8c8406d85ce1a4a034c5051f4100d601a80051d3e00047cb802d1e4600ec7d0850500ba02043f59093156e3f2436a83a280c33ebc0ac8e9e808f0e347e44035800a3a7c0168f23040207d47c390d11e8100160008f97005a3c8c01d87031bfa48cc7b380351dc6001477980471de63b8c7d7814b00023e5c2ac80b90da20ca41dc816b05361fdc17088651f0e2e141e785131f75011e29b914f1f8a0cbc0008f970aba00ec1dc87f9105245d41428fc8800b00d477180011f2e37f49198f670da21c0c0168f231fb63f1c0028faf0a6e453c7e2855d238e22fc433917509be3f22002c32900023e5c0ab80051f4100d60008f971bfa48cc7b386d100de24fc3818e5109560f440168f23007e011c01a8fdb06ae057444f925901563e8427e853903923eec7a0806700c1011e29b88e8806b3bcc01f8faf008e3e847a0805f00023e5c6fe92331ece1b443818e5107a201bc0168f2309fe01847dd8539133e00d405840618b8242ca01acdfd24663d9c0168f230e063e1c11480350a7245d47e4404780023e5c6fe92331ece01bc0168f2321a23e1c7d084ff00c208640234061807e00047cb80b10a72011e7dd82e1243d00d60008f9709fe0b84154402d8e0609cc01685d1006a3a7c4e3806f1ca201047dd893f09561704108806d155a048c8264035806a3ebc0008f971bfa01e40188517008e3d0402c80611ece4a344fe92c71f0e01cc7e481fb23521b3404087eb2126136c2ab85591f8a2634771406185c600d47d780471e8201640008f970a2e00c40308ef31fb604847e3406180023e5c28b80310e06053c04187eb2126363407140479f4237f403a89fd1ece43447c382ed02ea00047cb80351f5e145c018807904e6017492989bb1dc63bcc8d4804700c2020c29e87eb042a07a201ac02d0e0600047cb80351d3e01a42998fbb1f42170402e90d11f0e0bb48fc8ef91f9101a603492791f7501a601a8e9f00023e5c0168fa10a0a1c0c8a78fc504e637f42e090d100ea3e1c4fe80e105da081c7b38ef3107e01a201ac02d138e14dc7dd91dd0b8100b6016928d1ece00d405b8e9f0a6e43f205bc0011f2e00f48688f4100b202dc43487f124f23eec28d81fd05c6021205bc0011f2e49e41c68fbb15e23f2201ac0011f2e00b49468f67016e43ec49f806f1f423a7c28282e3006902de7d780011f2e00b49468f6721a23d0438180b71d3e43f427e8fa100ce13d443690931646038e52d8fc4816f3ebc0008f97005a4a347b386d1007a43447a087031bfa016428b80b71de6367c1ab83e505c635440ac808311c23b8c3f58327017e011c127886a816f00047cb8faf0a2e01e408982e3006a3e82030cfaf029e044c0008f970a2e01e40b68a56805b02dc7798061005a3a7c070cf8705da3e84381914f1f8a00047cb850500621f8c3f587e9217244349ee91b71ece4b7c7e340b780c200b474f8f870e0600047cb8dfd00e63f6c4fe8fc705da3d9c8a78fa11f8a141402e86f527ba443c27c40619f4200b474f805d09fa3e1c0008f971bfa0bb403080731fb627f47e38f670dea1b4427c8f4b1aa221b47d78ee3212642e40af89da80c33e1c0168e9f05da13f401a802d1d3e017427e8f8700023e5c2998fbb09ea21b443a90930fe22bc45ab8fc9258e3d9a01ace9f00ba00047cb803123524794041402d84e601bc020893f068e00b48ee817500da13f40138145024a3e8405b8ef300c6474c27a402d80de24fc1a387031ca212ac6fe92331ece01047c3827300023e5c7a0925d08060e5c01380b7005a13f429b8faf1f42019c01a8ef3017e3b8c1708242806b13d443787ff023d00b6020827300de1c0c7288397004e11ac49f84ab1bfa4964768934a8003018474f802d1f8200048d88f74800300040168fc123423eec0308e9f0a6203848ee85c10be63d0401a8f67251a3e1c16a8c3681c300b47e080611d3e021e1828282805b021c7b380611d3e00b42958faf0a5e3eec27e8fa10dde000407088b1221a3f546958f411de600d47ba827323c6230477140e1810e3d9c0308e9f005a14ac7d793c91f41021e01680611d3e00040438fc903063f7c1e192c7207e02a40d54087805a018474f852f040501867d0800100c23f040438f67251a3e1c6fe804f01ca3d046268f7505b6016c13791a11f76081c13881811bf637fc263850f02c23bcc8f180151dc602dc01592e50fb6272c98187eb0fd2174c3fa88af23460f541e9817325464afc29485511f5e055407080e308fe) (ReplayFast.packedGroup 6 0xc5a1e9c775062d0cb66af871685b70cb426293850f9a0b6c7cc43cfa70a1f349c043c3a40e24421dfc48d06550ef60df8d6321b6177a1dcc4990936255a1d6c93106be27ea1d1c77325050e86334832921b63d221cfc7cd264d0e1e1c39132871b06640e043878f9a4cec9c243858966093a1c1d35904a90db63ba881886bf13142658655031a4f44735435d889a3fc21abc391086a30521aac63d0bdd0bbe177888f0bbd0d4e29e86d70a850d4611a84cb099218ec4108260866b16143de85ec866716d413a432f8f1617ca196c5a327090cae257824e8653132c26381b70bbd0c5e2e686310b9d0c16198810a85ff0bfc80d850520490bfe28e851120250bee1c893de85f3160c87a42f7a422431a179d08f020d0bbe26484cb10050ba6249866307bd0b9e20b841d08222bfa172cf771efe140c7bc407f80d201fa170c19901e50b7e022853124890b6e32d88cd0f721ecc22e848d0dc2453216bc48511290b462498d9c853712a4243865f05350b3e2cf9166858f0b1c75782d11fc10b1e16782db1d4d0b1681f85ae8563123c12b42ab88ca0db2154c59f242d0a7e14f82a9158e065458d42a98316063c5c3429f96d22c040c68cd88027004c267429d8026483a14dc01313ad0a6600989ec850b004c4f842838026478a140c013240909d6009926e84e7004c9e0427180261a62127c01304e9090e009894a842b004c48e40f3802603ca075c01301d5037e00980de802b004c00a420780264382101c01321510806009911683fb004c83741fb8026418a0f4c0131b8907660098bde8393004c82c41c18026364a0d8c0131bf105ce009904a82d7004c7ec4161802637820afc0131aed05660098e8482ab004c73e414f802638a209fc0131b8504f60098dd6826b004c09e4123802604d2090c0131ae5047e0098e0e81ef004c4ee40e580263bf2071c0131dc103860098e8a817b004c71c40bb8026048a05bc01303b102c600988aa8157004c44b4087802606c2029c0130d75009e0138013921e004c029408389161bea040c4690f9101fe4ac8eda80db168407d8e3480d33afc4ac8f9280c31224752405b8c464c42023c4b1243900f61458d52806f0ac409f40358c3a1a12018c3f907e611c2002c7ab0f01000e02f80b90fb900060028fc100023e5c00185031f4100b69788df4800700047cb802d1d3e00c402380051f8200d445888b5221a1fbc3f18ef3000616047e38fa10dd623aa001c02d0002000c002853e806b011c0028fc100023e5c36180370e2100b60028fc1006a00b47ba4035800a3f0401a80378dde3e8201ac035008e00047cb80051f821b0c38890871162154488680371f5e155c6228fc51dc63e846958ef320f245dc19c8f66806f00047cb80051f821b0c45990931162443402380030a6a3eec7d0879b143e3f547e48f231e8208444f1817510563d9a01ac0051f8200047cb8037007600f47718f231ece0bdc96383871f923f1401a874e808f016c0238e9e80b700141788fc0808f00147e0805b008e3f140348f7500c23f1c16580051f8237f41c386df00864ae4771829f06aa0ccc1778f871f420eb41f291591b060d747794069800a0b647e04061859600147e08dfd05e20b6417282ef1d3e3dd47b38f8700860d541634047859600147e080011f2e0bc416c82e505de3a7c7ba8f671f0e00d4771875111723bcc7ed8fc6806b13047e48dfd05320b1c7e38fa1000a3f0400180351f5e14d41014035800a3f0400087331f2d000e7d080051f821bbc0008f9700063a7c17883831f7648f4377805d116222d488687ef1bb64abc2e891ec800700047cb80051f821b0c01a8f751f421bbc001804700c201a443688b318f248047d78fc71fb63f34779868100c6499c27c406980023e5c02380351eea01bc03091f11e46000c0028fc10d8622ec84990b9156e3f240348f870446130457184dd1ecd01a603780011f2e00147e086c31bfa43cc7b38fcd00861b8c14e918f064e1c1c7e387ad23d63f12030c0351eea3e840028fc10dde00047cb82f71ece1b247e282fb0381011e0028fc1006a3dd47dd804705f64aa2023cfbb008e000c0028fc1189248e49544003800a3f04001805b85ca3d9a001c2cb006a3dd403780051f82000402182ef00063e1c7dd84c1247243f42e085bd0be634b2023c0051f8200047cb803f0082010c7718f231ece16fc19a4035800a3f04016c2d91f4200b491d8ef2805b00147e080011f2e1b0c7d088d31f8e00b42c08fae805b00147e080011f2e1b0c1554005800a3dd41418035008e00b474f80011f2e1b640218fa100b63eec29c80691e46018411184c101621c747e4806b0dfe2adc7798f451f8d01860168e9f00b63eec2038f410a7200d4023800500c23dd2034c02d1d3e016c7dd84071e8214e401a8047000a3dd494680619f0e10141eb82d51869016e0308f23251a016a030c02d1d3e011c0308e671f5d01860168e9f1f4200d40028f7500023e5c89d886d21263c142ab85591f8a4c84771405b9f0e011c96380bc806b011c0008f97006a3eec2808fa0808f00b474f8005010e3dd201ac0011f2e3e8427f92791f5d00b60008f9700d200b47c380051eea011c01a8f670db20c0c8da91151f8d011e7d08005230a3dd2016c0051eea016c016883310e6011a02dc00100d23e5a016cfa1006a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222433a826325fa163c065814b0bee4ea41fc83df09ee089c04b8f47014a4d1c275863d0af1113e1fc87cf089d001e1fc80870ca2116a002c0070d2e0f6c911880b000914ae051822a8a53131c7d1452187be0fe228dc4910c0a13a43a686e10f6913e604383f90ca210dc22dc45b05dd13de1fc860b120d13be9da83de877306341dc435f87f2021c306835e89c7021c265836c89c311e40df86691075117625787850f95047e2da8dae81031f24040845d023e192439487b8870712443c3827301c61d1c1498d5c865315343a0903885b7151c0b0c59d0b09021e16d808702c227dc2fd89ff129a198c14c89d10c2624bc1c189b508ea1dd49f0896709360ca42fb93830302138425c8857108626b44de81d70be5138616d808702c227dc309892f129a42142fd89ff0cc60e0c24984c5098e1e0c33f8f8a880f1984270438385b6021c4a681610bee101c1c144e18b5608e42a3806509c61924093812d0b6e009a26fc48f01f2096226ec09d219e024401344db81ca0992043c08702c2182c4a4445989b6183422c44db924e180c4f944d98e0213060798718874315bc0c14087810e05821acc4930742262c1ac8252817f07542679084810f124c33182390bee10dc04385470c9216d42db84c10b3a02fc2c283e30be513062fb83df086e021c11c86630a8e19242db82990926113c9f084550936199c84280fb0202133c60381d50be61e1c1f180f714a2262c09e84c106f219344d444cf81de040401340878bee0f7c21b93e108aa198c14c844f0936199c24984d90306021c260c4c50996131c2648e3b1c7e200c40e8263022629441f192d706a10f8e3de8270810f13040c185f7086e0f7c33182390c92153c2a680870bda0a04139854101e71b543699282810f17dc21b85ed086e130411c86630c9242142a684930f0e021c3de843707be17dc16d80f30b5e0f8c2f740f3899e4e7407944cf830613145588f8c898347141ef40bf8cc2151c2ce806509c61614038802704ea02fc4bd43df8c320f7a22cc5f9125511563058960889f182c4e444378c02182c4f94409817e089c706803f004d101e0d0924926da03cc0ea808b044d0f8e0ea80f287bf182c49343bd8b2a0f7a1dcc4c5099619342e443a1809e4a5c9a3928286b320e4941416182c20fe218bc4750eea0c5c25c432985b6102c20b8423085a26f44da89d3125d05860b0864d13f50c9639c84af0f16124c11c8ea5072249fc20483c10e0e0d64838832501ed05864a88663053227640b08951077a0ca41d0866707d625a2194c40b082e10ac21683e3123224843c584af0652296493f891707724b2a1f1d39312a10ef61de83a10cce25a41f58950877b108c4dc416182c225441de89cd0cc60fac4b2866707c60e8432689f287c7108c21689b320b624aa1dec951071b198c14c419f833e4652194c4b50f1635ea177c4cb099208d43338fd083bf192c14c419f91ca17a4811416185b6132c26381df02c225343328329128a0bbc49a919520aa06cc4a185df033e224c22a8459109a1dfc1f1840b16390bbe0b08329128a08d40ef819f037e10dc4a1419f82c20ca44a2819f05b6253433281df05de1f3c58e8e7504363772194c16105b62534332838d077a250c0cf84af0936132c2638ea90ce60e840d988a1081622342ee877d06510e360b0893502c2067c16d894d096a199426584c7074219cc20588a1111a17742ef877d03660f6c4a18329a4fe108c4a0419f82c20b6c4a6864d129105861fc81df06520e349c18665098a132c2638181033e0664267818313ce1724441888d0bbe06cc26284cb099205844af8235080d0e36194838d0982199426284c90b2a193c22790848983240c32784c509964e0c0c089070b9222149e9444f819613021c6c1df089e25a49c1908501ce4f0c1c644cf85b613644fb865313d5113e194844f099e1366326864f13cd133e194844f0cd225bc334823509961324420845b898e37b2227c669046a0b6c26284cb099227dc4f593830306194c0c085c91106101e6f4884086534e1c19443bd8996131c1de432986524e0c0c0844f0cca131426589fb0c9a101c2e44437886e2c72227c2db139e2432194c32907f30b6c503432993b227ec33284c5099619347e5845b0742228c3c98f5683bf0ca448a82db125e19942e882db125e0fe449341298252077a1d0c4cb099219cc26788a108a2113c4204329874206dc0d98329232a2582267c4cb0992253c22a84571fa11306337887b0ac10fb6734890687430fb4194894907420fac4b043a1898e132c33285df1126208411a83a104c2115c177864f090b272414d89e687db0ca416d89f68307124c331911b04a6013c0c184f10dba4a0a1c1c3af12190ca619482db0996131c1c1894d07da24d222dc4cb098e177484893d687db19948b688a1111a177c0d9919487071314265866309260fb4332864d0706101e442911087f31934249866305b6131426584c922da189c45088a3110a17242e381810ee6096494188391c8e390c42043ed85b6259c1f5d195210a4e0c141913287a7063c1e9432985b6132c2648235074219a40db832911262244410826108ae213c3268653129a27444f587cf211a431448643e58f9a42821efce6912110f5e2b088790b910f5626284c901aa195c2b042ef8996131c177431790a6) (ReplayFast.packedGroup 6 0x229440888410e724e0c0c08663107220fc0d9820b15aa4f5458348418cc6123c0ac875d250616f41f1811e907f4e842c687830f0e153441ec5bd040520e6335903f0b5e0edc9c1819d210a152407693c30cc608e4089857f002a01cc03585810c9220e43e585f3092a14cc72d8d99252120e62da87870bca16f473f8f7c876f4e0c0ce93c3210a08e418d84b320ba0edc9418747106738ac44f43df87be0552401d0eb10060b9e17387f690630a4c82047d786f21f5a417c37917911c7638e87f50cce19d445090492746182c651482b8702182c62947f9992e104464642e785ce1fe2412c1e503ba009a410c82127462b5420e8bd690432bd420e8c96901700042f48f42900743ac8c947ff9f7a1bc63788fb08ff310b42118afc8fef0b9c5838427197d1fd62ca8d1a8b9b215c31988850b991fce2a490848fdb182c54c47e98c162aca3f3c9830415104e2098a168e6f123c0d092490e6d1f8e3058aa28fc310cc93f47dd9f7a1f6e305861914391f6605885408f431e8401347d78c1632e23d9cec5104a3ad480640c983c203946d880c88f5704d4266c5b70bdd0bfe17f84cc8f4336c48f3479f8a0a33023ced1cd0a8247523cdc04104a51e462de92828edb16d43b8476b94a217ba3a8c5b50bd91d3e23a91da8e9b22b442e917c8dd70754375473784b2152607685488e6711d44918674872f0e5c90e4729891e18f42db82b104aa03fc0d6471d8c162f9a37fc64d0c9e2fd237bc6211c151bce3058a348de318842d746ef8b22438a375c1cb004d1b9631086e48dd30a042a046e5804e0a049c646d991b21e92367c41124590f7e09a81e101ca36c41ef401d891e0072366c60b19690f6e1ed93d48d931c4c99783ca8d830a1c836833f0f5a341a35fd09b07851aee99a83c28d6b006400681ac82ef007c0bb92b28d670ab48458b2c8d3336949ad46978eea1ea2294c4531089148615e87528787148455e83c30a521a562488384862f1084309818f062d1a4e15693f28d1b12ec69b4685872210d472693b7039e12b478388dc8a9303fc01343c3878635221fcc64d0c9e34da1e1c3c3157a148469285491b560fe2325c60b190918ee3058d3687872af431d83c30a5118ee55e85291a4a0fac290808718062ba469f45218a422af22e9c18f041517363ba818f19ad15265cd86510a91170e259831b047248742488e4b08be37546ca874702be43e22dfc9a50b7b1d1c3a080528ae71dcc0ac8e110f4915c656e8f328ad7124421983911812380c3bc877702e515860658350834f069c78943a98eea063c1d443c3a07e0f0a294c529191115661c584111089155662a837d1911131618d84c48a932e6c1dc8c028a63420c1fac3f50eda4402091c4b109c6048a294c37f1a49148665d83791a4913e623e824a89ef423c70944ef890641f2271c48f249d132e33091bd033213262a384c7a3f61dac32444c58ec615244fc44858c16351222dcdd923564eca002c6670fce4e8a001c0050005002e002800a88b300143f04455800a1f62227c49b09322f1203fc07f1d7d10de0c5818d19c10fe61bf8c8887db35547488d9887bf153c7b243d59baa417c0f643c38b2a34fa1dec4151b110ee64a3814902ae4a1a1d6c6192761070625a823b090e25743e789c306b6470c472414f9ba6053a091d3cd04d2071c09141b1a7060a0c842417f9d02416c9b681a10c7a03b40d8826908ca05fc0e04349903a207c3ef884b06910d7e248824e86a3197c83885470e9219243b48e09224a1b8486080110b71067e216894e812f0a4c1e34087863635a2002c00507f210dc043400587f2021c00284b509dd021e04b819f000a021c4f7912920e226bc1b8899a810f001404b83f906a219945008087240e381c4888379135d021e04b83ad010d0d46002808707f2194433988a3102a384c1e14097812e27620cfc773010e0fe432884cb098a067c33988a3110a171c4fd419f812e27644fd808707f21dcc32884c50996138c1af85c71116221442e88a312020d440cf891f1242056439c435187f2199450093e100090bbe23c8e2e833f025c1fc808708b224ec4f989cd06be24aa002c00512d1052e48588ac812f001404b84a9033e1f3c0a5896109c64de44ad419f812e0fe44d38437012e465458e87cf04363ef20a5c097000a0fe40a589a708a9052e21b83f8812f148400283f9010e067c04b814b053619dc49289171cd2228c473887707a9067e3e78521010e0fe432882330996131c2648e651fa1052e25b800507f2021c04b8677114621dc442814b12c212141ea83ec82970fe41dc8086812f00144b4829b07f219943e784c713de067c1de40078dae09d2002c08707f219442948097000a114423c8006812f14a404383f90ca2115c24d8007889e0bba002c3f90cce021c32884c7000a37b41a840058a52001c22785f707f2199c04386510466132c26384c90366001404b840b0a4208a40c08249102637b442040978bee0fe433380870ca208cc26284cb09924bf425c885510ae216c8248841102a22241318de9049219d408981810b1e052c1ef84f7044e1ef404b80a5239213aa002c529000e113c1fc8667010e194411984cb099200043cc84b910aa215c4208815049213146f48001036614a4003844f09f217441fc8667010e19440c080051bca12e442a885b2092)) (q (ReplayFast.packedGroup 6 0x10c6d88027047e153c9b790cb243a00c42c3918d1fda09d42de838907ce163c29a87af07621b9c14580250d5e3c0a021c5e721d613f43c580010e720c9c15883990ee21eb43d782c504de010c14f426f80524c042be918d1aae379c6f991b90d86012413742c5809614bc2938eb0856300a427e875d064e09d42de86bd09ca0a5437387af04de0a7e01f833e84df1744980857d231a37ac6ab8df31bbe1be46ed82eb12a5095633580cd004203fc24887390eba1e2c2f6863d0b6a09d42de87bb0daa1b8c370923f00ca45140a3c00f09ca0a543ce91a7067d03fe066878b004219ac31680ff277e197c3a493b90e7246640f281470387454490c414783ba07943a4878b0e7247340a38103211217b4273833281ff19ac31681ab156216bc7d280ff1e31051e3d080f1004d03362e8825509fa11141738f79019a0d1c8fd87630f0e1e0c7c185bd0dea3e0427987250eaa21ba066c29f004206ac22282e71e26024c12a8f791bc6200c27e85d105623ccc03384f510da22ec06682db00ca41c432f82f9058903362e88f7909fa3ccc03384f510da22ec7898171232a12446f183271716051c61292411db200cc0e187bd0f0e1e0c3df878f246e3e0c2de8e031ed63e04139826f0e4a1af422a80cd0e75070e08985d11ef213f4799806709ea21c4404886d11763c4c0b885f50c8616d416287cb0b0a12542c785350b761adc0e142c5864e16043ae8f7b0b7a165416241478ba23de427e8f3300ce13d443a87f110da424c7898eeb00761ef42f2858d0b16153429a8533028e09cc74986b700520a54163403b8ba23de427e8f3300ce13d443a87f109223c4c2fa93a10c7a16d491087570eba014c2de85270a6a14cc3dd8f771d261adc371803b058f45a404242b19ef213f42e885e900021be4279886d11760b1c03282b0858f17a46f1832703ce35e42c085831ef646342ca87b1058b1a3c7c042b18ba213f47bc85e900021be4279886d2126179c8998eeb22de051c7e7924d0b0d051e6f184fd0a4e14d47bb8e93156e051c7c28ed90f5e0d14084429f804206ac22282e71e26024c2488de3034a20e48fd810f246e05ec2664255804206ac335844505ce18b47be8f1301ff185414f409387de28d450e818b151d0086010809306ae075c3c5866b207e17cc31085af01fd043e18d810e820b2a545448a4101db126c8be40938042041431080ed034240fc12a85ef0be618f42da87870e6e024c115843f030616f42a091d12505001e2c2853d000e150a076c105004218849f0848f047219ac12a85ef0be618f42db9237056216740c1884d07c6421413980ed10c90ac62f785b50be638cc2a587c304ea11c48958352820b19ac12a8105207e16bc15887830f0e198c42085bd206e080a158c66b207e16bc420921b0b09041633582c51042301c12a802127c2123c08292d3156203fc3318183109a0f8c842827301e6162c08982b100d60b1a158d1c50a9104160828da281ff47ec4108c0700424f849698ab10306213484280ed01fe218415880270bea190c910930b0226241403580f3058f1ecc52242b18b6e17d212ac7f3004105d6754849b094229ea010c66b02ea123c84282550c5a198c9c182b10f161e0c3c385e507c616f4194928304060084173884e8563198c2fa86430b6a16dc3948549108216343e5858500e6119c299870b0b7a36a41014283822616ea12ac175091e17bc2f9863d0b6a1ca43c383e30b7a397410141a5888a0b9c7be4175834a179c2f4866b0c5a09540ba8df50cc642140d888410a92162c3e5832900ea14cc232870b01c6080c3b685bc834b21a427e825502ea20843ed82830f161e0c3c385eb034a42ac7de80710d6a1ef473d83291079069619384b51b560f7c6dd81a500820134027844505ce3fd47f09001200a3abc16386ac850709542f691cd0c7a1ca4158884105061632434c8210fb619ac81f885f8b5e217a12ac66304a9219e2d78ab12055217e5588fa484ab123c12a45bb8cce16ea428d2210be9041633081050a8e1d9a410c8210fe6217c2fb85f310be17dc335882110a2213484280ed207e060c3f98663091e219a42fc82110a2213484280ed207e060c3f9885f0be640fc3f98663091e19ac433c3e304e6219607986e98a9617bc2d785b70dd1217e41087f30cd6421442f886123f640fc3108ab10b5e060c2fa86430b6e48842c2930b0a9209d42de806b00e603cc94187b314fa1b8c18648618b6a17d242fd03f104218845588677114e200433585af10a2213484280cb03064f84331848f0f061e1c1f182730b7a03cc2c5928302261b8c0ad8079067a1ecc18d90cd061a29f23f9c1d503961fca429c6771142412411892910cce4e8c131849b252921469c988218cd6208442693831bea1ca40ba87fd05ce11142f7884f9e66198c24783270ba218b427e8f790bea019c27a87830f0e0f8c139886d0b7a3e0c35e88bb23d63e02426c741255a4a0a425c37915f520861db882110731f5c92a482190821ce41f59383030240fc41085950fea12f45fc8b25082e199c0da9340904321043359383033a42142a480cb0cee229c40088211f363e942c58fab0c5a044c03984fd02b64aec7b748218cee210439c83eb076e20844509049097a20bc1bc893d15f5208633b88a12092210439c83eb076e40fc93988210cee) (q (ReplayFast.packedGroup 6 0xe65f7860d15ad0096335807e801f0094007803b0c4200e49e58fbc80cf074431080c48073009401d862100ce00e416d80650e92197c3de87631c16070a01cc021004a00ec0338621001e4f2c01c858f01fe040c2f987bd0a95040e9e592cd0ce606cc0eb81030efa47ec0ba8a4c81ff18cc3338a25147e0db452440398042003c012803b2796188433b8039035e17ca01cc025007618840eb803880cf1244310823b03a212d453691330be618f42da85b7026e1e1c3c592370b7a0a0470187bb04e61b543ec403b80761814012800f0076019c3358ab10de1019e60386050cd6219a01dc00f180e0084966802502b600ec0ee81e50a8e1d24838865f00ce0214355928920a640742ba80f10b1e009c33b88a3115a205442e817b0faa03fc3248223012201bc2f282e5080a000408283db1fad07960078c0700422ac433b81af001e00ec6038ab10cee22b442e81e51146221440a866b004216bc012815b03ba4b3400081ef0bea015c2d885c683df07bc8ae8a8b147e1e4c46a41ef8eea28b20f2caa3151e03b452441dda59a06cc2f481d723f605d45128a3f1492156452041af8efa1e2c081417b94622aac8ae8a8c82b712440078c07004a00846f881470a8e1d24838865f00ce43d43bd86e30dc2056c04281af203a17cc20487bd0b19056e0e581d50dd636c490541478cd6217a081c8a3114a22b440a87e510ba03340818109945e45745454103820645744808a8882074ca451640cd954628d44808a9880ff2ac47e9401f8cce19d49ea88a126a22a52007c00f0c0a01fc010803b001e151c2a88025003e1884193874920e2197c35592ad2512414c042901d0aea06bc06580f10b1e1bac01380cd0bca1ef413986491cf21b8c6ef8de70faa01cc4b8869c819b17dc33b88a7100218848fd85f50b6a1dec37180cd044a01e4048806f02b64a442028a7d2216046417287f9082e306a066c223019a03fe07f81030a064f62081cf9f0a3a3a5a07fcf8b1f22144474a40cd914241240588c9f27462f8a058c379195901fe00780678206151c248874920e2197c8448e2709ce0d0c3bd846f21e900ee9f08024801f009400f86210bee008419385d10cd62ac42d793e10ffe12447cd800f09d63e3401d8f3700ce015c3c387bd0f0640dc2c58fab0b7a09cc8a186f51f5201fc35e84fb0e4a21b445d873a80af3cdc7cd8491000247ec2fa93370c7a190c2da922110da4c2c2de8c2521263ea43dd8edd1e424a249fc403b8c42075c10d82191ef61e7c74c400f9bde0044007919923f648dc087400f828643bc00791a71875007e00f8605003e151c012802100ae1d24838865f0d564ab4042803b0be606bc3de80b11cf2102480e4085847a3faa02ec045009e089a02bc01f0a8e00940e581d509221d2432f803b0dd636c407891ca807741c495686ab0e92040c84484e701621dec3b485ec803f00ec875803b003e009401085d1010a17bc2db8fbd1f4601742218056818b17bc2da8643022244cc25a91af0f56027c0034085971617440e581d11f7a3e8c02e90a110561c7202ec4fd03e60b2c0548ea100ba13d443a87f1010a482401481af1e49015e1168229013e06ba01dc0250076075c197403b804200ec2ca87f519be2e446808d3b08ea4574206915a8077007c012866b092200e42f785f30c7a190c32285b50b6e1e1c3df92370f7a163470185bd243a09cc3dd80c50daa02c43744039892200940e58039096647ec3b187870f0605ec02185bd047e19043ad82810dd61eec13984e5007500e601281d103aa00e43df817b0f7a031c021864703dd010e3c187870b7a07440ea81cb0922487470190f1063a36c41398e7b050213943dd803b8daa150201cc66b004200940e881d5039606cc5c585ed0b6a0e6c01c803b0f964bcc23381130286309412f81af2522124433c8e6f067616f418182f50e1500ee2f685b50c8a18f424885810eba1f0413a85bd243a1eec6d886d5028d00e63229221018e39543e0921c803f19ac2d78ab1004a124400f81d70e721e2c3ae937b0be216d47d280010b7a1eec94487951f4d007e33584910b5e2ac401080251bde3e9401d803923f6043c3c38783246e4bb42de801f002208a4113810908860c0419f403980723e9201dcdef092200e48fd817b021d00e63eb838e8063174427984f50df2019c4054025804206ac2e880cd07a2466439c93b90f16000407f84fd092200c4049802500ca16742a3874920e2197c6b581c30aea079433f87690be900c63ae83271e2e1be4279886d10e222ec44087810d361a443b285bd0e6a3c7a012c021171609542fb80cd01fe124427e878b00021ce43ae93b923320f440d58327004a17d42d8863d0b6a09d42de86bd0f761dcc36a86e30dc20cfc61292210b1e14d433b88a3110a00ec02181dd007200c2021c5cb1e222d4478a40318bea488429a80010062077201dc2cb089245a2018c5f5244214d42c7863d09221eec3b985f709fa000419385d1220a42e4021803b0f2e3a7477880570061010e33b88a50fca102c02141dd9eb63cbc7ac8f6111ea3a3a021c8b30f521bb438840318fd621b404284f503ea3cd2012cb8b09221ce43ae84af277246640f280251caa050c05b823f219616f47374025804a14cc29c8c3a804b07740f281b30bee19ac87584910e721d7425793b92332) (ReplayFast.packedGroup 6 0xcba199d08527063ab4855432f821a3b741538b4b01a6035464142d98e721e2c16c40c5818a192216ac05505aa118a194c43b09890b2616485ee860703cc38b41478c5a051a180c7030b790be6162871885eb188416042e5863e36f20f7c1ef233e001a16cc36108090b5639888ec859b3dc47ce8fe51f6d0b1e30c8ae4819309940ed84db0a9e0322162c7010be50b0e1ca85bc8583150c29e86d722290ac62a1853d1abe470213ed149215e1c1c9d0426f84364efc2d787bd1cf1097e389906c80af17cc02b85ee84ab0a1c364421b8b16488410d42238b16161c3de91cc84371ef42fa421784d2076c09a41ef8f9e001a0eacfb305b23dc20e8c645018905ee1438d0720d905d69bb933d05820b0c71b416ba68e43da088cf711f3a48ec77740c58ede11c2039c5951965019e17384451dd5018e3ae9314808733546908b830ab233d2018c6b52155003e0628fc2800f010c0078007154d00a608888e50f0609d2007c0290c0a003a012cca927462fb2010c60b1a41003e0148007001e0e7401083270fea00947d884fd1f46018c7de85350a4e00c47508f9910da42e41d28f690522054c0a68ee522863bd2031c029004a00845c5800724aa019c38e4029808600a202bc7bd14a100a60038aa700524f84003800f00ae41c43bc81d100e605ac03140738c420752031d3e1000e0e3c00790710ef21d241ab81590f96119c0668e791cae044c8a8806b00e6214a02bc00f00520d5c9f08007004217443fa8b8b0e3a015c27e86211f4a3e7403185811f6e1bd4279886d217209f49bb8f71069e32a2031c4fd0ba23bbc03184f510da21d485c883504fa38c47ca8f7114e214dc7d940578cd600a49f0800700422e2c38e87f5001e16bc14f81471f1a19ac2d7800f02ea044c02b87bd0f06088a02bc66b0b5e4f8400380211f36015c0d9821904be3a642828be282eb3bec072407199de33b426a8cea805319ac0078071000e4954335800f00421fd433b88a11146412440a802902ea4e8c6518b5d194226ac57a417597ce2cdc56a89ab17c903962c5922922d61d740ac8203023e16f2014c17509fa44cc072919503b64ee46dd8fa51ee2160409b81351af200a4148821b059a3d7a0bac5af03dd05ae2cb8d12828714ec0228542819b122483040698e821d1c715827321a9001e003804384de003a003c0070c0a01a2003c069001e41c43bc81d10eee1d2432f80070bee008412a92cd0a8e0564163816b0f96010c234918d107e044c0a18a631cae289452080cb02f501a600385f700420954966800f0cd605d431080250b5e2ac414f86771f1a0d5c45188ad102a21740668217207a40642e280cb1f5a1eb40348ab4842f28cc26a8a3082eb003c12a800702ea009427e8fa3006221b485c821721d60b1210bc39d064e0b2c1438f6904fe0fec3628f990a5a3f0a0bac66b000e17dc12a800f004203940ba849b093228f20bad2cd02ea298c75481130366085c3de8e7b107d085e2fa93a10c7a16d40ac875d0b7a4bda0baca49141a4b4451240e58c5a4ee48999195026e17a407280011af20a440ac875d0eae047c2de805305621c5493a887e800f05d40038255001e00849f08357042e3ef40218c070de61fb493e80650cce044c131904910aa240210bd3e120e21de40e881d5a0e21de43a4854702b217cc2c681d50286454472b417584aa1f74003800f0cd601c6838877903a21ddc163854702b205ac16d93bf03ce1632021c497093229e200fd16f21d9001e0038fbd04aa4f2a003c17504aa003c9f082e5000e1efc3de87830f0e16f4244801f1b52080c139863d1cf60a4c2f7807122a20d0a00fc7830f0e16f4235846f063e010c1aa8202800f05d412a800f05ca382c1ab93e100424b342f685f3239a16d40d98217000e38c416a87470b7a09d4985858f003e28f47eb927d2011001e9f092cd0152001c2c7801f1499085e0d9835727c210fc10b80070b1e007c94842e5980e051a16ac489204239bc8a28a51052609d2162c4471f1210a42098a0e82eb09543ed8fbd001e17440a384fd02ea3e743c587bd1f6e1bd4279886d217209f41624175800209543ed814709fa0084966800f0ba217cc7ce81b30df213cc0ba886d217209f494893b9058b38c42238f711efa0b54507427d873a0c9c16582871ebe0e9413f827d1f1e1af401484f0853f13a43708bb285171d1c97b41d18f7a074212ac2e5001e0a7c17282c5051619441dc8479001e122412a88a3115a205442e8e13207a2fd40c6933115b20d5c5ed42558ca20ee45fc859504aa19da175c6331f950b961458651077220bc162c26b058a003c163d1950a8e08ec32f90710c92056485e42c5851611e49dc82c5114622b440a885d1c260b1a162d3b9051611e416287d70cee1654163d3311a010b161458857102a194480c81570fae19da14fc763050a1de4838428b8042003c0ee826f863647ec3c387830b7a1d6c418827284ab47ec3c387830b7a1d6c139803d1055088e3c385bd206e235c101421b873a0c9c8ca85e901ca3e741488d331ebe208c13e41ef8c5a3e920f2c65f040507761bc8b6483a31d0c13941c382be0a120d7c60b129d05ee20b92fc82b71e2c20241058ca20ee2081cbe71796457459b40ff8ca219345be40c58a063e8a03fc4110f49011e18d804680774ee422282e71f11)))) (q (q (ReplayFast.packedGroup 6 0x12ac52c404383aa30aa01dc49b107500c620e89788053124c0ec401781f2094a003c007005200c400b8b250076013430c858f0cd618b45fc8243008500ee00b8007240e2ac200bc0310052005c0f7803a802f005c13780310052001c026858f17f210b430c82430141013624c849b178100ee02b8a4e802f481c00b826f005210b401d4017896a07bc3318fe90306005c0f189390f161ce409a804d0bea1d5c07985b502e500ee25a920703de00ec899810d2772085c00b8dbb029a3e22137c0311649010e53191ff1d5100c613e80430c9e001c2c88029051e00c45f98619085a199c72d8ea9129e044c0d9847708ea11e463e8cdb04de2e22018c0070b2a09c4014827d00620a3e24c849b179100c60218029085a186413e864f000e163c0508bc9051e2cfc01882c70e7221045ff8bd508ea3af42e6811080630b1c5f0842d01f2094c0188127025a07a45ea8bff1d7a0e2c83483a88063124c331858b10820f8c0188850851f4b445ff427d800e1654903827183de0a9a10dc4971b2d010e003858f005216442ca864f0436010a134c9011581010e5118afb15be2c8424c804304e22c32021d0eb04d2010a138cafb0932105c05082698c162caa050c6670086253c72d8473022648a4050421b800e16549038a22833f183498c417788ee04420a1d08f0975044630c819e81cb194423c894e8143396c7548113036605da014cca90052001c58c80e521d62c643fa8bed154e33d4333861921d206d420e881f1022082c690818d01422e0a072c58f17da346c25086190c9e010e7548e5b0366044c10d4029800e2c6425a858f0fea010c4728d1b154e1644689813104ca00a491485870bd2497c2a7814309b5010e3fa84b50b1e346c55386190b220fac6898b83026204441328939036617a467a8d21008610740728f4d08fe31da121c64f0447193469d41778542488413885f482a713541e94007800e054c57b82970446126c333861902ee19dc23b847508f2228462e8c8f16be412413082630366044c1374153800e0a5c0a983711905054e14b8223000e2c940a9849b1a021ce40bb847508f2337c4208b9082a7199c9f540078486088c14b81530936001c1348c6084870a5c0a982230cce193c33a88ad10ba0dd41b8849b1d7a2284824893d04c206cc0038c710f1612bc63487e11831001e11182970c9e4a1c24d86670cea054c4509049127a09840d981130cd6001c13e849b04862de20a9cafb052e088c1b88af30c9e4a1c24d86670cea228482482610366044c335800702a609f6875878b04f9054e33a88ad10ba054c13782e7097211d4582426f90820a3a111c2231792088c13781ef175d09be14b822304de0b1e1b88bb884df0a5c24c8223092209bc39c92a10cee22b442e8adf06ea3af45d68bd508660e441438159078d09be24c8adf06ea2f845d684150c3205dc33b847508f222945ea8b3f0fca0a1c420826f1c461a9a14bc223052e07bc1638ca115ea2efc53d8c5b0c9e199c9d7867516ba228411c866309264214824899125e243a40608c971d4a37d2163c223052e07bc5d782c718e60dcc55042c78c9e001455342979952088c14b8bed09421e2c875866b24e649542dd8ea9022606cc13ec27d04350a862d2858a852f088c14b862f0c9e2c445f293eb19d90a5e5f686670cea22848248cf521d22c62147c663107d09f62d293be84df1df43c387830f4a16f41d1426d966e303c5e5426988ee05da12bc37115e5090e23c81768447088c903803b80764ee400b42238446123490382431fd2005c39c893906b63592121d3b922660cbc00b933a844712d447b800682ef1864216930e82a72c344808acc82a312343bc87b482930a3c1e641118b4a088a063c5a50b09028684280e72656198c9ae89e50db61d2c2a68757255a081c096858c80cf32a41b98c7680af09b41bf8c60802f028400b811303de0b445c580570b1e2ebc2dd9287253d015e050801703ce07bc1688b8b1b8e044c197815300d6031c3de85f30bee2ebc1538a630fe9005e050824309fa07bc00b810d00ce052429a80571cc639cc16585b70592044441c87da829307bc52a82a680cf07bc00b810d21de0a9a00bc067091a028412181ef0472198c1998991210a356402b821b002e153c06085350a6609f42c687c107760c441b740a1a26608ec033824309fa07bc25a8dbb091a05240869195042e053405085810afe35e43c385eb0bd219243d887af225e3a1c14b84e507961b9c02087151cc20b1c16640a1842e46540a88d5f02a602840208157a23e1c620a9d2b1054d0546246823b028617a46bc835b0b0605646ca918d04ea1ec414b84e50dcd053627e81ef088e0b2c050828d061a0a9c95885810a6620e4166414983de0b42033c24303de0b9c2228153175e019c0898dc724823b6433381ef054e37d40ab8b4b17164a1c9d7800518b5019e1b782cb088a0b9c7bc84fd00ce48ec7b5836f054e05340a481511d263b647bd80a11c9e159c2c641358cc6124c11d826922ee04d412980850a9a05da0a9d133088a0b9c12181ef096a0b440868ed9042e0a9c1b780a102a63a4a026c23b0a7e15042c0857f273235e2024c2a1009a0124129402d805a095a134c03f0f35090e0f7866b0b5e2ac4121832f05a20ccc1374243896a09a4558866b0b5e07bc89981370486) (ReplayFast.packedGroup 6 0x180c33988a3110a4cac2148a8a877b001c1f742c98592193c00383cb077a1994301867311462054209864f0c06199433988a3102a22848248013022604bc608826c87970b24241935305aa043c91a83e923f50ef69a98abc8593193c00382c9077a0fbc1e583eb084e10721e5c4af081624b21dec2c9077a0f2c32786650c0619cc4518815084e228444283f28797102c257907e877b001c1e583bc8593193c00382c9266a349433286030ce6228c44284091516193c214c3d3154510765e580391919102607c83eb0c9e19943018673114a2044451888504a606041388bcb07a62f9a1f7d32b15790b26327800705920f2c33286030ce6228c40a83ef0812104e5178c0f15151026301866b0f9e06ac04983fb8c4e3caa1f7c2c90c06193c33286731142228c7348885102a0fbc1f9cb67199e0a2611985b31aea091c0c6828887df193c33286030ce6228c44288151c4a2df41e9c77524490f2e55e8e691a490b2632783bd059219943018673114a2044451881504da00e41388c8d03162d72164c64f0cca180c33988a50fca12bc16443bd877a0f4c3338c02877b193c45188a5102a1f941de84af0c320b263e7813f0f8e1a8c34f877d05910ef65bf8c0f19a10eee190820483d3211c7f8412981f2123c7409099025206746d88d64811b03e4219828720da1c4c18e81e9011a0ad49a443b9893204421d4c37517910e8e1ba8cba86df29a44ce8a2e865f180c33593f283c306e40f042898b92114414442718c06465a0bdc28702f627841e5421ba1ba0f520bbc12f0ec21c9a047c12d011e05a2064c12d02ed00e62508aa8800f001c01c8b24818b19344a7400784e207bc10d80c90472001c197842d0c32198c2499383210a264419080c30966031432483bb1efa17948fd432f84e207bc0648239000e198c249908513224bc4190832e868711dc23a8c6484e3001c989821b019200e41dc842d0c324cac138847718da2ed41b7931884e3099425c885510b641244448bf90cce43a425d8cfa84cb125c24d8bda843700e41a18d1a8193086c064803904ca28cc0f7837f16a5099601c80c90436001c033826b03de291c1bf8bb484370d0c06481ef0072001c5508c7316f619449cf8815114609ac1d48be480cf11e432886670936019c339894f04e23aa2064c00700720d0c1d1812f12720324132842d077a086c42d8889025e1d8c2c5858f26390ef623b847916a509962588265036624e46398b7b19da186423f841d1e9a3452064c00701920e8a10dc21b09710e8e003803923320e8c5fc83430072199c1f783a90ca22dec5ba8b53093611dc1de43ef914241248748d008753199c48941e180f6106410641db9672303c5e740c9896204bc13281e103b624e418d80e1019212448538f72874b103c2e94353881e082a01cc00704d600e214bc497082a35ba0a4c37f159d00e601c814915bd05de047816c829300e40a4829703de001c333864f0cea0d0c0bb93c3210a0b4408580c30ec616321a1d135000d052601c83a50686001c1d183a923320d4c3278b19250e044c3b18663096643541b481490f0e11ac191844707c3038c6d64149892612cc0a490d48753001c1a183a50c9e199c33a88ad10ba228442383a915fe0ee4583838b0fee127c2dd81130ec643548bc83668753126c8be8b0486a7193c333867506a6228a1d2c3430cce193c1d1867511460e341a9c81503210d0e003859107522c820c8caf3133a2b320c2c191030a000a197c2051be905de451881502ee2674505837f158905de5088ac3020a2bba01cc03902ee0cbc1a181ef17720dfc5f64343807207bc0bb832f071a1f3c0868352865f05dc01c8a4c82ef00e40f7800702ee193c33385950cea46641d24177807207bc32781770cce07bc327832f122505de3338a7502ee2a9a197d30907490816255913682ef126c0bb4039800e08141978d8500710cbe456885d1142211c1a183b9065e001c09991fb0efa12f41b5841522aa0a8c22683e087bf0c6c3534343a13608145f64125824a04ac01342058c9e199c489832f0772199c450904921d212f20a4c369277a1e0c3c3803708d60c8c6b881e901c605220ffc37b1861019e23c820500ce264c40981ff26a1081681e847900ce08144c9432fa136001c1d183b906860cbc40a8857167e2fb41edc90117c100e609987630cee0a8401c43438c9e199c1ed86730cea0d0c1d4c76307510f6e33383a480d31244259831b1baa01a4320805508c61cc407a90410f76227c149877702bd01a6259831b00d2494482080f5052620ca1e9c64f12250ee68cc8006875304cc15043a59142228c824881521d20d021d1d353000d0e6e218904287331654543436f8c9a31fa1b0cc8f181e2d7a1a9c3531dc90d568a9909886a7035c3c6434f992a38945b2427d8c3209f21a2c5a51c6500e630a80388687164430c8b20828f19ac0a3434196f22674638433b81c216f41a0833f063e36c414a8052866743642c6432f9772267459f43118c3218549b34007a136001a164c7cf0b7a2c746e0931e852f1654511427d8c162be2138c1f71d9d054e308815284df10b41d441f9893e1382033c65103f1015e033814500ad085e32187fc83b312249aa401d887e00720eac5f927ad072e30983d2817f072c05f414d87e642b202dc65d00b504d60f786ba8143)) (q (ReplayFast.packedGroup 6 0x2dec3e7803921422d7a0edc031000e19440ed829d00f622844519049102a303c13b429d9a2e019c5fb41db8ca200c400387cf053a01ec451881503b600e48508360853b2fdc333899519b90a565fc8f491a3509de6668f4903b5067e5fc893319bd051e24f877f123504c60cf8d36825310849f6411187ba04a205dcbcb166e3b5c5f3407b8cca4f9a018c07b07d601ec018864f000e044409886650c0619cc45088ad2092211c42e8f49028e12f425782c717921d8c13b80bb05d109de5dc837b175904c63278619085a300c333849b129e11dc6444111892608e432781110cca180c33988a1114622b48248847110a21747a48147026209dc10dc31b0966086c0874277875220bc5de8ba1147a02345dd83d31785044625b864f07864d4c2278c030c3212dc1e186672632044423a83a304822de4673808d18a904de02b82a6826319943018673114241247a488ad10ba211c120849906ea0de40888ebd175a29342268bd51fe202345bc407b80f604dc018864f000e2d645cd86650c0619cc45090491e920dc459f826b16c901ee0188137000e01ec33293bb114620544ce8e6b026209dc1358c5e84ef01ec9dd88a3102a26740338bb8826311e413b407b88f212dc1e1807b0262099c1448c89133a205c40a88110fca215c7178cbb23f61df40d984b707860ab4684842d0f4e02ec1fe83f1041a1c347b18c5485130dc464442778c9e0ee209bc031000e09dc32786030cca19cc45090491e9222b442e88a3110a2054144823b096a36ac14a834f026e2d9214ac6030cca19cc456885d1142211c24c83751d7a0ee4226847916e22d247f8856b16f10a263278b3f08f2384c0888a4d26a60a3a13bc4b707864d4c5cd8cbb085a12644aa8d4482af0cf48b287ba828f125c1ae9330826f08ec23c8e13051238bc65c813720be2a7209bc4b50476055a05bc4991d7901ee5cd8067180500c601882c300f602dc1358056816f0b0c835864f00620b0c03d80b70c06165433286711142223425a8145000e19ac08687cf12ba2394313877d20563b9c8d780d701aa06cc4798b54816f051414e407b858636ac05b8dbb006216540a281350c06193c3328671114a204489991951c42051c0d984fd00f604dc3de8581214600047b7877f233504de1618277006205148ca81350c0616540d9864f0cca19c4450888d1af21df44798d20816f0b0c3278031028a04d430185950cca19c44528811114222346d5866b000e051409a8603092219948999195026e06cc05b8147059201ec14a42c98b02189c7d24295a32a06cc1e88327096a08ec6bc845d0efa0fdc1fe8e490bc6380c0b9829509fa13948cd8f6d16a23d5213bc27700610a7600386be84ef051409a86030cd6001c13b407b80f6281210dc7630a6247ea018c031000e09c4161821b07d6193c14e42c384e20b0c30c8bed0c9e199433988a1036e0b9444682c91a410b96327803919510b2670b88f28587001c1388d24853b199430186731142228c40a8885053a26745c1429d969e0a2463a42778f9e4fca138c7cf000e08de33586928437481c55e40bb826602ea094c4b51d064654899823b090e257458e835b046d02ee157836a80eb001c03a87cf065d01d63e781ab00ea19ac30c83fa80eb10dc5b6818f172500c63278007025201d484d803101760f0c54a86650c0619cc450888d03721dfc7248aa28177122400380f90436465489992810176426210dc0071a3a349432786650ce6228444680f90472086c25983df20ba0ecc129421b85920fbc0dc86a4806304a403a909b0c9e001c01883c3145e199430193bb1142228c40a8885081100c613884b50476001c0188157863604bc10d82668063001c30c8271096a12243278dbb1a4a199433988a5102200c41438157232a0a74205820d041601e40c083ed1abe09dc17280e305863f8a13bc4b51abe35e485b86b11b2209dc1e6415783662702018c64f0cca19cc45287e510222284423844719ea06e40ab8c1d093a36dc0188ff103021dcc6ad41578832083410580790302055a161c2c307990a7639e830884e3001c9a9864f07d23492136c3292085055e1d88d5f02ad01d6094864f000e4cd403a826d0cca180c33988a5102209c454a8a8b03720e94551427184e24d4c07c864f0cca180c33988a5102210741298181053a0b2664b803917ad0a760dc835284db01d455e826d04e303e4247919525020d52136ccf10c9e19ac5f484d1263101d632782c91a4a0a743328603063612cc33988a3102a09c498c826d047604bc133836300ea489c90e42c9878628bc8b88a8a853b349432786650c0619cc451881504e222844238cd503721dfc71291f7093a2d72138ccbf1c4a2dca094c64f000e0b241c881290736417c726823900260f0c5178a4327762aa4451844b102a35d45514013a0be0a74095801282530b243278007077a0fcc69286650c0619cc45188a510222a9c442823907221224257864f01f204a41f7825303024e5c3b99283066e0f1c205827117d9104e2d2829e87e70ef400383f31a4910261448aa287e7193c30186650ce6228c4428815114234841448b8287970e44257843307950fa630186650ce6228c442881511420fa414483ef97ce00e465143e996ba00e459b43cb9812038c3c482b721910ef698682c98c9e0b241c683bd0cca) (q (ReplayFast.packedGroup 6 0xc5607d85470b42101c3b342e58e8a079213bc7630b11099e2fe8f4c825f04bc685849719160b9460284b70aa203440f98b0b07d6265c5ce412f85ca12dc2a880d11916301423b842d07d62e7413b812f1272099c6a481b30c0e3d346a342e5896e154406881f305ca2c2c25b855101a2342c0da8c8b08ee126c4cb84b9173a21644088d470c26397a172c4b70aa2034464584771b7e35248cc835a8093124c331936100910b0632b91be80b3126c23a84210972215c4218775062e063c02c86d10755016624d8475084212e442c87e51022215c4428775062e063c30981532652135c107820b0f521bb41ba80592549055e42187df062a055a153c46508d60e5473b422f844a17a411742a1967a2ddc5ca896d173106ee21a81ba81a303446a042978c4a08aa070c31b01c107a60968026839b04cc2d289f4838f000c131419b88721244143839118120f143bb819b067506f6248831b067a41d42598dd50526227c3af87591c56190410140d181a2349a04bc39109221e2409080e3012d05de18f872e81c31c9c47e84b1025e071c0e6817701c20d520ddc391165103461ae935301a2481c60240d1a6562e740cf80d11a1606ec1538d4900c60c746a341bb9a16105c9958b9d197a126423c865703f24cc497e8d4910ae032c40a88431e0206046a3834f19d20a740dc8c5702ea34d414f82a503d103469958b9d01a243ac1508d4881a34cac5ce8cbd093211e406883571a8e33a4211883722b9034665e84991a92034406dc37518ad0346334932b173a11e432b8a03028a0b2c0518439052e33a421192fd00763a4c06d80d1037a06ec1a941578922055a0dcc5a5014a18840dc82c10f0e0b920dcc5a5014a18848e681b886c73efc09f43619c061e24071434f832a0d3a064c5a501910d760cf8c8b240e301424d835b02660d745ce865701ba4bf41bd841706d6315c1578d0a86bb47ec3be8663210a4e0c82d818105c233a46a3812b0846194c3ba8d3509aa183c36c85ce86b7322c1b88cbc86ab028c0b2435388aa0f620d1c19b0346009a1a7c77513590cde331905b26ba4b644f2433583663962197c43911dd0ca62ac8d1e863b15646748fbf05de1f143c182730b7a130a177c75702b209d4139811e84bf0a1c21f825e85d30c749a542e58f060e0c2de8e5c8593105c4cb42c38c420d12153c96d1a8d0a8609f8fbf19d20a546a3429d892210fc0f041f9882e07e214bc3cb07220c7c70f41519abe054438c42958b6617ec1b64291885630ba13bccbd06e2349a132c291004d00d601a861d0c7a18fc19a868a84af1c0c181424f84ae2c620f6c48d049d07a626a8f6c83c31b044f0825483bf198c26f819d1d0203e411c84910b4a45ac2c587c10eba080c2de8d95011e36c20edc5fb230d067e0cf8b30825704ac3b182a0833f02ac0cf8b1915e60f941b88afa83730b042c2419f8d2a2bec58c839f06f2288a049c0931e25054624887470daa1eea01ec4910e8e00f2098c31b09560e5a088ceb7201e3aca018caf51096284a00bc239091e043a00ac075002a090408881510062001c33581310c06005c5bc81b91d46346c0cf8ab507020de462885c31965005e301866507d6077c00b81db03c203e43bf81e90c62051c2f08bb5112611dc14b41e9882a125c98c894f08ee2ed20f0c41504a606049a0820b17ea20343bf888d26ad076e301826517c9005e6768bdb085a36fc9be84770302005c636413199fa0fac30c8bf707f24c6200ac031172207a403a8151000e04c4088803103b646549408d87096a3a0c6d381ed226600541e186030cca12349dd88a5115a20443f2885d05de2a849d881e118e630f414381d9079a102c2b941e9826212d4088803103b63a0c8ca80070786180c332823b00ea05446768b75152e4ec463683d506f232620edd207026304440a88031000e04c430181df03b607a41328b3883d3180c32893bb263222b44858be483b733b45ba806717b504c614e8b8c82230e3400387cf02221f3c5c581510062001c33581eb03b604c430181df0c4e3d4a098c13117ed076e5c58cfd16ea33ec5ed807b031a2aa4451844b229501d60ed83eb00e9076e0ed838d0062054400382e704ee180c0ef81e919862f3c132c1470c624c620f4c29504ca24cc75e8bdb10aa0e2c0f4429597ca4504676427799fa2fdc66e8d17036a199c23a803a83bf06e40db8bda82170304085419f99060dfc55a407380e629fa0a8c15107d6077c0cf8151047200c40038bf90c3234fc13b905f052a19349398c7f08ee36fa14ac1b70cce19cc55488a10936223468a8e171c9109de15390491142090c03d41df82a2067c25784311259067e003803103be09dc14a819f24e50a9e7a48ff711f10a56003803103be09dc03d88a120920a5213bcd1717ee337424d86671d7a216c444868c83bf0e340a8c031000e077c13b8b911a7e4eec451881502a239ac69d41519a3612346b287cf12ba10c4472872d0f12048407181510dbe341a13bc1df00eb00c400380751722194413b807b114620546078cde84ef194468b8cdd085a46fc712818b0c32126440b8cb110221f9a0efc03103b64c345c88031000e0a749dd88a11146412440a81df1e9239ac5fa41dfa776228c40a865117ca2aa42258d751a29076e018800703b62e3459c8b6b12662dec0ef8b6b1266) (ReplayFast.packedGroup 6 0x19449d9881511464c1208fc975195102763268b6080eb481c04e8a93023e01d404e806119aa13bc1bb8c30823f027408f8a92818f19944d08c6880eb02745828075018e12fc00a40c7813a018466a4075813a018403a8a1502a22a2a03ac09d160a01d400a809d096a018414d8c6316ce18649d8866519a24ee466782e7018d01d604e8061023e285454582d700e9047e04e837318d1027625a88f700b212d483d815300c2016455384b50476053c9f083c3096a36ec899809d087e047c621409d83fa05fc07f9305114a1f94450888d0c0233d4690877f06ee23cc62181b30139053e2b58684813b07640a781550ee602749c5830e82a7016425a907b026d0166903805882a30a6c00a4059a13601620a6c19116490166030813703de0164097c0151631047e1bb8aa681b731ac30593b081a317e49d840c788fe38f47a64061a40e0182053c37515d501a61b88b5880c301a403080c700d2018453b80a718b204d430081ef0476194423c893b114620542af90190ac2323a063c3eb16b5029e030806906fe29da030c069150e01a4030813503de08ec0539393096a2d9430086511276228c456881510ba384c80c83811202032c1a88c990ad63082053c06103de016400a884a80d30de4549837900d2018425b81ef078619949c992cd0476029c33988ad10ba0dd45308a37120212d42b58a9c814f12dc30083c280d30de403081ef00b200545114061896e04da02cc23b0cbe41c42a3817d2329014e11a81b5069209741a6834b1091010e82b88db240500be2d0934b03d2059a00fc66106290036008800d03e1004e09780fd240e004c99a812e80270164009801f01a207cc097831b092212cc0348b0b03d62b740178dc9088e35f46ca85be805f07ac2b8401f80c204bc02c8013003e4cac06881f316160134021802e809b3efc14384910f721ed422f88ff0c821ddc70187c90f8e1c14029404381a204bc02c8013003e4cac3a080c7009a038c03181f303d60a8406d831d1a3d007e00980d103e62c2c1ae801f005f2fac59e8da112aa2ff200fc013025e01641438491003e1eb41da87770ef238b447f833d08de363c0178d5f008500be15c88d0803f03440f9835d00262c2c0978059050e0b2c1ce8327028a031c43f92f71c5a23fc7f1863d019603d400f81a9003223440218307014e06d479d8f3f1e5e3cc474686c704fe4eac01788291e7a1fbc3de85f5264a189c30d8f38814f33cc6d08352808704bc02c828701a207cc186815d02c6029c14f862d0085031e0978059050e004c06881f309221d043a3804d018e07ac00f8273023e0f342de8465072605346af8e730619031e06881f3018e189c06d8f390c0e350a063c12f0e8203440f980c681b707cc3138f390bfa1aca026c1b3025e004c06881f3018e2b72009c059025e004c986804c80c3349c06d8cbc809b0164097836301a207cc02c84af025e0d74030846f0ad6366c026835b17d5013606881f300b212bc097835d00c211bc2b58d9b173a013409780d100b212bc030846f0ad62e7418f839103e605440a987390f160a2c17781590c7a0a4c7f185f5067e03d4876415381a207cc6cd8059025e189c142815301960cc47af8d47031a091c40b88151022215c10788d505c631020a8c4af03e61d1c0e487b10f5a0e6c00081510c4e054c7dc4061825e124403082bf1152080a142c1f30c4e054c7da82c11dbd013668c804d05090b062ae855b1f1e104c7d24203895e04bc320864702a237cc9e385a5057e05dc9858202857f1d043a381c908da05ca145c73905de056414541cb8cc64a0c10183c10f120afc917415383e60c5a02cc12f266a01649a9812e80b301640a9835d19e6334c1948b8082a701640a9835d01a2331c20a83a482a70344210835d00b207cc2228354818f1d1c13993bf0bea190c2da8275018d016602c8d1919a603440f9918306ba2e0423e8657181e205c44387e51a3e054c0e5833b0c26385468884d30e1a01e42d2853e80b301641ae80d103e6460c16093b906b72f1c59e83a317f90b0606881f323060e94160835b17390e965b78ce319260e8e24c8954858303440f99183173a195c8df84530932211465b405981a207cc8c1814506ba126c02c8285171d016624d8059172a0b046714059893625545b1805916dd0d560f981ab06aa3c4c8848b6e87371eb43c5876d02e509361268181072f08a411280a50c490d4e5bb907719fd03461cb812f266a034207ec0fd0e920d4a1cbc65f025e0e0e07e874919f10d76995812e86b734e414a8d3c86ab06ac6c08f1280872c7c021412f825e426c69343538cbe33e219dc6130d2d07060e0913283cb029c0f24315862a4f8a18bc6070d65064e32f80a108660c5c0c992f685ef197c11c849301f64f8c2a385a105ee15da097c12f1a8209dc1ad428592aa34e20f2c5ab02cd070e32f84350722064c97b8dad062e02820c9c48d09661de419d400382e2064c00140eb81d61cfc3a281c304e61ddc08f40eb8cbe4bdc6b381e50ef21d7c1424051891a197c2a385a1069e0214093812d01d6009c892857712f6013c39f805105de09cc3e287cb0f5a4b221a7c5a122cd0cee3bb833b02be432486f82bd01c50cee32f83e321be048213bc13304ed0c7668181f91a850a462118290862f1cfc3a28120827f1edc3dc86db027d))))) (q (q (q (ReplayFast.packedGroup 6 0xe749a9802a80730e740158037029a00e416a905e811b000479b85db1f3500e60668037026a0234097814d073a00ac1db816b260a2284456904910ba00e40aa8d63161905561348ad2829b00dc335839d005612cc6ea81ef0c4e197c1568df1099104be01b839d04da00aa066c037073a00ac00a831b0e9203340de40238366008a03dc66504ee0f0a01bc48d006e001c1ce802b0cd600540b0807b09560e440a6823927864e0c1029127055a189c11b819d0642009c15d81cb1ee21eb43a580f30dbe3ecc6838f5f08660b4c0978ae0829b00dc0a6412f802a04bc1bd8aea80f700dc0b0807b029b0554300814c80f700dc046807a829b00540b581550cca19cc4518815029901ee00382ad002a055456f807b02ba126c24f8b0682c31f3c1ce90a1005500de1ce802b04ee00da053c69f0d420b9201bc39d005600dc0bf8310806f0e7401584b30cd6151c3b191fb02c20b2c01b817d0cbe03ac0c990df0c4e36446f884c9040239e42c280110566430c2ce915f059a15ec05680a682c30e7401587630a8e19ac0b0862d01661c7c74d8fb305e2312a0c8c2db0c5905fe3b182da82fb1984611820682eb16742a1416b8ca2193c5644163a296228a088ceb70222403c75c8ec082ab00540038b2e82a311fc3288248828f11ac1ca815f06c904fe18d84891b15029e3a2856d065a3ada046c39d04d600aa03dc5d1055a18c43278151161101866b181bf2092228499193050c6219b40a3402b80ea17440aa802a80732b546b18b06805701640398075005600e40308b19159a194424c84890cca174459581d50bf2228c0728815014e102c0f0823680c32b7c2508061165619342fc8ea922ae06fc51184bd011a029a030c4a10cc612242e8866b09a22c4c32681d50b663aa472d9157114640fc0df8113143222145888b0709be04fc0c081df0b9213545874039805601d42e8807300b219ac3018163002a181483880610ee601ec0b3803880f7013403d88a3102a22140b58375166639ac5d5416b966e3f9c5f34163a07e0052015c02b00ea01cc0b184a1049e23e482488a100724eec03480fe82c7016408f807282bb3aa40df84bc8057016403a813700e6047c015815d091a174415684af27c6093c0c084a10cca174401c81b70c623f7448d840b0efa49fc77690c88057016403a8137091a01cc015815d802a093a015c5d103d619ac9f180fb055a189c0c0824f028a12843328039036e23e43188ed51fba207c824891b1022224445082090bbe19dc01582ed0a1646920aac7cf046d050e30586151a61046e30a8c7a811f182c5ff407580ea012a041c60b0c2a34a2036c66100da03ec0b5404d8ca2193459d404b811e01cc0418155009634945cd848500ce2cbc32886670ce60dd41b888a318aa01346444051822606cc161404b82aa01cc047808302ba046c02880070bee182c30a8d3106e216940528c870a8614f436b84f10096013c0b1411d8c162e5a08dc4a10cce05d40038b8b14c63aa43398113023604740d988a3058620540a180e5203240f40198171082e05ee0f981c5100e11541ab89be82870dc45ac837516920a1c21f80a30462050c1894175869e044c53181678ca219345cb404d902a01320aec15500e6023c0418b830042194425086671d52396c33981b30226228c40a834f000e346c161899d1a42344c63b84d5053e344c1ab804d19ea05d438f8c43054a1c3c7fc415580b2300c02c8073011e020c0aa815d0932047c59f805117f22ffc305864d06ae2f8420b890125fa215c42d80cb102a2224026903d0cee06042c881b917e5058e12f81b882bb01645f6415580a2001a041c15d02aa020c4b98015165d05760ae82891a4905564b9815482bb4e4c0aac083000d047e1638bec81bb3f2c690408f811e0f0a001c66700063f2a039c01d192900c61cc80728007194424d86671142228c82488152076098c81e800320310076018917300390276328809c803b047c00e86010d99007602c811f1792199c018866b003a4e4c6548cbb16ca126c32881f908f224ec0728a631d523274451840b0856044c0d98815184e09341ff903d0146032c15a82b7030208ac0b4819b0c4a31842d580dd1965054e04b927e803b00c41e18ca9150e126c0828b6502a63aa40df84bd07020dfc1c88c27003a31820a9c64d197105460df8146824f10d41c8848d047206841298ea5078a373c0608304823f01645e4803106ae047c0479393024d047e018811f183e0d5c3338673115a21749c98ca9193a24045b241439ca64d3a026c43f01460a740bd93491aaa01343bb8300824f18543058ca3193632ac5b0849b082e029449b411f80a2023a062c4770189023e0f7813680633254018807589521f3c240403180b200c403a801515f501d632f838300ea023c5e48b6500ce2bea047cbbf15ea328c04786670285023e57a8c5b194626c45ae40758cbe123407d93e31ba2067403a858f0a8e1d9c0478027024e161a03ac48d27c6060407d827d0cbe19dc45088a32092221403a8ca30c9a01442d090f7194a134c0ed40759792126c81d81b315f623e44be8c9d064a32ea030c28705960c9c2a887490c4e3ed47af86cb04fe209c45e873b0e461c941e58fb703d61ef49a68f9c8063016409b8031002a40fc6548bc900ce2d9202cc07500c2016408f8c94829f) (ReplayFast.packedGroup 6 0x23c1b88b82811f0e74001804d006e4e4c00e80c500d22d3a026c39d00060164026801d018a047a026c39d000601d4300848d073a00dc0268435011e194400180751276228c40a92fb03020bec3bb83911ce200742508ea90366396c08984af0806048413a854d0b1901361ce800300ea1804047839d00060074250804d0ca201d42e880370cd6396c49d8ea90226228c0d981bf102a267497d8371030202641a78cec813310f41cb408f873a00dc026800300ea1744011808f086a007425086511d5206cc72d91730482174401181751146205408986510cd631dc81e901906ea06040658c19014608ac0b485a50c49023e1ce800300ea007425086511d5206fc638407b8c02455a026c003009a00dc95e8136809b09041ce800300ea19942e88059003a01ec5fd893b11462054047804d2762290c14d92c2811f0e740018059177101ee32882410cca01ec0308601011e197c1b882990b35023e32886650c024c149d888a324da2a5a03dc4a10ba2008c8ab8ea9037e299a026c6650ca2180498293b1115a242c520403986f62d22006c43f09160e44867815d03a6386c0134003806e4e4c001826b001a2ee2001c003001a182c64340238c02192a001c00d16b2199c3288673115a21744518815091a00dc011847914c640f44c981130302102c001839103a60f247a78e710eee0262001c105001a0d1c0a58989000631ba011c00d02d631da006c26b001a2cfc135800d011e008c135800d009a00dc01c8be106ae070c03d9305180501ee4518815133a2fe201cc26b092e12dc20b80e5132e199401c807b17ed00e60758bf880470034135816b17d900360068023172e1934305849b08ee199c3398a63129e3aa4456837b0226102c0d9885d169223bc9988b788047003401b936b1705003601b80390936003401186011a8a0d5c0758d05059234ea011c49b08fe1944333867314c6253c75488ad06f6044c20581b310ba314c48088ef1a09003601c860b020a126c23f86510cce00dc3398a63129e3aa445088a3115a0dec089805f081606cc446881510ba4bfc97d899d019603640678181030e003499881b30cd6027c0508d3f1a02008c62840a1838630e405181e5052d027e2e8817a801b00344778901153900e601c803726d6348201cc667013e4ec40a280390c2e008204fc6671f96027c4518815133a00dc9b58d1b1a4a070c4b68cf4813f1944451881525f6061c97f80d9133a2284824803726d6199c1a3835701d633b44e2849f038e0982011c3910142008c4c7400d806e00e40069393013e301c30081391579027e01b9173013d03168b98036813f00e49668037001a1234097826b068e027c06280db02aa05fc51741558cce19cc456885d114620541a3899d02aa24040758aa082ab2a5454c88fb0005036e5348a2914de23c400140c5a59a199c33988a120922af40b08d63152a0dec529409f807209ac51c8a3b06f6290a01cc037272600dc0068039018a49243058615013e34c2062c601090900e601b939302d6036c3338039276200dc0629249001a1234097866b02aa05f407f859b093e396c08980eb013e1d8c2d7858a8073036c3338037001a1234097819b115a217401c838118ed031601b800d091a04bc135815f0cce064c9d891350189066e0b38672818b0f0c062815582aa10ac20d859a8327057c01b800d091a04bc135913502c30f0c062816102eb24ec0ea8b5482c3199c45088ad209221746b180390856166a097c391086a04ba0afc26b02be155433293b1167d057e1358bb88237182c08d4139a492027e04f8281027204f4032810c825f051c69740db84d600dc9b58a9e801b00dc006843d02ea04bc3f1815f006e003421e843501b605d40978161093e0e3c9c9819305b6167417a419381fe043452a81130fea16ea097c037001a10f406d939302ea03fc0af86670ce6228c40a819301d604ba0c9c037001a10f406d939302ea03fc0af84350cce166c24f8e5b02262954075810c82eb057c33380372726003421a843d0816126c0be85f702ea49a423b84b90076215c0d98815044e060481e86f282eb00dc06d939302ea03ac5c54175801a102c01b843d086a4e4c0af817d020a4adc2fb8193014e0b6c88a8174832700dc9c9810d001a102c21e843502be05f42fb849b0966064c1418a5482fb126c33380e502fa28a40bfc37b144d05f6333849b02ce19cc4a788ad08ee21741c0803882bf00dc006843d04d62a7a06dc037001a10f413583c30c0200dc9c9843d078610d420580c58cca031454f815f01fe19cc45090491ac633bc06d8a9482bf05fc0be40c58cca057c06241938b1e0ac4558417f893619940df8ea90076193423b838114dd05f61c0837b14cd057e0af8c3312da30fa0afc66512fe126c754894f037e057a062cba717562e7c5d28497018905863058cee82bf11dc60541478722074c0ae81a28133057c25980990a420d9a006c03704d60584259848d0ec647ec00681fb06ce0da4384846b064639ec1f0400d8966089411790b1001a36440a390e482d7129483d803682c300dc1c881d3091a05740d182fb0eee0e4401b81d302ba068c7388f4f095602641028753057a1e24917415d847e0eea0aacb43082e2d1206dc0db16e5053632681d50b664852097c36f154100e66068c0b12022d0201bc0370072)) (q (ReplayFast.packedGroup 6 0x1fa2041c08500060024024807f005e4e0c9e1908501ce0b84375808b0306126c333847703e6337c068822d081600ec4c9885510b6412444482630226036c32680fb01061bdc03b85410f0e0bf426040fb9ebe3a6c7c7867704f6145c43140db929e19d4041858f0a7903462fb824301b90216017809917f10136332804c80ff01fc24d866708ee000c042864f01a235140728ce681a30214327847700fe034406d80c78c02031a068c0850c9e01fc06886010c9e037623b80c78936031a068c49b000618045318ea9022606cc0df8cc9065e0552042c07f0936199c23b802f000602141fc8cdd0c7647f2042c009005e021401783711965021630082410446126c5318ea902260dec0d981bf01a2314203fc09918060264004802f17f22fec37f86650ce6228c456888510ba0264001804902660dc49c1908503020b8403f837b0e9e41945d58c1317b901fe842938305c206045e8807303b613540958bcc809b18048fe402f805e03ec04c8bed0cce0372017c02f027222943f288a1209203ec04c800319aa0094690802123f646643ba877d00fe33d2017c1391146221407d802f0012198411c800315162a8c326860b0eea151c8fa80850b62172c0c082530202133c0268136827304e401780fb00120264001814b078622848248d63114a1f943308239255633540128cf51a4247ec26487750efa433c3d284251885052e04c80fb17d904e601780fb0012000c54588a307862214551864d1c8a419207dc0fb001202640a881751772199c1bc849b02c22154824903b04c606cc08981390bee052c0114175915a21745dc8161893645f40afc00318d1054607d802f013228ec537866709360544934916c82a3000c3a68a6481f70dfc07d414b8cc2124c2f983e30ed504e6330823922da19dc2c78cb90ec618ac8fa40fb81f600bc09c86671f962aea09cc49b000622b442e917d152503ee017806d813204ca032c5b104a100be00486fb08c24dfc0cc923101f616849a5802f050201b2004c0650012000c66a80c5813e3482034c07322ba328a032cb830013031403480650cce0024089849b04c6207440a810500062a4c8ae8aba82670dfc52640c5818a047604c8bb8818b01a4032809900060dfc08e4069801201a433381130936098c8248855026603148be90491142199c0018fcb18cd031624d837122fa01ca034c0650132000c03480c51762027c5db40c58132036c04f8371178501a6099800880cb0024089800300ca0314333849b04c6412442a806908ee0dfc4c984231459031604c8065166a0dfc5124069a2fa2d32032c009026601a2004c0990012031409c806518ee2fb43338aa70fea4eba032c0c518ee04e406280090296199c0a893af0b2e0194689415180062a2c04f8aa28297031404c8bec82732e0c062c0c5027202641bf8105177104e60048a75001204e409b837b06d647ec53082a30efa0abc8738a9c8273000c54940c5818a002451b411d947e03ae04f8a4881cb108c0d7400980123484305834f001203fc04c8bed0cce19cc451881500062e0c0758150818f199c8fe403989361d32004c1390cce031c0048b8b0072039408e8c83190e457440988152092228c81d81d50dde06cc644834518f90476063813900122e2c01c80e50936047469d8423132d047601c8b8b013e0396333800302be19cc06cc60b19c900e65c580d9023a00e2004c139018e052c0b08009013e321a004c0c70272052c0b080e503e6002413b8371197105ae42a88572092205481d82630492061412540098ca2154424d8667028a45742fc860910262054824885711460dc481d82630e9e19d402f859910fa1fec402800882c303940018ce50c12019466d415f88f2194400188a1114622b4824881510ba40ec124899303660604205852b02a9039623c86510936199c0728ea90ce6102c0d988a3102a226c124415583fe31a20a5c139172e182c0a580d88273026409c8154823f047c5e440db86e201ca063c0c7069e2e2c2fb809900062fb433386731146205406d80eb18ea05468ae8c6281d726740a88d15032a333206dcb83018f0d3c5c585f701b6199c24d8673115a21748be85f7171619cc4518815000603640638c6881b70d3c5c585f70132055406d80eb0ce618cc1b68bfe82ab000c5ea414f813e2f9a0a5c49b0cce052c21180e48297059c01c413981b604be04f8bfe81d7228c40a915d17fd036e04c8b3e8073126c33384751d52253c0d9840d083e00e206cc00316e100e6034803901a30cbc5bc403980722d02067c2f30ce9031e4ce8cde81330fac04c40a1a426419204cc099018e02844d38d208143481c04c80c70142033c068814f038231d2068c1c116f9031e1358099240e031c53783711501031e1bf837918bd02860e08aa2813302641358059013f457440a88a30c160bac1b64099813e481c4d3809904d62d2c517408f8f16023a04cd207013e269c1358b4b0131027e90380c70142033c33281d5114620548ae81c1013d033e0e083c2814307041358b4b0141031e0509207000612dc1e181d511462054067915d018d033e05080c586fe2d62050d207157a07544518815000628dc8ae8a92813f000c1e18a8b01a2318a04cca2906e228aa047c439271d01a60348b64809b00643b1813d1cf1000e1ce8003009a00dc9c980c5003a) (q (ReplayFast.packedGroup 6 0xe7405d877517cd007e249801e818b0a54595406980d22d7205cd2ed2705029613b802e80ff199425d864d0eea484c912405fa70e00be0058271005d0156566809f165500be00580151632002c0038015165e002c01b802f002a2c1400a8b2508ea014632780c6805f002c903801515bd0086015805915a1002e00581cd21360154328802f004201d402f80730942180475481b31cb6044c030800b0b4a02940b4865100ea4c1445188150196406405c8008806712bc21a8152804300bc02f8073094201540058651006600846688ccf0c16396c0288ea8804300cc250800b014a015449b840b01b211e425080210c42339a019c4a10016169402a80a50ca218049828e5b1146044c40a81690196406466a402f80be00240178033095241ec5ea403380be00240178bed00e60024017803300ea2f52019c009005e01543289305114620540198bd480bf002c05280550ca2031433385a500be12840b7807f02d900863288021066a3aa202fc05f2136032202fc055014a017a064c055013e328a02fc49b00bd031690380d081471264026407f8226032c13191ab09f1017e2118936801700249a9800a8097199c24d807e8017002499a804b0016017c6898073014601d466d40a380aa194430081f9260a228c456881510ba028c66d405f80aa012c0058145013e017c686804b0942015423e86670ca2108c0a1894e80bf11f433386511346327c24d816b01d9012e0058009009600bc5f9404b8016015404f920717dd002e00493530015007666a89011991002e84d800b073a012c00e80550bfe22b442e88a3102a1854328800900be01842508ea90366028c05cc09719e9028e02a865109423aa40d98009091211e44c99019207a0dd420580cb0302118c12f8c39095e0e441e4836124fd017e02a85ff11462054004839d005e2fb4019c009073a00bc02a8651203240f41ba80cb0302097c5d6400b8c2a0154005805f0146335402a86150016017c01980a38ca2199c33988ad10ba11e44c989012089017e005920700aa090402f88a3115a205442e83db0205017e30a80090cee1644064400b81ae002c66a8033818a0152005c0550ca218543338673115a21744518815114241241e881f30cd611e453189932076406481e80b90816108c21581b300be00cc0c08171186226dc051800b0456202431285d10389035e9038bd501a304bc02a40c981fa2fe203fc42324e10156004933500aa002407c848f213206642718d4d00fe009c096816480ab2e0c9038b3f00aa0024064864f01fa2e42064c475010a2e5a02ac0c909362dc400480fd1722193c02a80750c0201847548b790366025e21a84af24fe07240bb8096819300240178b3e80ab002425980c91baa06f409287310e8e0a9c02a905c819b10d40a340358b4600d2064c0f5027d026611e8130808f08ec023408b80e6324a040c1f3019900ae1ce802a80eb0e7403a401d873a007203fc0e905d100560f9801480ef122412a406d88d60fd2032c0810f8900be07080588047027c59f40218cce058c3394009a136008c63b8023004200240328023005e49cc036809917da2a9c69080030046199c33988a319aa22943f288151142412404c8775004a46648fd86cf068100260118d2100060264011806d005e49cc032800900ee13f411c8bed046a198c01c8673114a1f94451888510ee22844469049078616cc55380d70b2a33543ba9065029a06040cb818904a64bc401289d500fe154c7e884571ada045408b91fb08b21df443a87a3241a177203fc5630a8a131a03bc66b0c4a060c3358ab10b5e405469084d51a250196017802300da02645f286671a2a3f2c45188850012124c331802f004634540018ccd0eea49cc9c19085132206040cc80c300c901b60368009004600bc9558077071d01b60458023005e00249c190850302032c03680771a420344689406d805e008c9398099007219cc451888500124e0c0c0808b004600bc939800300fe01b46658d0f20ca3432045c009004600bc04c800317ca333468a866708f61dd47e588a300924e0c842884303020b849b88c3d1826419c676406580ca172a021c7750822010a03fc0092706421406482e080db008c0049383210a060406580d11a4100e6332866717d1008e045802300fe199c036864f01b600e433a86730b2a49a206dc02300fe01b40018a650cce193c2ca8675115a21740b0408b80fe01b4017808a8047002403f849b0cce01b4017808b0c9e036c23a802300ee046c8fe402388ea126c333802323f9036e036815e8117000c1a18c6518fe020e326808480ff0474036c08300da0dfc327847700fe000c04580851575022e1bf8a9280db01b403fc0090106193c03f8477005e000c0249383278642140c080cb01ce0b84375808b00ee036c06e80e50b2234c2072c49b0cce1cca06ec64f0109036e24d86670c9e11dc06d8cd90c2a298c4a7811306f60dc42058417185a01cc4778cc481b7126c333864f08ee0344305894f06f633046098c28811700249c1908500fe032c0c08083005e026403b8bff01a22fca03bd383210a0b8404593c301ce1bac0cc81830c421bdc372853d0a8244fc26c82fd00ed0346327859109aa182406888a30cde18d431983d681a321dc4428638810b126c33380e48107020c042802f0486000c66f80dd06fe) (ReplayFast.packedGroup 6 0xac0108009094608e40168023091606841c88ea5086a3d3c8918b2926da0a34085402d80064e4c66940238006008a010d33500120084015c02b00060ebc525896d153500ae0018cc712da2f4a010c009004240fc001812700470de454840218006334c81f812680130fac004401d86f6297a004c009003a007e0018cbc8013002400ec39d002b1f3400a40098012000c1bc8abe80130e340048003079e349a00ac9e526ba1b6c3318239270a1aac956877b005243d42be87c480174cd400a40098012002c00ac7cf066d002e09b8009873a002499a80031a3e016c0c1801d1a19002699a800900060e740c1800b17d6016c00e8be280170054005401d80b64e0c3e68a830d72087c355928905fd005602d81830f9a3e648a080708017000c0218cf2801302f4003c0031a4d001611c82048007001c0018037000a12cc6ea8009063642843b190a503f6002c3b184b31c39002e21f80768013122421a815d019a0e447a781d304c9001e00280a5000a007c0038015001600245498b052252033a005c015000e197c002800b003e426c09a8a9316e21804082893b17aa22b442e80230039005600280070016007c0438a9306fe31a2003c00b000a007c84d8015000e0f0c3328cdf15262c143278595001219d445188151c2602145b8400ba136007c66a4005803e0084005802b00b22f54002802d00ce0084005802b005e007c17b8b70805b0084005802b003e2c12010c005003e01640168081006200b400a909b004204da016c01f005a001402c882f003e00b402c8a4c806320bc51f402d803e01cc0028031004200b2018c00300120de450a4021803e01cc0188651004240fc5b84021826a199c02592cd0c0200840cd40318e9204d40f7801f00e6001424c8031005618048ab8ea90366495c0bb8032806301ec549402d8486007c03980c7026a199c0028499260a22848248dcd1ac609840d98a931446025c54e4005803e01cc02c909b000a002c017802b17962bfc2508619006200b472d4031803e426c3268cce800b007c84d800501023352010c81b2745001600f805921362fb401880210ca2007c039909b00f62a2c001800520e21d24018801f21362a2c053877700c205dc0b98a94800b00c401086512136007c02c80048063007c84d8075026a002457f40218062426c5c18021213601440264021803e00e40104051803e01cc84d93a3209222840ea8ccf009740fc0014031803e016484d9273000b2a9c5f68ca90fea0012012d1fb0f0a1e243b1849304722134087809903921e44090806d027a1b8c93140238636386424884b5047644cc04c90cb027616f43dd82152279007e00f92070046109c30c81f3003e0e7484d866b004a06ac018818b031e2e5a018cf131e363bdc22240258046005400f909b207e44a409b4023803e481c01180310c021994011819b114622b440a884310ba0092018c13500120152012c025004600c400480c5159900c68be849908a6108c23a849100621d248388773074e09e419e833f0636032c04e901916c900c68be8499003e36ac0188b64804b008c84d8d21013e2e0a011c3eb003f008c00f801521360094025827701fa047a025c475002a012c016c113069d008e00f80250046426c30c802d00a20f0c09a866b213607cc00a839d026e46643b18191034901468b8807f167500b630c866701da216c444819a804b009484d801f005a053c59b402d8cce26545c14025803e008e0f99383002a08e432f839d00a237d200fc0230016007c01280db08ea012c089834f005d009602f8022803f008c005909b004a2c54016801f005d009684d802300160094016cac5013e2c4a012c00b21362b54333802f09264f8c0c08b130c9a02847e5402380460094016903f00d200241bf8af280d3008c0168025207e0024506866701da216c4448fcb143900b6011866309260e74016909b000e0f0c3008665004a108c23a80230486253c042828e804b01a4011866309260e74012802d801200b2012c0690046020c84d80070786021401240a3807a0322042c4930472086a012d09b24e64c1445090490049020e84d8aa680d3008c1ce903f0cc608e40048df5270601460bc91f4809b286401cd03f0011008e84d80390046001c1e1804d0c0211d40348b3f00a22e42034c105127613dc5fc404da136008c00383c3007211d4966804d093603ac5124023807211d4034802303de002405180db01062b2a011c03908ea426c1e18167009a126c0118bfe80d311d49668069026a002450680851439028e0048105029101a6966847501460134982849b114628345128a3d102a0024125849106361d248234039873a426c01c8007078649cc98288a3102a03745c1809f020e3452003c00703de002201cd09b007207bc0048b18807301a41ce909b00720f0c30080ff260a228c40a80dd017612443a48b83063611f4823824a8177002457793b1158901a684d806903de00245778ad514322b1457a866708b501a61ce909b0786180407f80bb260a228c40a80dd22ae01a206ec1091545033e0018bd516e2037463440c9a3ae0abc06f40c7800600245768373142900c63328651048200c406380cf0191037633383ac81b72b0404f8ada80db01b415540d98e06101206bcec91cd9034655d85591539032614a8cae818f2a0414a8a2a8177)))) (q (q (ReplayFast.packedGroup 6 0x38141054047a0aa002402d80472626001202dc1e305b224e2023c06d07d6011a029c02f00970074002404783e6020c02c8009005e010c0c580470092012c02981b7232a01fa029c0091e65012e01781a68093109c0214047805e010c0f980830012011c03f8401036e109c799404780b200bc0218083232a109c0d9802f008611f41338054801300240038017802e00ce0098004801312dc0098005008e01b40178043006601fc49983c30e721d8c004403380664652023c013000a10e41c080608077215c40a915d00a900ce00984b7081606cc019806d03ae10d40e783c3008601fc23a8669007500ce1f381b300260014205802f008611d402381e30e7201fc24d899310aa412412e87630065011e00284b7005e010c23a81b3078624cc303807f07d601640c58129101e204440a8859048a02dc069801f008e01a2019c119003d00c62d38012804744cc0198031028200240114033802e00c684d8033002601dc9f0805f084e0fac9dc8445006100ce0179207000900ae4aa8054804b4e4c00a40238046481c047402387d6019c01793e12772021c2228073004601ec20780488033003468d80ab00b5003600e805b000a0dfc1bc8c830d2a32ca002c005149a00943e68fe9146e12d40f68043009600940028a4d001a129c553400d800a293455e93b9153a125c0068a2300560fac51b400d800a4f845264005804a001401980050032288c0068025157615643e98a9c800b001455e8019144600341ce8025002a28dc3e690eb01a1001600c8a23001a001451b804b852a2aea019d09f146d00862db81ac80330064553849b004228dc015d2d115750086249800d00322a9c210849b08ea009455d818f0c260e14195802b150e2a747ee838b0c6e014a006c0250086003451193690066196c3e6848d070a1ee43bb832b15762a744b68abd026e00943e680630b7900360198043004a07cc0068a370cba427c2458aa7085a00ac3e681ed070a4d743bb832b08ca2a1c55d8a9d0c2625b40108abd103e2044105820d06e2060403c8a7504b20ce42de83c5262a4ce4223402b804a06d41958a9c801b0094015800d036a2a743e690ea801b009400680ab154d00360068aba80572af40158a9d12da2aea015c02b008500ce01280430cb64c1a016c65b25d500ae1df80248043358c55e849f004a4e2451181b504ba044c32e87cd13ca018c0ac8a5100c900660558024801b11e485f40038b3e196434c882c8003012c000807500f50006000802f004900060008091081600ac00183790116028c0104001812241540488071001a019c039802d011e102c040808500321e2c0198023055e00048ae805d0f32204c2508119103241243198262810b01c4006806700e6021414a80228123025c0388097082e00bc048407580be108c01780748117108c0454071805e023a025c42d084e01cc0178013085a023a024c1f3048246b2021c049003a2a4c0258cd52142010a025c04b0fa201c2025c07100964c9c549400380060a4204ec003033d026600190c4812f000c8c040938006425a048c0031535023e0018aa4810f000c67940858006348a041c0031a9102060018bea80ff000c602407b80062c5a03bc003152101d60018b0280e7000c6694071800633a2036c003166101a60018c8a80cf000c5c040618006315a02fc003144101760018ca680b7000c6a0405980062e7202ac0031a8d01460018d0a809b000c557404b800633a43e8804b0cfa31a2025d0a106e63252024c0030f9a33a2021c379192900f602e84ea80733a840fa8f24806f197482d8014806306ac04940138006004a013c5c11252000200ec003073e004a00ac015001b003400e80050d7e4e0c10f821101e600c401b401d803a00340799085001643fc013928306063aac3544027801a00743558302803b001435f862127060034079908500160074941802704260b1401c92830ad203da01cd2830926198c16891e90665009e00286bf0c424e0c0cc93c3210a08b437280bf0362030c8f4858c803b1884956877b04e61d4200cc1d702b500369c1800d043a088401c83590016044400c400da706003410881992786002c84284930cc6001435f8239003a024401380c30182192409b84b3011e0742006c03900160124006801c8073001435f86212706421401c821d0a860e842a04039800a1afc310938303324f0c00590850dca03bc0c1801d0152150200ec0070072000c00e8a728073000c60b4037a10217ca019c00319a61dd468f403181520be2016c0030522334c2128c408057000c54884231549006600190731a21003618482570625002e1c680150006002c04380050d7e1fcc18d848f047212cc087919923f646040e887870f0648dc92181830f2216f43bd8011003216bc944803d0dc602bc22191b3278e0b7480190072016155c627400b800e0094004c0031b710016004826b0006002c9c483af00164e240028009005600340dd40058006002c9c4848b00120c6c0918005075e00ae1ce802b0059002e00a800a802f000c4e7400b8012005c2e882390996002a00bc025002e001c010c0031afd005e0108009002e02e48fd402580062afa010c0090ba20092004c00927120052004c00300120084045802f150900861f580030042351a017c003075d00b60018ab88047000c68f40218012) (q (ReplayFast.packedGroup 6 0x13e0108045015a01bc059803905be0c2a01fc0f9004100e601090bb008a03e402980208067011416580b31bee000c07540238042011405884ea80430084001802300fe013c04e80391e85008e011870d00e5008e0118ecd01ee434c03d8eba80473ec4039802300be3e62011c0f721a50086010802320623b2c02d902280470084036803300b24092010c03f0042017407986bf0046024c819405d807e00847a185d701e61afa01fc02101e6426c1e1809300b9008e2ed85d51ea50046008803f004501a606080d080cf000c314403d80c201d201bc211000900be00180c8803f02ec0614003817e007c04380df21a6000c01b80a700fd007e01780a7000602fc00f8ea0805f02fc01780038432000a00fcfc300b63e8a002c005000601340654005800a024c00e8003213617cc00f83c2800b014c00180a1007a0202001c01d2136009402980a7017e4654002806701ce011400692a301ba037c6fb800300d64ba404d4005814e02fc84d80870126037c002808c80cf02fc040805280bb02448114053803a01c401d909b00a603d41e1805d015e007c03380690109017601d80bf014a039c02e407180a602ac063809f1cce0222033c5370e02020c38d405381ea01c4054809900a610e41148067252e1c82038c05321360f0c05480ab007645ec00f807100cd014e054805301860226044800e80a702a402980788187024c04387c480bb1c7c02e40898162039a003c02f0112001a042d17b00cd015602a8e9d1f6601647cf407d803a1afa017c02f01f5011e04280dd01be00bc7d3807d214500de01b8046811b030c1e182190119021604380de800701ac2a3803b0af2000c07884dd22a1014e06780e6805f0214029802f1f3d03ee7cd807d1f4d013e4bb804e81f34cb406e40f78076027a042ce9d00a23a5a039c0f700e602140298ecc81ef40b480f805b1d8d02160288072806f021401b805f1d2d013e05290d7009e15bc2b292a70c921a8c07b8179018616e207bc04f02f2238c97340efa0a20252073c52f22f501ce812802f1d850086010803101ce01ca010c0310041010678e8f1700823c5202ac0550066016c7ce4021804203ba07ac0c30191034e63b80d3170503ce04985f281df3e3c7ce80371f4900061c3800081db4254000408181020002075c683000101a603480008027004c000402380460002001c003000103a69a2800081cf451c000402d805a000201ac035000103961af800081c30e1400040df8552000206ec2cf0001036e35c800081b34dcc00040d18b520002067d3db000103362d6800081974c4400040bd817a0002064ca830001031e8b18000818b42d400040c38c3e0002060c61d000102fe311800081771f3400040b98fa2000205bc5a3000102c62cf8000815f1a2c00040ab8d0e0002053c6810001029633d800081471974000404d8cb6000201dc659000100860108f9b00763e32010c04d00423e2a050d0170001027e3448000800b019400240998e3e10e404180978126036438b409381064202048cf510bb240a2047d13123c1022e25a8026810f020c87f406580ca0062041c0830001011e7c68e99008e3e6a042ce9500a63e2a041c6d30daa1f3477f408180ba1a04033402b8ee600aa03fcea11f32011c7d1407d80b63a6202ace9b00aa3a5a03dcfb100be3a8203ccf991f6200dc7d14073a58a45ec0b7405d80e601747c880371f3d017602e80511f1501de7bc8f7700823dfa03ac015041901ce7cd8f8d00823e9a036cecb1d9a01547614007800e01b2038cd91210101b674a8e9d00823a5a003c0071f22011c7cf400780b6001c7c540698b463802033c0671f3e3ecc01d8f9080cf01a402a80671f1501a67ce80411f1d001e28e800680cf146400340658b26001a030c61b000d017e28b800680bb1454003405b8a22001a02cc50f000d0156286800680a7142c00340518a12001a026c507000d011e28280068083140c003403b8a02001a01bc4ff000d00ce2928006805f148c003402d828a00da015c02d0001009e0f68000804719748e7804111c500862898006803f009c28f401783ba2e0a00ac07d000d003e003800f1f31003636e9118800f003468980ab000d004e3b182a8800f1f3c003400d803a001400480b080174e14000400987ca0002001c003059d001e04c80130099000600b8015003e002c003800900a2125c000806d1d7a2154423800d00fe385c720400d800e0004036800b0012014424b8ebd10aa211c1c58ff10019005600383790065003601180828017014c021400180260014000800d087a1104030801500160df4034401580120144000800d087a010c1c5840b00b2211402a400d80260014000840b001201440038497005e010c00a8475097200ec02c4001963a00cc0a2802f002a001c000804300b208cc0048051092e492c006865f001201443a7885708ea0e2c24b8de506fe01a404981568013005c00980530042005402c80430012020c14a80548013005c00980530042005402c80430012000460a805507122112010c013008e01fc00b80070936014c021800900da24cc21083c31bc600ac02c93832786016c33180210c91016e2a78825042d00ae210802a808f005c023801f00a6010c82a806d000e02dc42c87e51022215c4218421095a002402a861304de4ca40c783890efa) (ReplayFast.packedGroup 4 0x2ec005801f005603a4064800700060c6404e8d21003a0634020403f807202ec0158741092203a405e804b096e007c01f807d005e018c04e851b01c610b42228076807f126c01f8d60809741244098055003100f60d9803d0095007600e808e80cf034c025406580ca012a00bc0170095017e00e80d6802b0054025405780ae012a02ec82f0095016e00e83c280b310bc02540559c26012a029c01d03cd01461bf804a809f0464025404781aa012a012c01d02190046025801d004a004488140458bee032c030403f8366001201cc0b70015004e25a80e4801f007403380b10a8e000c2c380131802003a01bc0b1001500ce0348004800f001c02a40318162011a016c0b1224900ae02693f6804b426c0164023803a426c0124021a79e172c0158042801f02c40608046800b0014011800e800b00c40108f43006e00140f980b3060e00ca002c021000a027201bc021006e02740108031006e02cc1838083016a3e2404b911280673e240fb8f24806300c403c80238042008c066917a8047008402980390042008c0198045016602b4996806f009e0c1c01f805101ee435a01fc021008a1b8401f84ec80a301447f78f271ff63c24813805b2049014602c80511e163ca47fe902f1eba016e0778a7080b340d47878fff1fe63cb404a86fd24d5))) (q (ReplayFast.packedGroup 3 0x221c32a8bed004216cc02d80050816444c0248dcb003624e407682af0e5500161208005001a03040128ee6800b018400340038006001404e909b00460022002c0030016003c00481f304b644d405c80d9261200d45b28061000a013c2f480531e19003e004807d0c0e06dc89a80d916ca1df42508ee9172d00260048016801700e4051804504b600540088ea11d36029c007800a8023004405d8004801b01a401e8032800f00541074003800e090401c80190142000c018803b00be00b400680c4803300741208025017200640238ee4803b02ec8508056800f00dc003400b802a019474c4007a13600e4248803f0482) (q (ReplayFast.packedGroup 2 0x1aac95692d90b7a00a487a87c50afa027a002c003000a001c0098bec800f001421680090086001c001801317fd002600492d1092a009a004c00300190016002800900861234005400d81162ffa005c0e100ad00262168051190e001e29492d0800b02ec0018d21031a184c1208067048e205c40880591886) (ReplayFast.packedGroup 1 0x2f013a426c0018001091a022c070805d00062fb2000c003000a000459f8239006e013405d80db26ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34922 : (runProg 6 (evenMask 217) (s34922,get4 s34922 0) p34922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h64 h80 h99 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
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
  have good : Claims4 f s34922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z7690,(R u1 Z3 1)⟩,⟨Z579,(R (R Z4679 u56 56) u120 120),Z579,Z579⟩,⟨Z1408,Z5298,Z1408,Z1408⟩,⟨(R u60 Z2248 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z163,Z3691,Z163,Z163⟩,⟨Z906,(R Z4819 u106 106),Z906,Z906⟩,⟨(R u93 Z1527 93),Z5475,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2478,Z6678,Z2478,Z2478⟩⟩,⟨⟨Z291,Z4012,Z291,Z291⟩,⟨Z1029,Z4981,Z1029,Z1029⟩,⟨Z1820,(R (R Z5676 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z7091,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,(R (R Z4300 u56 56) u120 120),Z459,Z459⟩,⟨(R u24 Z1218 24),Z5143,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 Z2013 103),Z6062,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z3025 u63 63),(R (R Z7439 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,(R Z7776 u99 99),(R u65 Z29 65)⟩,⟨Z607,Z4746,Z607,Z607⟩,⟨Z1425,Z5331,Z1425,Z1425⟩,⟨Z2277,Z6422,Z2277,Z2277⟩⟩,⟨⟨Z183,Z3758,Z183,Z183⟩,⟨Z934,Z4850,Z934,Z934⟩,⟨(R u29 Z1567 29),Z5533,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4075,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1082 93),(R (R Z5017 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R (R (R Z5734 u56 56) u106 106) u120 120),Z1836,Z1836⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7199 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z497,Z4380,Z497,Z497⟩,⟨Z1322,Z5194,Z1322,Z1322⟩,⟨(R u103 Z2060 103),Z6130,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u60 Z3072 60),(R (R (R Z7459 u16 16) u80 80) u99 99),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z671,Z4772,Z671,Z671⟩,⟨Z1456,Z5368,Z1456,Z1456⟩,⟨(R u109 Z2317 109),Z6538,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z983,Z4904,Z983,Z983⟩,⟨(R (R Z1657 u80 80) u88 88),Z5588,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z6850 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4139,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1145 u88 88),Z5073,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1868 u99 99),(R (R Z5807 u56 56) u120 120),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u126 Z2769 126),(R (R Z7305 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z533,(R (R Z4498 u56 56) u120 120),Z533,Z533⟩,⟨Z1349,Z5226,Z1349,Z1349⟩,⟨Z2152,Z6210,Z2152,Z2152⟩,⟨(R u127 Z3246 127),(R (R Z7477 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z747 u16 16),(R (R Z4795 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R Z6594 u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨(R u24 Z1000 24),Z4937,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1750,(R Z5632 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2556 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z386,(R Z4227 u106 106),Z386,Z386⟩,⟨Z1193,(R Z5108 u106 106),Z1193,Z1193⟩,⟨Z1946,(R Z5994 u99 99),Z1946,Z1946⟩,⟨(R u103 Z2832 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z556,Z4568,Z556,Z556⟩,⟨Z1382,(R (R Z5254 u56 56) u120 120),Z1382,Z1382⟩,⟨Z2212,(R (R Z6298 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3327,Z7515,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3427,Z7714,(R u1 Z12 1)⟩,⟨(R Z587 u16 16),(R (R Z4696 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1412,Z5314,Z1412,Z1412⟩,⟨Z2253,(R Z6366 u99 99),Z2253,Z2253⟩⟩,⟨⟨Z167,Z3713,Z167,Z167⟩,⟨Z921,Z4826,Z921,Z921⟩,⟨(R u93 Z1531 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6729,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z295,Z4027,Z295,Z295⟩,⟨(R Z1036 u88 88),Z4993,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1824,(R (R Z5694 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R (R Z7144 u64 64) u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z469,Z4321,Z469,Z469⟩,⟨Z1254,(R (R Z5153 u56 56) u120 120),Z1254,Z1254⟩,⟨(R (R u103 Z2027 103) u111 111),Z6078,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u127 Z3043 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R (R Z7796 u64 64) u99 99),Z35⟩,⟨(R Z614 u80 80),Z4753,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1430,Z5342,Z1430,Z1430⟩,⟨(R (R Z2292 u106 106) u124 124),Z6438,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z187,Z3762,Z187,Z187⟩,⟨Z959,Z4859,Z959,Z959⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5538 u56 56) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2511 113),Z6800,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z331,(R Z4096 u106 106),Z331,Z331⟩,⟨(R u24 Z1107 24),(R Z5037 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1856,(R Z5754 u106 106),Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R Z7271 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4395 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1330,Z5198,Z1330,Z1330⟩,⟨Z2067,Z6146,Z2067,Z2067⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7463 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z694 u16 16),(R Z4777 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1465 u124 124),Z5376,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6546,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z244,Z3824,Z244,Z244⟩,⟨Z988,Z4912,Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5594 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6863,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4163 u106 106),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1149 24),(R (R Z5084 u56 56) u120 120),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z1905 109),(R (R Z5853 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2780 126),Z7310,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z541,(R Z4527 u106 106),Z541,Z541⟩,⟨Z1356,(R (R Z5231 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2158,(R (R Z6234 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7486 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4802,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1491 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6606,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z276,Z3976,Z276,Z276⟩,⟨Z1004,Z4947,Z1004,Z1004⟩,⟨(R Z1759 u106 106),(R (R Z5643 u56 56) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2575,(R (R Z7068 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4239 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1198 u88 88),Z5117,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,Z6010,Z1960,Z1960⟩,⟨(R u113 Z2927 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z560,(R Z4596 u106 106),Z560,Z560⟩,⟨Z1390,Z5262,Z1390,Z1390⟩,⟨Z2225,(R (R Z6311 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3351,(R Z7532 u99 99),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R Z7735 u99 99),(R u65 Z21 65)⟩,⟨Z593,Z4736,Z593,Z593⟩,⟨(R u60 Z1417 60),Z5318,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2257,Z6386,Z2257,Z2257⟩⟩,⟨⟨Z175,Z3719,Z175,Z175⟩,⟨Z926,Z4833,Z926,Z926⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5514 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2492 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z299,(R (R Z4035 u56 56) u120 120),Z299,Z299⟩,⟨(R Z1040 u88 88),Z5003,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,Z5712,Z1828,Z1828⟩,⟨(R Z2651 u56 56),(R (R Z7188 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z476,Z4334,Z476,Z476⟩,⟨(R u93 Z1281 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,Z6094,Z2041,Z2041⟩,⟨(R u60 Z3055 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R Z7822 u64 64),(R u1 Z39 1)⟩,⟨Z618,Z4758,Z618,Z618⟩,⟨Z1440,(R (R Z5348 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u45 Z2298 45),(R Z6498 u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z191,Z3793,Z191,Z191⟩,⟨Z968,(R (R Z4864 u56 56) u120 120),Z968,Z968⟩,⟨(R u93 Z1593 93),Z5553,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z6833,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4107 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1127,(R (R Z5047 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1860,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1860,Z1860⟩,⟨Z2734,(R (R Z7294 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4408 u56 56) u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1337,Z5209,Z1337,Z1337⟩,⟨Z2083,(R (R Z6174 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u126 Z3198 126),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z715,Z4785,Z715,Z715⟩,⟨(R u29 Z1472 29),(R (R Z5386 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),Z6562,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z256,Z3855,Z256,Z256⟩,⟨Z992,Z4924,Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5602,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4175 u56 56) u120 120),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1157 24),Z5092,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1924,Z5958,Z1924,Z1924⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7369 u64 64) u99 99),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z545,Z4535,Z545,Z545⟩,⟨Z1360,(R Z5240 u106 106),Z1360,Z1360⟩,⟨Z2189,(R Z6258 u99 99),Z2189,Z2189⟩,⟨(R u127 Z3300 127),Z7491,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4807,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5450 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2457 u16 16),Z6622,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z283,Z3989,Z283,Z283⟩,⟨(R u24 Z1008 24),Z4957,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1763 u106 106),Z5657,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2579 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4258,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1203 24),(R (R Z5123 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1966,(R Z6026 u64 64),Z1966,Z1966⟩,⟨(R Z2942 u125 125),(R (R Z7416 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z564,(R (R Z4608 u56 56) u120 120),Z564,Z564⟩,⟨Z1396,Z5271,Z1396,Z1396⟩,⟨(R Z2238 u111 111),(R (R Z6322 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3359,Z7546,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7748,(R u65 Z25 65)⟩,⟨Z600,Z4740,Z600,Z600⟩,⟨Z1421,(R (R Z5323 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u60 Z2261 60),Z6406,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z179,Z3737,Z179,Z179⟩,⟨Z930,(R Z4842 u106 106),Z930,Z930⟩,⟨(R u29 Z1555 29),Z5523,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z308,Z4059,Z308,Z308⟩,⟨Z1065,(R (R Z5008 u56 56) u120 120),Z1065,Z1065⟩,⟨Z1832,Z5720,Z1832,Z1832⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7194 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z486,(R (R Z4354 u56 56) u120 120),Z486,Z486⟩,⟨(R u93 Z1293 93),Z5178,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6110 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u60 Z3062 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4768,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1447,(R (R Z5359 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u45 Z2306 45),Z6522,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3810,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z972,(R Z4884 u106 106),Z972,Z972⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5568 u56 56) u106 106) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6842,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4128,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1140,Z5064,Z1140,Z1140⟩,⟨Z1864,(R Z5797 u106 106),Z1864,Z1864⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7300 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z522,(R (R Z4455 u56 56) u120 120),Z522,Z522⟩,⟨Z1344,(R (R Z5218 u56 56) u120 120),Z1344,Z1344⟩,⟨(R Z2133 u106 106),Z6194,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7471 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z722,Z4790,Z722,Z722⟩,⟨(R u29 Z1478 29),Z5418,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2357 109),(R Z6578 u99 99),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z264,Z3863,Z264,Z264⟩,⟨(R u24 Z996 24),Z4928,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1734,(R Z5610 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2552 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4200,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1187,(R (R Z5098 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R u127 Z2828 127),(R (R Z7401 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z550,(R (R Z4539 u56 56) u120 120),Z550,Z550⟩,⟨Z1369,Z5248,Z1369,Z1369⟩,⟨Z2199,Z6278,Z2199,Z2199⟩,⟨Z3319,Z7499,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3674,Z141,Z141⟩,⟨Z883,Z4814,Z883,Z883⟩,⟨(R u29 Z1503 29),Z5464,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6658,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z287,Z3996,Z287,Z287⟩,⟨Z1019,(R Z4972 u106 106),Z1019,Z1019⟩,⟨Z1789,(R (R Z5668 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z7084,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4286 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1209 24),(R (R Z5134 u56 56) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1974,(R (R Z6042 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u126 Z2990 126),(R (R (R Z7435 u16 16) u80 80) u99 99),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z569,(R Z4656 u106 106),Z569,Z569⟩,⟨Z1403,(R (R Z5281 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2243,(R (R Z6338 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3378,Z7591,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3408,Z7691,(R u1 Z4 1)⟩,⟨Z580,(R (R Z4693 u56 56) u120 120),Z580,Z580⟩,⟨Z1409,(R (R Z5299 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2249,Z6350,Z2249,Z2249⟩⟩,⟨⟨Z164,Z3707,Z164,Z164⟩,⟨Z907,Z4820,Z907,Z907⟩,⟨(R u93 Z1528 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u111 111),Z6690,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z292,Z4015,Z292,Z292⟩,⟨Z1030,Z4986,Z1030,Z1030⟩,⟨Z1821,(R Z5688 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z7092,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z460,Z4314,Z460,Z460⟩,⟨(R u24 Z1222 24),(R (R Z5144 u56 56) u120 120),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u103 Z2019 103),(R Z6066 u99 99),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 Z3037 127),(R (R Z7440 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R (R Z7781 u64 64) u99 99),(R u65 Z30 65)⟩,⟨Z611,(R (R Z4747 u56 56) u120 120),Z611,Z611⟩,⟨(R u60 Z1426 60),Z5334,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2286,Z6426,Z2286,Z2286⟩⟩,⟨⟨Z184,Z3759,Z184,Z184⟩,⟨Z936,(R Z4852 u106 106),Z936,Z936⟩,⟨(R u93 Z1580 93),(R Z5535 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6793,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z4080,Z328,Z328⟩,⟨(R u93 Z1083 93),Z5024,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5738,Z1837,Z1837⟩,⟨Z2681,(R (R Z7200 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z499,Z4381,Z499,Z499⟩,⟨Z1323,Z5195,Z1323,Z1323⟩,⟨(R u103 Z2061 103),(R Z6134 u99 99),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u99 99),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z688,Z4773,Z688,Z688⟩,⟨(R Z1461 u124 124),(R (R Z5369 u56 56) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2322 109),Z6541,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3818,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z984,Z4906,Z984,Z984⟩,⟨(R (R Z1658 u80 80) u88 88),Z5589,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R (R Z6855 u64 64) u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z347,Z4143,Z347,Z347⟩,⟨Z1146,Z5076,Z1146,Z1146⟩,⟨(R Z1869 u99 99),(R Z5838 u106 106),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2770,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z534,Z4516,Z534,Z534⟩,⟨Z1353,(R Z5228 u106 106),Z1353,Z1353⟩,⟨Z2154,Z6214,Z2154,Z2154⟩,⟨(R u127 Z3255 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z748 u16 16),Z4799,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6598 u64 64) u99 99),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨(R u24 Z1001 24),Z4942,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1751,(R Z5633 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2557 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z392,(R Z4228 u106 106),Z392,Z392⟩,⟨(R Z1195 u88 88),Z5110,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1948,Z5998,Z1948,Z1948⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7407 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z557,(R (R Z4576 u56 56) u120 120),Z557,Z557⟩,⟨Z1383,Z5258,Z1383,Z1383⟩,⟨Z2214,(R (R Z6306 u16 16) u80 80),Z2214,Z2214⟩,⟨Z3328,Z7516,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,Z7718,(R u1 Z18 1)⟩,⟨(R Z588 u16 16),Z4733,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1413,Z5315,Z1413,Z1413⟩,⟨(R u60 Z2254 60),Z6374,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z172,Z3715,Z172,Z172⟩,⟨Z922,Z4827,Z922,Z922⟩,⟨(R u93 Z1532 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z6733 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z296,Z4028,Z296,Z296⟩,⟨(R Z1037 u88 88),Z4997,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1825,(R (R Z5698 u56 56) u120 120),Z1825,Z1825⟩,⟨(R Z2626 u99 99),(R Z7151 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z471,Z4330,Z471,Z471⟩,⟨(R u29 Z1255 29),(R Z5158 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u111 111),Z6082,(R (R u103 (R Z2028 u99 99) 103) u111 111),(R (R u103 (R Z2028 u99 99) 103) u111 111)⟩,⟨(R u127 Z3044 127),(R (R (R Z7444 u16 16) u80 80) u99 99),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z7802 u64 64),(R u1 Z36 1)⟩,⟨Z615,Z4754,Z615,Z615⟩,⟨(R u60 Z1431 60),Z5343,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2293 u124 124),Z6442,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z188,Z3763,Z188,Z188⟩,⟨Z960,(R Z4861 u106 106),Z960,Z960⟩,⟨(R u93 Z1590 93),(R Z5544 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6807,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z332,Z4099,Z332,Z332⟩,⟨(R u24 Z1108 24),(R (R (R Z5038 u56 56) u106 106) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1857,(R (R Z5757 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2714 113),(R Z7277 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z508 u106 106),Z4400,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1333,(R Z5201 u106 106),Z1333,Z1333⟩,⟨Z2069,Z6150,Z2069,Z2069⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7464 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z695 u16 16),Z4779,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5378 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6550,Z2329,Z2329⟩⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨Z989,(R Z4914 u106 106),Z989,Z989⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5598,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6868 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,(R Z4164 u106 106),Z357,Z357⟩,⟨(R u24 Z1151 24),Z5088,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z1906 109),Z5875,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),(R Z7311 u99 99),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z542,(R Z4528 u106 106),Z542,Z542⟩,⟨Z1357,Z5236,Z1357,Z1357⟩,⟨Z2159,Z6238,Z2159,Z2159⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4803,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1493 93),Z5443,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z6610,Z2435,Z2435⟩⟩,⟨⟨Z277,Z3980,Z277,Z277⟩,⟨Z1005,(R (R Z4948 u56 56) u120 120),Z1005,Z1005⟩,⟨(R Z1760 u106 106),Z5653,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2576 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4240 u56 56) u120 120),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1199 u88 88),Z5118,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1961,Z6014,Z1961,Z1961⟩,⟨(R u113 Z2933 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z561,Z4603,Z561,Z561⟩,⟨Z1391,Z5263,Z1391,Z1391⟩,⟨Z2231,(R (R (R Z6314 u16 16) u80 80) u99 99),Z2231,Z2231⟩,⟨Z3352,(R Z7533 u99 99),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R (R Z7740 u64 64) u99 99),(R u65 Z22 65)⟩,⟨Z594,Z4737,Z594,Z594⟩,⟨Z1418,(R Z5320 u106 106),Z1418,Z1418⟩,⟨(R u60 Z2258 60),Z6390,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z176,Z3724,Z176,Z176⟩,⟨Z927,(R (R Z4834 u56 56) u120 120),Z927,Z927⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5516,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2494 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z300,(R (R Z4036 u56 56) u120 120),Z300,Z300⟩,⟨(R Z1041 u88 88),(R Z5005 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1829,(R (R Z5713 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2664,(R (R Z7191 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z477,Z4336,Z477,Z477⟩,⟨(R u93 Z1286 93),(R Z5172 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,(R Z6098 u64 64),Z2043,Z2043⟩,⟨(R u60 Z3056 60),(R (R Z7448 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R Z7832 u64 64),(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4759,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,Z5352,Z1441,Z1441⟩,⟨(R u45 Z2302 45),Z6502,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z192,Z3794,Z192,Z192⟩,⟨Z969,(R Z4869 u106 106),Z969,Z969⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5555 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2516 113),(R Z6839 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4108 u56 56) u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1128,Z5057,Z1128,Z1128⟩,⟨Z1861,(R (R Z5775 u56 56) u120 120),Z1861,Z1861⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7296 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z512,Z4447,Z512,Z512⟩,⟨Z1341,Z5211,Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z6178,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7468 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3613,Z87,Z87⟩,⟨(R Z719 u80 80),Z4787,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1473 29),(R (R (R Z5399 u56 56) u106 106) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R Z6566 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z261,Z3857,Z261,Z261⟩,⟨Z993,Z4925,Z993,Z993⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6918,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4176 u56 56) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1158 24),Z5093,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1930,Z5962,Z1930,Z1930⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R Z7382 u64 64),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z546,Z4536,Z546,Z546⟩,⟨Z1362,Z5242,Z1362,Z1362⟩,⟨Z2191,Z6262,Z2191,Z2191⟩,⟨(R u126 Z3306 126),(R Z7492 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4808,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z5455,Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u64 64),Z6630,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z284,Z3990,Z284,Z284⟩,⟨Z1009,(R (R Z4962 u56 56) u120 120),Z1009,Z1009⟩,⟨(R Z1786 u39 39),Z5658,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z429,Z4276,Z429,Z429⟩,⟨(R u24 Z1204 24),Z5127,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1969,Z6030,Z1969,Z1969⟩,⟨Z2946,(R (R Z7417 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z565,(R Z4651 u106 106),Z565,Z565⟩,⟨Z1400,(R (R Z5273 u56 56) u120 120),Z1400,Z1400⟩,⟨(R (R Z2240 u99 99) u111 111),(R (R Z6326 u16 16) u80 80),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3372,(R Z7556 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R Z7758 u64 64),(R u65 Z26 65)⟩,⟨Z601,Z4741,Z601,Z601⟩,⟨(R u60 Z1422 60),Z5328,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2262 60),Z6410,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z180,Z3739,Z180,Z180⟩,⟨Z931,Z4844,Z931,Z931⟩,⟨(R u29 Z1556 29),(R Z5525 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2499 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z314,Z4060,Z314,Z314⟩,⟨(R u93 Z1070 93),(R Z5014 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,(R (R Z5721 u56 56) u120 120),Z1833,Z1833⟩,⟨(R Z2677 u120 120),(R (R Z7195 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z488,(R (R Z4355 u56 56) u120 120),Z488,Z488⟩,⟨Z1304,(R (R Z5179 u56 56) u120 120),Z1304,Z1304⟩,⟨(R (R Z2055 u39 39) u56 56),Z6114,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u60 Z3066 60),(R (R (R Z7453 u16 16) u80 80) u99 99),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4769,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1450,Z5363,Z1450,Z1450⟩,⟨(R u45 Z2312 45),(R Z6533 u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3811,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z979,(R (R (R Z4885 u56 56) u106 106) u120 120),Z979,Z979⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5573 u56 56) u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6847 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,Z4130,Z343,Z343⟩,⟨(R Z1142 u88 88),(R Z5066 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1865 u99 99),(R (R (R Z5798 u56 56) u106 106) u120 120),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R Z2759 u62 62),(R (R Z7302 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z525,Z4476,Z525,Z525⟩,⟨Z1345,Z5222,Z1345,Z1345⟩,⟨Z2145,(R Z6198 u99 99),Z2145,Z2145⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7472 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z724,(R Z4792 u106 106),Z724,Z724⟩,⟨(R u29 Z1483 29),Z5420,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6582 u99 99),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z265,Z3864,Z265,Z265⟩,⟨Z997,(R Z4930 u106 106),Z997,Z997⟩,⟨Z1735,(R (R Z5613 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4203,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1190,Z5102,Z1190,Z1190⟩,⟨Z1940,Z5978,Z1940,Z1940⟩,⟨(R u103 Z2829 103),(R (R (R Z7402 u16 16) u80 80) u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z551,(R (R Z4540 u56 56) u120 120),Z551,Z551⟩,⟨Z1370,Z5249,Z1370,Z1370⟩,⟨Z2209,Z6282,Z2209,Z2209⟩,⟨Z3320,(R Z7500 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z158,Z3675,Z158,Z158⟩,⟨Z894,Z4815,Z894,Z894⟩,⟨(R u29 Z1505 29),(R Z5466 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2472,Z6662,Z2472,Z2472⟩⟩,⟨⟨Z288,Z4001,Z288,Z288⟩,⟨Z1023,(R (R Z4975 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1791 u39 39),(R Z5673 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),Z7085,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4288 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1212 24),Z5139,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1975,Z6046,Z1975,Z1975⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7436 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z573,(R (R (R Z4659 u56 56) u106 106) u120 120),Z573,Z573⟩,⟨Z1404,(R Z5292 u106 106),Z1404,Z1404⟩,⟨(R u60 Z2245 60),(R (R Z6341 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3382,(R (R Z7604 u64 64) u99 99),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,(R Z7698 u99 99),(R u1 Z8 1)⟩,⟨Z581,(R (R Z4694 u56 56) u120 120),Z581,Z581⟩,⟨Z1410,(R (R Z5303 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2251,Z6358,Z2251,Z2251⟩⟩,⟨⟨Z165,Z3708,Z165,Z165⟩,⟨Z908,Z4821,Z908,Z908⟩,⟨(R u93 Z1529 93),(R Z5488 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z6698 u64 64),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z293,Z4016,Z293,Z293⟩,⟨Z1031,(R (R Z4987 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1822,(R (R (R Z5689 u56 56) u106 106) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z7093,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z465,Z4316,Z465,Z465⟩,⟨(R (R u24 Z1224 24) u56 56),Z5148,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u111 111),Z6070,(R (R u103 (R Z2024 u99 99) 103) u111 111),(R (R u103 (R Z2024 u99 99) 103) u111 111)⟩,⟨(R u127 Z3038 127),(R (R Z7441 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R (R Z7786 u64 64) u99 99),(R u65 Z32 65)⟩,⟨(R Z612 u80 80),Z4751,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1428 60),Z5335,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6430,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z185,Z3760,Z185,Z185⟩,⟨Z941,Z4854,Z941,Z941⟩,⟨(R u93 Z1581 93),Z5536,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6795,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,Z4087,Z329,Z329⟩,⟨Z1091,(R (R Z5025 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1838,(R (R Z5739 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u49 Z2682 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z502,Z4384,Z502,Z502⟩,⟨Z1327,Z5196,Z1327,Z1327⟩,⟨(R u103 Z2063 103),Z6138,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7461 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z692 u16 16),Z4774,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1462 u124 124),Z5373,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),Z6542,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3821,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z985,Z4910,Z985,Z985⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5591 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6857,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,⟨(R Z1147 u88 88),Z5077,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1871,(R (R (R Z5839 u56 56) u106 106) u120 120),Z1871,Z1871⟩,⟨(R u126 Z2777 126),Z7307,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z536,Z4517,Z536,Z536⟩,⟨Z1354,Z5229,Z1354,Z1354⟩,⟨Z2156,Z6218,Z2156,Z2156⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7481 u16 16) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z771 u80 80),Z4800,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R (R Z6599 u64 64) u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z273,Z3922,Z273,Z273⟩,⟨(R u24 Z1002 24),(R Z4945 u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1754,(R (R (R Z5634 u56 56) u106 106) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4231,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1196 u88 88),(R (R Z5111 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1951,Z6002,Z1951,Z1951⟩,⟨Z2893,(R (R Z7408 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z558,(R Z4593 u106 106),Z558,Z558⟩,⟨Z1388,Z5259,Z1388,Z1388⟩,⟨Z2218,(R (R Z6307 u16 16) u80 80),Z2218,Z2218⟩,⟨Z3333,(R Z7522 u99 99),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R Z7733 u99 99),(R u65 Z19 65)⟩,⟨(R Z590 u16 16),Z4734,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1414,Z5316,Z1414,Z1414⟩,⟨Z2255,Z6378,Z2255,Z2255⟩⟩,⟨⟨Z173,Z3716,Z173,Z173⟩,⟨Z923,Z4828,Z923,Z923⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5510,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2490 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z297,Z4031,Z297,Z297⟩,⟨(R Z1038 u88 88),(R (R Z4998 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1826,(R Z5710 u106 106),Z1826,Z1826⟩,⟨Z2628,(R Z7157 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z472,Z4332,Z472,Z472⟩,⟨(R u29 Z1267 29),Z5159,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 (R Z2029 u99 99) 103) u111 111),Z6086,(R (R u103 (R Z2029 u99 99) 103) u111 111),(R (R u103 (R Z2029 u99 99) 103) u111 111)⟩,⟨(R Z3049 u124 124),(R (R Z7445 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R Z7807 u64 64),(R u1 Z37 1)⟩,⟨(R Z616 u80 80),Z4755,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1432 60),(R Z5345 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6446 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z189,Z3764,Z189,Z189⟩,⟨Z962,Z4862,Z962,Z962⟩,⟨(R u93 Z1591 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z6812,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4100,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1111 24),Z5042,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1858,(R Z5768 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R Z7282 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4406 u56 56) u120 120),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1335,(R (R Z5204 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2071,Z6154,Z2071,Z2071⟩,⟨(R u126 Z3195 126),(R (R Z7465 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z696,(R (R Z4780 u56 56) u120 120),Z696,Z696⟩,⟨(R u29 Z1469 29),(R Z5383 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z6554,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z251,Z3830,Z251,Z251⟩,⟨(R u24 Z990 24),(R (R Z4917 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5599,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6873 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4171,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1154 24),Z5089,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5919 u99 99),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,Z7313,Z2787,Z2787⟩⟩,⟨⟨Z543,Z4531,Z543,Z543⟩,⟨Z1358,Z5237,Z1358,Z1358⟩,⟨Z2160,Z6242,Z2160,Z2160⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4804,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z5445,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2446,Z6614,Z2446,Z2446⟩⟩,⟨⟨Z281,Z3986,Z281,Z281⟩,⟨(R u24 Z1006 24),Z4953,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1761,Z5654,Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4254,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1200,Z5121,Z1200,Z1200⟩,⟨Z1962,Z6018,Z1962,Z1962⟩,⟨(R u113 Z2934 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,(R (R Z4606 u56 56) u120 120),Z562,Z562⟩,⟨Z1394,(R (R Z5264 u56 56) u120 120),Z1394,Z1394⟩,⟨(R (R Z2236 u99 99) u111 111),(R (R (R Z6315 u16 16) u80 80) u99 99),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3353,(R Z7537 u99 99),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z7741,(R u65 Z23 65)⟩,⟨Z595,Z4738,Z595,Z595⟩,⟨Z1419,Z5321,Z1419,Z1419⟩,⟨(R u60 Z2259 60),Z6394,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z177,Z3733,Z177,Z177⟩,⟨Z928,Z4838,Z928,Z928⟩,⟨Z1553,(R (R Z5517 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2495 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z302,Z4051,Z302,Z302⟩,⟨Z1042,Z5006,Z1042,Z1042⟩,⟨Z1830,(R Z5718 u106 106),Z1830,Z1830⟩,⟨Z2670,(R (R Z7192 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z478,(R Z4342 u106 106),Z478,Z478⟩,⟨(R u93 Z1287 93),(R Z5173 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,Z6102,Z2045,Z2045⟩,⟨(R u60 Z3060 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R Z7841 u64 64),(R u1 Z41 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4761 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5353,Z1442,Z1442⟩,⟨(R u45 Z2303 45),Z6510,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z193,Z3799,Z193,Z193⟩,⟨Z970,(R (R Z4872 u56 56) u120 120),Z970,Z970⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5566 u106 106),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2517 113),Z6840,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z340,Z4123,Z340,Z340⟩,⟨Z1138,Z5058,Z1138,Z1138⟩,⟨Z1862,(R (R Z5779 u56 56) u120 120),Z1862,Z1862⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (R Z7298 u16 16) u80 80) u99 99),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z518,Z4451,Z518,Z518⟩,⟨Z1342,Z5213,Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6182,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7469 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨(R Z720 u80 80),Z4788,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z5404 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),(R Z6570 u99 99),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z262,Z3860,Z262,Z262⟩,⟨(R u24 Z994 24),Z4926,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1723,(R (R Z5604 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z6925,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z366,Z4190,Z366,Z366⟩,⟨Z1167,(R Z5095 u106 106),Z1167,Z1167⟩,⟨Z1931,Z5966,Z1931,Z1931⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7398 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z547,(R (R Z4537 u56 56) u120 120),Z547,Z547⟩,⟨Z1365,(R (R Z5243 u56 56) u120 120),Z1365,Z1365⟩,⟨Z2197,Z6266,Z2197,Z2197⟩,⟨Z3317,Z7494,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4809 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5457 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6651 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z285,Z3992,Z285,Z285⟩,⟨Z1017,Z4968,Z1017,Z1017⟩,⟨(R Z1787 u39 39),(R (R Z5659 u56 56) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4278,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1206 24),Z5129,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1971,Z6034,Z1971,Z1971⟩,⟨(R u60 Z2962 60),(R (R Z7421 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z567,(R Z4652 u106 106),Z567,Z567⟩,⟨Z1401,(R Z5278 u106 106),Z1401,Z1401⟩,⟨(R (R Z2241 u99 99) u111 111),(R (R Z6330 u16 16) u80 80),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3373,Z7581,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R Z7770 u99 99),(R u65 Z27 65)⟩,⟨Z605,(R Z4744 u106 106),Z605,Z605⟩,⟨(R u60 Z1423 60),Z5329,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2273,(R Z6414 u99 99),Z2273,Z2273⟩⟩,⟨⟨Z181,Z3741,Z181,Z181⟩,⟨Z932,(R (R Z4845 u56 56) u120 120),Z932,Z932⟩,⟨(R u29 Z1564 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z317,Z4068,Z317,Z317⟩,⟨(R u93 Z1076 93),Z5015,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R Z5732 u106 106),Z1834,Z1834⟩,⟨(R Z2678 u124 124),(R (R Z7196 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z491,(R (R Z4356 u56 56) u120 120),Z491,Z491⟩,⟨Z1307,(R (R Z5183 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u103 Z2057 103),Z6118,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u60 Z3067 60),(R (R (R Z7454 u16 16) u80 80) u99 99),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4770,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1451,Z5364,Z1451,Z1451⟩,⟨(R u109 Z2314 109),(R Z6534 u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z980,(R (R Z4890 u56 56) u120 120),Z980,Z980⟩,⟨(R Z1655 u80 80),(R (R Z5577 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2522,(R Z6848 u99 99),Z2522,Z2522⟩⟩,⟨⟨(R u103 Z344 103),Z4132,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1143 u88 88),Z5068,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1866 u99 99),Z5802,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7303 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z530,Z4495,Z530,Z530⟩,⟨Z1347,Z5223,Z1347,Z1347⟩,⟨Z2150,Z6202,Z2150,Z2150⟩,⟨(R u127 Z3242 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z745 u16 16),Z4793,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),Z5422,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R Z6586 u99 99),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z998,Z4932,Z998,Z998⟩,⟨Z1736,Z5619,Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z380,Z4216,Z380,Z380⟩,⟨Z1191,Z5104,Z1191,Z1191⟩,⟨Z1943,Z5986,Z1943,Z1943⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7403 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z554,Z4553,Z554,Z554⟩,⟨Z1380,(R Z5251 u106 106),Z1380,Z1380⟩,⟨Z2210,(R Z6291 u64 64),Z2210,Z2210⟩,⟨Z3321,Z7512,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z159,Z3689,Z159,Z159⟩,⟨Z904,Z4816,Z904,Z904⟩,⟨(R u29 Z1506 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2473,Z6666,Z2473,Z2473⟩⟩,⟨⟨Z289,Z4008,Z289,Z289⟩,⟨Z1024,Z4979,Z1024,Z1024⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R Z7086 u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4294,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1213 24),(R Z5141 u106 106),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 Z2006 103),Z6050,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2999,(R (R Z7437 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z574,(R (R (R Z4660 u56 56) u106 106) u120 120),Z574,Z574⟩,⟨Z1406,(R Z5293 u106 106),Z1406,Z1406⟩,⟨Z2246,(R (R Z6342 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3384,(R Z7611 u64 64),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3424,Z7706,(R u1 Z11 1)⟩,⟨Z585,(R (R Z4695 u56 56) u120 120),Z585,Z585⟩,⟨Z1411,Z5313,Z1411,Z1411⟩,⟨(R u60 Z2252 60),Z6362,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z166,Z3710,Z166,Z166⟩,⟨Z920,(R (R Z4822 u56 56) u120 120),Z920,Z920⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5490 u56 56) u106 106) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z6716 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z294,(R Z4023 u106 106),Z294,Z294⟩,⟨Z1035,Z4991,Z1035,Z1035⟩,⟨Z1823,Z5693,Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R Z7094 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z466,Z4319,Z466,Z466⟩,⟨(R (R u24 Z1225 24) u56 56),(R Z5150 u106 106),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u111 111),Z6074,(R (R u103 (R Z2025 u99 99) 103) u111 111),(R (R u103 (R Z2025 u99 99) 103) u111 111)⟩,⟨(R u127 Z3042 127),(R (R Z7442 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R (R Z7795 u64 64) u99 99),(R u65 Z34 65)⟩,⟨(R Z613 u80 80),Z4752,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1429 60),(R (R Z5336 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6434,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z186,Z3761,Z186,Z186⟩,⟨Z958,(R (R Z4855 u56 56) u120 120),Z958,Z958⟩,⟨(R u93 Z1582 93),Z5537,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),Z6799,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4095 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1095,(R Z5036 u106 106),Z1095,Z1095⟩,⟨Z1855,(R (R Z5743 u56 56) u120 120),Z1855,Z1855⟩,⟨(R u113 Z2708 113),(R (R Z7264 u64 64) u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z506,Z4388,Z506,Z506⟩,⟨Z1329,Z5197,Z1329,Z1329⟩,⟨(R u103 Z2065 103),Z6142,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7462 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z693 u16 16),Z4775,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1464 u124 124),(R Z5375 u106 106),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2326 109),Z6543,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z986,Z4911,Z986,Z986⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5593,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6862 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z4152,Z354,Z354⟩,⟨Z1148,Z5079,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5843 u56 56) u106 106) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u126 Z2778 126),Z7309,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z539,Z4520,Z539,Z539⟩,⟨Z1355,Z5230,Z1355,Z1355⟩,⟨Z2157,Z6226,Z2157,Z2157⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7484 u16 16) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4801,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1490 93),(R Z5436 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z6602,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z275,Z3975,Z275,Z275⟩,⟨Z1003,Z4946,Z1003,Z1003⟩,⟨Z1757,(R (R Z5639 u56 56) u120 120),Z1757,Z1757⟩,⟨Z2574,(R Z7021 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R Z401 u80 80),Z4235,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1197 u88 88),Z5116,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨(R u113 Z2921 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z559,(R Z4595 u106 106),Z559,Z559⟩,⟨Z1389,(R Z5261 u106 106),Z1389,Z1389⟩,⟨Z2219,(R (R Z6310 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3339,Z7524,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R Z7734 u99 99),(R u65 Z20 65)⟩,⟨(R Z591 u16 16),Z4735,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,Z5317,Z1416,Z1416⟩,⟨(R u60 Z2256 60),Z6382,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z174,Z3718,Z174,Z174⟩,⟨Z924,(R Z4831 u106 106),Z924,Z924⟩,⟨(R u93 Z1534 93),Z5512,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2491 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z298,(R (R Z4034 u56 56) u120 120),Z298,Z298⟩,⟨Z1039,Z5002,Z1039,Z1039⟩,⟨Z1827,Z5711,Z1827,Z1827⟩,⟨(R u60 Z2648 60),(R Z7162 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z475,Z4333,Z475,Z475⟩,⟨Z1278,Z5160,Z1278,Z1278⟩,⟨Z2030,Z6090,Z2030,Z2030⟩,⟨(R u60 Z3054 60),(R (R Z7446 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R Z7816 u64 64),(R u1 Z38 1)⟩,⟨(R Z617 u80 80),Z4757,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1433 60),Z5347,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2297 45),Z6494,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z190,Z3765,Z190,Z190⟩,⟨Z967,Z4863,Z967,Z967⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5552 u106 106),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2514 113),Z6832,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z334,Z4103,Z334,Z334⟩,⟨Z1114,(R (R Z5043 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1859,(R Z5769 u106 106),Z1859,Z1859⟩,⟨(R Z2731 u125 125),(R (R Z7293 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4407 u56 56) u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1336,Z5208,Z1336,Z1336⟩,⟨(R Z2082 u120 120),Z6158,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3196 126),(R (R Z7466 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z714,Z4784,Z714,Z714⟩,⟨(R u29 Z1471 29),Z5385,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),Z6558,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z255,Z3854,Z255,Z255⟩,⟨Z991,Z4922,Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,(R (R Z4174 u56 56) u120 120),Z360,Z360⟩,⟨(R u24 Z1155 24),Z5091,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5954,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),Z7314,(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z544,Z4534,Z544,Z544⟩,⟨Z1359,Z5238,Z1359,Z1359⟩,⟨Z2162,Z6254,Z2162,Z2162⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7490,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4806 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5447 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u64 64),Z6618,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z282,Z3988,Z282,Z282⟩,⟨(R u24 Z1007 24),Z4955,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1762 u106 106),(R Z5656 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2578 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4256,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u24 Z1202 24),Z5122,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1963,Z6022,Z1963,Z1963⟩,⟨(R u113 Z2939 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z563,(R (R Z4607 u56 56) u120 120),Z563,Z563⟩,⟨Z1395,(R Z5270 u106 106),Z1395,Z1395⟩,⟨(R (R Z2237 u99 99) u111 111),(R (R Z6318 u16 16) u80 80),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3357,(R (R Z7538 u64 64) u99 99),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,Z7742,(R u65 Z24 65)⟩,⟨Z599,Z4739,Z599,Z599⟩,⟨(R u60 Z1420 60),Z5322,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2260,(R Z6398 u64 64),Z2260,Z2260⟩⟩,⟨⟨Z178,Z3735,Z178,Z178⟩,⟨Z929,Z4840,Z929,Z929⟩,⟨(R u29 Z1554 29),Z5521,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z6784 u16 16) u80 80) u99 99),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z305,Z4055,Z305,Z305⟩,⟨(R u29 Z1044 29),Z5007,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5719,Z1831,Z1831⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7193 u16 16) u80 80) u99 99),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z479,Z4348,Z479,Z479⟩,⟨(R u93 Z1292 93),(R (R (R Z5174 u56 56) u106 106) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z6106,Z2048,Z2048⟩,⟨(R u60 Z3061 60),(R (R Z7451 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4764 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1445,Z5357,Z1445,Z1445⟩,⟨(R u45 Z2304 45),Z6518,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z194,Z3800,Z194,Z194⟩,⟨Z971,(R Z4883 u106 106),Z971,Z971⟩,⟨Z1606,(R Z5567 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z6841,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4126,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1139,Z5062,Z1139,Z1139⟩,⟨Z1863,(R Z5796 u106 106),Z1863,Z1863⟩,⟨(R Z2757 u56 56),(R (R Z7299 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z519,(R (R Z4453 u56 56) u120 120),Z519,Z519⟩,⟨Z1343,(R Z5215 u106 106),Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z6190,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7470 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z721 u80 80),Z4789,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1476 29),(R (R Z5408 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2338 45),(R Z6574 u99 99),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z263,Z3861,Z263,Z263⟩,⟨(R u24 Z995 24),Z4927,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1730,Z5608,Z1730,Z1730⟩,⟨(R u113 Z2551 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4199,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1186,Z5096,Z1186,Z1186⟩,⟨Z1936,(R (R Z5970 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7400 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z548,(R (R Z4538 u56 56) u120 120),Z548,Z548⟩,⟨Z1368,Z5247,Z1368,Z1368⟩,⟨Z2198,Z6270,Z2198,Z2198⟩,⟨Z3318,Z7495,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3672,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4813,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6654,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z286,Z3994,Z286,Z286⟩,⟨Z1018,Z4970,Z1018,Z1018⟩,⟨(R Z1788 u39 39),Z5666,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z7082,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4280,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1207 24),Z5133,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1972,Z6038,Z1972,Z1972⟩,⟨(R u126 Z2979 126),(R (R Z7434 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z568,(R Z4655 u106 106),Z568,Z568⟩,⟨Z1402,Z5279,Z1402,Z1402⟩,⟨Z2242,(R (R Z6334 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3375,Z7582,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R (R Z7775 u64 64) u99 99),(R u65 Z28 65)⟩,⟨Z606,Z4745,Z606,Z606⟩,⟨Z1424,Z5330,Z1424,Z1424⟩,⟨Z2275,Z6418,Z2275,Z2275⟩⟩,⟨⟨Z182,Z3756,Z182,Z182⟩,⟨Z933,Z4849,Z933,Z933⟩,⟨(R u29 Z1565 29),Z5532,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4071,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1077 93),Z5016,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R Z5733 u106 106),Z1835,Z1835⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7197 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z496,Z4376,Z496,Z496⟩,⟨Z1321,Z5193,Z1321,Z1321⟩,⟨(R u103 Z2058 103),Z6126,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z3068 60),(R (R (R Z7455 u16 16) u80 80) u99 99),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4771,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1453,(R Z5366 u106 106),Z1453,Z1453⟩,⟨(R u109 Z2315 109),(R Z6535 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z982,(R (R Z4894 u56 56) u120 120),Z982,Z982⟩,⟨(R (R Z1656 u80 80) u88 88),Z5587,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),(R Z6849 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4136,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1144 u88 88),(R (R Z5069 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1867 u99 99),(R (R Z5803 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u126 Z2768 126),(R (R Z7304 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z531,(R (R Z4497 u56 56) u120 120),Z531,Z531⟩,⟨Z1348,Z5224,Z1348,Z1348⟩,⟨Z2151,Z6206,Z2151,Z2151⟩,⟨(R u127 Z3244 127),(R (R Z7476 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z746 u16 16),Z4794,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5424 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6590 u99 99),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z999,(R (R Z4933 u56 56) u120 120),Z999,Z999⟩,⟨Z1737,(R (R Z5621 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,Z4219,Z383,Z383⟩,⟨Z1192,Z5106,Z1192,Z1192⟩,⟨Z1944,Z5990,Z1944,Z1944⟩,⟨(R u127 Z2831 127),(R (R Z7404 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z555,Z4556,Z555,Z555⟩,⟨Z1381,Z5253,Z1381,Z1381⟩,⟨Z2211,(R (R Z6294 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3323,(R Z7513 u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z162,Z3690,Z162,Z162⟩,⟨Z905,Z4817,Z905,Z905⟩,⟨(R u29 Z1508 29),(R Z5474 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2475,Z6674,Z2475,Z2475⟩⟩,⟨⟨Z290,Z4010,Z290,Z290⟩,⟨Z1025,Z4980,Z1025,Z1025⟩,⟨Z1819,Z5675,Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z7088,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,(R (R Z4298 u56 56) u120 120),Z455,Z455⟩,⟨(R u24 Z1215 24),Z5142,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2007 103),Z6058,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u60 Z3009 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z575,Z4675,Z575,Z575⟩,⟨Z1407,(R (R (R Z5294 u56 56) u106 106) u120 120),Z1407,Z1407⟩,⟨Z2247,(R (R Z6343 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3385,(R Z7622 u64 64),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34922 ok34922)
