import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s41553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 7231871364596804927524) (lf 57349)) (node (lf 105015240155303) (lf 1135039058432458864) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 7527091332868290822190) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 1130538755527983112) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9740205152083120300038) (lf 3506557) (lf 9076861025044543668262) (lf 9740205152083120300038)) (node (lf 101717107859607) (lf 112155286831120) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844770111562) (lf 1144013269854847028) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 13798732086116386390070) (lf 1130511270958104632) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3691175943) (lf 136350985117740) (lf 3691175943) (lf 3691175943)) (node (lf 8523341879) (lf 900819985864507432) (lf 8523341879) (lf 8523341879)) (node (lf 1089999768121016482) (lf 1135043457754038326) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 141304359002361) (lf 7674728314962298044424) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8486322024707295297670) (lf 131948912074816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 8855247897879028072492) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 1117009269511323724) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 8560036925811680657422) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3490139) (lf 828752497295687716) (lf 1335435)) (node (lf 11879694508) (lf 16643325968) (lf 11879694508) (lf 11879694508)) (node (lf 1728595) (lf 1117002670428192814) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 140754333843470) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 24740152582149) (lf 100060054863888) (lf 1107999869354557520) (lf 24740152582149)) (node (lf 35737953558569) (lf 954875276826345488) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 9298122882434240004148) (lf 6241820749) (lf 6241820749)) (node (lf 140204310192311) (lf 140754334285892) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1548429) (lf 136351119163427) (lf 1548429) (lf 1548429)) (node (lf 680003) (lf 139646432968744) (lf 680003) (lf 680003)) (node (lf 1876133) (lf 1135019264605519936) (lf 1876133) (lf 1876133)) (node (lf 3293443) (lf 6789140486433576091660) (lf 3293443) (lf 3293443))) (node (node (lf 3020251147) (lf 136352864206915) (lf 3020251147) (lf 3020251147)) (node (lf 1663115) (lf 963864884029161516) (lf 1663115) (lf 1663115)) (node (lf 132507057873069) (lf 1144050658485190732) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457325) (lf 8560226076996030562318) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 1153035864822644772) (lf 13221568645)) (node (lf 1482805) (lf 819750793317302288) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 963865984212058158) (lf 14295916741) (lf 14295916741)) (node (lf 16577880275) (lf 1130538756467507222) (lf 16577880275) (lf 16577880275))) (node (node (lf 25839664226311) (lf 16643285008) (lf 8560226100085774745656) (lf 25839664226311)) (node (lf 11585104751533025017898) (lf 1135024762163740688) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827031) (lf 100062001102902) (lf 1827031) (lf 1827031)) (node (lf 141303956185273) (lf 1130534364192292972) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1400995) (lf 136351522775092) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 963886874261880872) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023655) (lf 139646433230912) (lf 2023655) (lf 2023655)) (node (lf 3391755) (lf 9076861010750892507148) (lf 3391755) (lf 3391755))) (node (node (lf 11068532857727317475340) (lf 1135019264605519939) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114897932) (lf 7896161321232462676012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 1080981565830070358) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3277113) (lf 1071946878649925652) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 1071953479478394918) (lf 11208351879)) (node (lf 31339772796951) (lf 963869282075574288) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951382) (lf 7527091336166825705524) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980418741) (lf 1130531060959739942) (lf 16980418741) (lf 16980418741))) (node (node (lf 1204243) (lf 10939531304) (lf 9076861041537218084932) (lf 1204243)) (node (lf 4094074925) (lf 94564442800168) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 9371864823832450269238) (lf 876647) (lf 876647)) (node (lf 16980484285) (lf 8707601867903835865096) (lf 16980484285) (lf 16980484285))) (node (node (lf 1026915284114751620) (lf 136351656206390) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1144052852273938472) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 9371900862525073948744) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277077) (lf 8559964868217642598414) (lf 3277077) (lf 3277077))) (node (node (lf 6936768500368374268044) (lf 136353803845699) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 9298239971626505338924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 1135043461646352496) (lf 16175194343) (lf 16175194343)) (node (lf 3342661) (lf 6789140491931134230550) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286727) (lf 3408215) (lf 9076545771971115532324) (lf 286727)) (node (lf 131404458762415) (lf 139654620758083) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418129) (lf 9297978763947629002798) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792527921232) (lf 1130511268005314572) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 109960357789828) (lf 3408255) (lf 1044936280431722552) (lf 109960357789828)) (node (lf 105015642742935) (lf 131948912050192) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 7822338320538517733428) (lf 2056413) (lf 2056413)) (node (lf 136905775538359) (lf 1130533261190987832) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12282159251) (lf 810743593928343587) (lf 12282159251) (lf 12282159251)) (node (lf 12819292335) (lf 100062001020968) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 954873077803057216) (lf 7047258149) (lf 7047258149)) (node (lf 1157564759124410608) (lf 936823495189987336) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 31338833174537) (lf 138546787123235) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 819749694476828716) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930661) (lf 8855401037858544992332) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227943) (lf 1153012773601722382) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3408225) (lf 1153022670682914852) (lf 872488965)) (node (lf 1466419) (lf 819749693805658128) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 7896125293534955274286) (lf 14295916691) (lf 14295916691)) (node (lf 141303419117745) (lf 138001057775636) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9887652990688889487364) (lf 109955995164688) (lf 130853695766616) (lf 9887652990688889487364)) (node (lf 12416639157) (lf 136353132675088) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 1135006070466150452) (lf 16980353237) (lf 16980353237)) (node (lf 9372063017957968232630) (lf 1130534362313244752) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 157234323701774) (lf 1135002774548742190) (lf 157234323701774) (lf 157234323701774)) (node (lf 55531042086981) (lf 109957605818408) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986815079) (lf 1080980466318344256) (lf 7986815079) (lf 7986815079)) (node (lf 3416479) (lf 8560027917512914272268) (lf 3416479) (lf 3416479))) (node (node (lf 11745468587) (lf 954875282128011340) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 1135001672419377196) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057823949) (lf 1117010369559838804) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440943) (lf 9076842997451894620174) (lf 3440943) (lf 3440943)))) (node (node (node (lf 882795696314450053) (lf 3342697) (lf 1107975676206186532) (lf 882795696314450053)) (node (lf 93089501971846011145191444) (lf 954858784151683088) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587159) (lf 9371909855430677545006) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712098005) (lf 1130504672546062372) (lf 16712098005) (lf 16712098005))) (node (node (lf 9961448974183116652550) (lf 138549404860432) (lf 8707908139066776682552) (lf 9961448974183116652550)) (node (lf 2056381) (lf 138546787385360) (lf 2056381) (lf 2056381)) (node (lf 53332555800657) (lf 1144014369366474806) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007731) (lf 140754334629998) (lf 1007731) (lf 1007731))) (node (node (lf 55528894308389) (lf 1144013272338382900) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878649892996) (lf 1135023662652096552) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227529) (lf 138555109113920) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211535) (lf 747675606019375118) (lf 3211535) (lf 3211535))) (node (node (lf 97318390292621) (lf 116554675683395) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 9298113870836938735660) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574823) (lf 1117024663345430614) (lf 69826572574823) (lf 69826572574823)) (node (lf 3522875) (lf 936839987327189012) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3211639) (lf 8560118003799113007142) (lf 1368199)) (node (lf 30239992635415) (lf 1135006070465789968) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210438565960) (lf 8855256909476329340980) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1135043461781422260) (lf 140754334040102) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 14161207443) (lf 16643547176) (lf 1107999865461997648) (lf 14161207443)) (node (lf 1548469) (lf 819750793317302312) (lf 1548469) (lf 1548469)) (node (lf 942147) (lf 9298113876334496874550) (lf 942147) (lf 942147)) (node (lf 14093884496544902398014) (lf 747672310840082440) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30239724216359) (lf 1144014371850010678) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745221) (lf 7527055302971760164908) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579048063176) (lf 136352864403528) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277079) (lf 792723703900438542) (lf 3277079) (lf 3277079))) (node (node (lf 8707709974640019669132) (lf 1144031964036055126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958097) (lf 810743594733699118) (lf 1958097) (lf 1958097)) (node (lf 16175194287) (lf 1130480481410842632) (lf 16175194287) (lf 16175194287)) (node (lf 3293515) (lf 8560027923010472411158) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 936845490522816548) (lf 1106053)) (node (lf 105015105872015) (lf 100059182333968) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 963865983540789294) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363537) (lf 137998238908430) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9814001136676590682123) (lf 112161125400643) (lf 936856486444400708) (lf 9814001136676590682123)) (node (lf 9076653869361651925158) (lf 918844280247222288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 1117004869854134324) (lf 1728715) (lf 1728715)) (node (lf 136905775440087) (lf 936856482887630916) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14429905047) (lf 95662008434734) (lf 14429905047) (lf 14429905047)) (node (lf 1441187619047702584) (lf 1144014369366392872) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 136352864206912) (lf 15906709733) (lf 15906709733)) (node (lf 141304157634800) (lf 140746615881736) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 57728185999397) (lf 139648916504640) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 819749696624312364) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1080976068271931468) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424553) (lf 96766553423886) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 8781532974780047196196) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 954857684640038928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 9298077843139431333934) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 138004279394324) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11610988677) (lf 117653515821072) (lf 140753059053672) (lf 11610988677)) (node (lf 136351858475188) (lf 116554675683344) (lf 136351858475188) (lf 136351858475188)) (node (lf 2072797) (lf 9372026952319524274228) (lf 2072797) (lf 2072797)) (node (lf 16712130793) (lf 138004682096728) (lf 16712130793) (lf 16712130793))) (node (node (lf 1288081174635397134) (lf 819754099167117364) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 97926681115943860034904130) (lf 1144024264971190312) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 117654187327552) (lf 7986798631) (lf 7986798631)) (node (lf 3514795) (lf 7231871351402665394188) (lf 3514795) (lf 3514795))) (node (node (lf 15772016811) (lf 112156629106723) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 9298059827641410191404) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 1135023662652194900) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391797) (lf 747687700647411732) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3260781) (lf 1153049058962374692) (lf 2617319431)) (node (lf 12416622771) (lf 136351119163408) (lf 12416622771) (lf 12416622771)) (node (lf 12617996333166656897046) (lf 1144009971320225838) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16309199029) (lf 1130531060825522212) (lf 16309199029) (lf 16309199029))) (node (node (lf 9346855575561) (lf 94568939094056) (lf 936856480538820676) (lf 9346855575561)) (node (lf 1466539) (lf 1144046255204073488) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 1117002670965063734) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056427) (lf 96766150213640) (lf 2056427) (lf 2056427))) (node (node (lf 88253503491431971867082756) (lf 954863182198366262) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1892553) (lf 1135024762163740712) (lf 1892553) (lf 1892553)) (node (lf 13282160193960349040712) (lf 7896125307828606435400) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408145) (lf 1071934784021889038) (lf 3408145) (lf 3408145))) (node (node (lf 97318390243469) (lf 1135023665269669972) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 1117010366875484204) (lf 130306960629957) (lf 130306960629957)) (node (lf 110621361578709332567834670) (lf 1144050659156279382) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3473729) (lf 130853695766548) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134925950983) (lf 3449251) (lf 8560226090190170095654) (lf 40134925950983)) (node (lf 93694038668630720082395158) (lf 918834384642424848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778333) (lf 900818886352961588) (lf 778333) (lf 778333)) (node (lf 1135043460841767092) (lf 138002669371472) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 1243022085866012676) (lf 94562295316515) (lf 140753058463832) (lf 1243022085866012676)) (node (lf 2072765) (lf 95663954444328) (lf 2072765) (lf 2072765)) (node (lf 1990885) (lf 9298122883533751631926) (lf 1990885) (lf 1990885)) (node (lf 141304358953151) (lf 882802293115224072) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88859811120685952352403462) (lf 116553870237760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 1116988376642601004) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117024664621465800) (lf 9298239987019668127816) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3408159) (lf 738668410120208398) (lf 3408159) (lf 3408159))) (node (node (lf 61026049777679) (lf 16643784739) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958091) (lf 7896017207143898185774) (lf 1958091) (lf 1958091)) (node (lf 17114718439) (lf 138000521560072) (lf 17114718439) (lf 17114718439)) (node (lf 3440973) (lf 7674593214670058078230) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1107982276363206692) (lf 1138823)) (node (lf 8781505959783715651726) (lf 116553870016528) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948557) (lf 1135002771931004974) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856721) (lf 1130517865209397262) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476787339) (lf 95660598910992) (lf 114361021169744) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 1080973869248479248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 9298113875234985246772) (lf 1810525) (lf 1810525)) (node (lf 140204310421687) (lf 1130533261996294212) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1515671) (lf 95663954444323) (lf 1515671) (lf 1515671)) (node (lf 175926223028280) (lf 6442975272) (lf 175926223028280) (lf 175926223028280)) (node (lf 1941733) (lf 963882476215304256) (lf 1941733) (lf 1941733)) (node (lf 3219847) (lf 792711609138135052) (lf 3219847) (lf 3219847))) (node (node (lf 10920940896786378440740) (lf 963880277192015939) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1679563) (lf 9371765739143089799212) (lf 1679563) (lf 1679563)) (node (lf 110016824881924623630630956) (lf 1117024662674341964) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309867) (lf 140749300678670) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 8560226089090658467876) (lf 4630814725)) (node (lf 12282388627) (lf 136350984929296) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 8855392014166615818286) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651140118578511626290) (lf 138000521674774) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 1171471) (lf 6442999824) (lf 140753998577782) (lf 1171471)) (node (lf 1007677) (lf 1144030862041055248) (lf 1007677) (lf 1007677)) (node (lf 794719) (lf 900819985864589366) (lf 794719) (lf 794719)) (node (lf 136905775456441) (lf 1130533264412213352) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 352291) (lf 918833285130903604) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 1080976068271767592) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 1144031961552699456) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 1062946278478807052) (lf 3211529) (lf 3211529))) (node (node (lf 59926403964965) (lf 1080976068271767619) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 8855355984270085161004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167116) (lf 9372026969911710318676) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408183) (lf 936838887815544852) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 882802295128490022) (lf 9597689991)) (node (lf 12416622757) (lf 98960341893136) (lf 12416622757) (lf 12416622757)) (node (lf 14430134423) (lf 1135043457217167406) (lf 14430134423) (lf 14430134423)) (node (lf 16711983317) (lf 138000521805862) (lf 16711983317) (lf 16711983317))) (node (node (lf 1224988445433233416) (lf 109962102112296) (lf 1153035866970128452) (lf 1224988445433233416)) (node (lf 1548349) (lf 810742494416699432) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 918834385984782390) (lf 876645) (lf 876645)) (node (lf 1711436586065559612) (lf 6789140484234552836104) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 125906229502117) (lf 100062001127478) (lf 125906229502117) (lf 125906229502117)) (node (lf 1892567) (lf 139646433230888) (lf 1892567) (lf 1892567)) (node (lf 13282160193960348811304) (lf 9298077857433082495048) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522833) (lf 792716007318929422) (lf 3522833) (lf 3522833))) (node (node (lf 130304007577741) (lf 117658683703382) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 136350985355308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735787) (lf 1144046255204073568) (lf 140203907735787) (lf 140203907735787)) (node (lf 3178821) (lf 17180590100) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 1153035864956862502) (lf 9740061023700435124228)) (node (lf 93696104730989123407757334) (lf 136351656099856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778323) (lf 98962489475124) (lf 778323) (lf 778323)) (node (lf 69826975162455) (lf 138004548419692) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1243039680132456452) (lf 963864884029186092) (lf 9076870070726705397868) (lf 1243039680132456452)) (node (lf 532543) (lf 918833285130780712) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1144014369366736950) (lf 1892515) (lf 1892515)) (node (lf 9445881521099734106302) (lf 140749300629512) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005875298439) (lf 6442975267) (lf 127005875298439) (lf 127005875298439)) (node (lf 12101460473106039078920) (lf 7527082324569524437036) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449960491) (lf 9372081006510169096264) (lf 7449960491) (lf 7449960491)) (node (lf 3522847) (lf 6789149494732342476814) (lf 3522847) (lf 3522847))) (node (node (lf 11142328850567594852366) (lf 138546787385411) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1958031) (lf 9297969756748374245422) (lf 1958031) (lf 1958031)) (node (lf 9372026984762366017710) (lf 137997836812296) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3178833) (lf 140747555405846) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90117) (lf 3473749) (lf 7674593222366639472676) (lf 90117)) (node (lf 97318524477583) (lf 1135039055815114819) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388905489) (lf 7822239238048180518958) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 140754333794312) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9740205152083120300036) (lf 3539325) (lf 882806693846089784) (lf 9740205152083120300036)) (node (lf 135802102669479) (lf 116553870213136) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 7527172400960118521908) (lf 1827037) (lf 1827037)) (node (lf 13798700558169410289718) (lf 1130517868027969592) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5838659591) (lf 1135001675037114412) (lf 5838659591) (lf 5838659591)) (node (lf 516143) (lf 918834384642424872) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1144050657008795702) (lf 1876069) (lf 1876069)) (node (lf 141304359002353) (lf 882780299661443080) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 31338833174565) (lf 16643522595) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638077641) (lf 1116991675177533484) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023324234301610) (lf 9298113888429124780108) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326245) (lf 8707610878401625505806) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3539291) (lf 8560118002699601379364) (lf 1335443)) (node (lf 131953275027628) (lf 138546786926608) (lf 131953275027628) (lf 131953275027628)) (node (lf 5839167571) (lf 9298059828740921819182) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314385) (lf 137999715434516) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 42332338626565) (lf 4295254032) (lf 140751448440912) (lf 42332338626565)) (node (lf 35737953542185) (lf 963882476215304208) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369941) (lf 9371909858729212428340) (lf 8389369941) (lf 8389369941)) (node (lf 135805189939383) (lf 138002668650576) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1810573) (lf 136351120121902) (lf 1810573) (lf 1810573)) (node (lf 1613893) (lf 918844280247222312) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1144026463994478656) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 7231862344203410636812) (lf 3318163) (lf 3318163))) (node (node (lf 7181017131) (lf 1135017068199903304) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 94564442964012) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 9372081008709192351820) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522861) (lf 8781587005880947834894) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3228009) (lf 1044925280483475492) (lf 11074117765)) (node (lf 31339638579237) (lf 95661806960656) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832804037) (lf 8855401021365870575662) (lf 14832804037) (lf 14832804037)) (node (lf 16577880243) (lf 140754333909014) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 16644333584) (lf 1153035866164822072) (lf 3154255887)) (node (lf 1564861) (lf 1144031961552699408) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 1080963973643763766) (lf 17114587351) (lf 17114587351)) (node (lf 1153058410315186360) (lf 1130538762238869612) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1466531) (lf 136351521988660) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 116554675683368) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 136355548889152) (lf 16577781927) (lf 16577781927)) (node (lf 3195149) (lf 1153051256375050252) (lf 3195149) (lf 3195149))) (node (node (lf 11068532865973856059404) (lf 1144026466477916236) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912724082885) (lf 954857685445673004) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 136353803927638) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3309881) (lf 1107975676205760532) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1171591) (lf 3482023) (lf 1107982276497424422) (lf 1171591)) (node (lf 31339772698647) (lf 98962489376784) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 7822239241346715402292) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980287669) (lf 1130533259983028262) (lf 16980287669) (lf 16980287669))) (node (node (lf 1543675923) (lf 6442999848) (lf 1044949469739286608) (lf 1543675923)) (node (lf 8389107765) (lf 136350984929320) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 954863183003811894) (lf 843843) (lf 843843)) (node (lf 9445872513899808129212) (lf 1153011673687425032) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1026919682161262724) (lf 1135007169977434147) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852101) (lf 6641611587432091074604) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803301) (lf 963880277863219272) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293461) (lf 8781325797102559870990) (lf 3293461) (lf 3293461))) (node (node (lf 8707709976289488486564) (lf 1135024762163740707) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712331) (lf 9372026947921477763116) (lf 1712331) (lf 1712331)) (node (lf 132507192058031) (lf 1144050660901109872) (lf 132507192058031) (lf 132507192058031)) (node (lf 3457353) (lf 7231862349700968775702) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548871) (lf 3424599) (lf 1153012775078117412) (lf 548871)) (node (lf 131403519221903) (lf 1144052854756982908) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192777) (lf 900815587818078254) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 137998105247756) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1138699) (lf 3441023) (lf 1062950678941237304) (lf 1138699)) (node (lf 135802505322663) (lf 16643522576) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 7896125296833490157620) (lf 1827027) (lf 1827027)) (node (lf 140204444672231) (lf 1130534360702631992) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14429642899) (lf 810743601377476654) (lf 14429642899) (lf 14429642899)) (node (lf 17114325175) (lf 1080963973643681832) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 963880277192015936) (lf 7315693637) (lf 7315693637)) (node (lf 141304291885304) (lf 8560226073697495678984) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 57728185999399) (lf 138549404860480) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 7379517379178834346028) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722662989) (lf 1117010369022967884) (lf 62129722662989) (lf 62129722662989)) (node (lf 3260711) (lf 828759097989333006) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 7674728330355460833316) (lf 1409359877)) (node (lf 3691421747) (lf 94562295316496) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 918829987938271278) (lf 16309215443) (lf 16309215443)) (node (lf 9445818464107210014928) (lf 138001863180308) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 81000834017446539126980612) (lf 112161125400592) (lf 135251742343256) (lf 81000834017446539126980612)) (node (lf 136901614297269) (lf 1135019264605519888) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810645) (lf 1144013269855109172) (lf 1810645) (lf 1810645)) (node (lf 9150697582724241866934) (lf 140754334384208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 157236471185422) (lf 1135002771931029550) (lf 157236471185422) (lf 157236471185422)) (node (lf 46734412128261) (lf 1080973869248479272) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 136353669611584) (lf 7047274535) (lf 7047274535)) (node (lf 3424517) (lf 8707601870102859120652) (lf 3424517) (lf 3424517))) (node (node (lf 11611234443) (lf 954875276826345539) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 1144008871808335916) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 9371909876321398472788) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457327) (lf 9076861011850404134926) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3178861) (lf 140748494929956) (lf 1105927)) (node (lf 11363464596172608782372) (lf 963865983540641808) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 65426915254295) (lf 1080959575597514798) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712097973) (lf 1130511269615927332) (lf 16712097973) (lf 16712097973))) (node (node (lf 11745222795) (lf 138546787147792) (lf 1153049060304551992) (lf 11745222795)) (node (lf 1564851) (lf 139646433230864) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 7896107283534492270646) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072827) (lf 140754334695542) (lf 2072827) (lf 2072827))) (node (node (lf 29140078338053) (lf 100059853537315) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276696404100) (lf 1144030862041055272) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 62129454227497) (lf 139654620758080) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244303) (lf 96766552866830) (lf 3244303) (lf 3244303))) (node (node (lf 130304007577771) (lf 1080980466318344259) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 9371900847131911159852) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 9298239994716249522262) (lf 69826572574767) (lf 69826572574767)) (node (lf 3350935) (lf 101166881374228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1153022670817132582) (lf 1122313)) (node (lf 65424633258023) (lf 1144013269854748688) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549287205854937160) (lf 1116992775226048564) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1135043461781291188) (lf 101166881923128) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 115460667523219) (lf 138549404860456) (lf 140751447720016) (lf 115460667523219)) (node (lf 16980091061) (lf 900815587817930792) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 9371900852629469298742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544365527102) (lf 8560036922513145774088) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88858040197222780681601030) (lf 109955995164736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 7822203208151649861676) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117024664621465828) (lf 1135017065582428232) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293463) (lf 6789140487533087719438) (lf 3293463) (lf 3293463))) (node (node (lf 8707709976289488437388) (lf 1144031961552699459) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712271) (lf 7379508373079091216430) (lf 1712271) (lf 1712271)) (node (lf 17114718443) (lf 137997836255240) (lf 17114718443) (lf 17114718443)) (node (lf 3342667) (lf 8781388851895389683734) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 96768029818916) (lf 1138821)) (node (lf 7010555477762724118670) (lf 4295294992) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716473473078755400) (lf 95663954591790) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363505) (lf 1130493675953225742) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9597722763) (lf 10939072528) (lf 107763951403076) (lf 9597722763)) (node (lf 9076653869361651925142) (lf 954873077803057168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 9298077846437966217268) (lf 2056403) (lf 2056403)) (node (lf 136905775440055) (lf 1130517868833275972) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118209782145171) (lf 918829986595848227) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702584) (lf 109955995140136) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908965) (lf 1135017065582231616) (lf 1908965) (lf 1908965)) (node (lf 3162371) (lf 8707908112678497615880) (lf 3162371) (lf 3162371))) (node (node (lf 57727112224777) (lf 139646432993344) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181279307) (lf 8855256905078282829868) (lf 7181279307) (lf 7181279307)) (node (lf 62129722466349) (lf 136353132838988) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457321) (lf 1044931880103510030) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 9076680879959936892964) (lf 4630618117)) (node (lf 12282405043) (lf 963864884028997648) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369429) (lf 9371864819434403758126) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445818464106941382832) (lf 138004547862548) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13758472325) (lf 117658683621392) (lf 1108015262517346412) (lf 13758472325)) (node (lf 516157) (lf 1080980466318344208) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1135043457619820596) (lf 1826911) (lf 1826911)) (node (lf 16712130745) (lf 138005219033176) (lf 16712130745) (lf 16712130745))) (node (node (lf 1335331) (lf 98966985769012) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 954875276826345512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 1080981565829988416) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 8707610877302113878028) (lf 3547567) (lf 3547567))) (node (node (lf 8633859947400709554314) (lf 112161125564492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59929625468997) (lf 7822338316140471222316) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590605) (lf 1144030862041153620) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424565) (lf 96768029392916) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 9076861023945032040484) (lf 1543626759)) (node (lf 12148170917) (lf 1135002771930857488) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215151126) (lf 1117024660661076014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980582629) (lf 1130533259848810532) (lf 16980582629) (lf 16980582629))) (node (node (lf 44531361898509) (lf 95668450738216) (lf 8560226106682844512324) (lf 44531361898509)) (node (lf 2056371) (lf 138555109113872) (lf 2056371) (lf 2056371)) (node (lf 1585320401457315920) (lf 9298059833138968330294) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2072701) (lf 1153003977105915912) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 963870386754863158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646727) (lf 131948912312360) (lf 1646727) (lf 1646727)) (node (lf 13282160193960349040680) (lf 918844281589432392) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440913) (lf 1107963581577723918) (lf 3440913) (lf 3440913))) (node (node (lf 130304007577765) (lf 1135023662652096579) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 9298122878036193493036) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666995246) (lf 9372081014206750490710) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3506497) (lf 17181310996) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 8707800042780114944038) (lf 22541129293829)) (node (lf 93696104730989123407855654) (lf 954863182198259728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761939) (lf 918833285130879028) (lf 761939) (lf 761939)) (node (lf 2023543) (lf 11812167768) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678052057092) (lf 94568939257900) (lf 1108015258624950360) (lf 1243039678052057092)) (node (lf 1564735) (lf 136351119163432) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1080963973644025910) (lf 1876131) (lf 1876131)) (node (lf 141304358887615) (lf 936845488643768328) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 100617059360903) (lf 117653516058659) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 9297942734051098345516) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621449416) (lf 9372026963314640552008) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440927) (lf 8560027918612425900046) (lf 3440927) (lf 3440927))) (node (node (lf 11142112669538808283150) (lf 16644333664) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663119) (lf 810743596881182766) (lf 1663119) (lf 1663119)) (node (lf 140203773452463) (lf 1130504670667014152) (lf 140203773452463) (lf 140203773452463)) (node (lf 3457357) (lf 936845489583292438) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 140749300858916) (lf 1204359)) (node (lf 8781505959783715618958) (lf 117653515862032) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948553) (lf 1144009971319963694) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856689) (lf 137998239465486) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 909820592747806859) (lf 95668450738192) (lf 1044949474571255888) (lf 909820592747806859)) (node (lf 1515577) (lf 136352864206864) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 9371900851529957670964) (lf 6510321749) (lf 6510321749)) (node (lf 135805995245751) (lf 1130534361507938372) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416376969) (lf 95668451147822) (lf 12416376969) (lf 12416376969)) (node (lf 175926223011896) (lf 131948912050216) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906676933) (lf 112156629106752) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 738667307118788620) (lf 3227907) (lf 3227907))) (node (node (lf 10920940888539839889416) (lf 109957605818435) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15772262603) (lf 900814488306450476) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 9298239989218691383372) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326251) (lf 7674674275065304383502) (lf 3326251) (lf 3326251)))) (node (node (node (lf 78582687194285503361908741) (lf 3309923) (lf 8707800041680603316260) (lf 78582687194285503361908741)) (node (lf 16308953267) (lf 1135001672419213328) (lf 16308953267) (lf 16308953267)) (node (lf 12544200349672429731908) (lf 1117009267498057774) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023667) (lf 137998776336406) (lf 2023667) (lf 2023667))) (node (node (lf 1140973579) (lf 131948911812624) (lf 882806687940509752) (lf 1140973579)) (node (lf 516147) (lf 117654187327504) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 918834384642506806) (lf 8523604055) (lf 8523604055)) (node (lf 17249018089) (lf 1130534363923857512) (lf 17249018089) (lf 17249018089))) (node (node (lf 417827) (lf 954862082686738484) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 136353132675112) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 131948912312384) (lf 16577847527) (lf 16577847527)) (node (lf 3260681) (lf 140749300662284) (lf 3260681) (lf 3260681))) (node (node (lf 59926403915789) (lf 136353133387852) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 1117004869317263404) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167084) (lf 1135043459767304276) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424567) (lf 90165859352596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 936845490657034278) (lf 11208302727)) (node (lf 12685058213) (lf 900818886352863248) (lf 12685058213) (lf 12685058213)) (node (lf 16577716439) (lf 1144050656471924782) (lf 16577716439) (lf 16577716439)) (node (lf 16711983285) (lf 1130504672680280102) (lf 16711983285) (lf 16711983285))) (node (node (lf 1225023080250851340) (lf 112161125400616) (lf 1044942872669519940) (lf 1225023080250851340)) (node (lf 4362575925) (lf 94562295316520) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 8855355989767643299894) (lf 942181) (lf 942181)) (node (lf 14020088513050138345532) (lf 7674584199774221926408) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125905692565637) (lf 1080963977066709046) (lf 125905692565637) (lf 125905692565637)) (node (lf 1761415) (lf 136355548889128) (lf 1761415) (lf 1761415)) (node (lf 13282160193960214593576) (lf 9371864833728054919240) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178773) (lf 7231799294908138962958) (lf 3178773) (lf 3178773))) (node (node (lf 103915460010125) (lf 117654187327555) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1135001672419639340) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194347) (lf 138555109113952) (lf 16175194347) (lf 16175194347)) (node (lf 3195205) (lf 1108015258624950292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 1044926379995103270) (lf 9740205138888510980100)) (node (lf 93696104730988573316399126) (lf 1135007169977434128) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778315) (lf 1080962874132135988) (lf 778315) (lf 778315)) (node (lf 69826975162423) (lf 138004682637422) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1237015) (lf 94568939520044) (lf 1153056760375722092) (lf 1237015)) (node (lf 8523358271) (lf 98962489376808) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 1117024661197946934) (lf 1990891) (lf 1990891)) (node (lf 9445881521099733975230) (lf 8560117987306438590472) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1035927981531652258) (lf 10939531328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12101532535098593320968) (lf 7822230229749414133804) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040960235) (lf 7896161338824648720460) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 7231871352502177021966) (lf 3178789) (lf 3178789))) (node (node (lf 11142328850567594819598) (lf 139648916504672) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978771065159822) (lf 9371756733043346669614) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1974385) (lf 1130531058946473992) (lf 1974385) (lf 1974385)) (node (lf 3244369) (lf 9076861016248450646038) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 747687704002871332) (lf 155653)) (node (lf 131403519221927) (lf 1144046255204073539) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192781) (lf 819750796135940142) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171752) (lf 137998104690700) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13490004103) (lf 3359103) (lf 936849889374634040) (lf 13490004103)) (node (lf 100617327796375) (lf 117653516058640) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 900818887963639860) (lf 1810643) (lf 1810643)) (node (lf 140204444672243) (lf 138001058037816) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5838921751) (lf 1135001672419401772) (lf 5838921751) (lf 5838921751)) (node (lf 8523341871) (lf 954863182198259752) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 9372080996614564446262) (lf 7315726437) (lf 7315726437)) (node (lf 141304358969585) (lf 8560172030501967134728) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 22542605918217) (lf 16644333632) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399305) (lf 9297969755648862617644) (lf 14027399305) (lf 14027399305)) (node (lf 1941613) (lf 9371900864724097204300) (lf 1941613) (lf 1941613)) (node (lf 3162407) (lf 8781397854696597929998) (lf 3162407) (lf 3162407)))) (node (node (node (lf 729663413244969092) (lf 3318163) (lf 8707691955289546227748) (lf 729663413244969092)) (node (lf 16107577518) (lf 139646432772112) (lf 16107577518) (lf 16107577518)) (node (lf 14430150867) (lf 9371846805035894243374) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 137999849668628) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 42334217707533) (lf 10939269136) (lf 127555160834136) (lf 42334217707533)) (node (lf 1405154423445291048) (lf 112156629106704) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8389369933) (lf 1080962874132398132) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968363734) (lf 1130531063778312272) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1810621) (lf 136351119335470) (lf 1810621) (lf 1810621)) (node (lf 46734412161093) (lf 954873077803057192) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 963886874261880896) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 7674584201973245181964) (lf 3326211) (lf 3326211))) (node (node (lf 7181033515) (lf 1135017065582231619) (lf 7181033515) (lf 7181033515)) (node (lf 44535388921925) (lf 1080958476085624876) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639725) (lf 963886874932985940) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359023) (lf 1071934784022446094) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3260777) (lf 1062939679261392932) (lf 13221601413)) (node (lf 29140480991253) (lf 900815587817930768) (lf 29140480991253) (lf 29140480991253)) (node (lf 120960574963908) (lf 1117010367009701934) (lf 120960574963908) (lf 120960574963908)) (node (lf 16309182643) (lf 1130494776941264932) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239499) (lf 16643547152) (lf 1044936275599753272) (lf 3154239499)) (node (lf 1548467) (lf 131948912312336) (lf 1548467) (lf 1548467)) (node (lf 2089183) (lf 136351656181814) (lf 2089183) (lf 2089183)) (node (lf 1024123) (lf 140754334613612) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 1026937276964864197) (lf 1080980466318344232) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892519) (lf 1135039055815114816) (lf 1892519) (lf 1892519)) (node (lf 3244301) (lf 675618010907705358) (lf 3244301) (lf 3244301))) (node (node (lf 11068532865973856010252) (lf 1144026463994478659) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724082829) (lf 8855392013067104190508) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1135024762163822678) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 140748494503956) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3424627) (lf 140749300875302) (lf 11208417415)) (node (lf 65424767508519) (lf 1080962874132037648) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 7896026217641687826484) (lf 53332287348809) (lf 53332287348809)) (node (lf 15369674933) (lf 1130534359494672422) (lf 15369674933) (lf 15369674933))) (node (node (lf 3422740499) (lf 131952334995496) (lf 1062963868517204048) (lf 3422740499)) (node (lf 8389107757) (lf 1135001672419213352) (lf 8389107757) (lf 8389107757)) (node (lf 942187) (lf 8855392018564662329398) (lf 942187) (lf 942187)) (node (lf 2089087) (lf 792724803009429512) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113556504708) (lf 1135007172595253302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 783720897457799212) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 8855401035659521736776) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162391) (lf 9076473702282449567758) (lf 3162391) (lf 3162391))) (node (node (lf 8707655931444491223180) (lf 1135024764781297750) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415695) (lf 1135043457082949676) (lf 14027415695) (lf 14027415695)) (node (lf 17114734831) (lf 9372081028500401651824) (lf 17114734831) (lf 17114734831)) (node (lf 3195211) (lf 7674584207470803320854) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3539287) (lf 828759099465728036) (lf 548883)) (node (lf 96218744414351) (lf 1144052852273938499) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 918829986595995694) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 1130531059214909452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1006739467) (lf 3506559) (lf 1071957878195994680) (lf 1006739467)) (node (lf 135801968320663) (lf 138546787123216) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 918833286473154612) (lf 1827019) (lf 1827019)) (node (lf 140204444672215) (lf 1130538758749208632) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12282159239) (lf 95661806960675) (lf 12282159239) (lf 12282159239)) (node (lf 17114325167) (lf 136351656099880) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 109957605818432) (lf 7315693605) (lf 7315693605)) (node (lf 141304291885296) (lf 1153035862943596552) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 57727112241161) (lf 138546787147840) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 7527091331768779194412) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722662957) (lf 9298122895628379537484) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309863) (lf 882802293517877262) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 882795692824231972) (lf 2483101701)) (node (lf 3557187603) (lf 900814488306286608) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 8855355985369596788782) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014896) (lf 138002668584980) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11610988683) (lf 112155286855696) (lf 17181311064) (lf 11610988683)) (node (lf 16711622839) (lf 1144026463994478608) (lf 16711622839) (lf 16711622839)) (node (lf 16980353229) (lf 1117024661063729204) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957162926262) (lf 138004279394392) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 157236471513110) (lf 1144009973803499566) (lf 157236471513110) (lf 157236471513110)) (node (lf 55530505150469) (lf 136352864206888) (lf 55530505150469) (lf 55530505150469)) (node (lf 7986864231) (lf 1135023662652096576) (lf 7986864231) (lf 7986864231)) (node (lf 3449251) (lf 9076536751577721241612) (lf 3449251) (lf 3449251))) (node (node (lf 15772000427) (lf 963882481382768716) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 900814489917128748) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 1080980466318442580) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506479) (lf 9076870019049658892302) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 8707908128071660404772) (lf 1006706695)) (node (lf 11363464596172608782356) (lf 95663954444304) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 65426781003799) (lf 136351119573038) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980533461) (lf 1130517866685792292) (lf 16980533461) (lf 16980533461))) (node (node (lf 11745222791) (lf 139648916504592) (lf 9076861034940148318264) (lf 11745222791)) (node (lf 1564843) (lf 136355548889104) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 900819987475267638) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089211) (lf 792710509358055432) (lf 2089211) (lf 2089211))) (node (node (lf 55528894341157) (lf 100066497396790) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839556) (lf 117654187327528) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731139051561) (lf 1144052852273938496) (lf 57731139051561) (lf 57731139051561)) (node (lf 3260687) (lf 936826793187508238) (lf 3260687) (lf 3260687))) (node (node (lf 95119232770189) (lf 136353670258772) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 963864884700430380) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 9372026971011221946454) (lf 69826438324271) (lf 69826438324271)) (node (lf 3375425) (lf 114361021104148) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541129293831) (lf 3309943) (lf 7674728331454972461094) (lf 22541129293831)) (node (lf 65424633258007) (lf 100059853537296) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549291054346977352) (lf 9297978767246163886132) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1117025763797401780) (lf 138001058758712) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 46732801122323) (lf 139648916504616) (lf 1153049061915164752) (lf 46732801122323)) (node (lf 1548461) (lf 918829986595848232) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 963870382258569270) (lf 1892581) (lf 1892581)) (node (lf 115457101795695841518534718) (lf 1153012773199069192) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811084653856798556166) (lf 112161125400640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 7895990184446622285868) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 1144024264971386952) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326231) (lf 7231862345302922264590) (lf 3326231) (lf 3326231))) (node (node (lf 1433647) (lf 131952334995552) (lf 1433647) (lf 1433647)) (node (lf 14966988943) (lf 7527082325669036064814) (lf 14966988943) (lf 14966988943)) (node (lf 140203773485231) (lf 1130493675550572552) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375437) (lf 9076536757075279380502) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 1044931881579905060) (lf 1204357)) (node (lf 8781505959783715651750) (lf 109955994943504) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226405969936) (lf 1080959575597252654) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507191877809) (lf 1130494775464869902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476770955) (lf 94568939094032) (lf 1044942877501489220) (lf 11476770955)) (node (lf 9076626847213796245654) (lf 963880277192015888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 9371864822732938641460) (lf 2056395) (lf 2056395)) (node (lf 136905775308983) (lf 138001863344196) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870385950048390) (lf 918829992434565166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047702584) (lf 112155286831144) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1144024264971190336) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 1153049057083326472) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999369) (lf 918844280247222339) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996939) (lf 1116992774689177644) (lf 5167996939) (lf 5167996939)) (node (lf 68726792429613) (lf 1135019264605683788) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195179) (lf 1062946278613024782) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 1153029267752779812) (lf 2483200005)) (node (lf 12148170899) (lf 94564442800144) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 7896161322331974303790) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 138004682096660) (lf 1990771) (lf 1990771))) (node (node (lf 13758734477) (lf 117653516083216) (lf 140753327489132) (lf 13758734477)) (node (lf 499763) (lf 136353669611536) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 1144050656874577972) (lf 6510338135) (lf 6510338135)) (node (lf 141303956300009) (lf 17180876888) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 303139) (lf 98960543318068) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 963882476215304232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 136353803845696) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 828759097855115276) (lf 3383707) (lf 3383707))) (node (node (lf 1417261) (lf 112156629106755) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 7896125292435443646508) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1117024663211212884) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522869) (lf 828752495148040212) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617368583) (lf 3211631) (lf 9076870031144286797860) (lf 2617368583)) (node (lf 103916265447589) (lf 1144009971319816208) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672278) (lf 9298239972726016966702) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582613) (lf 1130534359360454692) (lf 16980582613) (lf 16980582613))) (node (node (lf 44531361898505) (lf 100066497314856) (lf 8707800059272789360708) (lf 44531361898505)) (node (lf 2056363) (lf 139654620758032) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 9371846809433940754486) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1711436586065690716) (lf 6125057697579801018376) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88255274414891845003001860) (lf 100062001020963) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909065) (lf 16643784744) (lf 15503909065) (lf 15503909065)) (node (lf 108807456308923179341512744) (lf 8855355999663247949896) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457297) (lf 6051207674188580175886) (lf 3457297) (lf 3457297))) (node (node (lf 103915728511117) (lf 1144030862041055299) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 9371909854331165917228) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584177088541573166) (lf 136355548889184) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3522881) (lf 1062957271447273492) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133315338245) (lf 3219847) (lf 8781587019075087368230) (lf 40133315338245)) (node (lf 93696104730989123407855638) (lf 100062001020944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 954862082686713908) (lf 761931) (lf 761931)) (node (lf 69826975260759) (lf 16845766744) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1243039680132456466) (lf 954857684640227372) (lf 140753998102616) (lf 1243039680132456466)) (node (lf 4362592311) (lf 1135002771930857512) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 136351656443958) (lf 1925351) (lf 1925351)) (node (lf 140204310388927) (lf 96766150770696) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 127005875364007) (lf 117658683621440) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 6715425585324827770924) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 1135043458961997896) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 9076536752677232869390) (lf 3473695) (lf 3473695))) (node (node (lf 11142328850567594852390) (lf 16643784771) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1958111) (lf 8855247898978539700270) (lf 1958111) (lf 1958111)) (node (lf 16040911023) (lf 1130511267736879112) (lf 16040911023) (lf 16040911023)) (node (lf 3490125) (lf 96767090294806) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 7231952429390097743908) (lf 1335431)) (node (lf 8781505959233624260750) (lf 6442778640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579145) (lf 7527172397661583638574) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 1130531059349127182) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1155085) (lf 98966985670672) (lf 1062963873080770640) (lf 1155085)) (node (lf 35737953558581) (lf 1135017065582231568) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 963869282746941492) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323415) (lf 1130538759554515012) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1515657) (lf 95663954616366) (lf 1515657) (lf 1515657)) (node (lf 565315) (lf 16643522600) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1080976068271767616) (lf 15906676901) (lf 15906676901)) (node (lf 3260675) (lf 6125057699778824273932) (lf 3260675) (lf 3260675))) (node (node (lf 1400875) (lf 1080973869248479299) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 918828887084367916) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 9372026965513663807564) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375405) (lf 7674728318260832927758) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 8781587017975575740452) (lf 9463472261)) (node (lf 16308920467) (lf 1144008871808172048) (lf 16308920467) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 9298113871936450363438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990867) (lf 1130531059885998102) (lf 1990867) (lf 1990867))) (node (node (lf 25839664226315) (lf 131952334995472) (lf 8560172056890246201400) (lf 25839664226315)) (node (lf 516139) (lf 1080981565829988368) (lf 516139) (lf 516139)) (node (lf 778327) (lf 954863182198341686) (lf 778327) (lf 778327)) (node (lf 17249018041) (lf 1130538761970434152) (lf 17249018041) (lf 17249018041))) (node (node (lf 1351843) (lf 98966986031156) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1135019264605519912) (lf 112713432342661) (lf 112713432342661)) (node (lf 1958119) (lf 16643784768) (lf 1958119) (lf 1958119)) (node (lf 3293449) (lf 936825694213242892) (lf 3293449) (lf 3293449))) (node (node (lf 11068316684945203691532) (lf 136353132675139) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114947084) (lf 9298077842039919706156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 1144050659022061652) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3178809) (lf 1044925280483049492) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1122439) (lf 3375473) (lf 96768164036646) (lf 1122439)) (node (lf 846777897163571364) (lf 918833285130780688) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967038103) (lf 9372080992216517935150) (lf 14967038103) (lf 14967038103)) (node (lf 16711852213) (lf 1130511269750145062) (lf 16711852213) (lf 16711852213))) (node (node (lf 1225023080250851336) (lf 116559171977256) (lf 1062957271447437380) (lf 1225023080250851336)) (node (lf 4362575917) (lf 918828887084204072) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 1117004869988352054) (lf 827459) (lf 827459)) (node (lf 17249050861) (lf 738665111585325064) (lf 17249050861) (lf 17249050861))) (node (node (lf 810742502000967812) (lf 136351656099875) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1892487) (lf 138555109113896) (lf 1892487) (lf 1892487)) (node (lf 136905372803303) (lf 8855392028460266979400) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195157) (lf 7674521152677973508110) (lf 3195157) (lf 3195157))) (node (node (lf 130304812884133) (lf 1080981565829988419) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 1144008871808598060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 139654620758112) (lf 132507192090799) (lf 132507192090799)) (node (lf 3227973) (lf 6125057705276382412822) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 140748629147686) (lf 79791760605864921497911300)) (node (lf 101717107957927) (lf 1144014369366392848) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007711) (lf 136351521964084) (lf 1007711) (lf 1007711)) (node (lf 69826975031351) (lf 138005219508342) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3691175955) (lf 94564442988588) (lf 3691175955) (lf 3691175955)) (node (lf 4228309039) (lf 136351521865768) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 9298239977124063477814) (lf 1925283) (lf 1925283)) (node (lf 9445881521099197104318) (lf 8707691939896383438856) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1035923583015338118) (lf 6442999872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399365) (lf 7896017206044386557996) (lf 14027399365) (lf 14027399365)) (node (lf 15906726091) (lf 954875277631717452) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 7674593210272011567118) (lf 3195173) (lf 3195173))) (node (node (lf 97318524510375) (lf 139646433230915) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 819750793988456494) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 1130533257969762312) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293521) (lf 792724804888477732) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 8560036937906308562980) (lf 155655)) (node (lf 105015240155279) (lf 138555109113923) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750395921) (lf 1116992774823395374) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792662171728) (lf 138000521592844) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13490004101) (lf 3383707) (lf 101166881636408) (lf 13490004101)) (node (lf 135801968418983) (lf 6442975248) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810635) (lf 1117002670830846004) (lf 1810635) (lf 1810635)) (node (lf 136905775538391) (lf 1130531062167699512) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10256777044238822162438) (lf 1144008874291871788) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1040447) (lf 963870381587218472) (lf 1040447) (lf 1040447)) (node (lf 7047258181) (lf 918844280247222336) (lf 7047258181) (lf 7047258181)) (node (lf 141304224751857) (lf 1153029265873731592) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 57727112241189) (lf 16643547200) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012041) (lf 9371756731943835041836) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478765) (lf 963882476886474828) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211559) (lf 9076545759876487626766) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3375457) (lf 9076626836764408348708) (lf 1089541)) (node (lf 16107577516) (lf 810742494416699408) (lf 16107577516) (lf 16107577516)) (node (lf 16309199059) (lf 7822338317239982850094) (lf 16309199059) (lf 16309199059)) (node (lf 132506789224625) (lf 16845766676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 42334217674757) (lf 4496818192) (lf 129754184122456) (lf 42334217674757)) (node (lf 1405158271937331240) (lf 1080976068271767568) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 14832804045) (lf 136351522226228) (lf 14832804045) (lf 14832804045)) (node (lf 9372063017957968363702) (lf 1130533262801600592) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14765490316) (lf 1135002771930857507) (lf 14765490316) (lf 14765490316)) (node (lf 46734143692805) (lf 963880277192015912) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449944167) (lf 116554675683392) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 738667310608580620) (lf 3350935) (lf 3350935))) (node (node (lf 90068884478223274941366282) (lf 1144024264971190339) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162635) (lf 136350985093164) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091621) (lf 8855401042256591503444) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408175) (lf 1107963581578280974) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 1071946878650351652) (lf 13221798021)) (node (lf 31339638464533) (lf 918829986595848208) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 9298122879135705120814) (lf 1761367) (lf 1761367)) (node (lf 16980582643) (lf 138000521789476) (lf 16980582643) (lf 16980582643))) (node (node (lf 3154239495) (lf 138546786885648) (lf 140749837107256) (lf 3154239495)) (node (lf 1548459) (lf 16643784720) (lf 1548459) (lf 1548459)) (node (lf 53332690018385) (lf 1135007169977516086) (lf 53332690018385) (lf 53332690018385)) (node (lf 1040507) (lf 1130538762373087342) (lf 1040507) (lf 1040507))) (node (node (lf 29140078370853) (lf 1135006070465912884) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284611965060) (lf 136353669611560) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1908841) (lf 1144046255204073536) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 738668406630416398) (lf 3162383) (lf 3162383))) (node (node (lf 97318390292645) (lf 963886874261880899) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1117009267363840044) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 1144031961552781398) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391803) (lf 96768163627028) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3162487) (lf 7674674288259443916838) (lf 1237127)) (node (lf 65424767508503) (lf 136351521865744) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 819754094670823476) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135043461781422292) (lf 1130538757541249062) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 12013723795) (lf 16643325987) (lf 1071971067906162768) (lf 12013723795)) (node (lf 12685058221) (lf 1144008871808172072) (lf 12685058221) (lf 12685058221)) (node (lf 876579) (lf 1117009268034928694) (lf 876579) (lf 876579)) (node (lf 14093884496544902529086) (lf 6789149491433807593480) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1368103) (lf 1135007169977540662) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 7379481350381815316524) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 1117010368754532424) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227927) (lf 6125057700878335901710) (lf 3227927) (lf 3227927))) (node (node (lf 8707709976289488486540) (lf 1135024762163740739) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1827025) (lf 9372080991117006307372) (lf 1827025) (lf 1827025)) (node (lf 140203907735727) (lf 1144052860461236348) (lf 140203907735727) (lf 140203907735727)) (node (lf 3244363) (lf 738672808166719510) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 882802294994272292) (lf 77978150488493595035746308)) (node (lf 131403384971431) (lf 98959536488464) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843385361) (lf 954858784151830574) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074417) (lf 1130533258238197772) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5033287691) (lf 3539327) (lf 140749837828152) (lf 5033287691)) (node (lf 7010591510958326464662) (lf 139646432968720) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 8855355988668131672116) (lf 2056415) (lf 2056415)) (node (lf 140204444672183) (lf 140754334187576) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14429642887) (lf 95668450885678) (lf 14429642887) (lf 14429642887)) (node (lf 139650796011694) (lf 1135007169977434152) (lf 139650796011694) (lf 139650796011694)) (node (lf 6778560549) (lf 1080973869248479296) (lf 6778560549) (lf 6778560549)) (node (lf 141304291852528) (lf 1044909887320686600) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 31338833158153) (lf 139646432968739) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249731208) (lf 7822239236948668891180) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930637) (lf 9371909871923351961676) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326247) (lf 936845489046421518) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 8560172045895129923620) (lf 4630585349)) (node (lf 7717953587) (lf 918828887084204048) (lf 7717953587) (lf 7717953587)) (node (lf 1089988771796639890) (lf 1117004869451481134) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8892402629997261095088) (lf 16845045780) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13758472331) (lf 116553870237712) (lf 1062977067220303976) (lf 13758472331)) (node (lf 16711622837) (lf 963886874261880848) (lf 16711622837) (lf 16711622837)) (node (lf 1810637) (lf 9298239976024551850036) (lf 1810637) (lf 1810637)) (node (lf 17249018103) (lf 138004547862616) (lf 17249018103) (lf 17249018103))) (node (node (lf 157236471513102) (lf 819754091852234787) (lf 157236471513102) (lf 157236471513102)) (node (lf 55531042021381) (lf 1135017065582231592) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449927719) (lf 1144030862041055296) (lf 7449927719) (lf 7449927719)) (node (lf 3482023) (lf 6789149493632830849036) (lf 3482023) (lf 3482023))) (node (node (lf 11745452171) (lf 963882476215304259) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1117002670293975084) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 136353669709908) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195187) (lf 738672804676943892) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 9076843009546522525732) (lf 1543577607)) (node (lf 101716973740197) (lf 1080959575597105168) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856315822162) (lf 1135002771931267118) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16980533429) (lf 137999715860516) (lf 16980533429) (lf 16980533429))) (node (node (lf 95667109314694) (lf 139646432993296) (lf 1153051259327840312) (lf 95667109314694)) (node (lf 2056383) (lf 1135039055815114768) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 8855337975369133785142) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056435) (lf 792711608869699592) (lf 2056435) (lf 2056435))) (node (node (lf 55528357404677) (lf 918834390481076278) (lf 55528357404677) (lf 55528357404677)) (node (lf 1761481) (lf 136353803845672) (lf 1761481) (lf 1761481)) (node (lf 62129453998121) (lf 7822338331533634011208) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375377) (lf 1062927584632930318) (lf 3375377) (lf 3375377))) (node (node (lf 103915728511141) (lf 136353669611587) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 8855401020266358947884) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584177088541573222) (lf 1135043459901522006) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3408193) (lf 11811880980) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133315338247) (lf 3342711) (lf 936839987864404006) (lf 40133315338247)) (node (lf 65424633159703) (lf 900819985864507408) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346960968) (lf 9371765743541136310324) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1135040162306883764) (lf 138001864065092) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 46732801122309) (lf 819749701120606252) (lf 9076861048134287851600) (lf 46732801122309)) (node (lf 16980091053) (lf 954858784151683112) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 8855401025763917086774) (lf 1925349) (lf 1925349)) (node (lf 141304358953199) (lf 828759097586679816) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811120682653817520134) (lf 112155286855744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 783720899605282860) (lf 57730333810761) (lf 57730333810761)) (node (lf 1117020816129425608) (lf 1117024662405906504) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359007) (lf 7674584203072756809742) (lf 3359007) (lf 3359007))) (node (node (lf 61026049810471) (lf 131948912312387) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040730767) (lf 7822230230848925761582) (lf 16040730767) (lf 16040730767)) (node (lf 16040943791) (lf 1130494775062216712) (lf 16040943791) (lf 16040943791)) (node (lf 3391821) (lf 792724803948953622) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 1071953479344177188) (lf 1335429)) (node (lf 8781442908838841073806) (lf 112155286634512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 136351119310894) (lf 14027432137) (lf 14027432137)) (node (lf 141303419347177) (lf 1130511268139532302) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624254603) (lf 94562496643088) (lf 140750643134532) (lf 13624254603)) (node (lf 9076653869361651826838) (lf 109957605818384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967398977738) (lf 1117009267900710964) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204310421719) (lf 1130531062973005892) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237129) (lf 954858784151855150) (lf 1237129) (lf 1237129)) (node (lf 175926223028284) (lf 116553870213160) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 954875276826345536) (lf 15638241445) (lf 15638241445)) (node (lf 3195139) (lf 9076861008551869251592) (lf 3195139) (lf 3195139))) (node (node (lf 10920724715757726105608) (lf 954873077803057219) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12175328511995280900106) (lf 9297978762848117375020) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792233005) (lf 1144026463994642508) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244331) (lf 1071953477867782158) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 936838888352776228) (lf 4630683653)) (node (lf 16308936883) (lf 1080958476085461008) (lf 16308936883) (lf 16308936883)) (node (lf 51133264076821) (lf 954858784957300782) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896947) (lf 17181925396) (lf 7986896947) (lf 7986896947))) (node (node (lf 918828891447050372) (lf 10939531280) (lf 140753461706862) (lf 918828891447050372)) (node (lf 499755) (lf 1135023662652096528) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 9372080995515052818484) (lf 8523620447) (lf 8523620447)) (node (lf 141303956299961) (lf 17181925464) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 319523) (lf 918833290969448500) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 112156629106728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908967) (lf 1135024762163740736) (lf 1908967) (lf 1908967)) (node (lf 3178761) (lf 936845488912203788) (lf 3178761) (lf 3178761))) (node (node (lf 24741897609229) (lf 1080976071694614604) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 918828888426643500) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 9298239993616737894484) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359031) (lf 882795691481792532) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3244399) (lf 828759099599945766) (lf 2617434119)) (node (lf 12685090997) (lf 819754091852234768) (lf 12685090997) (lf 12685090997)) (node (lf 16577650899) (lf 9372026949020989390894) (lf 16577650899) (lf 16577650899)) (node (lf 16980582581) (lf 140754334023716) (lf 16980582581) (lf 16980582581))) (node (node (lf 44531361882121) (lf 10939269160) (lf 8781587035567761784900) (lf 44531361882121)) (node (lf 1126004373065187498) (lf 1144052852273938448) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 843877) (lf 7822338321638029361206) (lf 843877) (lf 843877)) (node (lf 1711436586065690684) (lf 792723703497785352) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 99517413499013) (lf 100066497658934) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052487) (lf 138546787385384) (lf 14430052487) (lf 14430052487)) (node (lf 13282128667113555558440) (lf 1117004871196311624) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490065) (lf 6124994650483552600078) (lf 3490065) (lf 3490065))) (node (node (lf 130304812916909) (lf 117654187327523) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132676) (lf 1080958476085887020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584177088541540398) (lf 1135039055815114848) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3547567) (lf 140751447654420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 9076734924254977064998) (lf 40134926016521)) (node (lf 93696104703966975552176150) (lf 1080963973643681808) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007709) (lf 963869282075672628) (lf 1007709) (lf 1007709)) (node (lf 69826975260727) (lf 138004279984232) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10182981059645083369476) (lf 963864889196724268) (lf 9076861061328427384936) (lf 10182981059645083369476)) (node (lf 4362592303) (lf 900818886352863272) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1135007169977778230) (lf 1990887) (lf 1990887)) (node (lf 9445881521099734106334) (lf 1044931879700856840) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005338427527) (lf 117653516083264) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532535098593321028) (lf 810742495222071340) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7449960523) (lf 1144050658216755272) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 792724803412082702) (lf 3490079) (lf 3490079))) (node (node (lf 11142328842320922066958) (lf 138549404860512) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1826959) (lf 1116991675311751214) (lf 1826959) (lf 1826959)) (node (lf 17114718383) (lf 1130517864806744072) (lf 17114718383) (lf 17114718383)) (node (lf 3539277) (lf 140749300744214) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 7674674287159932289060) (lf 1204363)) (node (lf 132503030849709) (lf 131948911853584) (lf 132503030849709) (lf 132503030849709)) (node (lf 131955422757064) (lf 900815589428756526) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419347121) (lf 1130533258372415502) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 24740152582155) (lf 100066497314832) (lf 1071971072335528016) (lf 24740152582155)) (node (lf 31339772813353) (lf 1144024264971190288) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402717) (lf 8855401024664405458996) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323383) (lf 140750642700356) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12349259912) (lf 1080959579020197934) (lf 12349259912) (lf 12349259912)) (node (lf 614467) (lf 138546787123240) (lf 614467) (lf 614467)) (node (lf 1876165) (lf 136353132675136) (lf 1876165) (lf 1876165)) (node (lf 3285391) (lf 792723703766220812) (lf 3285391) (lf 3285391))) (node (node (lf 3154485291) (lf 136352864952392) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 954857684640202796) (lf 1925323) (lf 1925323)) (node (lf 132507057873101) (lf 1135043459230433356) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391789) (lf 936826793724870670) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 9076734923155465437220) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 810743593928343568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200349672429731860) (lf 9371900848231422787630) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1990835) (lf 1130534358420930582) (lf 1990835) (lf 1990835))) (node (node (lf 1140973575) (lf 131948912074768) (lf 936849883469054008) (lf 1140973575)) (node (lf 417835) (lf 136353803845648) (lf 417835) (lf 417835)) (node (lf 1040479) (lf 963870381587300406) (lf 1040479) (lf 1040479)) (node (lf 16712016057) (lf 140754334580840) (lf 16712016057) (lf 16712016057))) (node (node (lf 1368227) (lf 98962489499700) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 1144026463994478632) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 138546787385408) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 8707908114877520871436) (lf 3326217) (lf 3326217))) (node (node (lf 11068532865973856059428) (lf 1135019267223158860) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939107644646129676) (lf 9371864818334892130348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368015970476) (lf 9372081013107238862932) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3211577) (lf 1062939679260966932) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134610055) (lf 3408241) (lf 1044931881714122790) (lf 10134610055)) (node (lf 1499191) (lf 954862082686615568) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 819754092523339828) (lf 16577650839) (lf 16577650839)) (node (lf 16980418773) (lf 1130517866820010022) (lf 16980418773) (lf 16980418773))) (node (node (lf 1225023080250834952) (lf 117658683621416) (lf 1153049061109858372) (lf 1225023080250834952)) (node (lf 8389140541) (lf 954857684640038952) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 9298077847537477845046) (lf 827427) (lf 827427)) (node (lf 17249050813) (lf 8560027915313891016712) (lf 17249050813) (lf 17249050813))) (node (node (lf 1026919682631049378) (lf 136351656992822) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 126458200129670) (lf 139654620758056) (lf 126458200129670) (lf 126458200129670)) (node (lf 132506789404873) (lf 1117009269242888264) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227925) (lf 675618015336906766) (lf 3227925) (lf 3227925))) (node (node (lf 130303739076749) (lf 136353804476502) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1117024660526858284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 1144052852273938528) (lf 140203907735783) (lf 140203907735783)) (node (lf 3260741) (lf 792723704437309462) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205152082650513412) (lf 3473789) (lf 1153049059096592422) (lf 9740205152082650513412)) (node (lf 105015777091751) (lf 109955995140112) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 1135006070465888308) (lf 680011) (lf 680011)) (node (lf 13798732086116386390102) (lf 17181925552) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5838659603) (lf 136350985904172) (lf 5838659603) (lf 5838659603)) (node (lf 516151) (lf 100059853537320) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 9372026953419035902006) (lf 1990819) (lf 1990819)) (node (lf 9408965512754617893054) (lf 1153022668803866632) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035927981061849222) (lf 131952334995520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012101) (lf 810742497369554988) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 8855392030659290234956) (lf 15906726059) (lf 15906726059)) (node (lf 3260709) (lf 747675609374965774) (lf 3260709) (lf 3260709))) (node (node (lf 97318524510351) (lf 136355548889155) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750395977) (lf 7379517380278345973806) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 1130534357481406472) (lf 62129856946257) (lf 62129856946257)) (node (lf 3391829) (lf 6789149506826970382372) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p41553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac10682111c360a04142908505ae0c8c02581111f9a42641af8439071e1e0c8088517000e0904176815e800f001c00087bf0549386e37080d722dd1b862a2813f009605f43708f95009a012c8bf828507d61514088835f08360df470b917105da089a708c13f02fd1b862a2813f00961b840be47838a1e002c0008439048e0cdc8a582a48dc315140258f9706be0e0c20d841707d20f8c7ca83eb22ea0a14146832300da01bc04e804d00d6012c005800102123d4c7a785070dc214a42ab8fa51ea2210421c87190fb60cda370c7830dc2386c7b88e1122e13d3e0fe813f1c3a026c8b88025009238460e782268dc314b400580010a0e44d43c18557076a210438c87db066e10e47088f471e9e45c40e9851d0dc2170a7a9cfa91f4e3eb48b98f529f2f3e541a7811122f11bfe36686fe9f2b15142e8806d00de013402583eb1f2a3e341be835f02222c027cac04d00de01b42a2804b1f2a3e5c1af4f95869e3e528a3c8590f81174606b85d104be013c028804d0096451c7f98ff11eba45328a3c25f009e0144026917f1ead44de09e8047004941de212849684b7094c12d82d69f070d3420b834a9c2b091c70a47bf81ee1d743df4e15801200042938509228d174689b825f01ae01b40378051009a012c2e8914d1c2a41b47be8e5f019e0fcc1fb8013003e045422c834f092e110c28f834a9c2b097c8a6916b07d63dec70a83e707c60df412f811923120d7c2a085371f06125c07481149f0745f431491868ba3460c89b825f01ae0144026804b1f06416c7be8e5f040e07fc1f983f722f6014406b804d230644dc7c18f7d00de01b40f6906d20b6082c83a83f707e6397c22f8459069e41dc24b844322ca41cc2e890710a2a462e2578344a2cb146c1e883449f0f146c1e8834c9f0707b4036806f00a20134025916507d63dec1be83e307d20f9c7c2918906be150429b8f871f0217447c183cb0c42107a8c4c37d1c2a046422f8459092e45f43148627230f1b0c5965185894e125a41ac8350aad460e12f917e8ebb21d43ae485390e6214a8c0c3e307ce116424b517d8792107a8a3c55702aa20d63be88408e2b148c02383488ba314b400580090a0a17f42ba8557107e1c5441a885309d619dc2e85137a28e097c06b804f00a2012c89b917d229a3fc28bec0d700de0144026804b229a3df48378fc9019e007c08a8447227144de12f9147226d3d5e1f58f56a26f44dc8be51698962125a89cc439000e00048b4477d90ea1df289bc06d00de0144026804b229a0fac1f48f7f1e923e1421c91371f02189c1c19138a2fb0144026804b22d745348b2c3eb1eed451e12f80d7009e0144026804b22d645d47ae83eb22ca3d5a3c1c5270a0e002400091470aae029442481530e4f1c9c3c15175a2d645d48be80d700da01bc028804d0096001c000917f1efa3f24837820b087241d489b90710a6e0d7c2239168a2ff012c8b2517d81ae0144026804b069e45947be8e5f040e07fc1fb83f322f7045407380e905ae049424b5175a2d645d48bcc06d00de0144026804b07d60fa48b28f491efe3e1421c91371f02189c89cc53706be111c89c83a3083d45de04d8024a2eb45ac04e806d00de0144026804b07c60fac1f483e7069e0e0c08a80e701d244ec244812522e23d247bf8f811f0a45ce21c9136a2e308040fe82d6a2d7035c8b5916f80a2012c8b2905aa2d745bc7ca5137801600048b54f9580de0144026804b07d63ddc7c88f4b0a8a10e41af844722720e8c1da841f1f2a44dc30c8f92a2df01b4037804d1f2f002c00083eb07d20e0c7c88f4b1f263e5c21c916b8a0e149c8b5516d8a0e45ae2ab9133066d45a62359167902221d43ae80f29027216440951378a0e002c0009137066d44ee24b82c9024d1dbe89d876e9ebb3d741018ff0a2cb04fc8a0515b87d6456a8abd1570edd458e2e28218a2c3049c24482d68e6b1dbc39a915f904e13428aec3eb1eb1456e1f48218a26b14a489a5159827e06028abc887104d45560d48218a2a7129c2225151a27a13428a7c6cd098a17dc37e514d827e15140c0514b8fb621d43df51498e0634fa3a2c86b0e89451e2939134909f141c28586088ec321643b047b590d6213a399c7330f69451636586e2a28721d43ed51418a8a05fa89fc84f10d61f72403c887100d1e7e43d879ea27b442c414513b910e21da405c7030e0a3522396c72d10150f7e25683dea273002c0008333226f11ac3ed887510211be636686f8a26b002c0008507066a155c899c7db10ea2102898c63d085d22162bd85ba90c3218430347b38f6621c443e4573835208522b8c57109da15ca430c885110e2172397c72f10c144be14c912d85a20872895c14102860b5a894c1a903cd449e397875501b5449688d83128eaf1f4c06d87318e621d5a5d8c2df05ba2ec2891c7cf0f6321ec3d8485f90be1822890c5910385447e119911d83520b9c16b511ba2161f3a88cc2e7044a079a5ffc2f705ea2ffa88bc77b222b21cc3c25113813a036a888c88f221f0c4c3eac7330fa91eae43187aa8f4b221c3d2510d8c0e1b6c42fc85f221721ec43c510985f20c5c09791078f9a4416443876ea20722343bbc8310eed44064438884a1ff0b9c0f150fd907e21cc41a431b862e0c6644288870f990ace18d82b30631135625c82f90259134e26a847109a5) (ReplayFast.packedGroup 6 0xf541a451e5809e01fa8f1c3d3078e125a8f0c457092d477e2608496a36f46dc03f41cb83fe072c04c81b2a3bb1a1428051db84be06028ecc63f05ad472626286fe85170a1c14582d6a073472481c51d786fe15b28e9c7cb10dd20de43a883709d5219e4398866a393472429b91d30a2615aa8eac53706fe14542b751d3a3a64042001c0030191474e3129040a26f04dc02880838a6244da040c57b0b790006040800101054746141817ea39f0c740178336a39b18ec36e8666a39706c416b5073a0e61f6a8e4c6bb20811d0629c8e1881231d0404851c7855a2d3a8e2c2410549470e1ba9036a38301fc8dfc73f0f9621242ab51bd8a56098c8cc906d237146ee0ea81c905ad46e62828556a36f00ac7dc50678702419a8dac381236146ce2128460a363010404451af8c76147c28051ad88720cda8d5c04f020e001403f51a9805e01fa8d3c26f23314696423807f2347209439e42978a8201741af4295852a0b2c14b51a1807a45928cfc5130d7e15ba8cec053011a003a7d1c1351f45466e33382370b85466609b9192a32f04dc132818b02de41b42ac474b90d61d2a8cac137031205b483a807ea32714ac02b816ea32318ec35986aa90b304dc071826302de041c3c5c78b0ed321643b4518fa20604b28a0c0692281463626285e50ded453e186914e970b0b7c16d82dd1709462e244848306161bea8c4c68f001119c609e804302b919ae17c84b91f35170e33884f10cd516fe2e184ef0b7d461e36284a5014a3dfc2cb81c3230721fc3d0c8630f411e8e3eb87a2a2ff067c0fc517d8a4605928bdc63b0cd145e631d851f0cd145d6184828ea2e7146c1ea85c2a2df439c87185fd21c945b63e58848a2d7024c0675165812602da8aec6cd0d961c2a356d12b05ae190c11f46a98d5213dc356514b827e44e62a181808f930b043eb87c8911709d444587bb90e21eea0d5c1410356009289bc26502dd44d600e850084130824898c6f30bf144361058224a1fb08cc16b509f827e14fc2805075a22a1cda839c8750e7141b688a883e8ffb20943fe487d887621f4400c8711001419e020834a9fe314043678641092d3f36299856a90f30bdc189472990f21ca441484ce9f930b7c36b4fad893e1b5219ac31d06693ea61328b0082a704d40a946d78d8a1b5a36ac6c50da93e9e36282e30dad18f6367863c9f4b0c742838365066918f631e84969f47091c284803502a91ef628383690aad1e16152878510e61ef27d0c1a90132033a7cec40701b53e6e23a84ce9f2f129c19c83d89f2b1b3426186a10df53e1617b86e09f03197c32685009eff0b942cb86da9ef70b7c24f84b51ecb134423ac317078320bc41887d287770eec23a83c09ec7126c23384ca9ec312942c7910c88a7114c39687728dc712b43714f5f873e1b4426285eb0dfa0b342c14f5d8d961b8c31d85190a013d6e09e803f0a4209640b14f578e721c6600787190e2d0f1604b83c5016d3d4626886eb1e9344044134f45861a1bfa70dc50902a5386609f828102fd1e0e15686c280130c2c37c4007800e035c0278051009a012c0048ff31fe23d743b1c13f0a8a05f2391c7230ec50026003804f00a201340048f5680df1af438740098012001c027804d07d60fa47b14009809604fc2a2800902f901b631383830ae100263c18203000e01b4037804f009a45fc70c8f5f05060ab47b28f45165a14b41c1837d1ec23d6c21c80089c33001c70ac06b023d1e0e003804f009a457238fc4410886125a2e8c13f0a7205f2106c099041a033a0eec68309b6155a004c00b000245b2003c1dd0ba2035c036806f00a2013438f8e191efa41bc08c90671f92397c04e804b1e920fcc1fc800920e214dc1af837f20da1e0c21c9003000e04f428b824102c6057c0098015038e073c0e980cf022a160c103850101cf08ec16b400987f241d472f804b1c2a45cc801906d027a011c2918009019e44dc10381ff01ce386c16b400987f241d48b9906d1c2a400c2918047027a0fdc1f9801f01323d4400483510e2a0d2c7a9c4a707b93d462918047027a397c0e981650482001c2188f872262125a004d0751cbe41cc2c180089e9341bc7e48e5f088e117422c913920da0d3c1f984970886147c8c54e1983ba013402883eb1efe04647bc8f4900da01bc0258e1907d23e147a78f811c2a45cc7b38f7b027a0df40238523165a3e0c32e81629e9f0e0c7a6c53706bd38660ee804d00a20fac7bf8f490e3e01b4037844708ba44e47bd83e323111f0611982908e3f077406b8051009a3ddc1f5905a8dc30b7c18b41dda2fe07743708545027e174406b806d00de012c3e0817d009a0a047cd8f9f1e9a38642a2804b02220d7c142813f040a45c47d1871f06fe3e743c184391ede001c28b81cf0482057a38fc04d00d63e841c7871f1ede148c0238e1b839e05823e0c545027e012c3dfc20302f9002628086350a4e002c00485750bfa141427590fd0ab11c7e70a8f4c83bb1b842a2813f0ba2035c036806f009a3e3c3df909122fe0a041468289050a42848428e71009604440848fcd06be0fe41fb837f213e1bfc84d852d1c2a40442918047226e026416b8e1b1e9e17ec317855903ba21140b2871f04821f041524f4f8e1a428a70dc2eb05de05923dfc545027e012c0be80d7009a1b847c78e710a8a04fc2e8806d00de)) (q (ReplayFast.packedGroup 6 0x1bde36686f68df71b3437d46fd8d9a1bf20bec13f02f905ee09f817a82cb04f40b24163827a058a0afc13d02bd058609e81608b071b442c1423f828608fa0aec13d02b93dbe26292289c9b1504912474180ca1d02424c06123d5205e1858f948f7f01a48a64681879a0d22235c2d1059a0a4222fc3690d01075e38786550e1901be037811703ad05be295813708be05ba0ebc06f08d63f940eb80531ede151480881eb80b604fc3df41e583ca0b1c0f54717890e0fea0ebc1d7206d110e020851f20ce0d2422184412439075e81c846b00de016c38b81d706c20da490f47db8bd218ba235c71708d51e3e2fe85508f17015c09b91ef0f16464a0eec36903b91a6e18e850706d24802235cfe52006015c81c852b203e075c0c58361206e485c34d806e83af40dc7f2806f2072407c0eb9003026e14ac0c5826323261e3c3e5881710921ef42ab902b0a060e04833843108d61a6e223844b052e40fa0ebd0371fca01bc02e813f0a8a40448a0817d04be081410181d706be111c26083fb09220e7c23086950d36268428085031f72480428f902a83af404409f806f2282097c81b8fe5070240ac82090390a0e04fc2a2806f00ba05f4102903d0a4e07f48a090371c9a0a2c0eb85510fb621020ebd0390bf617f481d81d7044d410681f844b24111f6e43a87db1f723c9601b81dc9db7146c8f347ff8612447a2bfc18b0afd1f0e067822122d6089404c861f03d11db61cc83dc8e7f14ec919473da0da155238bc11d00dd1b7e2618f448d0300dc3de913303b919fe083868323a61db231ac18b0106117e836855680df40e476d806f032a407c915845e89b71304230445f9f7201bc76d9039032a407c0c6900300d20a2481f903705023f942258375202204fc2a285292282097c726817f23de481c3b6902b0f96205c437846b0d0610c431a851f04ae19bc36f904087a707b4064417f827e05fc0be83d184fa45c2144c13f23a101be76d9039238601ba142c43b039720a40c0c87b0ffd01be76d8289200601447dc8edb039606041449003207214ac223922f0e7e1f2c424886f0aae156426d85fb050a3f9422f903f0cfe1b940379040850b404476d90370512400c81c852b050a40ac917873f0f9621242ab85590bf646e481d83d11e4a04dc39e88250f1a05b40f684dd0e7221d438b802b01c6003c8ce808b1ede018c06742898302072c223903723563b6a0eec31d0a0e46b20c0c1cb088e404476d90390512012c028804f009a400c7f28f6f027e151422f8203207e060412f81dd0f961cfc000800722d63c92144d01f1db640e40e5844720223ee4917873f0e7a1f2c412884910de1e3408f845f08ba019c81f8529010607742ab91b90ab2400c12f84db207617ec09f854503021a047a290410dba1c320e5c1cb02320a221e8d20f22e50a267f281cb07a2400c76d804f236e40e439e88250f1a469c144903e87a340dc8e381ca851340e414490030e7a20943c6919904be0a362a091908513150c1419190850b00bc8d287bc83973b6c0e5900300a240e4295901f1f7248bc39e88250f1a020c81f85410f85072e08f854500ce04fc8088edb238a01347b7820303020a1414483f307ee40e4146903f0a52151c1af838f1c9a48d40e58847104a1cf400080071e4a147c8ed804507a60d320e5d0391c9a46e42ac903b0bf641040e586dd23b60b5c1e881d70b7d48d6726871ea38b3b6c8db9039051a40fc294811f00ce1514808873f0f96212443785572372156426d903b0bf64714340c13f040a15ec0c085f904be1b9434051c5a07240fc29488490aae15642fd91b92076136c43790410dba471438651db8c7a125c074842ea38b04fc37284c50d023d148ed517383b245ca146d039023e151476d901f20220a3491a8203207a3dbc293804d236e1f0e39e88250f861cfc3e588492072155c8dc8503207618ec82086af0dba1aac8e2866883bb14a40ee4337863a0cda8fdc13702dd15fe09b852b23f5072e2bf81caa46b081414652338dde1a9289cc0d100f90a36032813f051a44e28e2c25f2389473628c91cca46314ac09b816f0f1e1f2c0eec84910de07728d5d03906ea04fc8a0828104be48c47f287cb0e7e1db48d5523190de212481c825f050640fc29481dc850304fc14051c7827e4504141903f0896471a917c02b00fd48b60658024a4570144915813f200548ae028804f20063f94140c281228147462a191d0a2db1cfc8b68554a45317dc7a251e1a0e601fa22dc45b23c1489e1fb8496a44b019c22f835e8007000c03c485980ae2162911c5d309ca1a0a7a8c4b71ea14886307856c909b21d4426521fa36240aa90ec399092d1e160c482650f0a020a90dc0c90e8f21cc3a3521989d620e42e7885790d6215a90bc8591f711f1644387c5058103de0718439006e03da90ac63b0d49484e3e5876ca4230bac12e520f8dba4102906c13f2281482e34a8294a4133ee4903c0e30872041c235876d0f96205a902c5350ad5480e1688212a40300dc21c80e3066e041c3ec876590e61d928ffc13f051a45028fec2670d05137e26f84d723f7098c0b751e7808a479a8fcc1ed0ba547de1cc83fa810704dc04151f58fb610e443a91f3902211ba8f8c5750b3547be0718106a3db1454022837f06920d2c1e980250852125a8f5c2030ba147a6028807ea3cf) (q (ReplayFast.packedGroup 6 0x15140be8309052608e40f6825f027e359c0438025011603243a687691e463fa47de906d23dd3c8e339852910af359c04380bd00b621ac09f836100de1514906876702fa141c0f68309052608e4012808b01921d243a39143107e206c2a886011f8108060b582008ff3404c43590468ecf02f402d85451ace0e04037900f1c9621ac906817d2062097c0f681fd0a4e180410080d31e46045c7f18fb700a61d9c819876b82420a2a3b3c44b23de1d9c3b5885710da488a100c1fd040240747258117205a0a2c1749035151628841518a6689b3149c3fc87fb10a6210c2e984d90aa140d63579034a05b3f8c80e90330526112c1198a1b14c20a8c54245818b0202540d95001821200927f0c38720853f7682491ff1fcd3ed630085270a0e1544420883f2286214c43985d31e4e15d482281d9160f187c1134331880e141c420883f22861d947d28331000a118c083457f903644cc2a840bd817a3da46b3806f017a047408b83871ffa21c402a836120260e04583857f20293ec61d68fa49e433c8420a4f6b870240b205ecd67070e02f2199c43906653c6e1cc83d690230c2c16b480f8a0a180c2a840bd817a401c6b38381200240147d88037103610e43ef8761022e3f7407180f2817b359c1c080bd1ee63dc47b6880f023a3daa407c52b0316117c7a340bd823a02f20b5c81b02d504de8b3846e817b359c1c080bd1e3640e40378361022e3ed48118fe904c6015409b8fbd01c600dc21c920720da203c2378f75080e02ec3ec480f863a015409b8811101e450c38c9115066e135c06281709eeb10e401b80e31eea414419b83330a161014357904d0c3e2b327dacd67017a0e0481c8f1b022e062c7f08fb5204f038c01b881b08723dd63ef876101e53d868fa881a9e3740bc0c5901c817b047405e47d9863a038c21c87130fb20cca583cb07205e413c7f4906d1f7a09bc9034b078a562c1c283845f02de3ebc1378fc2960f3f8c8198fb704de112c3c540bd80aa359c1c08361017a410c810911f04c6045c7f3416b90e63c6a05ecd6700aa04dc1c0836100de2c1c08b8f750afe408c8178fe9063a098c7de80e3006e10e4813816b00ae02f47b08336a04f1e1c05d87189eeb0154510857f0d5e41422bfc52b225e20fc88a852b204e15fc7f1845f1f5d2c1e1c08b07209e40cc295845f1f852c1e1c08361022e3dd414a826f08962c1a80cc601202e406439f901aa23f447c816512f8aae15642838601206240d439fc63b0d5e1cfa813d0230a56409a890c3a3075a02dc0ec9044a23f141c0b740a7814e1c62439c03310e541b6821844b209d4106809844b203140f60208515069140ee01e8088a04f40747da902308be4082443c439110d3c7678e821ca01314d435892149e3b0b441474d679ace00f470dc05d011121c6438900c9acf407c08b806f1c36359c8158f1c9ecf0e641ec4f2d80b621aa790c7fb0fb93c76037901f1c36045c02e8297107a047414a8f7500a63c748169043209240147b390209e3b014c813900901a63c8c7908f2d1ece3c72813d04f200e09bc81d5009a01240747da90271ffe0c74283826f207d402681e90011f62402418e850704ce40fe2259200a07b098c5374f759fd23f847f18fed1fba141c02a86349ecf141c31a4e1b80ba3d3470d902d06ca410a6b3cf711eaa017414b883d1eea3d9c137844b1996359c1568294a077112c665455b8a3e0d222acc55b09ae156226ec13704c615fc0c5816f0f0e137438c5039a042410c0c59004a06f359c0828cd0a05701747a6501f80ba46c2808c39d0135400e3b4800e9fcb0c248974f7f875e0cd27b0c7130fb13c9689988749c370dbc1b1902e910f21d428380371082450c19b487ba20a04b243ac5070aa921ce1d78fa490e340540c58ffc90d7081429f817c90cb03c4431c761001d20f62a2835e88870e04221483b8a56465a41cc051232920c63628f608c6b14ac31a478580a21e12417c18b23792096172918690471b4424b482185ca448226fc5332441015e02b84de8413184c104481f826a386a40ec6c51efd054609a815082ab04d40aa4331863a0cc2199c31d066505c609b817082d704dc0b5416d826e05b2373c6c70dcd1bb636386ec8dd31b1c37446d98d8a1b6236dc6c50db51bae36386ea90370da479247d78d5e47323bcc7d70ef11d663eb87588f8f20c43e347f5906220ba3e5c8310fe91c763e5871c8e4b1f2c3924797904a1e5a390c8250e41205641288148ed720943b547f390c61fca3f1c8630fc51e4e43187928eab218c3aa463990e218e201dc87100751e4643887908f5f21ec3d742c190f60b02048c87b01211fbe43d87ee8fcb221c3f247b7910e1eda3cdc86b0f351e5643587948ff721ac3fd479990ea1e62118c87504611cae43a872a8e8721d43a1471390e61c4a31cc8650c7113ae41e84ea903320ec27547eb907213aa240c82309011fa640e84808fcf207c24047e5903212023e3c82109011ebe40d8480872f1fac1cb479b8fce0e5a3ccc7e5072d1e5e3f4839685831f1c16042318f5e08c20d3c799034d1e563cb81a68e571e540d3471d8f36069a01dc72b0075003e38e800e8e371c6c00747138e26003a390c721001d1c96392800e9f7304f48be4fa38d9a4632371c6cb0dc53e560c88fa29c33019470c420d80c208320d9c1410365) (ReplayFast.packedGroup 6 0x3dd6031806d1e2e063484090b304061d8a0edc06d1e2e3b0c0ed9053032606140c790f7210242cc86685391eea07547d2c06902fd3dd60368f1703b6414c859819321ee3dce1138f718c4a43ea792c627044d076e0368f171ee243340ed9081031a3c927b8c06d1e2e0654792d0b321ee09fe0e88f2483b73b0c85981db03a2058433884ed09de093c0bf9171003205ec0d9827f05ad076e12a81da9edb0ebc5914f6b866a44cc2aa4f5b8a42058a7aac23306120a4a7a3c48308c13ca617391289e4f042c0754f258a2e0582790c42523bd215e253876c8fc300e428784dd048e1c9e3f0872702a9137621c833680db01b485941db83b60572143c5150d0107ae29c85171c2205f40b187ff02c103de291816280db07ac7d58fdb09ba420402d828706c2215c3bd808921c200fc01e90531e8204d404690f306d243dc906883d00da04441568ffb219a014c12380f690af43bc879828709ba420402d836f06c643dc1c690e0903f189c2b6477b80820e2c044457f8a460582143c4dd21023cb487c805b1fb60a1c7a0803d01120e041c3838521c243cc87b90ef0a4e1804283857e850f1374840920d04be016c7ed81eb1f5602340188287070a20f40448447008200fc08890e120a63fec18e813500a6038c8018106850f13748408f2d21f23f6c0f58fab21de034c1438381070e438487990f710360ebc3008f20850f016c41e84c1022e0a1c23044df83a2058226ec11709ba43dc87984df1fb6017429b8387071a0d7c04490e1098200fc21c846120a61094592811d0306433226ec8570a5643cc26f81eb1f5601547ed877b20a600fc40f90cd08be4384291816103a23d040468031022e3fec07184dc903f07ac7d58fdb09be1dec7ad90528ef714ac02a80350a121dec40f81b51e4a20fc88a816d03da0882792c5550bf6089a3bdc52b0ef61df488a884102da15540f68e238bf608926b3c03f02b9137e1b090f309be43dc1b4901f21c1137e26f90ef06c22c1e313853710c7144c2b640f7806e0c74071886301ed137e1b081eb07fa43cc1b7836321ee438402e8f4d0a2a40f426f87f9898247da34dc61321f5082e02e8d6683d71fe4105869b21ee062c840854503d51a6e1c3820b00b2022401f9053023a43340c8818321ee2124840420b80b243cc7ed869b21ee0e348708037041600fc829850f023a433412381550efe1d8407b8b0684170164044836104150e36020838d01111a6e34d90f31fb6117c87080592369082e02c820b21ee359e1c380888417082c34dc5250a5607ac840420b8416359c34d90ee9acf0164711420b807a0164044820b07024382433c203019d082e794905300b200f404483611e4e3c94877820b10ce359c840852503d53ca602c803d01120d847938f2521de024c0e880b702c213b419d81eb21c2219c8404f279e4a024c01e80591e4e022482981d1016e058419d84af1e353c9e0c887f89e4b0164791c03d1c470e140444d67807214242aa884122861df419a8153074606d48d04b07822e3fea105d0b300b2180487c820b22d5219e2958b0710ce21d2583c841228643cc40d8fda8d373d0434d88678bf6180487c910d2165215e0c587f9823a43323dcc52b031a05b23b5c7b904e90f86028818d245d0f6e1ed848707c10cce01b83328ecf2afc39fcac708c62ad234dcf2510e5139e323850089cb209c267408b8116359c1c08f6d070e3dcc7b881171e8e409c7aa408b81160e1c6b34201899e1ebc41440bd84660972045c08b202602f4906825f1ace0e040458201202913660d885008403359c1b0806f022e0802198c48b050f12441fd4201a01e3f7c7d9850700a6206c34d914308964104420901b20321cfc2a88527202d022e08e808a82d703ac012408b817a016c6b3836100de022c0b58f6b1fc21fe47dd831d0a0e15142938601006e045c2a8817d1fce20fc0f6805301c6214c2e980bb09ce1c4a0b5c08b022e01bc06980bd00b6359c1b083810a8a48340be825f03fa05ac7288fe91f7a3ca48178053240e1dac836416b817a016c2a2920d02fa07f40f6806f10d6359c1b087670a0e05ac0298feb1f5e149c300857e82d7097c02d886b06c201bc100850704be016c435836100de0a1c26c85270c0215444209143103605ac711876a850f141c82a8fed1f86149c3008f6106621542100c507063a08047f5903f1f81080629485070c021544420883f2286214c433881b0ba63ebc272844b0d0504de4208550811702f4791808b00a63f7404580531e4602f402d886b1ace0d8403781171fda3fa47f58543070248343b38527040205f2045c0bd00b6359c1b0806f026e3dac7f087f90a0e151429386010aa2021c0be8841107e3eec0f691430e8e00dc7d2887301923c9c0459120826f045c7918d67050e413c7f48381205e0d840378fbd087200dc7ba80e3026d0a1e08b8f2310ad0806143820090af02f402d8545241a05f43b38d67070221ac1b0806f10ae0a1c26c8527040113667f590271f81080618481ed0a0e180426c8551082a21041d69143103608047df8e231f8a46ec5834857817a016c43590550a4e215a791c0bd00b621ac6b3836100de3ed47918053022e3fa47f585290ece180428385511082450c40d8fae9f6b016c1b08f6b1fc21fe42a2817d03da3ed48254f23822e02f4906867300b6)))) (q (q (ReplayFast.packedGroup 6 0x13400180d500f2468c42381db0bf642cc30790f70a560dcc2aa41db80da3c5c0ed81dd219a001c840806d1e2e06247ed802b1f56013406a80790e720ccc87b80030a66450c87984dd21c214548eb433380da3c5c7ed802b000e42040ee90cd03123eac02680d500f2468c423852b06e6155a0eec06d1e2e3f6c015800721023eac026833321ee063429590b321e60dd41f087390e6e468c8a19115108e07743dc90e103da1d0471185548e83140c28490530bab011c7d945d18a461d2a199c007210201b478b85d520a606140158fab009a0ccc2e8807e866742cc19980030c1e1ce48a190f300da3c5c015874d0a0614543a0474d80061afc7e645d58006145c859860f0ba91d0626e90e08bab3ebc7e644418c7e08fa1e4c809089d001e00390b28787148c023834c81c3108c240407d908e1562038c4fb09de19b2003c003040a14fc034817c8007000c3a68faa8007000c87b90f900e217541e190530a12149c00384410aa9001e2ea80e11e8201c40368f17108e468c003806d1e2e01c40708f410baa211c8d187411f5643e400190f70786414c284807d07911d3600190f70786414c28485d501c23d0487c852700e201b478b91bf0e8300a4026913887870f0c87944418c020f261f590ee87870f248d188470baa000c87b807121f2156430083c321dd0f262ea80e11e8201c40368f170792001e0038000879317540368f1701c23d04014807100fd0f0e1e490e106fa0f0a1e4d1a3108e43e400190f70a4e01c43de43c38a461c5402383c907860d2c76184410e811d2e023834a80fb00a429380d70c0245b403e474187ce125a270c06d09c23c5a2eac06d1e2e000c27090f681c3000c87b806d1e2e0384270c37521e50386859806d1e2e03840268fab01260144840804b10cd038600190f701c2414c28484e121f2149c038806d23823c5a070c4e100e201b478b80e11f56013403f85d521650386021813d00c6024c01280e11fb61384038806d1e2e3b0c1f583f3216607448b284af07ae0e247dc80e904823fec027807f01e21d8439d45d58086468c42385d48d0307c43dc44e180da138478b45d786fa0f4a2ead0f9000643dc293807103a20584281855689c300ac7ed4003800642ca1e9c0450d010e261f992268707144c35d856884ab175427085d683ab143c19a400380e2000c12a81d50706145429b8f710ad90e0e8778f4100da3c5c87083db06ce3db212acb0703ab0754829838306c201b478b80031e8200a412a807101ae01f439c914307120dfc87043898a1e3dfa0eac5370a2e075487786270ada07541c1c38321dd07561c490e100da3c5c0018f4100e20ff40ea438987a6145c0018f4100e201b478b8537071243bc06b874a8713189c1c4856c87a7145c3a042878736160a13fc233052507561ed80d7075e285a001c06d1e2e000c013802d04fe414a001c0030c4e095403890f900da3c5c14390810a5e0f4c39b807f06c214dc1f5856d1f56145c0f8905303aa05b21e9d0f90a5e000c12a8071222a05b40f883d2850f000c31385390706218a12ac06d1e2e0144026908110923eaa0eac06d1e2e00b43c691a300fe0d84879836b21c201141434003a1de075400190810a7209523a5c37f142909567b885130ad61aec87d400380e243e40368f1700a214bc12a8fab01aa07c40b687890f1a1d2c8d1800284ab43e4297806d1e2e4334038809304aa1da4031837f0e991da686688d9012601b478b8ec300c63d3426083f323da1d36870802f019e07b441c474784c62c0212ac06d1e2e076e1b890f283ab3b0c7b981d503b6420429c8fa483b701b478b90ef03b63dcc0e89053005a06d403890f900a214bc03f806d1e2e014401687390e6e1df488a815123f6090412f86bf0561076e0368f1706ce1d0428a90e080f714bc02880d503e201f483a816c80e343e40368f171d8601c4008802703b643dc2e882551e82011402190e120a63f6c0c2818f0a1e420485990cd0a7221240bf8fab03aa013479290ef01aa01ec39c914309ba43ca2e8d0b30667174419990e08ba314543a0433380da3c5c1b590f284ab42cc0ed90f7004e00440368f1704aa42040c29053008e43847ed806d1e2e0ccc06b80d121de0f4e1f58faa866701b478b805100f61ce439b91430e8e0f4c7d583eb21de0ebc19990f287a701b478b8051011a07c4064425580da3c5c42485d11f5607b4026808d01a201ec90d873683b700440368f170326414c8598195219a06348408ec30a8a05fc0e78255015714840af407180da3c5c76181db1e8202ac03890530e9a43dc0c68195210243341e990b28e9b01c4829851721661d06879836100da3c5c1b890ef0a6e207a038c06d1e2e01c403b83611e823b0c0c98185031e43dc84090b3219a04fc29c88490e823eac7fd808d00d248340bf817d1e9a097c16381ed088e1304064874d0ed2041c23080e1092245da055c06d1e2e00a47618f751f560134068807b0e721cdc3a18747015643dc0c681950326420486690b320a60f4e034854502fe073c12a815c815701b478b80d1011a01340559053030a420403483d30ba102ae29b806d1e2e00a428b8161036a02ac1d18fb521c20ebc87783830ada189c8594fb586fe0d227bac06d1e2e3dd487b90b3109242040c2818920a6433428b8fb384b2058a7d7c6c121f5) (q (ReplayFast.packedGroup 6 0x3d428d8c52b2399464e16f9192a27301448d84fa58a8a3e927b0c3691ec143ce28f91389f770c147dd478f8a4e1e3a668c30b19a11b2621690f282a300d40a8468180a21a0231cc6c90c7108c609d8230834f04e40d3471d82721c723cac1390f291cae09c872a8f370c7c3cd4799863e1e621cbc31f072d1e5e18f8796a49312fc924469b86021a6a914c4c524513c8e02e8f2283ab00e40ea4feb89623faa92ac4a31f81494e8928fa68aff011c2bf483d80d220f27dcc0471f71494618391052202493e25f9249025a19cc07d8460a49b127420284d0a007400c0de524b91061f547c25249860e1ba234dc4bb0d35491e34486930b3d491616e8310a2730d142579138a48712fc8829101025a099c37452418a82115c1af523f896e133a91ec235109148ee87092398e22453a705ce0b092d114e229812c84d74404373826b0f8948de15082b2a46b04bc19980dca46702e4097522f899e48ae7a486e89093085410c8093109148a62f8868b0ded489e1fe80da8e83036c3a78751220a1fbc3a0812ea44301848a551dda3ba3432904d20907f5477653f82c3098a48848ee84071a0e48962578126a44716dc371522185e60c346058a7f018612e409787750eaa036c04e9105104e0b0c268921f8932049a90dc735025d485e20c876ca3bb0bcc1868c0b14fe030c68684b9025e1dd43aa91dd14fe0c3420884071a1e341c907c5e5223e4826031916aa3bb027406d8a7ea07b0c342f386f884f31a2c8ee427784f20aec13b47b980a21ee23c7c5050f1d145600384c1070e1454833903d094e109490e5207894e0e6479052019ed23ddc0c28ece8e7b1cf40b651fb84c605ba8fac3cb0b7147be01c850f02a547b631d8500a3d7141c19a51e786fa477a8a8d1510db5477e1e58714a3af010c8eb51c18a221b048e0502b808e40aa8ebc51d03be05828e9c085004940ae0e9902a9f6714847d951d1897e04ba8e6c505031a15528e3d10706291d8e0348762a38b1e843e851c38a2215b28dbc51b00820e2c8db51c18c2e15aa8dec5e904291d3625f874ca37713ec2e0509f8af6427a8dcc5290aad46de1e58348a36b063c03f51b1831201fa8d6c4f50b8146ae1f5806ea33b12e48905199809e47ba8cbc2f9062916a62338a9a8b3f167c2d48500a32b29242338a44a327127c7ba4feb8e0e3faa8c6c70705e212c48a2864722ed461e2128444a2fb06bc10c51778b4e167428051758c9e19842805173896a12dc69c516d89ee13b43365167873244e41eb516389a6036c3acc7591065450603b80dea273147c1a591338166049a897c491091a1182890c12f038b455c26741c1838a0adc0e0511f883247da886d083210e0dac77750df86ce0d9478a4f07a1b23c1c1b990de9f571b147d550fb89623faa87cd19b04b93fee16e8ffaa1ef17dc10b421b8d1a130c37d421784360b3410b50f38982042c23050ef8e0a1a347d150e18d1a3dba866c63d085d40e62f390749f573eac36d4cd18d4240e2643cc87053a3342859c46b042942063ea8480a0eb0c3437e431986321ba2836c7a503e541562908160a0a7150c0bd504f833e2092824c42d01d504c625f83070cfa04c2823c061229940fe2e59034a07304441495035860e12fc37550338b263562818c6dd211540be1d0809aa05b02740de502b8a3a05820edc51903b616f203cc19f00f11bb6320842e8263041437691030261409e05c9162a03f1f143ce81be82bf406c85a851d02bd406634786fa8f671ecc125500f828e06fc801c2bf04953fee0cf81c29fdb129436d4feb85e2451240ec4a510393fa638285e723113f9e25186d8810314640404fe382e645d27f0c4a10c0e0ef41dd85c70b920e5419583291fbb1c8440c4fdb8b5616842804fc585f61ba27e1c2a310f13f0617186d89f7f08d412e4fbd85460c4a7ddc5cb0dd53ede24683dc874b0e9421d4fb5a2361b627d7c51b06953eae3e388809f3b449436c4f7f8ce603ec14a4f7586263dce88d86da9ee313841db4f6d82ce09ca7a0c7bb0ee53c9629f817a9e2f129436c4ec3a2021baa711c239085203aa583c18520bd219e88586d88f9710243e5486386b21402430c16904e5212603080249073172c3b4481f8b1e1b52404c5af22891f7e44087f509951f2e2c7876990c21baa3a6c3070dd2440c097474b8c7a19b23a1c67d1b911d0623d83bc8e6f200421d469b8cfa1ba230ac22b0f8913863e5888089bb21fc3f983bc89af03ec339829288df145c0af43e1814a030c0978f9d06671d543ba425b887211bc40980370fbe1372003c3872055000e00183f9000d0776009809904b6058a0edc4fb0cd901e63e2879d038501b60218160800f3f6c0368f1703ba43340039081031200ac7d5804d03b6135c19990ef01aa01e439c87370efa44540b690b303da138411181b507c2054482944e18d36000a1f0c06d1e2e3f6c01580072102077486681891f56013406a80790e721d0c0da81d11e820234054433383b6135c7ed806d1e2e07748668007210206240158fab009a0ccc85984e100fe20e439c81ed0e861df411181b502a20f84829460f8f9a0c5a0a8c24702a1138619981db0a06000c1b084e121ee14cc2b643e183a23d0404680d10151076e0ed90ef07d2000a199c0030c2a42ca0edcfdb00da3c5c0ee90cd000e42040c4802b1f56) (ReplayFast.packedGroup 6 0x197498c52ada55a42d298cc6d70db216442518bc291f723ec2804727a036423c84b90b103aa00e40c88726a62f27b428053158b222eda989cd9124fe2f5a988d14f0e224c3e3578f6ea61b1b6c985d27d11051b7e34686dea61337047f68d86a60f3fb488d9236a5ff0e7c2c152fd83520b9c2b982191e52078c09f809300c2055c88e929f846a00928f9c2a1211d3db6173911d225608dc2804277a50649748f98277253e3db41108f6d25fa2e8c609904f1a36107497f8f6d0bca2e8c609904f1a36107431784c5073248241bf83daa5fb17945d18c13209e346c20e92fb044210744bd86cd0c66157c2cf84c5223e3e8c32084af07114bee1108630a5d307cc13481289edb3db497e8b190bce2e8c14d92e91a364b5c20e85e70c564bde2b38d3ca5d30c343668597014a2074412887710fe067415e82bf0f6e1d543d082e905ae07041198cc11ede19cc13992e9030a02e406c4f6da5ee4bec2f3830d17460a6c68d881d10ee1edc7b786730552330417f8825033a0afc7b68214a5ef179c5d192f71a36107431785650abe0c3436682e905524b6416884d9260b18ec7b752f78bce0c3436682e9083618bc2af8825033a43f496c529fa53e4bda97fc61725fd4c0e1cc9208a603027409352fba5f6107497f52a58d3e4a9297fc4af05d2047409383d5071d4bf630f914ea53f0a6c94f52fb8c2e453a94fc58505be4a7c15952f7a4ba4a0c8f982770836179497b92fb095e13141cc920925154bee2f2841b05be0a6c11092cd05661f3c3cf92e6a5ef179426286cd061a4bdc88f92fb03fe0ba497852fb8732106c3ed837f25f312bc1eb52f7a29e1c1497152d9842a4b6410c52f585d208cc97552f387360e740d952f184a20b5a977c5410d554bb63668f45092e150432084570d554bae18686cd0d3e1a6426cd12b09b20b5a974c22905a209cc0b3821ca5cf31345ec8d93033e4a72972d113024d4aa617b92a8a5c72f6493f8d92a5c3018414452df81724b769068216a5b30184708519195c249fc59b4277a32225ec13b85a125b2188430f861b1f464b6e08e838f06a246ba96cc41b0bca4b3469e4277a3220a6c1278c131632030c13b92d78e0a34f213bc3030bca106c262897b1ebe3e8c37e862b0ce60c2c2b2855f198214040b486971a6212f4082812f1e8209da969c19d03d146469699190a5ab442c7e452d38b0a0a6c26285e506a24b4c17982df253e0c52969c2e70d9a1bfc895863b1fb54b463e687cf220a442c967d2c10db54b362b387050c654aa617a8c04a2ab0c348aa52a3846e0b5a8c8c2af2546179426292a90c4a157c7d186fd06160d3c8c852a98bca106c262824f05be0b9c14d862b05661f3c88582a902320474942838f257e0d4c3e183fb0922121c1d0812701624aa416580eb004a1b64965c4a513654aa636692a90dfd4b26061812ea58f33d46e192c5820a04a2961c0c31899487e90f86d8a58311c409752bf83a20f0c95ec4ab024d4aa6173912b0a824aa40d691aea5531504173912b05ae07a411b8235016202b4355835700494a8e17385e5254615942af92a9059a4aee12c81e2a553131417386cd0dfe44ac95481ad23d94aa617392a8849f0b9c366830d043e06a40f1824f22394ae6022834ca22f445c0aa51f3a3e64ade1578d3ca56b131437b52b382d24192958c09d01bd4aae02d914ca3e70a6c1b082df25561614157871125620acc3e7910b0db6128c113811d1fa63be4856802b01f21d748f952b18b0a0b7c14d82b30f9e442c36d84a5250a364a955c2af0e224aaa957c33907ad4aae9558227216a3754956c59117b14aae16f829b05661f3c8858dd51fda4a9c6c952a983c6093c16b52a785ce49c62579270a51f17cc2805283a4ba4a0c9478ca6a54b1a6428052a3883618ba947cca918f24a3c9518bf30b0a31e416f929f1f094a8e2c28ca905be3dbc3478c6705ea4a8618b929f8f9e4a6e88586d6a51f31e416f929b251d4a762cb9266a53731e417c85670e0a4a645f986c30ce61a343478c9d18ce2bec0b482a106221f343db810504ed4a66382914ea51f31e494c8bf31f0a1f3c885929d18f20b7c652929917e63e143e7910b1fda4a3a94ccc79194a0b7c94d9299253b32945bf85911f9231e294dd29b251f4a3c646529b85be3fb494cc8830faa0c5c17a8c67252f1a3c7b75283995249749418ca6a52b0bd48925293897a04ba943c2f9025d4a0e63c82df250e1c149415291882e3e5a943c6bd250d4a3e257928d816a4a2e20b876ca50b12bc942528985da02d40f35287855a319c8a78bf315f608940b487bf20c94a161769270a50731e414d82f91f461a3c633868d193a4a0618887cd220a49d292ed25d195549fe16f881d104a220c15e927d8faa0c5a93dc7a11ff549e60d68582a4bb49746ee527785360aca26fc04309bd49d608284bd0259217e2c7840910be3fb2939c2e724e302d40934fed8b1e3fb2937c0670049497692e8ddea4db14049348175052149766a082df24ba220c3ea926b85f20c5a0f2c1e503d206a4112525d8cba497436c52698d121a4c2805267814a070a932c3fd24c701ac06f52618f4a1f3292fc5db0bc2140292ec4a31b65496e1748126a4b3106c319525789820fea8e6c2e7043e05642f1c1a903c517762ee85e30a010f8618183e090730c1441c4f518d8e))) (q (ReplayFast.packedGroup 6 0x4cdc08292b506214ace2b08b4ca5074b0c92ed2a905be0c5c3e7910b0f9a44147c1d2c10db109ee11487c484ef104c941851124ba09dc13d8f83174634ec2c892b318264a5e94b9238a56708cc6688d31033e47243b88560a23b0c0c097427b998244742fb8cc1223a09ec7b7522da2161b6a13dccc1223a0c3469d8f831746164433982ff24721b7c69884bd020a04b43b8877323921eec0ce82bf04f6059c1138214a23b304c17e8f83174634ec2c88c13033e47243d3911d0b8a030c0fc51c985ca1e7c0e1929d013a346c1749224a23b304c0cf88251a360ba42578127098a105c9814f838d9a3e0c3ff823319a234c425e830b1826030c181812f0eea1eac8d7868f0522059c0fd85c523913e0e9888f82a0c703349165061846a44727c1cc1301863e0c83085c51826330417f8b19044a3c940b4905720c607ec13387ad0eee04a2830ccc11e4a4b1a7c1c4c506c24acc37f86f705961c4466082e704ba197432d86bb02ae1efc6098b1902d2089469d906120be3f1c82e86010a96096c82d8f8320b14ace6608c1301864b5c6608d3d0d1605ec95952d78ce60bfc388868d1a6212f4082812f0eea1dcc3d587bb259a05a458c52cd83e60afc13d52c78dde4ace6098b19044a4aca830cc13163208940b490609e8b207468d47fd84660ba412e852125d605847a2804326751c9e25790548a23104c288925d0e4e4b5c8a747278e4e34f2319c7710f3e0b040de8229028a09722b0c0c306064a4a288c41312f6497420d85e51a7a159c3828fa3245218ac3428fda88274a0c92e85110ac2131420d85e5082618cc393c5e508360884966463385d24d1c09392090a5f0e6497144138a22497494182770ac24d042f2841b082616242b387050c563e8c2d085ab04f2255c15088e088274a0c13b851105ce49742f2841b098a104c2b38705259a18ac37e81d305960972209c561250609dc288925d26820b9c2f284c50836104c7d186fd059614bc2b2855f211e186c7af825d0c7604f4280452f85ce18cc31581d304b9104e2f2841b0bf60d8439386170c4a157c845908d210a05ec2ba90570a5e173c42d87fd08260eb41bf90828e4f0b9c2f284c508364b1c05c83fb090e1c9c09386ff059609740e891d70c5d4b1e16f92a906221f34882834f258d4c7e165825d03a2487a393c34f0de2150498f8726a6a30b9c16582cd04ba04f47ed85010c5a160c0e88487024d4d3e1508cf490c3218415f81f2a69b017408f534ba2d600448b247278d9a0ba416b912b0e4e071c12e4727835a179420d863b1fb61c9c2805349a11a415c0f787c4a68f12bc9714f398b2e029479c534585ce073412e534385ce16ac0ac81e8a6830b7c17c841b0bca0c5c3e7910b267f0c2c26286ff04661b34174912b04ba148436c92a509320e7c99ad209024d46be173830b04661b3416b825d02b2073409384ab0cce13dc34c829126620a4a836c2f71f0a067c83687cca27f44fc2cd45618a2249742b091af1ede0c342f3933517b249fc6c9933d898a0e6425792eca5fb087c97e533b8906049a99ac21f03524cb62b993298a864b6298fc2370d554ad68838128a35f497413b9283235e3dba956c4a7255d48168838316a35f08cc174825d0a424baa82ac2e9024e097405990548e4f159431745618a224a6492e451185be09dc941925d263e15843888511256a0be426283170dfa1f3c16582c32216375411282df216e097429086d70bfa481485846f581f6047a288c7110a220894379d08f0b1333d41508b548a231bcc37a87110d9a1a646ea858904461c9c44187d51f0a2dbc93f85910a2242d2393c2df1fda4ab4288c3610b7e2214281851d06761444393458984660b9c89582d7035a089429d82df06c2162444187d51f0a31322c4cfed235e1b5c2c4850102b2144c393526182b20972379c71105be4ca495483170f9e442c26286fb059a37547f686f304464ab485cc51911091bce11282df25520c5c3e7910b0dae161479292892659158698f928324ba158437986af05be42e493092a9062e1f3c8858fed098a1bfc166931905be4aa418b87cf22160894997c2df251b197436b86d90b0a128c9448d7ca4c30c2c8e450b998960bdc7c280c30f9a441409784bd069e3702379c2df23124aa418b87cd0f9e441488584c50dee1a3437993190d1a4a34379cc4b19e6370406192c48ac349749418277263e158437986ef0b8a42e4111933524c20b7c95483170f9e442c98c5261a4c2059c997533996de49fc615526197ae312c17b819f1f0a49840fa50b98de61bbc16f86cd21724cd495483170f9e442c946532d99b230ac9968b36a66f2bc41508c04a51b3fb432e86d70db2161424c84a3251a35f299ac23305260a44999c53f266301940be5325835a0b5a85cc2e70b8a312c17b8f850f9a1e9485c82251e4a4cba991c65d0db2128c6d650b984660a440b381f5033a0b5a2b0c65b0ac2088c44290b9216a16445b780c307f23e6285cc5eb0be2192c98b45618d9a0b9c992856121721bd43429322a173089416f908f21724ca49548f25062e41943e782650cba442c7f38ce2a65f312c6798b53265b05a4995c2a120ad4c9632586c30dea4c92994c30b264f131437d53258a760b9c3669323a2564c862f58500a63f497491c925d263b3dbc357914ea6370b4416384d8a633) (q (ReplayFast.packedGroup 6 0x974290886105f24152134c2e910c23cbc16f826905f60c5c3e7910b13da497498c8bd893db0b7c17d83170f9a440498989ed19e612bc34d9249024e370433980b3015e0d6c36480248de7045408f42698da621847978269044e1bcc98e870d19f247cc5ac4f2f90c20ba499782fb1e5e08cc12e852120ab0b7c0b0831700861f3c093910b09321b62797d35704d24cbc17d886105be1b1418b87cd0fa24414880879326b249fc82a91911aa633641508077097e492409680fb04de09b408f81970f8a483402e81b720763cba82ac5e920a94d662f482fb17222b8434d82a1097e47449248bcd025a02e433984c101f609bc897920d07f6085c314906aa6af09a42f4932f05f6218416f83170f9a44049ab927f26b241562579054a6b3492466c867d069e361a82ad05502864cd29abcb910d360d3c5e6532f85d2218413486d30482104c997823304ba14849ac8d6d17ba4d5c9aec06d024d4d5e25793571b2e1fcc9adc87f10394d669758f6ea6af12bc2558d971b66165c052935588064d4e19283baa65f09a4430932f13f62f7493f8d970bd24cd291ec2cb05a248f299ac2e9095e049c059905505960b4411a906304ab483410e40f984aa214c3ad40f58eba001607c800501e94cbe8a78705265b2f6493f8d93264f453c38285e726794c8e8c7924889af492426b812ca63f1f3c18b52fd84ba02b4058928d82864a7a89dc21f03520c342f3932d2079218613486d310c21b94946870d05ce4bf411987ff04ba124c244848f092a39fc0e8913aa5fb0bec16f83170f9e442c3e69101220a0b9c0d491d1206a02e42e2920d043a4c7c10b52d1a4862c22958c2fb2669409e81a902723a14a36134821f10c20bec0d482df062e1f3c88592b10ffe39fc8ae86d9094a4a32958c2df05f60c5c3e7910b043e1b940d486d3264e0b7c78b932ea05b171481a4fb7843e06a410c92fd01721614967486185ce0b7c3698241082621847db8d6d1bb249c46cb885f0a9e2d627dbc2df24d61b4c134886105ce49c436687ff0482104c20f82df0f9e442c91c8fb71fda336459b8d530542153c207914f1ede1ad48604fb785be4c8a379c7110de53ed62418fb690c31b4c120841304d206a410f88611ada0b9c9388d970806129416f926b05ce1f3c3e8910b0eaa1b6c2c28b5903ce01dc95848618d9a0c342f392fd0b0a0be410f85e722aa02e416f92d1062d09a616f886104d23ed48168c5118962dbc17d92a18b224a82816c8611f6a0bdc7c287cd220a4b2417b82df0d8a2f74816819f04f509a643082691f6a08cc16f902d05f60c5c3e687cf220a4404885934116de49fc61584af097e40d492491d10db21b5c09685c50ce602e4251858501f6447c20c8399186e0a5426083d7067220f29a0c2df267f0bec99dc3170f9a4c9688292c8a5831264980502d85be31445ee8f8524fe067c3e78d970f3e0ba48164fb590c20b9c93882df1f6a0bec97283170f9e442c36c84a51856030c9604fb585be31446cb8f85094a3ed2974c6d126493e0e88287a525d21f12134cf832552218416f83170f9a4414880826918a22dbc602927f0d3630ac620903523a2171405c93398982447a134cf8310c2030c95482df062e1f3488291d104d14cde2578d9284d30b7c18b87cd220a1b1467c826917b94b2625f92c884d709ac0fa53278e161bca7c1d2a910c20b7c7c18c51180a4c9c99ac8771106443e921910ea64f0b9c9388c2b26071294973c2df0db14b9616f92049f07030c16f8f850f9e442c3e6910525523e0a90fc059011141b603b819690c3487c8368860a58f1a3c993506d84660c2c36682df05f20c5c3e687cf220a1e7c88582e905ae09740ce81450db212642388127013a06f409780c316dd2186954921f10c20b7c18b87cf221641b497180c316de49762c886d6a0db4aa443082df062e1f443aa87cf2216487c36982410dca104c174906d1fda49742c886db08e2442292ecbad176e103c25792e4a0db4aa416f83170f9a44143628c4b19e62f5c134c129033e09a4836521f8d9a4974119830b05f20b9c16f83170f9e442c16b825d039a487a92ec861258e4972971c0c318954b1e95482e705be0c5c3e7910b24e2030c6258fed185521862f28860a3170c2c11982e70d9a46bc16b87050d1e4d148c581269ef305a47bc52b585ce0b5c12e8157035521864309281258e4ad417c823305d20974290830b05be1b4c26286ff0d32199c18b84ab0f9e1f44093910b0eaa0274913933ea5af131437e52c790c24a0436991aea5031c148c4486190c24a0495ac0b9098a447c0619338a5032184940502d84ba12bc0a2902d024d4a0695482df25020c5a941d1270ee94a0695a928125054ad695482df062e4a0c38287cf22161f3488282e925520b7c26286fd0596097432d813d025e11c436d82790b0a3d7a941c2e905be1f3c3cf92e7098a10641cc84af266909a613487c490c3218494192818e0a3e8a430d2a905be4a0c346886101863014620933725014ace1889261a20e04b2430d2830d0a1a3434587050ce61b4c12086e508264aa416f92b505ce4aa4430874f0f9a49846668ced161201dc25e923501b2100c04e922519b1498616f831105ce0a844708fdb098a3d7c37e850105964982430d10525661edc2b08cec8f6f1edc3d281690542218295acc051882) (ReplayFast.packedGroup 6 0x1b9412086570cc619841a6852f0ffe0ecc38790fb03b2077c7e9908f212e406c9a781510efe1d849b8800487671b2c3ff82eb24e21b1c2d7821f21f6162415990311f96420c3e78d931b5e0eac1d98435097e1eba297c0e105d612c4093809d02ee0bec32b8ed3062e0acc15b852f0eea1d543d58c4d16aa4b0c06c818903e514be17d852e9da70bec76951db8f9a0aca8d7c6730e9927c60cf92668ffb171499642699e7603447cc40e182ee0bec13489f705d203845ed82dd0ffa376c15789f10466097432d864b028a46bc627830924da1b4427a84d8a35f067c992879d037927c6134817701c22f6c17487fd1bb60abc16e89f119ed36c6931811e93e30bec18b87cd0fa2441488087550d36371425f91d1249240d409680b90ce6171407d84c1225e047c93283fa81c34da4157865b04d20ba49388d9513ee05dc12089f10cba36c4325911901c2313a1d4c0d90752037288cc2330ffe0c24368926c81c312fc25082fb0d8e4b240618775220a1de43a687550f561f34339831705660adc0f981670f0a0a5406c80dd02220ea40708dc493e34da413481770dca27c438682e924e236544f88dd7081233dc1578b57054248dc86187cd083e440434d834f1b8927c667b82fb16ae48dc3e6910522024b248e89035189e02e42e2821f25b909ce260883c82ef05dc32b82728f531c048a7427384d2377c139914f04d209cc6ef930f02ed09ce0bb82af04d209cc11986571bbe313c1858cd10d1e0bdc6e2829102ce030c2b08775220a1eac3e681f3056e0c5a139c1770cae4aa40bb82691bbe33dc62782730f522f6a3fec09d014a049c2578d9484e709a46278cf705d24aa415792710cb6365406189f104e6375c3fe85850b7213d42bd865d1b621d0404e812709061bf4165825d03a62d5c209817b26551ff613482e924e2365462780c313e209cc6eb840919ee4aa415787fd013a4db406d47fd85d2049c88c84830ff909ce67b92a916ae0a8413949f184d2313c06182e924e236541578cf725521c146eb840926da0374035811f01f604a488287cd246e2d5a3fec65b13ee33dc16882cd035a097413c81c70dfe2d5c7928413265505de134934705d205dc11982a904ba14844f887ff0ffa12c49ae47fd84660ba49a3830905ae1ffc154825d0a42377c9758291041e1ff27fdcffb05ba1e7c98f49f184d205dc4f893471bba08cc15482e904ba12c409380430cc60c2c66882d7268a02542c080b725e6131490491db082e20f414749f1855208cc6ef91af17b60b7499b417782ee37721aec35d004905de0bb914f26b105de9b182f905d212c4093809d04d24d644f893470e1e0c3489581770bee3dbc99e937b0f9e1e7c9bc937517b2161417484b1024e027416e81c3044e067496c53798d3a150c9bc537b862e0b745ec537985f24de405c8227042d4de63e887550f9a441409780db097a37049bbc4091b0d4cf62fb933c82ef0ba42588127016202b4186906103520ba489585f7004a418c424821d03b205dc9bad37322e94d8e134935926c627c64f8914f1bb94dce0d892fea6df100c8a05359a6b24dbc9b44741881212843a05371887242b29b7c2e90962049c04e92a919ea375462692c326da036c2048d9324e22f643d4c2dd033e1ea418b536d8e9e1d5488287a50fa204a4159831704c60adc0f94e1581f638529b5c39f0bd6160a9b4c2691bb54d6617482691bb612c4093935913e243ec32786610b3a37742c2809d25524da46268bd905ba067c7fd93670f394da64ab8c05172214047fd879d220a15847d1869d19d94d666ed85af13e243ea3d4d3670f9909ce627841316ae4d643e68311056e0ad40f987a90f764d5c1395367a20a030c7c1847d025d4d967b792d90a8608529b1d2391bbd4d863398f6ea6bf089484753598f6e4d5e3398fa2a68f1b343658ddea5af179496b53379bbe313c66882f71b8a0c5c3e6932fa20a158298cc703229d4646262911e93e337743818dda90a716b4371484b9096214c2e7441396ae05a4627426984821b4c16f826905360abc20986e505f61c2c18a87cd0f9e4414885919113e2089c9428dd51fda364a8c8c41304d20a6c16f82fb062a1f3488091050da60abc372870b0552464498c8bd924fe4cbc67a524f89821094927532f85f61a6c6c98dc3098217a48e8932d8172447a98cc29b05be0bec18a87cd220a0abc120821f13e33f4c08c811d1fee3be4071804f005603c43ad91d1017627c4989c9f50e254646209826905360abc16f82fb062a3b4e3e689eda20a14be9648c4c88271b4c120841304d20abc14d82df0a5e1c4415987cf221615c41128227250a453c6ec8fed1b2d15c62b890b1023a3be4856886186ea35a2297c6d30482104c13482a9055e0a6c17489ed05661f443aa852f0bd246446b68bdd19f21c2c5ac886100ee49fc05c8d97223e046408e84c11da604146e3519185520abc996452f84d20a6c3698241082627b415987d10eaa0ba415793470442049c08e809d0a5e46448f98d6d0e162d6403b8ef8a3e713142f29208a3230ff496180da9f6f011422249ed855e0a6c16f89ed0bd20be418a87cd0f9e44148858ddd0d9a0c347db49ed85360acc3e8875505d20abc96189eca0ab4c0406f4f2f81862bc24f6cb551ad2218603b80d901ba02742019337024d09a6134823305d2))))) (q (q (q (ReplayFast.packedGroup 6 0x16402d82129fc704347f14fd585a2094c0f1415982b2038440f4f29982635049318d3a9daf0344777484b85ce077c093481f8cae34f23e5cef920ca061480d47919dae061c772415785ce055c42547538a7e17e231cd05703e242321d4c4c50dfa1bec2f592a4833717c48ba4179897e0c1c11982911d9a19cc07d932282b3038495b8179033605640d2c30924190566070817903360c24660830d1a820bcc165931305ce4a9c68d825d075206948e88777111a40b410b881f03360384989817905e60c341848cc1254e346c17382cb04ba0ea46a081a523a21ddc4468d3d205a085c32e83c30eea1d543b8910b094a056435d86d50b0a3ca4317809d244d056632e8d27163218e40ac8d0d00ee0c9477841598596192c173825d02b2159c361854126a118e6165932b00b202242b39258834b350425f80b9034a085a1d4c4a51a82087c0e98d3b0e1a163c86786d5248621da0d2cd410b8a17a43e58d3a8337038495b80e1163203840bc83a926261b9412082771a1a304c1858cc102d2440c061897d12f20bcc16582e7254e346c12e8403028a48d406e84790e9e1d4c88287a50f2204a40fd81f3032e066c13382610a4e06942a7854d0c7248621d4c3a902ce03846a08c1302f20bcc98980e101864b2495387710eea346c88587ab094a4cda1d4c17907520aa41874433a69e34ea1d4c0e116323fbc1128d41182605e417982cb26261b14173830f018612fc96492a70eea1de468d825d0eaa12940e881d3257e4af46938433235e0444698842309020ea403b8d0d08364bdc1c7443380d648d406c83a9075e0ec424090dd08663f527f7c0e11a82304c4bd817905e60b34165931305ce0c3c061934f25920aa49538d3b0ee21dd468d825d22161d54252815916323fbc9bd91af00be4de42c286d4a557157436151afa35e0a527f7c2a905ce01ac08b80d9052a027431d81e7257a3f6c34986669edb3f6c769d2ff0a0105e607092b702f23b4c36687ff256a05e40d48f6d1f263b4e7b680e112f605e495581750ffe3fbc58c81591da6144c386936ca56b4ad49a2c0e1256d4ca636f84c30e2241d295ad347255748347b651ed8bee08727b6c0e1256e03840bc8f6d0ae617dc7bb8d409edb47b407081790bde17d469e934505a63db28f6c0e123da05e40d4821d01724aac6608233052219cc8a7874d1a814aae0bc81a9043a03848f6821f2626453c40fc2ff017234ec1738d4123a21dc488592711a36129440f51ed82f2087c388930f0e19440e03b92aa9fdf1ffc36786d10a013e4e2fb93291edd3dde18391029edb196c7b64ecd84660a3a0bcc0e1256e05e2288c32521a109a61348ef882fb21dc880869a82f314440708f77182625ec1738b191d9a3fbc11980c325d209740ac817d00ca05e48f6829282fb05f429c918b26fe3e4a7f7cc13163205ec823853901863e4a7bbc0e10a223ddc6608233051e2c6408b937d021a042495a4f7781c2304c2888b1902d2030c7bb938100be016437a8feea70339641738fa122d60b5c12981e0a55709dc6864f199d9e3c6406b8f8e9f273b3c7c98f8aa31737c473681951ced3b36955805b0466462a069cecf1d9a034c7794f93832a3e4a9bed37d1cd94dfe0ee80cea6fb39640c48df0a6f73ddc76781891f154de67d0916b03cd15c62b88eec8a23038469e82af0a214dc60b48cf2a4e712ac939536d9d1e3afc0c88e56a6d306547014fcd8ad63f3429a86f8a6c714d4353535d80b2022400980cea6b310bc24b518f897a0c1c34d8105231d4d3e18192628a2314443df934784664d16173825d03a2071c8b0518b82fa150c08b82928a23038460980c3044a14446608233052219cc3a680e123163502288c0e116320894609816901860c0c98980e105ce09049388d1b094a14446a092c90ee21dd488587ab266f07cc15b86d88a231b9499b851100ee343299bc6e50a2234342019235097a34c48778d3ca65b41ac776818f20154cae173815704b94c96119868f05214c7e2e286fca4cb02c4932531381c234fa979c05f1f41440e0d482130ae602e42e2910323a1414e9318dd69e4b3c9482986f8a5770864109853f24cf016c708526585ce02b494f825ca4c7172c9649103a20640d28e6cc2b02d2336288cc4bb1f753b4e2d591cc909702c40f04599909616624f6c5e525011dfe260830b0d4205da3b6c30b25ad162605a84af0ed915c677181871e2914be32d87ff0d9e4462209c41319ed096e35086fe82ef179437f41518f421dd2070c0e105d612c4093809d02ee1b9412081510a5e15c414d82af0552046408e82b30f9e1e7c5ec82dd04b2193c12d870f044e43ec7fb901b1fa63be42c2804f026a00d407181c301e20684989875a8ae30544070817705f615c432b937a8ae3038432b815101c20bac25881270cc215c4119806d80da09722b8c0e102ee1b940a8852f0c9e1f3c3cf87cd2202441417584b1024e027417d8bd905ba096c38790fb0b0a07040e18145033a097416591d1206a02e42e282270431096e3e69101206a17144f98cf50d36370c1ac917726e9054607082eb0962049c0bb82fb0dca49c4058815105360abc15987cd13da0ecc387866321f6096433081d920360d342b890ad1fa6425c1b0850f04b50ece0d482eb0b5e087c95d415181c20bac2588127016249c40da86cb02ee) (ReplayFast.packedGroup 6 0x6f2994d10724e948b67c291090f9e11c491652c786164b1a989c1b904954c1692a8db2a35f0a440b381f491170afc12181bc8f930c0433e888b0d351b5e3e488830dad11ae0cf91ae83fb07f423552f58b22057a0fdd105220210cc168902683ef07ec15e81f6a58304443b1920a9f2f09842488f96a51f044426091b2a04f0c1c8134f9383523e4a93ac2ff24e93e4e7c985f70ae53d060c990ca81ef011c07b4275820a12f413a8f410259448e1889123049547462898668a393472463382a31981472614f82a118f1454e9a78ca4a207196428050cf83ce078c845c0431eb5407e021825ca023107c7efc5c524ad3b5e79a8ed71f153d162f6928e903f0d3c20f40e18e0e34f2030c0e1103e018279cc233055201b200cc019002202da79bc4bf060e04b2776c30724852c1e18391d0909340b401f825c82f3019410e40918bd2447a039c18b1dd901860398091061208cc03082a901c20ba44bd937b10920a440bc92f51a812126119830912f205d40fe81010a011cc62cb8d908deb102405280de835f06bc057901082b30bd4188409181c234f40ac809100c2089c07082af00d6330437a82ff1a7e056403982411632440c25f812d0ee2442c1578d3f12f62e8c2f493351e8902460708d3d02b2018403980912532089a048c15900c2089c03985e901c235041578159174634fc172897b266a346c052881d0ea221fc3aa809080c34d1403045bb8b8a02e410b42618672454a030d31301c20184039815917460ba4184823312f24dec12e8727205a170468d80431e710186989826110923cdc0ac80e1174634ec2c882e5198208d416882290d8a01cc12082530b761b9413b8d0d081e17dc66082ff2652086410a8d31017201840828129022a3f7c3b8877505821d540db80da8b77350436b873110ed098603982e91e6e25e4362884902b203845d18cc11a764dec12e82e505fe16442dd81451cf2422c16b819d239206fc80f87710f42098443f9337025921269898b071e6e01cc42482d10bce4d92355c5430d552126070815917462c1c11a82d102863cdc0398d410bd2330417f82e925821dc4885881d1a3612bc8a48849024d2c1e9898f37160e433c174807302b24dec98290770ccd433e17486cd225601cc4bc87050c96433a583d32b160d444688886eaa65701cc0ac80e11982350417f932a9e6f0ba4039815905960bcc18680e1174634fc6608d4104ba05149a88d3b0e1a164484792431e6d4d460708d3f02b235040398d3d26572e8c17282e926f625ec32e864b1a4e177425192c125bf219c3b852c1a5be474295ac1af205d4a8e0a0813f042914fe831853ea4b30e7c79051cba3061b5a8bed08b201a06ec79a507785d201b495e42719e8209c2816c25d26f6058279bc2e50f3a21dc0e092c10db53ca628e85ba9e3308cc32d864b24d925e636891ca90cb17bc2fa85008e63440481686c705fe441488091d104da02e43e2819d043114fe10b917d02e60092136c301097e4924136812c82031b3c95140dd8432084c29f8e1081a7129c83b40d181a63c6406880d51e6d024606f8403069e3432039cf290962056417580dd048203841548c13174625e44be8cc116320884093819f05fa05a404e80c303e61e9c3d687770e6204a409780d9020203f423d80730f7e02444328fc6a29312bc17491329e530ba406e815901c20aa46098ba31a7e330458c819f05ca030c181936702d207cc3ce87a70f5a4a748e487771a36164496484af1a764d446a0419b885a125a06ec0dd03363ca43808b069e534ad4181914901c23ca28a4c0dd03361c1c583482585ba0c5a319c4171079037641292b50c66038406e8d3a8e8302943a048258c66066c41280e12291209695a863324b2067c41280e126d9496e1fd839f10c5414e4d980248ea3220c3a887d5263e33023a8c877110644043ea869b263e34c2036d37b00d9135e1819052886712fc18391052202135a0cdd32b0ea243ec331843324b603844bd8d271a7613140cd937ca4b712c492d537d98260c0c0618585013a1d0468d8399079e4822995c75121f612c421992d705960ba499581268ea303843a85019861640629bdc52104b91d469bd8d3b182610cc06ec303018605645d18d3f0b22067c372824104ee472468687510ee2103c0948e1501b94dee69f81591746304c219904f26db346c25782e926a3049c907c4c5241d10ce9a8863301c2304c2198c1302b22e8c87d858505d2214c68d80a5033e0c1406192c90ee21dd43cf87550f56070406c81f3030a2c629a8c0e11a814d1e3f78181077211fc21d50dd873210641fd85db21b918ce174815901c234fc6098ba31a821b14172819f060a209468d84af024e027431992c8a66f11c436d532ba3ae0972199c33301b14c8e0b3829084d70c143d2826a90af106442b531f85f60c5a97bc19f03794ade3478292a56b0384609525982b203845d15235894e0f5a913c65b0c96497a90cc5410d4d46be18191050f4a04bc0fc84b3263d3d5e7ab807ea0a7414c6ef4eeb8322417a773c5190a2618aa76acee71daa064477550dd88320fec2f085010b3e147c1eb50cf8cb6140413c85df0df14056249848908893ff634986c2960f038469e48438846114e25e8452833717ac0cd47918f2240545838ef68f231e440c681931ff91ed63da88429fdf)) (q (ReplayFast.packedGroup 6 0x27e030809f19562d646ec8d4105b60be415183110fa21d540a4815f238e365c2048ddd21f6169428c84b105de27ec5ac86470a024c0406f807706a235b20afc06119560a8c16d83110f9e1ec43cf8bdd21f616148074149813e350417c8dd916b2018465582a305b60c443e7910b1bbe3fb46cb9285044e32ac5ac8bdd028e376497a8dde813f018404f8149194a0c1c25f926317e6057c8e38c8d081243ec2c287690b8a329c87d85b50b4a12c4177893d0c8e14040fc8c67231e0d6464e41f983520c240ba93a30429057e030830719520bb463c82df062e1f3c8858fed24e232320a4c09f036a1b1c17681f9238e12c487d858509ae07b40af82fb05b60c5c3e687cf0fa2441488087b10fde1d5439786d710ba12fc0968b07249240d405f80bb0b8e172443182a3045a08ac89180fd0cee1f141268135006a052438e879509d61d7c18f8321136a03cc25087e4845b43ec2c284b112aa256466c84090c1233d42a587510caa08b41178ce309d63f84051872490c7027c0fc82ed238e12c487d858509ae057c2d285b510ba23845848b55231e191c4318b4c90bb0bec16d83170f9a06a417683092746409a36bc09f03f20bb48e384b121f6161426b815f05f60b6c18b87cd220244140d485b50b4a1b2c25f812d160e492481a80fb017219cc2e286d719e637549b6864706b24c5a36bc3091fca0b5c0ba823b262d057e87d85b50b4a16148e3897b163234ec68d8307097e10243b485c502be330436b885d0c1234f42a786471a1a1e0e1a885008ea3092c0c990548daf463c69884bf060e4414880812d160e492407d80b90ce61bd20afd0fb0b0a0c1c8e38d1b081212fc3b485c512f606a42da85a50d960bb418482d7047614040ba815f0429135e11292d126760bec16d83170f9e1f443f7872f24c642b40938fd31856027420483bb1ec218220fcc09f09ae1b5c0fc82fb05b60c5c3e687cf220a44048858751250a4e143c192c9270d1e0e34d92551fda4c249278d7c8ea30bec16d83170f9a4a143a88b571b2a0a8c2048783055a376a3c1d1012492441425f812d2186107c1a78dc50896431a3a8c2fb05b60c5c3e7910b0f9a441417692551fda35f425f812d268a12ac30280fb02e6049c0568e2320a507e636b8d3f03f20b8c18384bf10ee4414880812d249219cc3c18751198209bc906834f250a107c686840f20f11e0e9428d1b10be151c3c18d3c8daf0bb469d8dd705f60b6c18b87cf221649c478b8d9089af135c17192d126760bec18b87cf22164a147f686d6a6774d3c60952d1a67634ea964c4bf025a4924583903524bb03ec33980b90b8a1bd689786e68c0b12ac17686048daf4d3c615415fa1f612c417793a281830c14964409f80c2057c17d8227013e329457d8b7f104a1f443aa80c119520bc487d80ab2036329c28c80610c8e1b5c84786bf2162061c0c9854f20ca1bd4642909f191a105c85b860121451b5e030893d031e06440c186f521624194646853909cd030617d806116fe20943e7910b05ba497204fc22700c2027c055901b16aa051c5ec409f82be0b6c17d83170fa21cbc3e7879f0f9a089c03086d721f602ac32a901b013e2b84151908f0d7e42c40c9811d1df1027e9d981350b0a4414113809f028e052c4718b4301822bc458380bf25a21afc08e90b1215a3f4c77c80ed06ea3d5a968d08f25a209ae18481fa81831e9488086c70b96067c13580c0a7672d4c0a38bd68daf0b6c17d83170f9e442c3e69101044e39fc03093b30dae2b845ed82a31fda49548478bb71786481c5e6869b055a2e4236bd3b50dae2d5a9dad10b24b94ece113806116a62f5c36bc1470156406a0afc06118f2018458c82271a762e8c0a3815f0b0a164487d8d3e836f0b840db82430dad4ec60f89064a75f0b6c126409f8342027c0e153ad81721b9a9d5c44b02594ea616d82dd16fd4e9e0ec8222a6770bec0308ca518960b6c99d53a585b60c5a060c19f01814e8e0ec8126a7430b7c36d44d789ae313a99bc04522c94c8e34386911fb54c562558f20a59f10b407582d3092d3fc62a08ff0a513067c17082c0a46316c4944481f85c61b6a373c81f24ad1816058812683f30bb41718fed24e2346a0fac0b9266d03062e591190dce07d40fc86070c0a030420792308f5b16440cf82e503f21e9c3d6910b0eee4b3a911c7710eea0b043d58229264607ca398c7311b2a2f6c2c98dd68e631cc42c793148e631cc45eb51c785de488a883c29d238d05668838158a73f0bbc16b539d8a3e19b29cdc51d0b714b4e0a292d2a733008400e80cea72f0c2c262938f0bd61bfa9cac5a50b6a4a929c9c68d23654e4634786fe8c2b0bf430a538f898a140495285f10dfd4e3635091b28c8b1914216823ea6fb34f49be8cf4a71708ec14853898456092a9c3d2751b891c5e2418716a2230bec8884f3b9df23cec06b90a2a04f44148809026a70b33646798fed19ed448e115829d22454e0e1718feca7031ed42cd51af8d2a1b0a15fc2bf045246ba9bfc23905254df614e8ca6a6db376434d8dc08dc744148808b07206a02e437147578eae0aca9b3c6731fc94d463298278a68b0bec25f9109062e02e43e69105220204b49249035266f03ec33985c51fc91b8e2e2821c84b70c2c12d44e78dc6168c2d984e6a66b14dc280532b895a16b490b4245848a) (q (ReplayFast.packedGroup 6 0x1c1403193790b0a12e40978771220a442c3e686d51a923fd65ae8f8da46e34027acd0a11de6416c3c29084845313142f2809905d208a437f4e6b8f5a0c0c17f8bfc8ea3101c8b14229a73215040318fa126f204047ed41b389fe13cc3334129a1323bd41b3909281330264378830d05e60b2c05c874105d21c0c38285e5098a06cc9a581270452088409442299bae0ff420d919d09de1eda094c4851bae02e403180cf00261d4427b822906be46743db846101f6375c2778129220a1f3418b882505be135c2038bbc8453375c1a7902d053608a442e82b30f9a2e5688284b9025d1d46242875102320474230866709da0d7c2b2862f1f0e0e3a405c399264e12bc90783dc89df12e417c921a8133179426286ff05d202e43a087030e0a0264110932703fe04042778f8d0f6e202c5ca82dd097244223dbcd2b08ce3442277cdd7017208a63d6919d05fe29b45c484ef197505ae181919c8133179426286ff05d21d0404c822905a208dc0b58f5926ca1c140d98f8d068e487c9a592210ce602e438285e5023e03ec7fa82770f6e2e54735900185f22092735c7cd183b441426a4b9595c60a845ca47b78f6e46548868f35183a02945b347b785ee1edc15982dd1cd64d243e64ff58e0609dc6eb87ac9eb30ba404c82d10bca131437f829b25c208540d98f5904ed3f36206840718393e361a792ee8f6f0bdc57182b30f9a1edc5ca4f5f89723d927acc0b910151f5e2038b2289df101c05291628367483c912416b8bca004c0089365019d02662f284c50dfe0ba4366912b0e821c0c38282d70f2a026408c87d703664c9c0669165024e12140b541b389de13ec0d947d785d21b3416b80990022033c1f587d69e5f20cc792c7d505653c5e15987d30fea2f5a6ebc49f093a126c6c14bd7897213423ebc5e5098a1bfc38187050fae18ec33385130fb52d4e17c812f10bf44148ed485d8972331417f812f220a209c2688817150a101c68c481788c634aa405c2b30f9a441440540f99fea3f3c85480e301f203c23a0c2e90bca13143668233061644ac37f86990d3e217495e885f102e4ba43a04817898a179488f82e9257a2d4c00c881696a7131436682e90616179437f912b073e1994952485f84660b5c04a912b20a60aa4147901f00be400242ec5e5098a0c2c37f87030e0a2172277c1b309de199a42ec23305d20aa43ca48178bca131418586ff0d3e1dfc1fd841b06bd202e25c92868f5b12e417c91208f2b18ec3a8d37b0ccd1d0633285008d731fd426946ad9a3e2c74203806f21c6061c83744d785ba0b7c51d446f881a101c6ab446b95a62aa440e8a38870f12d422742778e0a202c5d38a8b182e413c68f422f96ca0b9460c421b85be2b920fbc649220505ee91484c502f6168c7af417b89ce4d4416186fa8103020487d415d828e406a04fc061013e05741858863061a0894117809f02ba0c34185922902f61314112821b0c8e194c0fb86b30d7e1bdc2f58501027a08fc47041f78436194c04f864721f648a40ae830b10c60c3411281f70b4a3f842808f171f1507de04f815d0616218c1868225245205ec82b821b21f61614262865503ee0bcc16180ab201a09dc3ca818521123bbc1c391c284ef23847978ae11686139c3a08b368437027c26281f702ba0c34112830b245205ec372821b08d64a142379065023a104c8e68ef908120634851885f083e0b8c13b446f96322bec7978af116ae2cdc16d8dd688d7086c04f815d061a08942359065023a3be43e5818d08de42c2235cb1915f60b6c3d641f7813e05741858863061a0bcc69d8b53194a312c971885d19e60b6c18887cd0f4a1edc0fb86730b8a1bda10dc09f02ba0c2c431830d26bd057610d815d2392027c8a784c5044a1bec84786b30561057610d809f0d9a0574176914f098a089437d90190ea20a0c829908f1f32152c26b421b813e2c6457d82db05f211ac584829d06221f348829275169a453c10d8225045d11ae57d8b1905b6205c5a684bd229e3cbc884415d844e2f5c23586ad05b20bc43d691c9013e453c2628f250df6423c15886b9047e19c40ae8013002200fc067826897af1ab4178809f229e131437e90190b8a3f323d6cb1915c22d5c17c92a08ebf04340b982948d5b2f5c04f86cd225611ac113914f098a3c9437e86fb0b8a17ac2f8924f0d5a05743d691c9211e1d7c15847ad95c23cbc57887ad16ad1ab6009801503661ab25ebc09f0d9a44ac8a784c50dfa1bec80c85c50bd617c49278fcc88d7027c69d8b53194a2f5c17c82a3248a1f348a78c4b25c611aa13ec2d704fa084a7a5c3cf21453b3e7a58f591ed23e4476780e3006a013c079875d0e7201fc1b0836b1db63e32927c4b11eb9446e2c28588a0ab12ac8c35053841a0a2a7e6d2c31f993f869cc85009f9b37545ec8c4d1bb61eb618187ac9eb7048c1eb91649e2f030c48d4dd985b644226ebc58f2459218e8e48b0915f60a7458c485d98964dc45a947c9895611123cac187031a4034777803f1eb51d468328795211e04743e58ef90ea2063485847958306062c80d875121611d7e35c823f823a1e420b1c163003613c411f47518a2e3f3236bc01f0036033a2a5c2a31a79135e0618bf284eb1484280424d828e4032117c2b1211d08b6321823e83f308ac17f827482bf0b7c14e9255223621e20a4c1050f91) (ReplayFast.packedGroup 6 0x110e2218651030e064c77446519dba06348024443a0863c3c0c2907a878b2a045558a4705ee414a146c28d20ae417c0ca8ee4851b0a3477b818b1ddd0a360c681892111093e40b8d3481f3115c1c440998e061c142f282e90e82026495e80f90c3e18a4405824f0c0a087c0e481d123e64bfc24882e9098a12ac22286650ca20d241a8834f0a023fd40a182f304ba0a6c14689850566414c3e688c912524cbc4f2428d893e12744df424f85d24af425585e5098a093c1fd849107423edc05b424f85d24af42558aec83670b7416f890281f3179407c80990e821c140d9824f08360f141468491088539ce24f92e68de749d453646ad815a0ba489585ab039a4992221c4ab05d24af4222866507a50a3617492bd015a181426286cd0956125c146842904ba04f4791926f023d0f163a0809901f206cc12785e50e0a0f1221ac49f093a367a1e2c2e9257a12ac83b828d09223edc1e2428d85a20b2c26286cd1e423fd2127c4c50bca447c17492bd0e0a0fec24883a1049e02dc26285e5049e1b3425582e9257a111433291d508860d24317811f069e0d4c0ef8fbf0229093e25582e9257a011480f918705960b447fa41b385d2026426285e501f2447c25592bd0e821c0c382811d036618743118259049e10d40f182cd051a1bfa21ac019086a3dbc2e7c289042d10d68a68791086a2c72127c6cd07c63c820d9c2e9023a046426285e5223e12ac95e843107f64b7424883a1241a1114332865104b201148ea8349016e18bc1a88fdb0f22234c44980c31d9d03e626286cd013212ac17492bd0e821c142f2824f03663c8424b80f90852106437986050b9e0c3435646f38852468400c86f283670ba495e86cd095606cc30285cf061a4184356d12b20c5173e7c9916a849f0ba404c92bd0172027425587410e061c1414d811d0d5a49c473983fd0c3a188c127904704b2173c15987910fa2449c5104e7385d24af4255870515db179407c46ad81721c0c38285e501f20ff420c862322ca4d2c0218f6f25c210d42e7ccc509720bfc0979105104e1344235c49f093a348221ac79114422d7459d927f15c506ce2488399266e111207cc4c507e64bb490440998bca131404c80f90c520fec2438625223e1d0417487030e0a049c23581c903a202c421a81b304ba4994165835b1fe910d69068dd705d2131408c811d1ce63f3c7fa82f30b9e12e43ae87b7086a414c57645cf9bae173c3568a8a9feb1bfc08092ee9f9f0e3c7c6c51f0699173e21a85ce9ce70e84366835b225e1bc42d5446ba41a13141fd83a1073e375c05b8221002e010c1868f6f043a0b443ca829b25b611ac3ae87b7056612e417c87d320a61fd4576c4d1080e244e2068d5888d71f6425c84cf1052442c356846a8fb30acc3e987f50b9f12e426745ab85d244ac94f82d682533e440948fcf21523bd482e9099005601ea21ac83304531f5493b40f981f21c0c26285e50132447c6eb87410e0a08a48aa87d90b560ff420d87b709720be427784d110661f5421a85cf1ec921763fa84d08b570ba40d985e522aa131488f8dd707f6121c1d0875d024e02c42d5862f0416047c033802502162bb442e881712252bb66eb82f9097203ec033812d209e441488187cd1fe91f6604c85e5045203e438184c5223e1d04382811d22aa375c3df875d0fb2205c3db834f10ba244e0618c108fb31d7414d8dd704ef0be425c82b30f9a1f4c88287f5025e134413b80c3080e0f0c8ea879115d91d763b384c7869e0eae2d48ab484ef035420380c31de23b4421c8c268453179404c874125ba03e438184c50bca026488f8dd70e820ba438283ab04520ff413b84b905f213447b2883305ba0b7c3ea91c88453447c17483fb090e0e840938229016d0eae38184c50bca447c6eb829b023a0eac1fe8f1704ed0eae26285e5223e1c0c38283fb090e0e8409380b7008a009c13b8dd705661f343e787d3220a442c3fa8bd708d6131c94384d500a6030c06a80bb080e10347788ed112261f6207cc0990bca470c8aa81b50e06131488f87410e0a1b942fd824101f247341fe861d0c46134c4138dd70755173e16f8f8d15e910d67c28f8d0186288a1d5d0871f9e39cc85490a7214a15d428285270b9e2154426875d0efa166c0028f9520260f0c84983ab086a12e43f251cd8bca4554262911f1bae0ba41fd87bf090e049c2d5862f23aa424c84c90a91f2241748e690a7075a07c460645ab85d216ac0ef90f8a39b421c8548f9120ba07c433582df15ea0a8460440f98bca17ec37287bf023a3f3c77a802b01f1470e2f280990e824b748e183fd01321d0426988330faa1c0c26285e5223e375c382827705f219ac41282df23933e3457251c3898a179404c911f0e820ba4381870507f6121c1d08127016e08a496e80270dca17ec12087bf01f1465616586fe8453407c8cd85190a2618ba07cc1191f22417407c81f12151026604c8229221b16c420c858884531c0c6eb80b90e821c14114910d10ba44861a787b6a21b1c0c6eb80b90e821c1425c82f909de04bc88287cd062e0b7c7c68a23080e2cf2881c2f320a70b7c98592e684530264114821f0e821c0c6eb80b91cd53e4e02f8059023d08a604c874104520c347c9504f85d21b3489586ff0f2a0b4411a8157004939ae735919c8453026411482f30e06375c05c874105d2)))) (q (q (ReplayFast.packedGroup 6 0x26438582eb0962049c2c083ec8253017c04c81290c3e1894314871722ba1c2c12b825905d6090409391671f4a027411083450f6e267c3ae915526ea11bc06f835900de46b40c9818520e10d16221850d0ca201bc0168f0884af0d441a7864f0cc2094412c82eb05523e94110937509b2273417984431fea126c46e41298252026436e870a8253017c04c812904ae106431183fd0e1619841a282590552483457587910f6e440c13bc49d09362cca12bc1290fae18ba094c05f0132106c1a8834f0c5e0dfc12c900904ae120c24683d704ee04fc4e6812884ef1c2c9ba87630252093c3ae87630536046413b84c9093a126c7f990a1089635ea094cef520ba404c0c2812884af095c20d862f00be02641fd84870e1639ac09351bb86da420a8d6d1ad164a118c59351ad88ce11945a051579662119c5a551178c960d647b6c501035a3db284dc4b71ec9426642e888c9f2348ac2684ec39d86209a7c7c4b71f8905be6eb86511f1e426c84e8ef320b63d441ba8505009a0c040b74a15a132429477a8f9106e6035450a4f5b85d2048c7ad806ca2072d7c57190ab896e0bec16e8f64a15301b40934f2fa10e3bd482e87852155008e3e1802320453b9625b82fb1ec92bae10b90a91dea424c8528f9120ba0db40f8818d15d51ee679784d28a1b110c110865103da01bc871906f21ca3c243dc850d222d3b6600f8015016d39ae88f862307f60e7c1d085370b1202da4efc13d23851f0e8ba870a80bf0fe402f4751855e0fb438546ad85f63d420ffc65d03fd0f9624f849d1679017e02f865d07c90fde04c81fe87cb02640ff805e878b0ba495e41ff8cc61c2a0eec36d21a1017e1f5805f055e1c1c0ff83f707ca087c0ee8f930f85077617392711bae0abc32d80b903a2049c2448063019e047c07d81dd02560f1476c91031dc90f961fb81ff05ce017c93882af0cb60d143a883e504ba3e4c16582d105a61ab40f0475183fe04f402f82e724e20fdc157865b04821aec31785a123761d447268e6a8ea30abc08f43e58162012202fc1ff07ee026438585af00be0e6420c84ad1f0e0f7433080450695017e0ff83e5043e026438582e70962049c0e4916b00be047c1f6c2a9061e455a1f2c1ff05ce026438584b1024e02c4049809d07ee16bc4ef8661017246b408f825d1f2604f49bc87510c5e0fb41f2900701d2418a3a8c6230ade0d747938750a35b07fc17380990e1616bc1d9806326f11d463a887b70ece11bc8d651c38282078a8b0c49d0936345a108c49d0936309a0ffc3f70422187c31481ff1eb30ba4512c4af22cd07fe51283f70e0e08443128dd7055e02e408f80fb02560ba41108651040e07fc101874104a601b48b0421187d628947ac8210a08f0b7c98f4f5985d212bc0938093055e3e4c8a48bffa51a1c9a108ca250e0e0fdc6eb91c30e0e3efc30b82af04822ffc06682e91f7e0abc120864b0cb61abc2e086d11cd63844108823309b139ae7ac828d0ca12ffe05c806306be047c7268111208e39ac5ff8f58a387289435d862ea37715143258500a2d32ab41ff8a9e97ff0f145ff4f27885a3c9a82fc2f71049289604c83f7144a417c38551278a8a167a82fc419224d28961fb8a2507fa02e404c870b05d612c4093809d20be1edc8b491ada2aa036a8b4d04f09dd45563aa91ad0fa203ec159829b023d417e269882d0eaa209c88280db209e2c1c82f504f893a126c5504a2587ee02e404c904f22aa45a43128221040e07fc10182eb0d9612c409382d7013a094c3a08651144a1edc08f80fb235a036c2d48a18a35b30743a74a2589a6458c41386e3144945a68aa9169209d468629b856ea2d30bac258812700da3ce49a582cb05a2085496c86dd0a7218ba8aad04f22aa088410381ff22af0bac36592f0a2ab413c1fb87d70dba18ba3ebc537233d1d463a890988ca319443eb8a14a29b147c1a2512785d612b42d691668ea340143a8840d1aad40168028a9aa19b127c24d8d2ca0f719f469a4fd585f6414a4efc2e71fa927364e6846313bd41a66e884631b79417e3d68a8e8b13005c8ba451b896e48ba1fbc51b069e018c1fb82e90c4a187c20d82af071e047c82185890196087c946902c8b130ba411087c30b124afa821c01520850fde28d861f069e0d441fb83f30132413c811802322ea4dd42c181ad0441413e04c870a9f0f12b41eb4f5b846a3d6a278c4f123753d6e169823726b1146e1a7835107ee0fcc20d809905d2018c7ad862f209e0e3c28d8f87069a0f54093504f85d2005436e870b055e0e3c08f9043808e02f408a4f5b8ace185c8ea9023002a0ba438590230962008c093917524f23d6a811c70b200e12c486650078e1645748b4412b89721cd4095500587fe2aa27ffc349002e14027fac44311be2bb446a4fcf89e613f42e04f27846a3c9a7dfc4ed23593ede24f849d15553ba60098011019d0f161ff840d07892ffe2648ed917fe3b9653f8edf880e341a5ffcbff20a53b6654e84071ab1267e4cf846713993b5666392751a6d3b3e28d92b895db04140e2481780ba00fc0444811a2ae04b20e2c4b9038a04b2405c6cd046620423e1c7c305ce08823a0c741102e202c0c381931da9205e3a0819503163b52405ced9031a3ffa3a0c7411016060c0c78ed4901741a40c28efa8e83408c80381891dbd194620683ff142d) (q (ReplayFast.packedGroup 6 0x3ac482d85250a462d6c2a98e410bf6455c8158eae96b71c541d1857f036a210441f884d222a1a045ad859b8aea17f42cd4b5b96b63a9c8158e7096b7479c8934851a23a39942ba85fd270239022a6ce6706c21b4424a848f091204f4281854d0a0a3b4c7f8911d1d2a0b3c16980f70ba2096432e82911d0a3acc2a4c26516190a9673391a906c237ec6fa857f01ee1c542e882a50a9a14142a48dfd0b6219745ad42a5827a399c6fa85231da637bc24784890da212547f88e0101ee09041b08047235237ec7948df7215221448a38fb31be6062c13282a4a153416c29e8dff0e2a0e8c2bf81b50a4646a46fd82d50592479c1e981e71bfa42a48f84e679cce0da41b68361102e37e2733d1a906c2399c40b8dfaa35304f428b8e9ca30b013c7465167805e3ec2769c6d10d9e3b4a797c49f1e5d455e36886cb1cf247d473846a58c0239ea2a1c6cf0d9a150c35251558d9e1b3490c51039bee3ca61b78df8990f321c6884e9d8da21b3c99a478d808607448b246358c423ca22ebc6d1092a123c2448ff11d390c8e8f091ce8007398c0018eaf00a20dd441d4029a0b6148c3688495091e122409e8ff10a7a00a476385fd000500a682d853d064600a47608e650a0a014431a8375220500a629183230bfa180488e8ea7226e175c3c68e0f234600a47578375227145461da83348e1318a4384512787d6387a88ece5f1cba479c73151179cca184c7344f298da21b2c794508b8a7a416c84551039d2a3ac429e905aa1531b4436585fb0bfa37f4794c1d31e5142661f48dfe9d1b0db48d44e6786d63ab2720c5050bfa154a131c67d1d1a399c1318e4086cb426474a83651d4542661b4836f1d25422e1f48e92a0e314f473d505b8da21b3c09e85230a014166202858f0b11410e8218acf0b2e2a9a821c5930b222aaa811c52b0aad403e358917a8e7b14ac39e50098b963d420aac411018605527afc2f91ebd1c8e17285910b11055625c849f2435015e1cc9184806b038c01a80f10eb61c8c88a878100ae05523c4c25921151d163a28788a0074cb40c481831dc53fd60c190649fe707442bf4fbf8946414a18cc2fb09760c648234fab896e42647e24f49897213447a492489f4b3e9454c83ff154d3e9620684071aa93e4625b8f909ee7102c2088a909eb720f47acc69524193d3616d859124a53cbe25b82df1e1f1344433c86710513c0e11b886524793bce16f85911ee62092778c6070e5e20b2767c46509a505ee380817a9d871ae43e94bff861a1be2143c5a3050d2bae182851a942b0aac992499f85fe4b123e1c0cb256917be2f793728ea300b4037472785c2400a308c2df1f55182e170900e8b13127c8a84581896e3b0c267421b904a086a2b2c13f224d13ee78183651e1d0fd617286d887db127424d89a887cf217c58343b39de6061482d41c99de241640c4908282d7030c0b5416f89720c1c9174129903a28aa074c0c32239017e247849507f5008e02f811f0252188c314802305ce18744ef8611083602641208e4d01d2197432d9117107a3cba074c3e307ce1c2c8ae90070cc612c48c080e92045017e094862900460b9c30e89df0c46184420d805f01320abc385866307660fb487981ad04b21d8c8ba835902de2baa094c02305ce017c04c81290c26087c38b8127039207443a8811f051a019c932428d85ce04f40ffc14304b904a6094802300be02640ff811f051a0b9c30589df0bb6178491387c2851b0b9c38b862f00ce049c0ef92fc83ff008c1738099055e1c2c2d789df0c5e17842ed917482df08fc8d641298046026429b862505ce185c4ef860d0a263db427d91750d761c2a011c023013207fa011c12900be02642b285810b8a182c30885e90bc2184c0118707023e0fd47ac8589021e04448ac828d142a05bc8ab45898bc2019c1af43f5823e0ba41c7834f06a60fd41f89043133e12bc7ad83dc8047160404c85db0bc2184430582e90e1612c42c481270cc2193c0118f59016e008492f4023869e0fd41f880228b031594094805f01321c9c5ff84190c5218747678707023e3d340888fa5023e160416991809f4b130432582e91bae45341fe848506b2196c12b825d027a14049b987bf051a2bac8ab84b924a2457a7a6c11f048220f47268f2f851a46b47974ecf82522ffc20c80991d9d3ce640884d09d9f0ba48ae870b023e12c409380191db23b3c8c081149d9f0ba479c4bff8e4e04a402f80991d9e1c5c174811f024e019c36e870b0c96196c7a69149015e2ffa7a6cfbf1e9a0d7a769c5450a013b3e02f87170e4e04a41748f59023e049c76c80671da6192c32d8f4d1d9d3b4e38b82e9024e3d6404c870b0cc2193c7698f4d8982495c92d83a1002e02da769c0670e2e0ba40938ed91d9f3ce408a475d893a126c6c047278aca017c20d871706a60d3c1c7835102520264174811f024e410c1a2875d133e0cec3934e6b987a118c6234b339a5a118c69b49cd9712463c5d0499f8cb60d323aec38f0e2e0ba40938345069e0d4c08f904306a21c2c330834d0e4f095c39345658252017c04c85650c1a188c38b82e90d761c2c08f812700ce39ac2608f4c8acb183402f86230a6e1c5c30b81290aca095c2c0c2e92151095e0a182568a1b111433283f7808a0d221bfd25706bd0d161ea8ece84af0b4411b8ed282530abc1fb81290bd2) (ReplayFast.packedGroup 6 0x3b4c1be8e5b0ba2063432e8b2c807f1b2c3668708805339640c58e6c8007074401980f704b2000c6f8803320b615140018553000600cc82d8523008e1b4424a848f091204f47f8853d0d4a39b472c8051107639f2001c03f0066148c3688495091e122409e902b1bfa3a248d48ed31fe23ae40018195005100fe01f807b1be207460198381102d01ee8d4807a81af101c6cc407b80660ff42a683c31fe60a9401f80f70a4604f476983811bde01ec6f48dfb1be619741d8818b167500fe2c283fd0066416c01f80d706a20a9206bc3fd0066416c8d4853d0c5d00fe01980f70482416c03d80d70bfe074429e803e83a314cc29a85391d8e3a2c3c28e6481af00cc03d80d70a4604f48d486d1092a123c2448ed31fe23ca475e40d780d616141fe803320b6151c30183510066011c24a84890e2a0a9459583dd0f12462a03dc0330a46175201fc6030bfe3aea019c03307fa035c3b180690e7a46a473b813d01ae3b4c281920d00f646a401f806b00660ff442880470c0639bc1d69167228621040e8918b050639f4294855081af035c737803300f6011c01f91a901ae39dc3019167228621045ad40d780f646a401f8033008e074c74b802f0a160eb419a87dd0ff6035c36586cd082a17ec3868ebe81af46a401f803307fa214406a80d71c3a1e3470641d380f600fc01983fd10a2011c36886cd0c0614140e98e5d031a46c41da883f03da445413a83b11c12137c3c684ed1c2e1a0474d85f90c263a8213ad1a9007e01ac01983fd10a2011c0e841d3806601ec301803f008e459c8a188412362074c0ca8e011cb5074e023803f00f600cc3019167228621048d883ad07fa214459c88750a4e445a03dc6d10d9e04f40e9827503a639e40e9803300f6398c3b185c507fa18d203dc1d30066141c74c83af1c1e46a475c803f005e0ff44288047031a01ec70f878d1cf1074e283803307fa21448eb81d30b360ebc703459b80660ff442885d68a0f00fc03591a900660ff41c791a9007e00cc1fe8851008e1254591850703a63ae40c68e630ec61514034886b04060dfa283d1a9007e04f473b8e79031a14747698e58807f46a401f859b0a0e203c09e86cf0da209d613a8ec0901f00cc1fe88510da21b3c09e851d03a641c428047b58a7a1402283c03307fa21442838e990baf074c73745078a4e00cc30080470a0e1544420914310e6175c40d8e048baf125424784890926449a2cdc03f00660ff44288eb903a639da01fc6d10d9e04f401f859b0bae09d475d473d90d618d6101805e8baf04f42eb85211da5175e02385d71cca045c08e8e3f105e3a2a2ebc6d10d9e04f413a459b807e1b44367813d1bfe09d629e827483a30e3c591403f8066011c01f8dfb1bea149c6f8859b1bd20744439459b806617141fe88510f1a017a01fc521007d07468a18634807f175c01f80330bfe17142c283fd10a2011c36886cf027a14040b0859b03a239bc31783ad06a235522cdc03f02c206d42828033008e1cf470483b10f1e1ed42cd473d807e05840da85270a0a00cc02383ad0b36213431ac841101d175e01f80330bfe15d40238e970a160eb473b852102c2137c0da913f1c191556360856a826f18a47d94033826e00cc8d48e5f0d961b3475f83858c521c3209bd1a91cee00ce019813721163a6a09bc0331cbe04dc1c29098826f380409b43b5831a014439e41378066397c1f48e8b032a1b2c36681370bf61c3476441379d62011c36886cf027a14842808e350a4a221a019ce5f006614142a380470bfa149c1c28e01026e39bc6f88e6d231600bc71285552286211c8d186351ce904de72f8e01070a149c01985fd026e38948a180330a0a011c09e8e29032a155441f8847222a468c1da85211da6175c6fb8e5c876b011c01791eb1cf614841da4e7b808e00bc31ac81b227204f429086349c533a04742881b1c51389629385fd0aea1414023884110aa15548d881951c4a396a09bc0330a0a011c09b8df5006614140239143223a37a429084de9c4b47e43b14e018d9e1b2c8544b5ba362396231aced31c4900ce8d48e0107d200cc31a8ec10a4e2d6c74c8eaf08be38ca5adc635070a37f436886cf027a0634731854504e9155e2a28e19091e124c230883c80670b541678033202a39640c68b5b070b0e1440b40339cde00cc28380471cf6149c2ab4033808e21048a18e7923ae381c01991eb074644dc30e8e7ea2af0b541679015a2b61d8a72fd1a91d4a3a4c36886cf0d9604f42908ed30a0238b429290151cbe3a0c0c5845f1d4544fe89f911ca2a3047474751378da21b2c9cd41d38da21b2c28e81d30b81449e75791d71c15447601991509c0b38cc8eb8e04a153148480ac259202a19ba1dac495091e122424986351d5e137c1da4fb38d961b343864f299cc219cc16782d31d0e0a440c4826516151d4e36886cd040a1d4a5adcb5b1bf9399e08d8e029c033ae431a8e769bef062489b43b5876a382a5adc6351be1214624a848907b2475c1eb42a58a9a1c52023c361008e205c1524553a35239da2a6c495091240ac7f983dc808f011c8d48e671d2e123c09e84890da212542918ff11d7a3b4c73080f7048209643c28e86808f399c1b0837306ea15342a98195031a3a5409e80470a463b4c7d98e5a8aa704f474a857f0a46416c38a81b51da6149429e83a310a2))) (q (ReplayFast.packedGroup 6 0xdd46f9426589463f52131c00708be00d40c580030d962cbc16982c904ba2bdc1678493091215041488b010d9a2cc41808b291626127c14e854c805314dc00380290c2618a430f803505aa1254167848904c60d94020921f043a156c11080b507b9098e003845f006a062c08b915d0d5e098a0c5c00303160994724418b800606440c58e448053045c22f80350052001c16782d3051e1a9c2a482628d4f117c01a82cf05a60a3c0018029059209747368e751cb2389c71c886308ca14ac42c463596be463c58645498d5e4552131c6cd16620b3c169828f1602123c249846104c62c9a2a0c6af0b8614f68bc84448a6f3ecc00342658322061c72d4153a43e022a01ac03508be001c00186cf05921b2c169825d026f1aec8e840838a72499a01ace770006394422f8e87000e1b4416a86cf059e1b3416980351bf6063c09b8e6100a215242a08ebd0522099404188d516221e1c3be81530a0214f475d85371d4a18a479485cb15d20fac10e41538d962c3c0018e51005a140c28f851902a63a5c75c83670b223a943148b0a8a831b3c16786cd05a639342a0828f0d5e1a9a2a4c45f006a04dc73080031d0e39446fd818f059e0b4c70f8ebd1c9a38f414787468a6f0dc47564137827e37ec7698ead026e0dac29b41379d0e3ab409b85378a3e3a5a09bc0031ca2063c3f08e30806b000c728845f1d0e001c09b81171c6238f412380350a533cb40b640359cc2060c01a445f800e1af48ae42a7800606340c98e4485134a243e74281823a37ea0f8d10306e60dd4751416d8c6a1d8a08dc6bd0cd1001e15380031cae123c2498289000e046c75f81871cd220f4140846082371f5c15340558a3e3b4a003ceb705123b2c24782cf05a6124c02a8ea10236390c230844b107a39a414c826f19960da41b58ebf000e380a08dc0551d420a9c08d836b1ccd046e1448ecb00aa046c75f85370da21b3c28988d90a01046e750852908be38da02ac28900aa151429b8ebf03e2046c1ba81171c05046e14480550a8a14dc0f88e6902da046c70141f19d963afc7348e43089609bc3c58e3680ab0a2476580031cae123c24985491d7e142402a91b9107e44540f88e4308c2469c41e8e6883e30a242a48055054e046c701816d1c3239a20b6c0031cae3b2c75f8509237200b442391a323d1046e08d82a680ab0a2476585491d7e14a4153848f09260dd41b78e031d5601741f491b707d60d7c7648ec51c4211847208281107e39a488a81f100aa05b22a4c2a70d7e4752144c2a705123afc2a0919e85130a9c144811d1c050a261538eb71c9a390c0018e57005a0dd40c9804f00fe468c4238509204639a40348288854f000c72b8e8f1c4a380c0c782a70e763afc284854922aa393475b8e4306ea013c8fd8f5b1cd1152639d8ecb0d860a9c712920d1d1e000c72b8e03031e1524734473b8a263a7439d8ecb1c4a380c74780031cae04fc7348785048e38da39dc2a70d6238a2153ce251c0638d475f8e2d027e3b4c0018e571d1e063c12f851f1d420db441e8447059e1b2c36682d30222390c14980f70d2a1cec75b8d771aea451c40982a708da397624f8fd49c6b38b409f85131da538b616782d3052239341474e298d9e1b349b14e2580ba0b24244903b024d387e16782d30ce60a447d443c7824e1114022851f078e0d2270ec4111ec9385e0a381c09c1f147484f4e0d85f20712704c2a91ea9381e2258f9a9c0b0b6c7cd4135826a143c01c8fdc90030b6c7de47f190021fc23dcc4110f713806383885288e70bec25b849f08e537c620884d296b71044182c30520112c8e7cc93b1216d285625b838a910f127c1fa48738ae206140c9907e90e306540c88ee290a321c442881831dd521ae39486da90770b5441d43b3876601ba428d057030e4222426cef109a520ee00181e2905f0c1c2c0481ba1be3c1a40bd283025d203e16f8fec88e70b7c7cd4159853a0b6c0ac927488a711cc2294809893e1fee16f8f5e8fbb127c16f866a8f1f3e942028f728aa30ab42a8478d899a1e263f9882c8edb051c04545bd861a16f239ec3c106291c5604c92d68e131c0c3b646a58b5a43ea340c5af1fd5180e2d68fea8bc70bbc40445d7a4961b622eac7cf248907ee18482ad044e07ea2dec5e70431166e2d785e28aa70bc4093455184660c2c95b45318e1e027a0b8c53102e1153616f8f9c8a8f0b8c89292548a670c142c0452388221342285c87724a9141e41484dfa216495220ac2a305650f2e2038f64876b0c2c50a43b188c619aa1c5c40709a10df60448740868b130c24b433789720bfc79c42a58b8a0dfa13ac13902760b020aac30302a9074e3f983b683a313b427a85bc81ef013c01691b481eb0d14093407b85ca164424f86da808f0f2c30e841e807f2d546ea854f1ad100ce01c8336800700cc001803f008e10c403d4047807e000c02391a91d49011e01f80030066416c023853d1d51011e001803f1ce2000c01f8e2d006603dc120804720563a9c3c780f5108101ee1e1854d1ce100fe019837d03a6074403d803301ee148c2bf804705aa0b242e891df07a619740f38b2d007e4da20e8c1d100f600cc07b82410a461b4424a848f091204f48d48ed31fe237ec73087851d7901ee01980f704b2074c03d91a91d0d074e019838b102d01ee01980f704b2148c023813d1be6) (q (ReplayFast.packedGroup 6 0x154c3f082f3016e1b2c09f813d07660c2418685cb047e238446b88d111ca235447684b905ba38748c7849b11be481c46e45cb8fc20ecc186830909f213cc2b685cb11aa23b48c7834f11bd172e27c84f30ad604fc09e8b250d7623621d9c0170042154c3f080b709fa13e4279813f027a4e646fa84c50bf20c3c6fe823f0ad615b415684171bd6082c1d99201108a1f5c208887b1236172c4fd4dfd9bfa23826fac017004202dc3f0813f027a37d404f8dfd047e082c3e54dfd91ae23444698dfb897237e616e873a9beb0e6404e84fd09f237d489892089beb13e409f813d07fa105c1c1823f11c2333c4694df38936134249bc93d080e24da1f0c4b907c120d641a8933054224c26f5c143027a48426f4c8e111ae234446d88ed05ba127484d46398c723e2a4d6c2db267d257e4af829d128124b617d82f7125908fe11f8850929f253c4e1918f1359160e09f81410b0535d605c911299fb243c452897f24c6264267dc2db0c01248e49188c3136f101c20889b69247230c4918ccf8a76332e061928297270ab49604b3188c60712409c2ad10252cbe1568290964f1f3488291010b752c96360811d0f952c4616f92950db12c2e3ea90468b772c1c2dd90349603127c2674af7896e1baa574c001240d256e186895a95b33b0c412495b827e05048de48ef85ca416246cc13f027a406c7fa908e8b130b942c8840b0b1121ee80b8fd1048e423243ac41d255d17fe37585ff09a11ad635a829090d74034777818520ad21664b288ef24fe253a423c29d0565211645e80c3123d210603b8570906b0a7c151894c90270444905481189864e4a2cdc21f0b351f8636582f122551f5e061890a8f7b1f34238887a8f6b1c3c8a2478b8d423dba3c3c0c307cd160e184821c83f30a740fc448d8b3a1e1c37e8483091a451416385828f0f0b0c1669145090e160a004d2a500111e0e34e836484270c240d4821905da0b5c11c823b042602b405880248f03179c37f477da08628bc51b858f14751d4e9428127096216e23a3c6c509461eba23fc3b908fe10f239dc2f9240a03a2143c1b1050d1ce625881268aa712c42a9449599e6330c17c849519fa1afe24f9052892b29dc6798cc3092a2e4c9428cdb0c020b6c634865719f514a62da81d903be3c0c12e44958d9629dc66182f919e60b7441287d30fea180466d8495240e14a46778ccf0d4f1194337c40d09a5180624e84071ebd156624e82f90a9b165c29b43a5874a1f922a4c4b502d9151634e86970a0114ee25c80e88a6f0b7c986452b85e212c489945298732105c19c92350b461b2c32f895b0a52122c3e4452980ae109c3c1449599ca142424a8b928a130e6417884b10b6e02d494590f307bd125624d82dd0cd6118c233849519dd13d625b849b0e52495224ac34f199d123e3468647066a0d9222fc463084613341fdc1cb087d084e0d482132252383c0f043dd835202b4065902e87b349445839035092202e47ef43d781f630721e9c789076d0d9626186f6866b17c49904301813e22da043c08723a50a3e27a82ab046613dc276926c84c70bbc3238653228a169428040338a7645142bd8f5c800f143c0039073006507c62bd87b483ab0b7c935416d8936133a07bc33d01660f6203fc0230e1d015616986cb0592000c12e866e80a312e440884cc808f01147c6402d8a5601440c7802d00fe14248df404189861a3437b4039808201741c0835f20ce481c1a440358a1220d47ca4029893e12dc4354001800201540144007805a4792000c047005204fc01a845f000e000c0008e4f1d0a3a5476980390e7221040b68e4d1c7603dc0f8416d8006393c74281910a1246e475940398006393c01c8e8503221b2c8a1877d03aa47bc28c8eaf1f62164c2cb8e751d4618a46b84001808e00a401a845f000e000c0b68e4b1c8e000c724883d088e04fc769850304c637b40ca802f051e15644208845108e450c40991a3066a11b47468001009a101c8d58e12851f000c2fd87531caa17f428c8e5282db00a409f8ed3008e00d422f80070d961b341478263060205b42fd875306ca3a6c30083851d250d960c8850306ca47bc3c0877d234621043de91b90a4e37fc76391851c9a38fa1b2c519092a1224365836507d60f5c1e98ec10c023a9a1e9c59120650d9624a848f0d961b341c283fa82db04fc76982630602064428186cb0ab221048a1877d1f2a05b46b88e2b00720cd48f783a30b2e06d42df8e3282db18a4309816c8603140c7408df30072064c18083650c3e18a43098e891d063a2c1d685271ed50d9601c83010a061b2c6b887531d16149c43a8f6b108214643be8e890b2e47ba180c5fb0ea63a2c2fe85191d110a3e22f8e6d005220f42a28047027e00d422f86d1091e0b3c36586cd092606449068763165e2cc459692511e3207dc43b8af724aa2c920f8c1f11bf1011e0038035008e00a20f8c2631ce9011e0f88047027e3b4c147851f06c90a3e8ab82638d961b341c2852880ab04fc02a41f1827e0dd41b680551d29011e09f8df906d201546fa4029806a117c003800305aa0b24169818b0052098c0f8828f07ba37b46fc83691bea147c02383d304ba37ac6fe8de903d20c021eec00305aa1254164848f09120b4c249837506da393c74a851f008e0f4c12e8e2f1d5e07a47058301848e06ec56c428f9d0a) (ReplayFast.packedGroup 6 0xa060c18185030e0a047434b0f91a2235c47088eb0ab221ec46d4b038ace000257ec6551f9e18aa57cc35903ee1b441c442198bd20d6457c8afd042e48341848b0304312bf62f48b0f0d2a2bf2587c5e9251e2bf657e8388960706c40fb4afd859e0b5496c4389884a12ac1c44af98bd24a8c1679207069e13cc00b834920a92bd607180530e252bce11c904883d701a40f54035832200d2577d20710791a26344823b05252ba6213805695cb130c21291e320a92b7e10f9128942f013c8d291b8864700bc191410784ce041a3dec2f9104a1ef477949fb898627ea46dc27705f212e446d8b3f142e2c0c56f8b3d0cc62be416d8ae5220a440426a8f8f0ce64a3c7038b3495cb0be456f8b3d0cc62be416d860e95bf236c17c82df15be2cd43078b3f04ee441488084d51f1e112c3354adf942e2c0c34a928e942f236c59f82770cba195457c8b3d05b624de95892e691b7236c17c84b90caa2cf416f8a1716722864581893725660a7432e8af894334a042ec85df03ed285e32a8b3d05be09dc17c84b91c3a285a49bc0fb020a204459a427782c2126c13b8a1890eb0b6c49b453f861214fa253c4a710e90156367805481ef12bc07b49fb82224e324dbc5271c8107ae00181ea891b1c0c2464781861a1e0241dc513201d17d616685f485930b2441d49ad800637b24afc0031ca125260018e488377000c72b41b7837606da15fc2fd1f0509f6184827c85770aec15f493d85fa4b3249bc2f5224524c6174806c8a7f4a8c29f49238982496a48fc2f71ff5242e92f8f6c91170c2c9c742b5856a222a1aec4f906b923a6172929c91cf02949b7452f855614ba46ac2ad235d0ea618583a88beb0b5498d427791aa28840b0c3e5093a09dc2fa827702c20f944738655169d239e13b83e50d96481a13bc16109362d0413b8b4691bb02e4349c4c1012109de1f282f104ee380424d83e504ee2c5c17c8b450d261c0446e8b4b24c62bbc2848adf044e20943e688d9a20a440490685ba8d270f9413b82f1019e0d64273416187ca12740b082770beb195459d416187ca033c24d816105e223645a58307231e2c145a382ad11ba471c42984e7168a1a4c9318aef0bea0c240ba8227216523765a583070e0e2d149318aef0a122b7c2fd8b4b162e1c3c1139001055a09ac3e648d987ca126c23888d90e022d1a46cd1c715be2c5c16e873b229e2bba3a8c70310a5058646a83e5019e11c40b085ad0cc64a1487d865f0e06193458e8ae315fa2d7c17c82dd0b361cec4128b0d15e61f342ee85ef220a44047c084d5025e49240ba80fb01724d9a0b0d28511aa0f9424c82270a56197c2a98161013a1d441fe84c9081a104459583391e361b7485647518ea22c748008ae28ea31f343e887d3220a1d543fa84d311ce23a458e846509aa2cb406d80df020603fc05d8f57082e1d4246ac65507cb127c23883e511d6288c46a8b5111b22d84183918f161e4a1458f8ae505ba1cec18b8af50f9a1f4c184910522021fd426a812f1f1e40d407d80b90ce6112c2e28b5d073206bc7f284d3055a05cc0ba83fd0866047c1bf8239010d236624f88d516a2288c1f28471163e4a1417c8ae505ba1cec18b8af50f9a4414097927501722c3c2628091252d235624f849b16920f9443dc34f15d121160d492308e7b1cf42674839828604fc597428d85de0a323f0c6cb273d1f2e18682d68c272c9c8cb45f9845605222aac4f909e615522cdc2f9220e49d21f6c67303f10ece14e822b275d0a362d789de84530bbc2cd40cf819e1f82104c4b71071033e17985f9019e0bbc27e84f9027e04f41d986130b360c241148061127a25ec4fd8957013e0b6c14e84bf231e442415989d901721f342609105220249442dd849104121b9a114c5f9019e04f4177859b076626dc114896d132212e44a6897f093a49348c783371e923d44413897501f619cc2e29105025e02e437a4229819e0ecc09e82ef0b3626dc2fc84b907da13443e5883304520a321f6c0cf076617e427e84f909e613fc24e83ed129e41541a78ffe8f9712e426888330faa209c7b282b305b6252492189308c27033c1d982f30bf20bbc0a0813d061e1f2c2d781e9013a184c422891b121e245467d890a908b211443d896d080e333a43dc4b9199e1cec16d8936908b24f44bd89ad13f51f2e2fc84fd09f213cc27f8cfd0f96246c4fd9263262d1f2e06783b30f96154a3ebc0c309dd1f2e4db809d0c26333c48a891f121612e424e875385b63872309c2a9051917e606782ef0d9605040a182d70766184c87d85af0bf2195c32a855306020fb44db830d27320bcc09f809d274e1f2c85183e91646242c25c82db1ec917e60a0814305ae0c3427e84f30bf21d4a3e5cccf121d184e06782ef07660504365814305ae0c3438187010aa617e604e892313e5172e4af82b287670bbc0a0813d0b6e02d40f4438d827e04f43e5811d11b1033e00b80210aa602dc1cc8123024213e4279801d09fe0ecc42985ad0e0e106478d80cf0bf21f6c2b7838d10ea172a2fcc553002e008405b83b3019e048442981230bf2183409f813d047e37f22fcc4fd09f213cc27f8fe10bf1033e00b80210aa602dc09088530fc2048c00e86130bf2081c06745f98b5a106478d88530e0e0e6427c84f3003a13fc1bf887520ce172e9ce802300c10ece11380170042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225404e832f828e1c9a090c2b1024a0c04385895b0b62230c9cc812101a10c060c3812507190b6624e821985b63b920c3c187019e224a0c3c8eb11ae238417c83e50432234477988e509720b7c092813f062e1f348829101025e02e4449873b11a6061c10b4219824a14dc2c282ed13bd081e312861b21f506ee783881b21da0db47864185a00641ac81481851dfd06e683e904b030a3c420d9c4a50a6d061e2e285e5206a23b2099c8730ae2402c0c69050824b0df40dd81250bd204cc4c88187073210640d980b9040e2c1c3a687770ce6223418089750d36261441c894c8367160c92b894d231e25d20c3c37d0376087c09988f311ae22940d9821909fa13cc09f8017027a00842e080b712da165c0528f2b1e863ccc31281871e7d04ce092837d037617a417c82d903660b7c10f8219062e1f34882813303720c044f484bd24ea04bc4b480b90b050c060dd841907320df42f48301040e495a099c2df05f20c5c3e6813f002e050401080b7065e1b8c184813310b10cbe483927f138504ce880910505f20b7c36285fb03da13cc09f801702662c1c79b9249206a09b405f80bb04de03f429686770f8a15e42e988550e5649fc4dd8891129e017c38c883713520d34050832f1e610c0625784f909e6005c27f8143069e000426c920702420d2c7b341b9837610641cc81b3208e1f34880910505f60b641be85e9043e04fc0a084bf0dc604b49248309040e495c180918f037223da180c95712a6112c23941b9a08e1f34880924905f612fc882812d160e1f4c3fa87d10f260b7c3628eed231e09b413789d911be1f1424f84d105aa06e406a819685b306ec1be85e9024a06cc10f813f0282233444a90470f9a1f3c885881d11560e6420c86e30612081c44f9257231e22ca092c1bb06fa453c30f814309f21b3427984ff061a13640d9821f09fa0494090921705b225ec47d88b724fe26ca16cc1bb06fa050c27c86cd09e613fc18684d9024a453c30f8121242e18a410f813d05b22294479855712da101c03742d983760df40a184f90d9a13cc27f830d09b204948a7861f0242485c38281b3043e0b643e7910b060223fa16cc37d028613e436684f309fe0c3426c82d924d50c0640e89ba83670df40dd821f043213e427980170282007427f8143027a008446488eb120606cc366830d13ee13648a7861f0c5216ac0928121128a051c037840d080e268c94589be83670864505821913ee0df40dd821913160bec10f8903104a1f3409f81410dc60df40dd821913160bec10f8903104a1f3488084b70dd617140d988c90612081c4b28601231e26fc99c89e483770df410c84f909e604fc00b801d027a0c0436a88c9140223ac4968a0b0e1a06ec487830912ca0e244d180890ada21020ddc13f0375243e46489151316240c0d98411097244247af8601200202e424d89bf0f9a1f4c4e8910522021fd426a84d3121e282c43d924908962792487c13f02820c348f646d593e62294487830113e6127c20884b9044e1344414910b0daa163c942896c921f27cc4bf41bb8376243c7344afd89721c8a4f9c30112bf0be435f430186020864386892d8d9a0df41868915044d243e0c1818515f921ae0618dd886fb0df411245b18d9a0c2c895437d844221ac46b890f114a16c436684fd09f213cc27f8fe101860df40b4894d06162456176912a86fb229409f8f890c523df44bd840706fa25b2435c5b10d9a088410c82ed22560bcc185892905be0c5c3e6910510d6227c93a88b321de230a435c219044216c417686cd22560c2c49486cd05da44ac17982df062e1f34882837d10d614ec300891490d7246c4f9856110d524a6464892911d6259406182a116a612e44fb45b1844208642d88991141624b41be89c31137129482945b1843208842d8898b06fa25b4252837d12da243c45280c1220a209c50a897a8b630864110889b0b6227dc1be89bf093a2854413910512bd16c6110837d1faa127c965437d816a16c41be489b8432232444d8f850f9e442c73988b695fb45447014af98bca46424d6c4b90e750a9e8809105097e0a9c096495f91920304494472388221c8a45ec49f0fbe4952435d0ef13b1172e24f8099098a172c3e7910b274223fc2cb89bb267a4e6488f4557802e050400e8021061a235c2d5814712650e268c7834f13c90df60a0813d05da07a216ac49f0a6d0b3e88291011e6e0a9e7bf92488433033c44988b70972229417c82190cae227415182db06221f4c3fa82a7019e089c45e9285249a22aa153c2f1002e0084383868110a60a0605b85528433033c461418b827e04f4435405f86b2130410c818b0122017c2b385630c3617bc0fb84ff1ffe415202fc4c1054e086414091b30bd2062c02f8091043e0d642558f2123020e7c0fb86bd15f90a9e35982818bd208640c582810982024410f835921c20a9c34382cf0cb217d432a865d0156087417982d507fa106c31085ef226a07dc00b837d1bd10b563158fcf12450b3e35782a785020d3c32e86c306b61c1c31486490cb202ac491801701121d04587428186b2130409f828123fe386436186490c52196449142819eb246ca02fc5e9059e0b5402f8255043a106c31486270d2a155c361418b8432087c1018af907121b2c5818b0f0502257c153818b023a26b2140c2811cc2064c0c5811d1bdd) (ReplayFast.packedGroup 6 0x272425089b4840b126c24e89aa8407114443e84b5112a0f24942887d096a232c4c6890505ba17744b382030d9a131441a80570852081241ac6cd131a1314574873b12563dbc94b869f0236215a102c98d0166081439d892a840b13142fb81ff223e4a5a101c4b50bba259c9428905131a0b7417c84af141a1cec18b8a0712561f343e982ad061209ac3fa82a70866134c101820502e608e41fe81af066220d244bc6c510810f2643e84b5112e274c46585dd12ce126c25a88730ce60f243638a0d0d1e281a439c49b096a21cc3638a0d099e209c882853b1ede24aa439c49b10e5225e25a8895863e0c84362849f0f5e20a4580487d917227e425e887d0a1f143c4e4487d897a27e42238321250a25f447e82df05f21cec4128061123a1f3449f9105100e0564096812f089e256407d80b90ce63dbc42885e9051a20f47f247e989461fa2287c6c5063a0c8418f84a30a1d114622888b912fa21f44fe84bb13ea1954301850911fa0b748c7873b2002256448e81fb0f99224e113826a90fb22e41788751013e1c044fa445188a2229c43e89710caa261a43ec49b10fa264c4c388930c062602449c4b50822132c41c882690fb126c25a82f1063a0c843a8898108220a142654451896a114443e8893096a0c7419088951395224e18e83210d4a1c1c44a89ce90fb114425a92850caa21f417d88c5120227fc16e88250e761f343e989250fea0a34337855490fb1144178865510d9114625a82f1095e0c8443e8655024e027446284110f72134c14d8827105a201c3aa84511c2a037a43ec87d05f212d418e8321112622bc44ac49b050a05b2449c4b506420c7c20887b909a6209c41988070faa0e1c228831701f6099c15c82db0fca126c4e7895113aa154449d487d85f612d443e8411118a195428488af112e224624d82dd1f3521f617d887d0a120bec36384b509a620cc3ea882511ea222e24d884090fb4a1432a8ad9120121ce25a884090db28243a889fe90cb0c74190831f1d3e080242ccf8512392146386809e808f011c2a9484186420c7c100478d813a1e341dc483986420c7c36384bb0fc90f2619083c88fe30ee43f8843c87370e6c0104835803a0d0c222481b8c4a203622592488fd30c74190887d24a90f2621383c88ef313e47d14737897e1f9236ac321063e129484086228c230c8418f86108d830b7c252831d063e10242c78f711fd91ad611982a919a118e63ea90008c4b0c8418f84810ef204b2311c2df232d186e79b812d05f2264a236c2f90d8a0c8418f87af08da22243b893ab1f8911b616f86c506420c7c3d7846d0c25185e22583188c2312942c786108c270be427484e311121dc43e79249025a47f48cb45ff8d8a0c8418f8b0b09011776190810508a220343bc92748a1f1cdc3f443238a1e0dac1914177898a05da2e5d10b1ce507360e680b68b83018456445b9a1963c540c4907e8b6306a4162823903c62b7c021801c8b3f244c6ca4583999603a22bec3990cbe14ac25486cb092e2ba41a58287085200840ff81af06b915e60d4821f219d15c62d7870321f515ae1ac84ab069e0004790839f03ed109e18f83210f5d0a3619c87c9051a109c1a8811a8aaf159c20e838e8aab440488285e908320e645838f37249202e407d86730122495c1398fe5206d151624e8a148a6f16bc01190fa8a5f3be40c490648a530b2c89645018fa61fd43e6910105f612dc24f85ff05a906ce2c781b288db11b440a886c89ff14642be8020802f005c50c44fd802e14a2004c0170011021e00b808683e3005c0f84335802e0cd227cc0170a8900ce00b803284c7005c131448f802e123a109c01704250a3e00b828e89e7005c78144e7802e242a0bdc01702f507de00b81f68753005c9ca438d802e222a1c4c01726450df600b9396869b005c273434b802e2192180c0171e8909e600b90dc847f005c491420b802e0ea20ffc01720c5062e00b852e830f005c9524143802e09e20a0c017248d04fe00b8fda827b005c2ee4137802e49a2092c0172319048600b91768237005c2cf40cf802e45d205ac0171f01009600b8f5c8043005c280401d804a005e092813f030e04f400e8851002e046c06780b505860084092813f030e04f400e88510602050c15188350d6a250208dc2e90169033e105818a816b0c04092813f030e04f400e88510d76230c0678125027a050409f8187003a214418084f909e615ac30b81e30c1a02d48ae912b0e16256c18588350236246c9cc863882370c2c09284f9027e061c09e801d10a213cc2b5895b019e0c0430680210b9624a205ac13d003a07fa010c125027e061c09e801d10a20c040a1802105860bb417488f31266051c80688350d6a2612010c01d002e050c010902d024a04fc0c3813d003a214418088a5019e13fc09b4021914a033c092813f030e04f400e8851060213f4279814113be078430b80b50b7100760a0811b0042007400b82af060245742d5813d024a13e409091c121fe13cc2b7855505520a6c09f84ff047e199c0678703114a2254466830f05ba184a11fc13d024a050487f801700420f1414680b6824304940c3813f027a08fa08dc121060213cc27f811a8243048406788a4851b129c248826082430a6c18082b30f9e1ec43cf8187027a04fc092811d0f22155431186c10242033c1468553113a)) (q (ReplayFast.packedGroup 6 0x259c1909275020a1dcc396935708a90f4e202849d063a0c7c1e9924d0b2620a448287ef05da4c041dc43f7876e041c07a865507ed0f4e18e831f093a10141e9924c87ef12dc37286c7063a15ac4f38465134a080c24e84c913820ce414684170e1a43621dbc107140e03d408385ff076e1b2c25b8553118a02741fb87e88bff0edc50384b70dca1b1c18e89e108ca26842a988c5013a080c1fb84c9137a0a3419c841703ae43621dbc3b7140e154c04e89e1118a12e423289a10bfe0fdc4de45ff8aa60274178826110da122c2088ccf0afa24921fbc31d063e127420383b90f1213421dbc34f20aa147c5038a090aa61b041fb4107820e127c36280f506420c7c1db84b90fca209c3bc84d1114e10343c684110bfd1de625c86c5093e0c7c190861b8fca1f340ea43b7893e1b14190831f09721f943e6861b03aa0eda30dc4b90d8a127c18f83210fca1f3430d81d5114d186e25c86c5093e109c3b8831f06421f943e6853b03aa264c48890e1130d184e4f08463139d17fe4b5828d1301041e07a8107096e127c362820386420c7c3d78889060e206a083c107040625da228c8b508c622ba1dbc97708c625c2083c4b7093e1b1407a8321063e111c3098107040625c423383070c4a25ac4c387e50f5e0edc07d88270ee23c9c157811f09a214ec58380870f1a244405c81ae840712dc24f85fe820f12dc24f86c5001a002c190831f115e229c183862508a20b7c10187af10de222490981071f1d184e21284c1096e1b9424f86c506420c7c18387af11121dc4374867308c203ec30d43b7896e127c3628321063e1f9443b92550bfe24d2101c321063e1ebc30941d38fca457a07ac20301ea0edc0e987788f1b229c203896e83a711cc0e947798ef203d41db820303a71b1c4bb81d3093a126c4b7887b12e11de61db80f50d8e080c17d878d0ef222d44e381d3093a26bc94288f905ba0c5c3e987f509a637c420689dd051a26623bcc6c70ef21f9c0e9849d10f627023f3c7790caa1f9a3bcc6c70ef2074a3f3c6cb0d8e074c24e87e90ef322bc1e4928511ea0b743bc478d896e1b1c445477985f60c5c3e987f509a610341a78996876f03d410183b713b51d1e38381250d224aaa1dbc8b900c224fc1db897d0546238a36ac50f127d0ede36384bf12fa0edc4fc862305be1b543e69111136a44142e28b0701724ce437288511171167625586cb1e420e7c1ac80b4876f1e344be89c908a20edc4fc4451897e0c8418f86230e8e1f3a1dbc31d08a20edc85d4451917212fc363831d06420c7c2a9809d0b3a161436e809f0d4a26d41e484508b3b43ec35e89f4876f0bc41a790f281eb03d41db89f48a1f018445c43b781ea0edc2878a071412261c3f389cf0fe627fc38190fb0b3a169c3bc47f385f212e424d88410572387446247e9a40e26f23f3c9870fce27fc26186630c9a197c4a1833504b6258414e87b911891f9e38190fb0b3a02d4384c5df0f051b063658ae50aa5143e10180f513c10ede28789f483971bec37f85e50e2103d610180f503960edc4c6850f12f90ede1db89e713f212e42b589d30936210415c866a876f0edc28788b8876f0edc28789b513b6018449f86cd0fd2481c4e443b7876e143c4ed43b78d82143c87789ee8397080c07a81cb1419074e190831f097208020e5c50f13f903d607a81d30e021c1c0e589c513d6281436583b7240e27521dbc9fd05f212e424d88410572387446741d381ea0c7419090fb0caa074c4fe89c513aa126c2d6843b140a060441489fd1be2233a0e9c65501ea0c7419081d3076e276c4e389af093610ec8e388050c7223e21dbc70921f5074e87d8519091e25da0e5c701132503d61db80f50e0227f45028405039619544ea41cb893a0c74190843b0396134a07ac3b707460bc425890fb0caa161407a83c903a61c244ed84b910c9074e1d183c9063a0c8418f89fd13aa281421d840503a6200a384c519091d0ede1d1831d06420c7c7f58655024a1c1c2c283c90fce10ec40187f3076e1c244ed85dd13f91f9e4e385dd13a91c261ff8709245227aa384c5dd06aa269a2eec5df0081143e25c88948407080c28785dd11721c241e4878d8caa27d2384c9b50f1a441425e85610e1224723c6c4b1063a0c7c3f6889d07720efc204858513de43ec38389f48e130c844038839089e4d844fe45dd8406143c190831f096a1774384896f05f21f9c43984cf0f1a209c4dc87e505723872439c2f9040a198c49c82db09a620cc3ea8315054605823f3c41113721e34102865513791e3625a8321099e209c4038839070e271433987031f451c2610185dd096a143c203849d063a0c7c38445dd896a143c18e831f115a12742ee87098f1a154a2eec49d080a22fc25a88410bba1b1c4508709119d143e43988350a1e12d444b450f90e620d445c89b512fa27d43f3889d097a12ac28747e78d8227bc362831d06420c7c25e85dd0fce143c4ac87f3002e0ee443e89fc913b0274052812705da23f243ec40313360ff436089ef05be1b14190831f097627d42b393410fca247443b86db0b0a165c47e821f0fb521ce46589c113f2127425a8407063a0c8418f887d099a209c41488070fde0e1c1dc8673014a24141768127095621cc4e9487d93f2127425a8407063a0c7c3c64835893e12944da44518fca1fb41df43c9840a) (q (ReplayFast.packedGroup 6 0x3cdc07d829502e610cc11c8280886f209c2a24427904e15141e4d10d1b190efe623934f1b950e7e09f85b0849711f43e292d304950c6e17d831b1f750c7617b8f64814f029c1cf83c9063a0e7c05384b1157e0ece9148262873f0ecc1cf43b99f4617943429229027e139c2b1862a873f2aec560831d073e2af454282df20b24a14551439f87720e7c05343b9814e0ee41df43e9827e2b7a1e9c3fd22350ee654283030d7d0c7618e8ac1014e0ee41e4c701157d0ee605383b9077f453c52543b9863a2b0487d8585150a28cc1db891e863b0c741d9c4b915750c7655d8a33150a0be4053849f1de62af418e839f8e0a2afa18ec31d1496453c053431d950a0be4519849f1de62af418e855915450c7617c80a71f0a1f34072d10524662be2053cac3097e0c7452580a701ca2af481f888d0fea4a141d940e5814e03945608681157d0396053831d14962a14925910d26062a8a053cac3063a292c519819f150a0b7418386c7104a1f343e28321220a3cdc0728b07018e031425f91010dd61ba42968637207e2af41cf8ac1157e002c4588feb0c061a0c2c28aa310d2029c48f439f904a1f3c885888715750c8618386c7220a440413687c4820306a418487ff1eee04041648175027d0c7655d8ac3063a2a141908ac1073e12fc1838a6105b60c5c3e987f507722af49268aa3250a2a141908ac1073e0ee41138a33060e298454282db062e12fc3e691010f9e1e7c3d887d10f264414375832115820e7c1dc8abd0b76059c50d82a3028e06642fe860a87731c1c55f43b39546493455d439f897e0c1c53082db062e1f4c3fa8abb05e20b6c1cf8abd249a2a8c55f8655069a2abc0b6846706a22a521cfd0fb0b5a2a8c24e8ee507fe2a541a88125157d0c865428e5d15750c7655d8ac3063a2b0432b8abe863f1404823431d893e0c1c8298a8484070b7c41841f1869e11ba0e9c6910d0e00820e5c3992521041e2ec848c81eb0e7c411405f8e22027a006c4c50395002e08389f5020e017c4e4800d13b625f418f8321001627e425186c5097a186a006c10700be272400589f9094600344fe83b910ee495436a400d801a041c02f89c9001627e4382897d01ea24fc92a88830faa48ec42c40f5820e143a006c107001a27f4877809f11710036083805f1392002c4fc84a3077221dc973897c8017041c0e9860300be272407a84e9001a002c27188b9013e1c044fe897d060e0184284893f11fa20943e687cf220a44041dc87b11e6e492421b844b076619fa0e9c10700be26d41e481d313b6080c4fe870121f60c743238653220a07c48c4927512b1080e083805f01ea074c4ed84bd0792080a0e9c05f0792041c190831f077e1c1c38089fd0d8e12fc18387c7084e22343b89035249217143398b070172074c37a43bf80be0f2408389b5063a0ee400f89fc87730c8418f86c70e6d0c7687d8585063a0c7c3f683bf076f02742a9405f820e25f432a89f90956017c25984bd097e0edc4ed89fd11fa10941a786cd05da0f1c24b405f820e22e44be865513f21b1425580f5063a0c8418f805f136a20d4308889d0fca1ebc4f787ed0ee20ee40748403123a4a6423689fc80bf041c45c8061127e25f417c865513f207543e69105025a04bc07480fb017224741e9895902b2276c870805f10a10f4e083928511fa24fc4be831d055a047c4718d670546051c4a4901d240e01743bd808a876f0be423884bd097e3bcc4ed89ef21de27f219cc4172559080e3638202840b0ce42ab41d381f61892083c0f5020e0edc0e9845107a612dc36383e90c26081424d846309fe104420389dd0c0626ba102c9c7096e1b1c3bc820504051de630986031396271c4b882fb231e4d3c4a889170a120ab447a872d904a224c3e643e981ea041c1db83d30e5a0f2425886cb09820fa2396c0f5020e0edc0e9845107a612dc363834f0e5a13fc2088407081a2654301899c8e5b12dc363898705f6189421380fb11121dc44149249206a2c1c5eb86730b8a02e4377c3fd0bff44bc92b4451876e03d422888af08ce0d3c45441d3876e03d40e989d508ce118c4d3834f13d5074e07a8107076e074c1e944ff89a2109c41444c985e243ca247c10f0741115604283a083a7131400f861303a60fde36584b107d30e6424b842d07c70d6c1d0c553050302bc059801c83a7007c30984b1098a261c25c86cb040a011c1408491069e116c1d581d308de1bdc38193ad09dd074e18e8321063e17941f4878f1d22074a019c6ef00650a0600f8613069e007c30982810d96131425884970742154c023831d07ee3dbc23083f1021e0f8c37b801d0e0602c43c7822321210fde00f861305021b2c26284b1092e154c1cf82f10d3a009438186cb0962125c1d0841f008e184c18e878f06b60074058822721210a06023801f0c26131417884b10d960c74216810b092e11842a9839f069e0d641f183f1004a13e41d5846f21ae3b6438185b521aa0e0c86985fd13fd007e26284b10d961c040bd90fb2452098c323865309fe123c24b842f003e005414043d393a6119c23189a5069e279a1dbc10701ea0edc1fb8655141a1b341e989c108aa481c4f34455931a11541e989c111964a1448282dd097219744a3873b02b224ac94b896688ab0f4c4e090ef051a279c23289a487a712e425583d3140643bc00b870513ce) (ReplayFast.packedGroup 6 0xf3c06f450181f6154c04e80df00d61af408f43cf813a25cc0d4858503b20eec813884f005e0c2465f867701fa129a104c3b301ca029c10487430446208c10484110e7219c4280870f21f6428c1e785528a0312e4208850f0a02195424d82dd0e7630d23a1c0a701ca0a5c3a187db18851d0e05380e5052e0ecc39c92850ce11ce6104849d0a1e1d0a338cd8f269e30a2287c4b90b62387426882db104e441429d865717e10ece07280a707661044287817b1b910ece3fb85f71ede131405383b30ce2039425882f10d960be425c8831073215f424b87eb00361ce404e86ab0172205a355c6ab23ed20c605380e5229e1c042ab45cf844e173a3fbc3b30ce203943a787f690472f3c6fd8c428fef039405384b90fee206e16e873b18891fde5b687db876e333a3d1c4ef1ebe030c16e8b6c8e9f195400f43b381ca12c41d9868b061a0bc436581a905ae19c40538f6f0bee057439c821d013a0be405c80db172a1d3a345c7010ca6098c32383010d162ffa1d9c67101ca12c405383b3250a362c24e874389de030c62243b387660392338c0e5014e19c469a46ab882e4902338c4b90e021954692849b09a2209c882853b0c87453c60845bd8162154a2d2c4b107671c041d94565866a4822280c501093619545e0455797a20b7440d4505885209821dfc2dd0822127405285930a0a493423d83bd0fee1f543d183be8a0b0b7441488330f3e1f541dfc1c3057a2092104cd331a72104460885570412126c2c28d2503ae43ea0e1c0a50b26070a1c5cd8919f6327a163c5b50b4a008214bd2850a1d09be6e6874319dd073e6328eed1945057614586430d55053e2c9860681cb073c6e2838b17a6029c69b815d01ca374c1df8dcf1b8a0bec41287cd220a2c1c05c84b722021bac3e987f50a8a363420c80910176135402980fb03da1f3c7e2852d0fa21e4c3cf85fb05ba278c0cc814f19e1066618482ad054e1a2422885651f69053e77680fd0cee0c8413781a30ba6215438c86870142053c0e0850503322d42072c1cf07162f4c07280a682bb073c1c58bd31a6e0b746e280a71b96104414b8dd30e1a12dc17d90ab0636209424c8c470f9a441426a80fb1b9e073c69b838b17a60bec41287d10eaa05740e7838b17a634dc17d88250f9a049c16182c7044e409a0aec1cf07162f4c053809d01be01ac08f82af044e2d44338815d19410a5e5e98dc51a6e37ec62382dd0972400488486010f9a02e46c6910509aa17dc7b7914f098a03ec8fb8711082e1adc14b811e879320943e691050a750e2e3ed81cf1b8a029c69b83c90352087c1c58dd30b7a15143058d8c8b7b12e44138833220a440481387d509aa3f1418482b304ce33c21c5c1cf1b8a1f6c69b83c909720be410f81a90b7a02e40979105104e12e410f80a7108a0e2c6c643c9839e029c6e287db188e0f24410c53b220a209c25c838b893a0e2a3edd2850fb5201624d8f5e8fb7073c0538d8d1b8a12746e584111a6e180425c84ef05b649340618ca1104e20cc62387d505660a6c3ed8cf106124a5c11984331ba51f6e1508b5088e3147c87c41cf814e11c40e7880505f2018464e87db10a2371c25f877b208e361c3e687cf0fa24414880910b0f263cdc58386e90dd6495407d80b90ce617146d2860b051a2f346b1883d1fca33b4776826f169a051c83647dba6224a646e141eb85f20c5c3e69101220a06a410f82ed0c16079c0f18d8f016216ec0f587da903718046c54471839e201462080a705ee0b7c39d847120a5206620c83b88b630bec2d8480592be073a401d18310411fae36683991ede131437684968fd31e5c39044a78daa1c820e7c1cf1a69095e1868714839f34c40e780a70fd21fac30584b91742127c94c8d3909d217a41cc840d1a160ff4172825718ee03dc2538877220a2c1c79b80b901f606bc1988353003a03ac16582d104721fce90686e284af2e8417284b9093e0abc174865b0c961b6409e8877110244143fa84d1081a342c94c8d391e6e03ec1a8811f0236095c42447eb8fd234c40538d3309721c8c9428ba08fd334c40e780a71a32101c3f484b90fd62e843f6c49f09a244f440e47eb9a62029c68c84b9080e127c0d4821f09a2209c8829101253234e481381a50b751fa66988d191a66163c25c924d0fcf20a48858fac839f029c6088d310a761dc488581cf110e2e82236c49f0db1073e236910d0fcd01ce0ca8072838f071c0e782d68fcf029c6988c111a32127c3e3c4070e6b12e439a853a88db11b4053478d88224dda236c46d1a611dee17c889a81cf1b3c073442f803610ba341c5910d05002e0058af4826b002c09a477980163d5a38dc00b0e35003e005800e8e4b002c392471380161c4a39bc00b0fd51c8600588188e33002c41b44eb801613aa36ac00b0e411a1e00587188d070b7c061922c8cff128c40f4637833e23a2312d283160d186e32086d7085d184e198842903fd184617b8f4c8c17087c42245b185ee3122253c6db24aa16142538d248aaf34e46088b5b1a65143e20884071b11142617190588a032f545b68305179d13fe17c905289d3127c26884e39052442c1fa40e585f212e416e88250c021f340728d8c89670ff41dcc705077111b660881551a65109e16f89ac877f12e469b8c471ba61cec29d83bf05ba44142138bd288a344049248673220a)))) (q (q (ReplayFast.packedGroup 6 0x30c05c87390b62084c6074739a25e2fa4109c35b069e1b9c10f80010b76084c90645b18b1a0c1c0e280fb0a3619cc89785810b8a467406180b9096e133c41382ed09ea13041ac86c906b61b9c92886810856306409f83dd047a2b7a2c6d28522c110de942843718ea119c1a78c70886f10dc18382ed098216341ee85b11a2e101c50a8f51104e17148829251160e1244215842d01720d6c1ac86e7003a04fc0588ade8b6313042338739104e20a4882910124a2442c58390350922495405c85c50b621a0437347398a8a1c761a78d068b1b303c233834f181510de25b80e9086e1a042c640eb803a10b407582cb0fe51af636483dd047a154a2abc49b0aad08e611c87e08ce3127c24e8da28c87192c1ac863f8cb6139a31ec4b901864d0439d84ef05b6101c649443789724d3c0748d1d220a10da2d8cd2d08ce0d3c689458d8ee2441488588270a8a15e66908d1724aa31ca2afc1a9043e07822abc49d1b090f2620f83c88a230ffc7b1450f843e06a4261830d0bce1e0412d869d25b114062f386de89d7042c00e448d86ae1e3a1e7caa9080a2b321e5c1ab05ad0f26233851087670a74508433384ce0cda188c1872079091629d80c306650536130848b0af900be01780e5048a05343018dc285b30bbc14bc5af0af109160a68d31014e018464e802f01ca091416c8dc3029a361c0538bcd014a00bc0728feb0b0a0a5a16cc2f905b61e7c3e7831105462d3214bce17169909163408dc284130e6431e827883d7179c2468653052d050e3298142839f12742338325099a069e3c483ba829b029c072802f029a069c0e781eb041216b425684191e36147c90b85ef0c0602742f4841905f62f4441287cd0fa244143aa8b0709aa02e407d82450aaa10348a08b4e848b0cc41a8835300420a0431f80ea84130bc43a886031ba107ae053814d039e069c01780e50c0607ac25b881b17a107ae17887510b6231241e48bd4839f4a140d3c14d005e08240f580e5014e069c0e786550aad069e0d38407081a35441a881250aad069e85581a70cae2f420f5c02f029a082407280a7048a039405386810ce21b9416c85af0bde17a410f83fd080e10340f5862f1aa20b6c2af80cf19150b6617785af15be027410f84b71dca134416d8827105a20cc3aa87d501be0acc035829b1dda14dc1358c64848b12dc122849d039e30a4331873b05b6322a122c681048a101c6c542458d0212dc2688827220a03046224209829a00bc10480e5048a029a14bc14317fd091612293191b1e2f54136c4b905f2127416e83ca848b0914203826c848b0914136cbb51bf630a2122c49d0f45082607285710d0237420e7c49b093a35ea0d3cbb505b22df20a6c02f01ca05343018d34829b03940538d19080e05345d080a5034e34e42a288290fde34d432a81251fd634942c283bb064a0d4468541a78e060f84321414d8d0234d2051c245251100be0178d31014e018464e82db1b82275c07281cf0a62371c17d83170f9a44148808209160e40d405d80bf0b8e028c5e686551b4a05340fd8cec829b0b6c17d83170f9a440492491051e6e1f3c3d8826d029a21d2051c02f1a62029c0308c9d05b637040e78dc705f60c5c3e691010412492433990350b8e17248828f3701f62c1c05f80bb03da1f4439787cf0fde14c44eb80e5036a4a141ee8d870f1a0a5c676832101fa19dc0d3871d0daa13ac051884f0b160eea14bc309055a1d7c280423d81620072104cdc7014e37049a78c40839f039401780a7013e1c046e1402f805e372401780a70766373469982fb039e2f3c41287d30fea15146c482090f9a441425b80e5025e02e409680fb22021bac2e282870caa369c24d816d2156119c1fe8d6506620d441a98553050203ac11e826f8ca60082017c0a7039e082407284b107661044017826f0e1e43ec14b8dd117a242ac24d8da90afa154c24583d508890a5e07283b304de029c10481cf0aae00ba137c0a701ca0ecc10481cf005e104417c84b90caa0a5c137849b17820b7441291090f9a1f4405c910522021d54096903501f617142a9809d01be01ac08f82ad0717089c96e429797aa36ac16e880484df42ac77282db0cae2df2017cd3922e62e8469a802f1a3225cc20886551a4a126c268882710524414880879f0f620c1c7a4812d025e40d402980bb0b8e195c63b8553013a09bc1368cbf06120ab4228426da20240d4296867701fa09b427580ef0e4909be2c6814d038109b61709101206a14b488286771dda09b407e82490297052c0a684a6805f104424e80a50b2649344138829105a44143cf87ef0eaa1cbc0e083bb01be1824427836d005e064c1838f49142e04b20e7c2090766039436580a7250a073c6e68d890a8a209c8809249052e1ffc32b826e852f0e2c69941cf84124a14053829707660f3c28781cf0ce312746c541cf814e03941d98209250a0f3c14b850f0e1e43ec25c82f109a2073c41987d50aa60acc058829b09f9143e0728657039e126c24e86551af5073e05382f90972039470e84d105b6209c4198ca3220a1f541ee8f49025a0acc33980fb0536073c3af83090a03154c14980b1047200721e7c3b3041212e494280a7052e34e468c8307093a49347a88f49104e20a441685c70b9244143f787550e5e04b40978053017634d40538d1901ca140487d8553013a) (q (ReplayFast.packedGroup 6 0xffc10c406985da13d434a81111026121403486c90b6913d627a883910820b7c25b92b1108a13441ff8a9324aa296a422c2fb104e443c41944f585be0bec25b923f0e7a211453984f514ad1e3625b85bb069e03ac9428fb7151a29fc52c8a8105c60ffc78745bb869e206c07592851f6e19742dd8a8f15ae2ae454f82df08ce19aa2ddc81b0b76062c5c945bb81d64a1440d834f0cba16ec25b82af0f1a2adc5558a9d14f60c9423385112176211677688268f1b206c07592851f6e0d3c32e878d05be11cc41c8845126e29ba422c3ff1e5d20de55b8aab153a0c942338836908329cc2338a6e90732a842338a908f1b0d3c942881b0cba03ac7db8a8314fe2a04183846707fe014428d80fb0ce60abc242811f00ba1e3241bc3ff21a120d6043811e90632a0c546925514b1206e942834f0e3a206a2adc55b20a9206e1a780eb250a3edc1d584b9099e20a48858a8b1ce62b4a402c3570f191d663ac8ad28f1b0bb479385b4890b12147a3475994ce495455a4739a2f2461a38ed0550c0a156a321d24b24a918fe24f849b156d01ce03985b88b770bb48794537881a101c6ad448d89a61d6406f43c9800607a20abc40d1dbd03ae07592a70b76055c24f849d0aae198c6d1415781d64a9c7938157084a12ac30283c50a1a02b41ab801c82af03ac95385bb09723c9c1e48d23080e134441391050a76306c24682af0c96196c0c58cc905fe0cdc1ee834b025e03ec05c811f02ae18fc11f448d8b76352c1e4c0eb254e16ec25c83c9091a195c29b448d879203ac95385bb0972123429bc537080e30cc6d182df0e7514de27780c310123172246cf270aa6027405680b1003a190c2068407091a356c04385368c87333c62d43c981d64a9c2dd83c9055e192c32d8643081a101c1a78d5a8c870d2c1ee8f27097213bc26880b9104e08fc88284d501f6047c0ab863f810e107a1e4c0eb254e16ec1e48bd70a7f101c6d043c987ba03ac79392a70b760be425c8827106644143ea84d5025e03ec05c83c90e160acc14d8157023e14fc043878e8a7f047c043914d083e3f5c86c90eb087236f20abc1a90bd2087c0ab82170a7e48321e4c3dd1e4e0f242a945bb81d64a9c17685bb0932049c32184250c7d190e07592a70b761fec6eb45bb81d64a9c2dd842509560f1431fc34f0a1916ee25b80eb254e16ec321871d0c9644148808b071e6e492481a80b901f619cc2e285ff06b20d3c31f841e8e3b209c2a284d1081a1c72321c0eb0b760c1c25b92a72242133c8ce81c50a36160441380b9018603ec33985c5220a440460b8f2705da206a2ddc4b701d64a9c40286570b76190c2a284d10e724d041a78fcc8c87209c4149105221614ec7398c310c861e322ddc65b0c9612dc79381a90b76151426883fd082210341a5823f03fe055c10f834f1aa916ee0c58827220a440426a8b07249240d490680fb017219cc2e285bb225e087c373480581d64a9c41182ed104e2014093848509064942411c1f117ad206e70483dd06b6483400e85bb0162087c09384870dcd20160568f2707911fee79385530f1302b41e4c0b1034b0d6c00e40eb81d6069410992850aad069610980eb034a1e2464092851a5e12e4691840709a220a488592551a9a1a04023834f1a460f2468a4789a50a1e223f9c1d524a91e2625c80eb034a1e2464a840709a2209c4168833220a1d543ea84d501f61fcc4048cb68fe70acc14d85530faf02746d8478985b613ac340878903aa49543008d8483ab220c3ea81d48f130b6c3008da289d70be425c82db1c3a18046ce41a59a964a1425c81a5196a21ac62d41a589720be46d08cb51b7a101c16d8bd71c3a20a46f1910b05b249546f340eb842603ac0d292850eb903ae109928501d60694275878919222fdc20387d68f1312dc16d873b0b63180461744eb81d606942758c91080e28543fd8827106632cc3ea85b118d618f677682b289d706a40d280eb05f612dc16d8e5d1c3a13ac6cf8de1142a087c4138833220a440481387d509aa4924184831504ce3402275c0eb034a0b6417d84b705b638743c68d98834b15ac0d2437f821e13aa0d2c0eb034a4a1424e849b05f612dc6eb8c890d020b6c88480b9062e1f34260910124a240d41ad834f06b212442e2841f06fd069607592850c7a1e243f981a50f1a1d0c3fbc411191d06960d48681043e069464947f38ff61034203834f19051e2616d8e5d0f121a043a187a3869e1e3a3a1c4c1096e1ab4277874309a11e36260878c8f13130417d84b71c3a1e243c68d9a8f1306a410f81a51ebe1ce61a7859e834b17a42038a1509de209c05c9027034a085a31ec4c10e721e8c31e8bed17f2101c50a86810f1118f69a780c30c7a13bc3408407191d1e8e9a087fb080e2fb239cc2db1cba1e8c34087388f470bec25b8e1d0e761304616878d880e28543c4c6ad09de1d0e41385c50172494424886e68e7312dc39d86011861163616f8e1c81d703ac109d055250a181428f834f069103ae2c6821318fa084c6958213060e44848ce80c3096e133c0e280fb06b6209c27a8d49182e06a41ee85b10aa602c407545b5824e08f6056823c8b630bb40d4830901ce16c438790fb0b6a19b22d8c2290a4219b221bc5af15bd084e2b5858d086e4a142c68307038a03ec28d8673225e12dc2678827220244142c085c5233a) (ReplayFast.packedGroup 6 0x4a60948a8c909f0c2487e44938006124a422c2dd17cd210623388bc907310142038a4e906f0ffc2038a2c903f0ffc2038a9c8d5702e43f785e18b8a0ef41c886e689bb127426e45db85ba0b7c5de45378bb617820d5c53722d1026e0d5809a879f122c35540d781ae0f3a22fc4b508bd0f1e24883c68a93118c2a4448f8216123a367c6cf15d110de177843685b3195c16c41eb8e0207aa40dc01f005d177638285dc851f0c2414744fd85d613f20dbc6c5036d117e24d845e900b0be495943c7890e0f1a3fec2dd0cd51fee00f8a2e8faf041c06747cb91121dc492490351e6e2c1c33985c501f602e42ff45e18bc202d23dfc49d093635fa3d9c58f2741166634a8598894f0cac19484a68f1b30242a88bf88e970bdc3a547898faa417a3c1c58f05a91d8607d8550801f1d8400747598e02010226ec7ed103a165c23d84dc8e97165c16a474585ba21e20b2c64b0cb60082021c1650086154a3a1c03d0aa516e626085b90e95124e0d4849282c7058c06e452f8a5e423a399c19320350c1624e8304879708b41e546d18da2496238ecacf207e2b5a2b4c5130ad11c5e568840515591b5636586d521f51bd64388f148dab476416346a3817e02ec36a4049822e01241bf4645a28a12a48b6449382e608ec16b439f82ea124a11dc23b02ea0e7a2dcc6cb09523c821a2c6cd0689096e261825a89271a8c14a443989820fe412d41c9847a044e0898af2831307240c484390925062677a908703124172249ced11f9606247e341d385ae124c1168460831b074c36140738b7201cc77f818d20d5074e29081d28a3b0d6c8b541e783ce14740f044938926191416b4691869e000204dc01d047a026a2e8c49f093a30c22dac411080e30b22ccc1d3045a4ba2287c411080e2ce2281c7b3103d0da61ba83691e010fc62338d7887df1ccc41943b38a7630621a3c53b18290c162028304866b02748b142cd833607fa109c4c30e0240620f4cf9901aa3be2095d105220203d658387fd206902a6254842509821a7407a80b4813317447d781e8803f084c00f406985b60c72019c6cd03521f2a00fc01f00d204ac17680330ae2179426380a901321bd47d1878305361a5c2738ee707fa134c41987d505662a2a054c63f097202a42674033869e00ca133c2ed0b6900ce01987fb254e04ac00f83ab059902a6414910b0eb100ce095801f075602a403492850f1e099c269882922161d64038803284cf01a4095801f07561e3c269882922161d642588553015a02c40d284c3259e41241f89194815301a409580fb07de18fc91d81c505f20c0c521408d811a0ecc507408d85460a8452b401f80d21a3409584c321de007c31f834f0152080c046864b254e196c3c783350dfe08fc17980b909f1080e34686c905da044428140a9a50a107a046d285069e01a4346850f003e43bc095878f011a0d1c41b80a9217e134c87490d1104e20a4882910b106213541338a7114e60c9453740a98f1e18fc41c84b909a220a4419910b0faa20c49d086230b1e125414e8a64811b01a4877878f0d1a143c00f90e102560bb40da802701623ba409384850e2e03ec08b87bf0b8a080c85f90e920de3cf47cf8f091bee02343a280a884071e3c31f8839066e29b453d820314ed143e36482ed0232140a166c711083e1e3c875412b859a15ac03482cd0d1a0bb4364812b0a0712141ad85b489f312e490d412b869e01a4166868d0d9203ec00f90e121de4a1420f878f1bae13e405c812a89f3043c11e811709eb089406842cd84260b321b2c34f0ab50b3616683ef00d2130c2a984f509f201a416683650aa64a141f786a1069e1edc23782b10fae1d543e882b3190e119c64b829d19cd13e603482cd06ca01c42a983ef098600cc27ac461085a1e22019d2850ae212c436986e505da06d434b869d006613e416385030a260d3c20f878f21ce4394871916f0aea149c2cc43ef821e042c11e855286cb1fec166c06909860bb416684ab0c0a4a1482a855b067e049c056837f236620148bd42cd80d213d41b283ef1bae143c166877f069e1edc2378691190e3c5a166c0691e4e0b341b2469188ce36ec2138c3a87df44341b2c06924764a146eb871d0b760d9427788091ebe030c16d8bf886cb1c44034923b250a375c38e85bb05da1d0c14d83650f1a375c38e85bb0e220fbc1128f991012030c62c436589860d9434886fc8e8701a491d92851bae1c742dd87428f1b089485147439bae3c5a38ec0eb0972134441391050a76305a06bc41101ad1bd604c87151f461a4616587948b77104420385ba89eb13d42e145bb9b36109c61644f59e4e01a427a82cd8132179438a8fa30f060b3434b84e70f124d0a27ac7112476089485640eb8822101c68e406981d64a1427a8aad093a2a3c0348ad50cae1a045358ad105b616762028f5e89eb01a42ce84f500d212c494280eb05da16ec34082630d921a441ab85b48d23413c37a426389621a4435782628deb1e3c3a145bb81d6131c0759285209e13d42dd8a6705b619aa2ddc7fb00d113d607592851502127425b8069060e13d43408a89249a10147a488271ea219cc88285c5160e3cdc05c80fb0de913d60758a8a80d34a14075834f0b7601a45568a9f07fe1c745358ad71572119c25c88bc80d316ec1a7881b01d64a143c6871d1f6e01a45558a69153a))) (q (ReplayFast.packedGroup 6 0xae60ef8a3f0bb210444048bf9057219545f742b983be10444048bf90f320be43c685d90972242424d84630a92108c70e84ef1c1a209c41482b9017e02ec07f91010fde06042d292850fca2fec5f68393076e40d4924848d0b9219d425984a70d460eec2c587208f33206c3c6c1df17d2077c5b1878d17f2077c17c849f1de62fd43cc8bf109c62fbc3f481df051a28fc5f5840d10111fa65f6927f147d1e660ef8a3f03be22d4404478d83be2d8c2ec8a3f05ba077c17c84b90c022fb4301865517ea09745f745d983be2fda0d6c6dd035912ce195802b08790efe233884484ff20e444f422f882222ca0efc1df077e08bc13f895f0972176460d8307121a127c3628a431036118c2a484230a3616040e2919d1052080433a86790aee040c07f80bb03024a1445c8c0c84ff077c1df822f096609fa38ac46315d912ce24f82af10361c5432e82910f1a300c08284b3066d1e36271881a8e2b206c17c82df0972127c33584630cba1e34524427f90361fa413f865d0e0a1c54607427f90361fa4521849f055e3054208833717fa1a3c262827e8e2b1e6417987148f33118c3cc47e981f604142a88bfc89c70b7c24f83b0845f077c1df84e312be1b4c5b28c1b045e243425c8a4309d21034605834f005e17642c3c49f0972219418386c508c6108c014851b233a08042ca85870cea19e405d87e885231c14119868f06160a42271c95f09c51e3670e8c3889c7138c2ecc65d181d138e5b284b9093e290c3918c150e0a010401784e30a91133617c847482cb4b1c60440418bba01042ec8164839f0ffc0e743bf877e19740ef43bf877e206c25a801f03be195c94289271832294c61e88b11cd630c417c8423080e13340288827105203ec08280ff0206441488081810f1a04bc62e80bb0d8e49242c0843b0fca14b433a8577094d0efe0ef865d03be195c60c8b7305ba0be44588c3d09723e6c2338e6b069e308a0efc1df1016305c16f83bf16e24a142d88a50877f0efc61d8a5124fe2024617840d051a30821dfc7dd08c6119c1df8c449017077c60b8c5314a2104440441df83be316440586631876119c1dfc34f1841077e0ef88b7077e31623ccd35710850efe60b8c450f32126c1df479992420be425c85fb099e1eb40e2882900a603fc0828181180e169c3318c5b18761b1c28d8581084619e433a8201011e15dc2e988550f3222e6253843a916f22dc60c801f14a62dcc16e86010cd630c443d88b0916f12e43318c171876126c26788330faa007c45b41df9172077c62c880b805e118c1dfc6631875077e45c8c5918a600bc60b880b14a230bc24e83bf1c1a2dc40828c070aa612c417582a9017a07340ef87b4901729446f88833254e1f5445b43c18782400212ec49b1c390736154823305d6154c405825d203e02540e648b998b2314c331801f182e30ec5288b710936104416e8f5e916f40045b848b5881a0d3c5f548b3820a0cda458c49f093630f2448c49b0cd5214e17588528fef101c3fb487994262b6c58d8723163d21ce69a84651a21211620684cc8fbf118c64b47b388ce21e22dbc4ad0b6e1ed23b5c2dd25ed082625682088e372f1c2338bae8e132b4c51c887315511be65698a390e962aa234fcbe5112236ea34ccab90d3629ca27dc2df108910ce2318d8487b71f7c3d9439b8df617148bf4371893e2c421b4c35b050101e6170830300f10bf611582fd25121daa13dc27b08650d0634f869902360d02138c2e32535090e0828271133d06fe084937e836f0ab408f4079833e164436281bf048606dc03c41bfa39606fa1a0c3db1ea60d041cd419586c613ea008c015002204520c9c1950326063c0c88f1283273bf40c990c8832b409482681951dc10d8e1b1836911550d8e1b1836f06e23c1227dc4fb1e1118ae1bf912e8bbf1e6c38d45358b5a1c0c0838751016a0b0c2ef86f90a6a18aa004c703020e002438448af95f608ac584457b850e15ec2f747b585d6195c3da45f38a96329a105d1450a32082a14cc2d7041e0a622f6c5f30bda033a021c521008522b68b692148faf33340828d628907041c81e9039090600923e0c14716111c2608380b4871b1c0c38487d683b71c3c0ed41438e02050a0d6c38d035a4daa37dc30b2721152e2a58b5484ff0c2c3e0827f26661bfa345c40126a5076e0ed90fa82870c34345848320ea1bec2f6814290ff1dbc93a413ba652400209cc13902761f12439c597103a49ec43f437d8d1e0df225fc4bf0d8e21cc928410185ce04022eace1705461e7c2ea47458cfa07e231bc41b00dd054606081510c6d0a2617b829d04560a243a2454d894a1532455d0d321c60dac785423983520c2411c48a99dee42541b590a4875f420c84283af1e69188e14d86228a9b0bdc2a648a785da00ca452ca710822336a450cc2d186201ec5b4489f8b6a291a326c49f2741169e3818107019e00262768008871b193432f838c8013177c0044311820e1c0c18885a722890c76202831c913b1c142f392812275226e2418780912f49d45c4489586161c52445c2dd05b62e1a15ac2b5251121f683d8cc485231b0c14982910aba4cc243cc40b09a50aae18482e905560a3c119864b12f24dec01048758b263512439c4210fc921be16e82db144d21b616f905890d30d640fb4865880e1fb242cc5ef00411b9e05c85c50dcd) (q (ReplayFast.packedGroup 6 0x208a071c0110536090415480730f36032c223870b02323adc7888fd91ff2038c01580f10eb61d948cc84c1030a12646eb90cd0c7e452416687b901221c4a0c2c2ff09721c2c3ec84cf233a2a2c0bccf1100ee035485687e921d6106c11340cb81ca019c0658121893e126c35a411589720acc5a98ef90fa6035442e40dd820a2012065c4b5099e209c41991050faa49d40c88cc480e70044154829b00aa453c10d8073078a18d40729055008a0d3c43d855a80e712e451083e5163a01cc57182dd16a6032c7af80b9044e07a2065c4c109720acc5a987d301721fd40488bd7069e194202ac70b04ae1c42016c2b324ea2bfa008c01100aa00b42a98931046e008c87d82530242083c0c24073a0d22d3c231918f160900b6016801182f2015408f80730022154c258848f0e1e089c49887b501020b2c16881d125b100461748227002100b602a80730cc6008c42980470aa643ec49886610c9e094c09082cb05a204f49068215040e18841a881bb0ca200b4861407385d208cc036855280cf41a4231918f19cd01962bf847080ab01540bc870b00ce089c134811f05d2015403382270022043c07d81790e160f9425c88791442045416582d105a6037406585ab0a1e08342684011802240b4165823500c9019e0bc870b00aa019c0fe920d030a01cc28b834f234109a6906852e841f14e40c7c18f0dea3bfa0c7c18f1e8240a20c7c18f10e24142106cc1d104d07f608f806703fa0f1483b84ab20aa0b4c022837f012e3c820fec17900aa019c174821b0bd207f416582d1241a0874106851323350836385834f07d62cb487981ba83fb0f948169149069e1edc3288b5f1e5e42ac5f2411592623cec1f5826880cf047c02a82e9002240b411a8067022901561198fe306120ba40bc870b126241dc08f937b205a0154333879502224524427938b09e207f4107820d04d2169c3be90b48b4f1c2c3188f4f0c5905e62d3879b061a154c08f893105a208d43fd85ed044e05e41c6811480cb004408a902d1f260194901479b84ae48e20bccf9302f1169e174823300da154c94b82330b4e41dc3cd47fb8bda4d923f4c8330faa1fa491b8d108fd32e2c8008cb8843712e41f284cf10661f5458e82f904360c5a0c8c19105651e6e17489310f2a226c093419185421f7468040dd844e03720c1c0230e19020e863904b0322060c878808320f91cde34d8a78850b126c2a48423050907d62c0851b233a07d40e24575899e209c8828829060e160428d8b071e6e09d42ba852d0cea113439b8201011e1e6a3dfccc90a0232fa3ccc105081a0cda384c41108162a7219cc399067106c606580cd0e11033e0d880ce859b13041cc82cc8e53127c3948fac89b3192c26c402da0f243b4037802d1e191cce85887331df116ae8a485aa8e13154c946893087b710141ed46b59b7e463c67445e18d9a131490e45db85ee417c30b926089af34a488c8d2e88a7114c0e243f1a2161f2a1e6c3f11b7d0da61cc8419098248241ac82798236485a094c19f100601ea01bc02f04f200dc15c836902520f3424e87c70082195c32e881b09ae144433585db1462119c40545db893a153485585bb869e207a288cad70ab228f2094c4b9079a12743e386570cba007c0948a8311021fd41a7851114fd0f362dd86570972197440d8dd70bb60f3439d8aa108ce0d3c54845bb8cae11ac540873507c30d3c0ab436986d20ae413c83e1103616ec24e87c70df116ee24e87c70972198c1a783ab099e20cc256c7d520be28e21f0c369057209e41f044439b02119c6ab43e18972206c1f08663078a176c04e873b0e110f8625c83e10bb61cec55443e18972154c04e834f07c20f3424d904f1bf22eca1f0c3ab08de333a1e6c16b0ffa1fea1b4c2790572347c00f8a8b07c22e9a13cc369005d024e6de84671aed01661cc841909821b2c42985ad095a4cac7c3802303360114327827900b2024c00e40418e0a0102199c259088500de017803705720f342f083690cae19743df801f044616fc199870d216a1df42dd8734866719743df82af0d1a0d3c35a841f0f1e1254842833321411c4e24f849b1b6d178632b8d450cba34a424d84b9003e2a245d280e90b530b9496f43cd806e0ae41e6836905ee197400f86571bae012c26b877d1ebe0b542028aaa86d33c9c17484af06d2049a259c8ef15190f3615c8037003e12e432b865d219a012c5158a8d06af16240a7c34f14fd012e2088734806f0ae4017801f044600dc02585bf0e2242d43be80c31f323ba48b283c51bae1fa439a404b803e198c2a9809d26961e8c18184b9003e333c82784d1105220b43f7872f0f322a245158a810b2617840a7403785d200bc79384af2292049c057828106fe12cc43d87111fee3f4c025802f003e00dc3f48a8b0c7e135c3358357075500de071809d0606333c851863f079a13e484b80c5006e03c43ad88c10e2512ce00f866309661fa454585a91566102c1a78a928b530c0c25c801f093616a47cd82dd146e102c41c45a985d212bc0938f2705020d5c2d448398972007c7cd82dd10170d3c51647e9897203a420891050f9a350c8008bde89670ba425781270f1a12ca3cccf6505ba28e23c6c4c307ed176602280b7012e4c52259c70f1e961ed215cc1df17d2077c3c685d9147e0ae45fa868117f20b7c886860117d9) (ReplayFast.packedGroup 6 0x55e25c84cf104e44140ab83070b02146c79b8b070b8a19cc07d80b9090a047c0938f230bfd055e25c84470f7e353417f8865233a237469141218972055c27440cb804604840ea802f000a0aac065825705f206440f88b971cba2e620f8d18f020a05c40e240cb80460754090819104ae032a0eac1210322008c00282af055600440ea81fd03e22e3c233834f171507c6011812103223c9c00282af055600440ea864b05d207c48a484af205a049c16582d1015e0a041bf8f93023e016c10e865b027907c60f8821b177a2b74150837083e3209c41981f11e49086e25c820d89a20d3c41b41fd855612e4267882710661f543ec81f1172e411c5cc41f185423bb457341d5973e28ac5c48bab03e2130417f88f10972133c0e2919d0a361604413882d01f6014c07e80bb0cf619dc25f812b0fc6047c1a78577173a055c0358b9b094e0de2090c6570009008e00282ab03fa075432b802f0046048424f849b02f304ec674412185f212e43fe846300da04ec24a406d85ba3bcc70e8ab68047001432b81d5055607f4017812105f212e40c8802308c601b45e4858d1789008e17c81c5020a008a090c17902420be43fe84630d6a3bcc24a918f1b7105e617c84b9032207a48c78179004507f60ea80050cae0abc0fe820d1bae086a106cf2705d24524257902d024e089c106421b85ba083e3d18f5e83fb0754002865700220aac79382f9055e12e41748191044e07a446c882709a2083c3d141e989f628f470e8be283ab001432b90cd097207a4008802f03fa08540ea8463166634a43918a82842b2e94515822f171107f618686cd055e0ba4119828f26f613620f4c0050cae433415784b903d200bc0658227042a12e44138829220a442c93a81b104d607f210ac54909a234a42088a8283fb331c53687230929032e0178bab02de0c1c28d918f038a19cc0658b8883d307a40028f270cae0abc174822703fa083e8a484af205a049c106c2cb05a202bc140837f1fde047a0fec4b903fa2a042598a8883fb12e407584d1104e20a48829101221606c41838f370dd63e4492e8b0683d307a45cf81f188ce0d3c5cd41e9800a0aac32b82af097207a40f884cf09a61c4c208863e83e30aac41388292216089c46c81b083d312e40c884cf104e1c345d58b891dda431a0eac4b9099e209c8829275100e32f42118f6f0ce60e1a0e8c75d0ff906e66a18d490e462a2a0d8cd4700f635320c8c49f09362f220c2c49b178d05e6231918f171d05c65e5846317a905be5cf8463174103c64e68baa819703ec704407f912e2e82036ca311472118c00880a680cf0d3c54c40659a32118c68b403d869e3452008c64b0dbe196c1804005800a004417580650aa60474036803d05960b4411b92bb044e198409e8254809f01fc5e8403d8e8606c2008c0111516019c0088005019612ac1e2811d1262199401e8227174e12e402780cf90e60a346a488651a3d032e033801101074484127407f88c62f1a039c61304c1019e0088d490972127c2678829221600441fa8ba680cb08cc15488488023004417c86bf15a500f601e84f280b318fc3354011802212ac1e2804f0022001408e83c5126208cc17c802f0d7e2f9402ac13b1a010046008800500aa03940c28f2709720be40328be505ba400402c8f5e80cb3c9c25c82f910120b7c18b80598f9a441409780b903e245240d7805d003901561748463178e36ec93f880903aa19346c083fd0b0a12bc78d811d00c9004602a80e500220be425c87dd0d3d0156174800500b2126413b8127023a24c4119825300aa020a02cc2f909721f6426781c5053620cc08288490faa08cc80080238fba2e5a008c4ab009e0f12002c00500ce198c03f912100fe00441548119000a019c03986630536008c04980cf156a198c06582a9246e1f343e988d90fea089c2a280591b01033e25c849b05662d4c3e687d3017244043fa90351f1e13442e286730ddd024e1a7809281972d1c233834f1659008e00882a9000a019c039829b161a0acc3e68d0311b2089c103920d04b2008c099407f80220aa408c800500ce01cc33180cb019e0bfc58e807f1a560bfc25c849b02da467428d8581104e02e433985c5151623642ff817901c718a4113407f897234bc547849b00fe05b2067c4b915fe32f46648a6d093605b4183807fa33a01fc0bc40cb80220aa4002806700e612e4331829b05662d4c3e687d30fea134c267816d04ee032c46c8227040e483419940cb95721ee406a8db900463c42039c30d071a089c90685f71ede085434e80ce80cf004400282a9053600bc065866300ce01cc0788cbd1992126c43e816e80e701cc15987d30fea152467340cb805e0aa414d86630196118c127807319cd032e01780cb1ede19cc66282ff020a114a065c29b005e12d45a993190bee02e41c5407390be49d2002c01105520a6c3cd80cb078a12ac002807301c63314078d18f1a95038e15987cd220a49d426a8d030c2e3402039c0e5009f10941a7887b0a1900161208011019610c43cd870b00e60ba408c82a903da3adc7888fd91ff2013c002875b222a038c82a857f04a242b48b881b881c71aa407290f5020a48340b8907c819700443cd870b00e60aa414d80cb01c60d3c3db80f1030b127c08ac49b1b7503c626384c109720acc08a8b530fa6089c05c87f50122))))) (q (q (q (ReplayFast.packedGroup 6 0x15243e6910524ea12e417c84d501f60b7439d8161095e094c7bd87dd05aa0ff420686170b0a35846758c3f1e3617bc156830906761a241a8802084a712bc61e8ce91b7e0c2415682a708a21a24449817504f1019e03382f9000a058435f8a6904a600bc877900109b21f34175863e8527037453d4253843612bc80087cd220a056426a8a7b01f60ab4084868f0616047c14a829300b60b1210dc2dd098d019e0b082f909720b741d184ad00ce21ec017821b093e3bcc119838b07322a6420b833904c2072c07b8519110a122c1f2421b80ce21ec01784ad02c20be425c82dd000a29a412982ad04360a3430784f380022bbc153421b85ba400456787cd0636224c5294067895a058416e863f043600bc279838b05f218fc779802f15661f74233806689e7130431f84b9156e13641a7812b153a209c23384ce89b30b745678f5f069e1c2210dc1610c7e12b417c82dd098e3bcc1c58005043611cc55944c78c7e0ec455b44ad82c2257c56b44738a0e15220b0c4af000a1b2c021865502f611cc1cc8161095a00ba0b0c39909720be480087cd220a04bc05c87d30fea440416e873b0caa180c93a854902c20b347c784d31be219cc1fe840d1aba30e424a80f7035e0a3a0b0c2dd0972195430182f9193636e42088df11c3a11946b0841700de051c0b044b3859a37c2239c6550d9612bc239802f073212b6260826f0336168c1efc34f09920d6c14083de88e7195430184b905ba40043e687d3220a1fd493a854914e62acc55c82ad0636224c524447188c61ff2237c5e121de4a6457c87050dae1bb47d1445390f600ba137c6cb073212bc2608359092e10ac137442985f61cf21ead05507aa154a162c281058a049a1fac29f27110f96309920887c30c1c1818c1a87af2ddc03d8c7e83d707ac6d18d83002e337a0f5c1eb0caa36121e2cfb9071d04260848e22871b22243b88829059a133a1c5c2f90cd60c5c3e69105220204ac26a8f8f0982112c05343878b2e21dc169802886e317340a542338d8e1194119433388ca34548c78cb886030ab4086811e85d70f5c40842e985b61332169d10522020b364068f36855f4b1c66b42918546093206ec29d01b90a3e156875f061206fc00e427788de4012134c81f0b3e2aaa12cc74519b9095651e8407177d094e546874514f508de2028218843729645358a65063e29a20c2c465153504ee5ce9289181901b65248b6b184e219461e40558e1e451428c85b8802310a42f0400580aa09040028037096a077c09d80110cba086a008c237030a004409d8055000a1974120803708c6077c18182af096a094c16e905f00da1cec3e68ab3220a0a4493a8a7284a7118c2238a83166616a42b041858022090409d8055000a00dc0ef82370cba0612128cd4d231e331a0c2c463096a111c0c285610ee2441488587cd20be0fd459942378022090409d800503be00dc25a816b099e20a4419910b0faa417c0b8c887151900460088241000a00dc231813b00aa111c0ef865d02de2f242138a30802305c4120800503be0c0c02a8037038a03ec2a8801082e309040028037046e118c02a844703be094432e817102de4d0451842518482001401b823708c604ec02a865d179108de120813b000a077c0b58a3d145611cc51d4233805216542ba4185956e2ae42ed8a8280230c0c008413b8cae0152094cd7f1f763612067c157197901561208005006e01542328233027612d422381df078a02740c282370252033c21386f9153608fe1468acc819f2a2c06781b8846f35246fc8ad2830b2f945d384271471015611982410276001401b84b503be061424f849d05d20f1404e823700aa0aa405e8145045e2a342358ccf081a1044689828d1a89015602a8d48846f28ec5d48bbd0e76333c206841117620a345f042358ede1582119c663027704ec1208005006e12d422381df043606143b38463049e109c6dd421b832243346fc863e830b090400281df006e12d4267816b106612b4545413b8482001401b84b5088e077c09d804f0ece37e4127413b85d60904002803703be04ec154821b093606142a980bd013a0514695822fa0be47143b54185830a086e120800503be00dc25a84cf02d620cc3ea821b20be2a2a10dc241000a00dc11781de827712d410d849b178e04ec5398df9197904ee09d8d2a84370c0c25a81c5099e05ac10d810510661e24536422f888e013c0b58a3884370c0c223804f002305ac0e2810514510016008865d000907f669b8105198d07c62678ba7019e2a2a0eac49f17c9060e5d48a2b174a127c2914179800602f2065c1571991008e38290388023032c008802f000a195c1558023093e126c0bc90cc804700140119299030600141558657002200bc06587fd08c613fc35a4183804600141558657002200bc065929902ae331c65e894b14da3324172858682af0bfc8c78105166234ba048c1d5151d004601180cb0122001417c84b920021f34882812f01720042048c4470196008c0028657055643340ab818301220c1c17f87be83072a0c233814e81233c9c01184c1030645240ff80908307008c32b90cd002202e41f084f8802317a4008864b0556195c15782e9241a085c294937b109208fc08f8183069e189c72686c283ab35344328d2282af00441558657055e12e417484cf1052442c0ab83f51519) (q (ReplayFast.packedGroup 6 0x49ac3e69105025e02e45b88baf0d261034767802e816b1b4c000804f00b2024c07a82f90972001438790fb07aa00bc1be873b062e1f34882910109aa04bc93a80fb016a0b346f88bde81eb013c32a80f50f9a1f3c8858e73009e01640498655000a2e1425c873b05d6114a07ac2f902d9024e07a805880cf013c32a822e80b3000451c80930002016451e84b9009e195451d849f16021344033828d145a43bc232802e80cf0ff451d82f9097228dc972840b025e28b42628339017242e48fb40598002013c02c8a3b0caa28e202cc001012612e40278b01063e28dc1468a2d08ca114a027c00100b207a4129819109720e2c16d873b05f249ac3e687cf220a442c09780b90412019c3c6804e832312bc23782f9097200140bd8b850322097470e8bc50fe62f82129c6cd095e209c41991050faa12e417c853b025e02e493583990bc20b6c15c85f71ede19041e7845b085d08260028b850322387457c8b8117c249545e241e98002094c25c81e904120644267804f069e1c6a104c0050002094c0f4837d00b20be425c82c524d61f34882812f01720824260802f0a922f1a1c5c00517050b16002837d095e1c3c93590fb0f9a16cc162437d85b62e0a162c005220a44041628371805e0d761cc85b883d3000402c825305f200141ae8b85240a12e40c884cf000a2e1439d82f9025e02e418b87cd0f9e440488581e906fa0dc472e925517950dc60028b7b057215241b8437d97ce2dcc16683718d2600ba0f4c2f9097200145c281911c3a07a472e8be086bb000402c825309720014301835d220a1f3493582db17022dec2088df286bb180c000805904a60be425c800501d20d740178549058a2dec44782db24f90d76257834f04de13242d18f1b0bde0ff45b38f6316d50b162a48bc509662f2a12ec2f9097200145c0825d16f5094e02c80f5904e20cc3ea822f000203d40028b83047f0b6c93540f58c0603d2117c2f910661f540b6c005170a0c5a07ac001000a03d4423863d170d03d6882853b0002001493582db11162dd40fd82b880b3000451884b905f201642a4816d08ce202c017409385f20166002886f08e9000616e84b905f20004049805920021cec3e687d3220a1fd407a86bf02c312e417c812f017221ec57c802f24ea0584232822f1a024a5c62c422f898a04542be8417184105866f884d3092a0ff408a814da52e315207ac4b905f2016480087cd220a04bc05c87d30fea0b7439d8093000212bc0a6849f1de62c0440480f5081a00bc1a78af91add053625c82f900b240043e69105025e02e43e987f505ba1cec0498001095e019c07a802f15f21e3491d8c5881eb118c2328d5f1876178420b85f70661019e2578df102da134c1fe8af9187217dc19885e080b3016443d80590126000417c84b9000a00bc1e080f5093e3bcc03340f5805e03d40c2900115a6299c28284550f9e05642a9879f0f6229e404e8281021a047c14d8727028e288207ac0f509a5045626286cf0732154c2be865f0ac903d61fe84af15a6299c1788535159a102c0ac8a9b14f20ce436e820a81e70bc43a8409385f21afc049406780ce2c02049c001000a03cc07a887b000a000407980f509720be480087cd220a04bc05c87d30fea440416e873b01262bdc2e284c10ff20fdc1fe811517ad024e0498df102da36e43498c3e81eb12e417c90010f9a441409780b909aa03ec3e987f522020b7439d802f24ea03d405a82cd15ee37c426985c507fa10341988261184215546b740b5816a11946f38c5b029a35da05ac0b91be2134c20680d5016a0a342828de50e1e115478840b59ae630946bc8cd5265606bc08480b5050103d680087d30fea15243e6910524ea12e417c812f0172135407d87d10f26440416e873b01ea0b347c78af709a6325c61d8ce70ce6171406a8fe5168e04e60b381470546065a07ac5491b7903ce02c887b05f20b743078005000200bc02c82f909720b74882910109aa04bc07d810301fe02e407986c70e6e3e3c57b813915a6299c08486790cea154c140809d015e02d452880c506e208ba079c00115a902d6295835d02e602d43878537242a3f9205ad0fb0b4602d2033c23f0309016600082dd004e0d3c26083f707560162013c2dd0ece224455a400185f20b740b0806720021f343e991050fea000435f801d89720be409780b909aa03ec39d84af003a20440179275098a17843678027181219641be40278bee3dbc8a786b7269a0f3a00ec4b90e76007401790e1069e30f445883bf1845007693a854919d230f4007cfe9252d00064af82c5005e21ec162802f09720be403390010f9a441409780b922020b7439d81610002130434980f518b90006162802f0972019c80087d30fea05841a780010e2636dc1df8d7080030b1401784af09720be403390010f9a441409780b9069e00041cc84c1033602fc05d84d501f61f4c3fa87cf0f62440416e873b02c200146f88e1d079a11dc24d88b11f1e2bdc09c8253193206bc33d86770b8e0d6c115829d01fa052c00e8249004e003c07942c589720be403390010f9a1f4c3fa82dd0e76058416286bf05d7441493a84b905f204bc05c84d501f644041758df109a610341c5828d1af2334c15684f28717379462a81fb09290bae93a8465059a35e46828c5d0a0a0ab40d78834858b019c80087d30fea) (ReplayFast.packedGroup 6 0x1ec1d94051807a1e3400e403d904e441400e8001005e12d401d803d01d249d40288723068e4a5c6614055a19a1b62028cc19252e331a027c4731a8900f601d802f096a209c882801d000203a4262817b007a15f460b403d82f6350c0bd802f104e441425a80e9105a1d542088c17095e17847b785f70fd6006c2a98d75079d00ee414910b003a0004544807b151a05ec545401d8002001400e8b77007a21dc027802f00762ea492a80508077013c017803d104e00ec000801d145612e4057405190f62e7a027c03d104e00ec000801d145615243538b9f051a2e6a01ec03b000200745d58307145612e488280e9025e3cdc5b280b901f61064095869301e206645d3403b800200745d58a2b097200145d28411269e2d9401e818309a600ec0b78655174d00f600e800114562eac5d2934f16ca00145bb88271052442c01e887b00762e7c92a8ba8807b00740008a2b17562e949a78b6501e207ec5d3403b85e20e64257804f00a90076039887b00e6001400084b9003a0144033803b219a13441fe840d007a0d3c6848d1318e20fc492a4073800212e400e805100ce00ec01786a700e60a34689849f016a07c2039c073005d02d614680b509a2133c206833305a6344c084887705ca1b6c2c288570502017418040b59a9a345424f840d09a101ce000801d00ce00ec2a484b9219a34bc69684cf05a621dc443403b80a217ec25c83a3104e20a4882910100e61b1c0748b071e6e492481a80b901761714296809300760a3443d80b51a22352420684e8816b44048828f3701f6492418386c7005e11343d7849f183207f420c8199025500ee86687af089a00ea049c5770ba61e5c42d40739052442c4438d4c80cf0014000801d00a2019c049887b00e502be301887b1a56126c1df80a1869e3442049c603005e152403acd2b051a3444439866e80cf007400080510972209c882910101d2019c58390350172171499c9101206a17149248673220a3cdc07d8b07017216b430182f10d9621f460b839908324cac1848fe525f211448ea817302ea05fc31740678002019c00e407385e216b430184af073210641ae8a2506764be2033c6031a95014625c8a8f00a22a3424f817110ee2204885910522021fd426884cf07fa0b343e5802e80a3180c545403ba67200ba00ec001097200ec0dc803b0e1e007400084b9000a43ec0288d430b661614257841109a6352c183934f0ed217141b88447049e21cc60b852b082e01ca028c03b0002350c00e80010972209c88280e9105a1cbc01d870f21f616cc2c282f1000a010c36584af0822182430385270b8a352c58385c7017602fc1b89101249219cc8828f3701f62c1c05c844701fe21f433a8c7d1306305c0a58fe511260f4480d403b803a000425c8005007601440338c7b1a8a351c170849f09a20ff42068d0f00ea00bc43d87cb09be34a203ac3990002351424f8549231e34a466186d904c23e5c19c88770916196444281fb2411019e028803b003a000425c84110e46134c2688d4d219a4d3c60c839910f600bc2328d13082e098407b83390c26196444240518076007400084b9000a209c41487b1221606c40288c7b1a8a0b842364051a20240d4924852d0002441458380bf01763cdc07483a3000a0f5c39185c705c2262460c81fb198e07f411580fd1dda19dc43d84c1029609248668d2d097e03bc2ef403b803a000425c80050086195401d80511a52126c1df85491a1e01661a7802e80a3195420884d309a2126c63a8d2f269e303c027802f08ca342420b806f028e2c5a01dc655003a000425c8827220a03a401d8c151a52351c0fd849b1986055c027802e8077209c880801d000200ec0178051249219cc36483e280a312e4413910501d2306c027c57b04dd00ee00e80010972209c88280e9220220a4002844724ea013c36383071e6e492416680ff0cea1134028803b05c209d201dc827220a03a40289101206a171c924852d0ce63cdc07d8b07017e02ec36384111056195400280430002052c037803b055a18cc14a403b874632f424d8417040232e41cb8725014203bc1938075007501460008005057207ec62f404f904e441493a841101d220a43cf86551a5e320460d8cc908c60b84156804f057a117c2a9809d016602bc0de828f048e1abc863404f904e44140748c1b24ea332418482ad0caa34bc231849b0822014409780fb01721a240d7865306960a1c2a9813701660a3a014c1bf0741007600084b9151e00a400e8a8a8053001452c82e115122a342c4807b0b2229fc43b8029069e441488082cd005d00760008a890caa2a0c00e88270a921ecc0a7802e803b00045478a890caa2a0c24d830722022bdc81f85c514860a1c0fd8a6d02ae09bc01740018002013c02c8093003a12e403380b5051a03cc0ea40b580020164049801d05f212e400280b5170a1c4439d8191229e2dca05ac001009e0164049801d00ce0be425c80050da62e0c16d873b062e1f34882816080cf0be425c8005104e20cc88287d501d2131418b82db170a15f415c401d80ce001402780930caa2e1402c82f902da1f343e79105221639cc00e409380b2013c000809301ea12e405a81e9051a07565d7840d03aa13420f4c005170a0be425c8be50323127c70e8bde816b00040278059012603d417c84b9016a0a341c582db0e76))) (q (ReplayFast.packedGroup 6 0xbe425c8bb3003a126c70e8bb8816b002400084b901160b6c517873b16d21ea45df82f901ba2e343078019855a07ec00c82a681170be425c8009000200145bc8a27093a101c3e384ef09a20ae405c88270f5244148808b8709aa2bdc7c780fb0b8a19cc045802f015f0d641a785ff024a107a045c4b9000a00040048b79093a289c20384d1104e441426a87c705721ea45c3910105f204141668b7503ea07ec00cc1750249002625c8019093a0004004808b20021f4c3fa84d1069e09da045c019097212740048001000a022c80087cf0fa6442c3fa881d0b761342045c26d093a0b742ce808b003a09b424e82dd0b3a12e405787d30fea1e8c26840af882a287a045c01d14c9020625b842880e712741ff832508ce01cc41484cb08f611e43f840738fde060423f40198002006417c8073001215ac0008019010240043e785cb1b3d020600c80011bae02044af8d8281030004004801905f202bc35f84b905ba0204280808a815f0004004801905f21afc6d190ab069e09a2040c2f905ba19ac233834f1ab23bcc6aa401980120004365801920aa17642a9401980320024000875d0ffa0d3c22140198caa0004004801d003200f63ac8701010100761ac812480330be425c82dd20021f34882910109aa04bc07d80b9041e155c7c78673069e44bc8089034802302dc04b85b88013002400c803d04da156456940098032127401e801d00220b74002802f0b3a09b453384b505ba037453c80091599022e555873b1861006600c803d00020be4039c6bf1b3d006601e8001005e006425a82dd15521cec617401980224c640008011007a00bc17c84b50aa6006404e8aa920021f343e891050eaa135409780fb0172366420880df00d63dbc2fb85cf023d00f6017803d04da0be425c8011003a195416e8005011601cc00b807b0b2e1d2c8c982b9053a2902045c03d0022007432a929900e501ee1498a6880e709b424e82dd0b3a1564567403d805e0be425c8011003a195416e8001007a0c5c3e6910524ea01cc00b8c010e7629c2039c2dd05f20c5c3e7910b0972228439d8aab0efa4b5201ec2f90022007432a84310dca0004002803d0e0a40f433986bf192607e40f5403d85f200f424f8ef3191e3dec0ac9297114900f694b8c9302b2337a00ec02f000200f46eb801d00e61ff4231876724fe36ea039cdd708e2360201ec02f007a127416e859d05e20014258801d002201cc03ac1070e0645b40128fa280e719ac036c4631b6900f600e80011b1600040e8803b88c6360200ec011003a00bc24e82dd097200043a7803b08e201b439d854d043500ee01d9299093a0b742ce8db724fe2aca01dc49d08e1009e559873b18710076008802f05f20004002874f1bae00742388d830d8a3bcc6bf8705004e309c14482ae804f1c147f4903d07da335a00ecc9309c63222008c2dd0002001425c8011005e0be4800873b0c021f343e887d3220a44043c987f509aa04bc93a80fb0172007401382d3206a3e3c26985c50ce632446178cdd01aa3f9409c8b3a804f000416e86011b4100760088001097200bc00e82f920021f34882812f0172135407d92750fa61fd488082dd0c02009c16990351602134c2e283fd0caa09a466f81b706620e043e440278022001400084b9005e007417c90010f9a441409780b909aa03ec16e8601192a00ec15681b71ace236c0a382a3049a022c0719028803b004401784b905ba0004800873b0c021f343e991050fea49d42a486a719ae309c6c28d4f1cba36046c181fb06a20492008c4b9000200140178011003a0f0456a8aa9093a133c1698a670f9a1054510401d85ba000400286551f6e009c01e801d05ba29a433582d30f9a1054511403d800239745554027800214445564011804e00bc25c82dd0002004401e8073003a131a039cab909c62b5a01ecaab09c62a82008c2dd0002413c008859d007a463c1d88a731566018e1568707024a15747fe403d85ba0ec455c4011a09e004201dcce101ba325200ec387103900461e084cf0a92361480082d30f990006000801d002200f4017803b21de2e9a01dc03d005e0044000803b175228ac00e8ba502aa48ec5b2403d8022000401d8ba9093e28ac0028b77003a11cc5cf8ba7007a0a3400b8b9b0f322e2201ec001002200ec5d48ba7093e28ac00e8ba5042a05543478f6f16c900ee0008011003a05ec5d34011803a12bc0088063003a0044079803b000200bc25a803d051a019c3538d1323ba127c96b870503e1019e25a8a8d14fe127c23284ce807b00bc2a484af150601d426285e115f2179438292990c361bda008c01110f60004008803d00ce00ec1a790cd097201ec1df80ae80cf2a2454684b906ad00f600e878d002300ec00e8001095e00bc25a8549007a01cc353807b0022019c057cd0f0e46344a03dd0cd0a4634a2039c4af15122a3454180110b1229fc033c1cb06a60a0201ec03b005e152400e8001007a05ec033811507fa105c43984d280cf34a41278df0807b15245418655151500ee00e84af007600f4031c5e10bca1dfc215932706d1014626180f30d9a415406990ef068645e41ce862a807b00ec4138807220a007400084af005e12d42f08af9084202e4031812f05e64b5c0bb87050ce64904227828d049d00ee414910b104e441400e8001007a00ec028923b068e) (q (ReplayFast.packedGroup 6 0x131407840f7981630644208c0e81eb350c2848d4880ff0bbc2d787030c8a01fa045c169011503ce16d8fc2811708ac14f808a81e31bec2f585f103ed03a624f80e385b63d7a069c2ef095206b410540cb8b1e0a747ba40af88c60a12050c4a507b5022e17f824281070bb436a401982e60062005c543001501fe38184828007000c0e3407585f20f82039c2b917e501960da8000806f090401b404f8482077a01ac2ed250a049c25583c303c100b61688162805712ac39c4019843e08ea005c2d102b900262c980a51c2d001e03b854f06f500060048019174e12e401a849d009e101c268882d0eaa21940028001001200640058007005a3524021802a809f002400c8a8a805b10c424e84b9151631f406b8d43014a13442c98829105a02d43cf87551c2e070406d80df017e0c8a003c035093a002c2188019001200145458c7d097221942678d49105a010c3aa80071a8600ae545807f1a22239c58e4007893a12e4267882d0e5e20a43cf82e1080e02942c981c31c2e02d40e08609091a0af41b680070389002e00c80090106002400c803500162a2c052840709ba3522005c065006a002400091610032001403984b9099e20b43f1875510521fbc41391051516260c69580a5080e01d46a583070b023cdc58380bb069e3444027802d11ce4d541bb83790056002c41f89b680e7019401a800900322a2c6958d43097202942c981cf0141019601a80090002458400c84b9099e20a4885881d1a92002401a8019000a010c032807f00e501d617884b100e901fe5458c7d080e2c740a3863680e700140008009003200d417886cb22c2076c25c84cf105a1d54414879f104e44140178a8b18fa035c6a19275014a1f1c17085930386331460b884d01b6067418585c501723dbc145821c80cb00bc6958285009f34ac1928d10806b002400080191a3d00b669580731a2100660048001000a00b45ce8b77093a12e4515840709a220a488580191f822ea200cc009005a12e40008b9d093a28ac20384d1104e44143e38b650f522eac1838f511f223cdc58380190b8a19cc07d80b9015e01fa016c00900ca00b401a804f07fe101c0a7404f89721fb201ac81d11021fd443b9101220a0b9424e802f0972219482c84cf15120b3493a8a8f13da29b2016c02d00ca12740048005151a12e420384d1105220b43cf8755163e029463f88e7028e344c06f8e1700d600d42b3841b078a01ba026c04f1a5100d62cb8874805b019424e8009000a00b40178655006a3fac0928747097216142ee82ad0aa602741aa804d07fe073c2688c75162e32f441487b10115013653f8cb91a2a31c4589808b07de151201ac00100120194016802f0e9e0edc25c849d006a2a0c6948d2f080e164c9268307105218943558f50806b00140048065005a00bc3a783b70972127401a840709a2209c41487b1009a164c63d8d4701960b8411583211dda4c4a026c00900021d3c25c8065093a00b401783b7000a00d420384d110521fbc3cf8827220244141de8391009a2c1c3739034809b320470b8b20806b2a242c981cf029d00b6032849d001212d40268655076e00b454184070f8e134460788270f5234bc06980ce805b04942ae85251fd6161438384b5000a010c24e854908c6108c0e78827105220cc88281810faa10fc75a904b21e20e9401a90eb218e1884156811d0e6600b2026c655009902d620281a724990136004874f00ca12740268a831a5e033c3e38545055a303c4498826809b1524413910524ea20b43aa88290fde1e7c231800900ca0edc0028043093a032c2c984050d160eec1de832b07260e5405a804d060e3e4441785c91e6e19d407f8103026a412c36e9044809b2a3c640898f1c2e03b424680db009a1de2065d10500122a246618d4703f60d1a05ac549105206042318423093a10fa048c0cb1a71019600480011502019469080e30012000403280b5197612e45408d210e463474235800518e60b8468c84731a2e005c04882331a0e106c07480fb036e03c46b380b90eda2c52078c307233a112c3a640e9860e12e42d4812c816b12e45408d210e463474362800518e602d401780e3869e048205ac22b05fe49d48c787711a464a6409d40658012000454080b519760ab432a916100ca044410986950e8e348c89780eb060e13e43738f5080cb00240008d191502458468b80650a9205ac4138c0d0f52348c069c307003102d632a8001001202d4017825f22c21d3c691801d150212e468e80eb044e012c2688c0d11b2209a05ad275220a209c32a85491a2d022e170814707e90026000800901162eec04584b90012127405a82e909a2101c51c40b5811600241c5408b89720024000808b016a1274069802f01d20832069c009000a022c5c28001016a034c071849d05f212e406e80e90a9213442678407145228c400b825501df0b4c30740e9800a022c5c284cc81c70be425c80e281a700145c28601144d02d60028b8505f212e45178bbd084e127c5b48e1d17724a6472e8bbe811712e4004808b05b602d424e80d3005e03a409287470536465c3e987f506aa20dc26840e9816a022c16d82f909720024071c475093a038a069c65501a5038e92684d1080e28da069c08b05b602d400480d30c0228c2069c08b05b602d424e83b0816b195405a802f00020024517808b05b6) (ReplayFast.packedGroup 6 0x2bb453c411580160014953800d0572002c002881b096a008c08a849f01ee197402a8827220a14ec3794115801a0ae400580f70cae2a344108d2081ef058c545402380162254036400b80460004036889d003e0bb400588a6811b0bb411e912880470004046806d001a0ae408a80f70286008c09b414380da00340468a69093e0b7c0a640f7801a0ae4000808d022a01b407b910d026f20842138c92822b0004036800d14b2058439a83fd077231f2046c57100db02340368115263a1e6a08ac08d000a01b4366830d20c2229c00f82e70cae16f40ff8134811b000440d800d022a2994036800d011a0454657849f252e31a408292850fee0cda08ac00110364a1408a82f9096a003409b849f05be416470e8a5c826f12d4046806d001a324c9268827220a4a5c93a8c6c811b0574036800d011a00040a18cac811b00041788137257a02740368057022a0be445387a905e200bc25a80d3026a02e45a9808d0822205a09bc06d114e1ea41788057005e045400681390fbe015c3d680b9026b3dbc2fb8136822b003408a8c7f093e12e463d806d14b2104457e84d116ee209c40d910524ea4a5c62f411580da0034000814318f901b608a800d057201b417b84b90002206c09a816902de109c39d853b0186208415b8775220a1eac3e6882703e615240b383b5254e05de6c18cdf246e236a0b7c00102d24a9c0b481351036045400682b900da3edc0bb8aa7159e1b1425c82f702de3e1416a87dd0f9a1f541d391050902112409641779f6e0bdc0b784050d7e2aaa0b7c4b910121344413910524ea04b43b08a7a82d304d4036800d057205a42138821250a324a0b4c2f714ca29a43c182d510120f4c52e41358b4a045600682b900da000408a8135254e299c2138cb2826b000440d8135086a055a09ac2b90002206c4138833220a1f542b08f8515a50456000928500da003408a849d1b320ae400082ef05ee04d4331875c82cb12745544135893a12e452e81390186104440b811b813a4af208ac0011036055c00682b9104e4414000881b0ac203dc4139105103649d42b081cd14f103de0068a6680db04d40008161029e111c036800d057203dc025816b18f6197408a40f781ee003400092a714b103de00681350002053c25a82b908d603dc0258a81151a49344139105023504d63a7806d82ba000403681611a9203dc00682b902aa2a2a08dc81b001a0ae4181815524ea04b452c8a6d01f60c2c15487631d9901b609a816e8047206401140278a92108c23183fa801b003400040238e0a4a6408d400d804e127c036802305b600340a6c81b096a1c1496b83b905e605a2013c00100da003401386550046227440d84b5001a1c1416d824101ba053439d8164829b005c03d406d8002009c942806d093e007c01784b5001a195401182db05f203740a684271c3a125494b85b51ebd0536006814d0a1203c424a414d801a03c4538406d803e00bc0139285001a195425a802305b6090417c80dd00da1cec0a68e1d0c02174494b8cde829b053424a406d85f212d4567807b1f6e4a5c036402780ae003401182db004e00bc25a80010e0a4b5c179874f221a0ee46eb816987fa3d92013c001005e4a1425a802305b600343a78dd702d211cc17c80dd02ee339494b802682ef0b6c70e8509154105a6006874f1bae12d401182db048205a494b82f900f6387406e849482d3375c25a82f900da2b3c39d8c5480db3874555831d14a5008e011806d001a1954000928502c205a498e80f682d300343828fa324521a1432c84e681ef2a2460a80eb0e6901b625c800d00461954000928502c203dc98e806d0a12012c60640f7951a14245404023801a1d3c0ae802281c72a342398a828047000486684b90046015602b802f0a92134454184071a2d008e2628057097243340068241104e20a4882910b0af220c4203805500460ee420d873501ed015686680e3252e3b54171805481c70d1c9c1806d80963062006c15d001a01b409a80010ae2015c01784b505b6038c24e80dd01a63372071c0d701c504d600084b9103615c49428d431a3e4934413910524ea034c662406d82ba015c017800d02ee00042b88acd01ae01b40b4813482df05bc2b8800082ef015c017875d001a17ec0ab88330faa08fc0b741719ede17dc1788071006608e41d48187026e07fc29080b103c905be02b80d71a3e2a2c1278001104205a460b416d861a1b34350829904b505a617880331ede17dc09b80b9066a154a0aed2850001015e00f800080331b342628057229e3dbc2fb871108324c9c0ae8340801b000400f800d05da229c91c800b861a179c097800b1edd00360b480190002007c017847305c60bb40b6928509564af400684270b61003612080e902b20ff406b8a7923e6179418584c5001a12442a086fc82db30ec2138ab482d300045458c17250a058e4108d1e803300046a482db003e00bc25a8ad301ba340400c849d250a367a00cc30b0e76316445382f91c3a37842fb83dd003204ba0b0d28508d50576059861282af12d406b84d0829f206c000413b8b0a0b744f8411b883217947d1922925f61a1408d4139893a126c6444137801614a202ec41d040a141402e82811f2d04d63ed8c52825f087c2b9412585a609ac14d808082430b6c18d41159a52118c6994107855a03f641e82ce81e3)))) (q (q (ReplayFast.packedGroup 6 0x2c38790fb006e015c01784b505e2001400092bd03b22a2c5668aa9231e0b6c24e924d14f20494413402789824ce40668026806f00dc120800500770bc414b8000806f003412084b100161c3c87d8519006e206c053835d03b500de120916d156a15244139101000200140d4808306121cda018c4b705f61d4a013c4af07321a440cd8359092e0a042158278804712e41c640058046001401882b9095612e4000815d10360bb42e88127004e02b401b803b231e013c029854509a23004084823d0602021c7e6405385c6219a027c15d0ba20ae46188c19080e086201dc00b02ba0ae462e8c1b18660b8c300403780020bb401384ab024e02b440d84b9001629548c78a41055a042411e8301010e016c52282cf08ca1392018c14f00020014011928500620bb418184b9257a027401b853b1042030c01d8775220a1d348c787ab104e1a9c027873b07ce091415b82db0f0a07ca027c2ed257a02b465d804f1a0d00de0188fb700a6015401b82db05be019a01bc303006d019e32e8a6880ab463c17692bd015a29b41568109047a0c04043805b00ce0b3c413405380162b5c54780530cba29aa029c2ed257a02b400580e902b206ac53e804f821208f40438300806300c4410803b1a3e4d046cf403b9042002c6d184271a4500c617692bd015a3edc006918f15162b4c53c82df1ebe04243358277047a0b4c043810d0f9a188c08f4023800a19540118027857205745288c1705b616c2011c0050046208432a84b902ba198c07b886b1921008e002802305e219540ae92bd0cc60594000881b231e057453c80f714ce042416d866b047a0d4c0c24023800a19540064005800a008c0138031221a0002018c05701ca00ec2fd8031009e303c4af8c3c809f0ae4034846308e6045460c403b80ae03946eb84b90a7620840b5910508c61f344138d831f0a0152018cdd7001600c415c8c5d08e630fa018c00b104210cc0b540278002008c002910d00ae03940138031057229242398a528063015c07283070c7e00c45418ab705be00de077866a8063015c07283070d8e18fc25c85490846118c4148201233a071457585810302023c2bb805301fe19e433a80310fba2aac46388b880632a0445188b8804f015c072800b15722b5c2a48829221639cc547402382ba015c01784b9000a002c000868100ea008c3638031006e0ae41088c3b185e248460b8463084602bc01384070f5a3eac2c0820106520cac07686790cea15dc3518720806f2084061803b0eba4672018c00b00ea015c8278767233a071428d858114a22aa455a88c100a603fc33c86750b9a0314064402380ae002c2ab9069001a05ac62d400d80162b52002c4b9006200140278037001a008c29d8821220a1ddc413888d0a920284939853b0eee223488288270a92002c6da86571b6e109c26b40a1801604a432e8d98809700140058d9d24e636e2011c00d0062013c01b80050046012c9398ab28097002c2a4882710662b3488087d50cae1c747c28a88804700dc0058ad11176013c1818aa7093a008c32e8ab30a92118c211882915d614cc8ce81c5030219d433c85cd018e031407f88b8801b00c4027800d269e05540ae804a801b013c01b8005097202840068fbb111a1fd493986631f6e19740ab400d8142001425c800b0cc62b5c939800b155a416416f800c814300dc02784b901420c147dd888d0fea152455080b5156e0c7c54140a1809e00dc0058ab90a9220cc3ea80a1016a2b5c7c28a8e816b001400585b68143002c01b846309722ab405a8ad70142003205ac00b006e126c027830308c607140828a7d05520014173800b096202f442587b480d30c1c36384b90936118c211851b233a160410086790176024a018c15d097200c403482b904fe02d424f82e31e1d02d605a830701b630c46178c2d057212e460687530caa084206dc057005e151441391051e6e09fc183849d09f23d447c8852d0cea11342a2882705a602ec05f82b9022a036c60c4115893a0c1c25c8e0481b7305c32a849d0972151441382d30d8e08041c991051e6e03fc4868c0f0193129c05740b5801630cc62b849d057212e400580750ea6306a034c0570a7620843b8910b00d2127c0aa8fc1191d01a629d8777111a441441388210972002c025934f1b3636242a48d990caa04a2025c53b0eea1d5406188210016368c6ce804b082200042ab80db05de046a018c4b9006201a415c8a4f0a12291a036c00b155a29ac2848ad08063015c05384b9001601a452a889914a6293c523827f0d8e0c1c00082ef249a127427c8f911ea2209c41486750cf2171c88282d303023cdc08180ff089a08041ca80c90e921a1c38c858b065a02d404e8031087a4af45244069801a12e40058069155a29740908aa680d3015c05384b9093a01a41828a6505b619ac16987cd01e6287a034c00b14d61c5c034402380162b545668305155100360058a8f15122a041828a428017002c036825700160014953800d0572045409b84270046045409b82df093e002c002806d029a001440d84b514f2041440282a1144104de00682b9022a04dc011800b000a206c410853b220a1f3441385490286195c0bb41439b3e198c6c04137801a0ae408a82f70016001440d8023026e195c32e8fb714f61c5455b413795a6002c002801f1036195c33181650ece) (q (ReplayFast.packedGroup 6 0x1ddc4468023004e1a92018c001001634fc68d8a871826030425887710eee1e7c4468023004e43ec2f1858517460b844f8402780020382011c001207e34ea00fc001013e2a1a006c0011a3634ec60984090b05002e0008d3f1a821d3c69e40058bd2009a000c001250a053c006801f093a126c24f800b231e001466b8cdf19761954331825918c10016006800b060e007c24f849d000a00040d48309004600c410f8037204e1f349d28c93027219546484031803e002c0008005060e127c24e814f0076366c20880311b3e4e940c58c9280631f343e982d30d71008e0028001001a007c0b091610cbe015a005c01f093a053c002800b0ce2155c32f8d230046338493a91051b421f3432b88471929008e02b8000803f053c25a800500ca07b4005804b0d8e0c1c8c780230302007c2fd8031009a013c02a80690d5a3eac27784d100a614b433a80bb104e44141698f3701fe11343f285770126174c42a82310e561f1416f8c6d12c6197438c86b5065210ea034c04f009a00c40a7804b0046442c8c7840725ce337a029c14f231e12d4268882700a60b4c08a8cde80ab013c0268031029e012c8c78cdd00ea3402027c04d0062007c0a7804b231e1b1c25a80010d02337420385450d5a3eac27788270a5a19d405f80bb220a0b4c79b80ff089a1f942bb8115009d01360188001003e053c025802303020c1c8c786c7096a002c0268055129632ec12884070a8a13e47c88f51104e014c05f80bb0cf219d488282d318be3cdc07f844d0cba1f940678577117101560a7918f198901363408cc4806300040028067003f053c025918f096a002c026801f092a104418f80311e921ab427784d10cf219d42e380bf0176209c8828f3701fe01544b18d0119be31b432e80c90d6901560a7804f0cae318449780c90caa318a027c14f19ba257463586630192339a00fc04d009600040028055003e035c0c587f6803f0014184814f096a00040d4801f0d5a3eac27784d10b8a19cc05c88271066087488287d502e605d479b82b301f60a6c02740558096013401d8005060e053c25a81ed0ea601540368219080e01a46bf405582ae014c6f0403b80760012026c14f0096463c18384b50002007c005804d092a10447a484d109f23d4443e86790cea252c65d8827017e02ec2e3910505a63cdc07f805504a2163c3944055829e002c0648655019d0136025814f060e12d400280010352007c18480eb09a23e444138673220a1b8c79b817302ea03ec704804d18fa0ab4027c3dd06be06fc41a404d800a0004025830701d613e40d48309029e12d426888270dc605cc3638f91220a3cdc22687e5009e3d442bb867301f6382407f86750cf202ec05f802322160154036804d0af214244c480c91a59015607a8d1e809f12c411c826680970014000814f0016013c025805500ce01ec93a8105220a0cdc3e68407246e2cfa03dc00b1a0a338403ac2df0c01019e176807480ab012c000814f00161a0402a81050a7e0cda02ac00500020bb421b80ad0452148402a86810016340a02ac1a90612039c09e80548097013c17c814f096a01ec04180670102021408281c5066e118c2088407009502160058d0519c221b467f408380f6013c17c800500020bb40058083010a1ffc1548178810b32c464a81b3196d020e00584ea80f7013c0a780050076019c04086570cc601ea040c00b0fee22cc637407b829e001417c803b00ce000400f800b0e1e41a487d81c5020a33fc63787b90b7a0a6c27e855280cf0be425a800b05b61d4c06e8cfe8077000402b86530075013e00082ed000a013c033807587ba17a402a4067829e002c6918cc9080e22ca02ac21f03520c24073812f02ea124c09f81e2809f013c0a784b5001603ac6918d471a9a13442c787e6809f0004005804f0d02352a027c14f00020014005804f0cbe03ac02b88b31991013e000801f000a002c027865300ae0242027c14f000a002c0ab8827220a49d4681803b800206a4005830900ae13b43878082801b003402a80050002053c01d806705f6013c8c7807502ba3edc036865d14ad01d60a78055231e0014000803b00ce013c31f807b031629ec03a8a7280f718fc5348a5f00eb0b7c1d8406794b2062c8c78a6c80ab013c00280010076053c0058a6b15ae2a3c0c5849f05f229f493a81050eee071444684630cba1a62027c005000200ec0a7800b0ca6195c535918f00ae295a01dc14f00aa0b6c25a803b0482013c17d806702ba3edc0368e5d00f501b600082ed257a02b4302815d095600140d4830902120a3c133867306023e447f78085043e1e3a033ce5d029e18fc16d8ab71446118c151808080ab013c01d8001029e0154071404f807609040a784b5000a00040d4800b15ae0b8c2398ab909560574547806d01ba087c53e83090212099c7f783008077001400082d90ca64a1401d804f0caa053c0008005250a00ec827874500ae29c411b849480af12c40d482ed061208e407387e104ce0d2c0b980cd0a51013e0008005250a12c416c814f15022a2424e918f080a3d24536867304720ab43af82668077002c5478717155a0b6c24e8f5e806f087c080400d806e00345458e5d15a500de01b86cb0002053c942800d0076209c027866314cd013e39f904f247d00ee00291010e6e1ffc53340378482001401d815d001a) (ReplayFast.packedGroup 6 0x330443f8fec80131b4c03240078002002c00b800f0dca00240038ac910a201ec3a28cf680f7000417d806717b62d5c15193a50f9a02ac0a38075855a0b4c81040078012003c00b807b000e010c04180850c063fac2c2800105f601d45c88cd9161202942ea40858002020c16d84bb01ba25545c88cf3200244243e680bf017644148808f37249240d407f86730cf219d42e3814b044e4102003c001002e002c16c800f001201ec041809f250a194c16d84bb088e03746798cd9081249ac3e687d1220a0b4c3f18f371612001c3eb86470dba0d4442c408380021d1453a407b801e002416d801700160ab403d806305f6224c307408185f61cb203dc00b00ae005a03ac0010053218c2fc400980020024660918f001d00260008d3f001e005c00580570086018c005800100ae2e8c5438d3b013e0ab418488930f3a089c58c81470012346c03a874d1ed219cc066802880eb02e40d783b7028e3c7c05986af051d003e0008017001601d403d8ddf00020b6c25e800f01ba33da03dc00100161ea416d82f9097a01ec06e8cf880ff178c04f407b80021ea4565805717ba010c03d86031fd6365c2c280a50baa2d6203dc0010f52015c5ee82ad16b2089c14840578ca6015a03ac0011a7e1ea46a040178002005c03d807526fa17e467a4075800201d402182f109761b94005804f05f2009c2988bd900fe4af404e80010a96000492287cf0f3e1ec41978b5480ff111c000854b000217a492287cd0fa244143c99287025a02e407d8b55028e01fc0cb8167115a3f9203fc00101aa01dc037841b1ad101ee0008dda80eb0004176800b0dca0a5c2988ac6802f000401380171bba01d4027800105b612f406e8cf480eb00046ed804f0002002c17884b106223754000800b1ede12f416d82f109620c4404f8447221202e409a92eb0a2600042fb8f6f0a96089c87b8283211a42242fe9030802f00046ee8017001600049be88a705da111c09a80b9009e0be415987cd220a4a4a00bc00b002e01960339296802f002c223807f01a605c2005c0010016005c032406d82fa1b62034c657007500de8c78aca802f000401b800b002e197432b803b00c200045438ab105be128c2eb403b8002170200bc00114c631e42b091050f9a3e140008a6318f215843b8879f1952005c655803b0c061a047f58c8d02762dfa01dc00122a5005e0008ca918f21c0400b803a80cb01cc0308a4c80b70004030403b80022dfc53182dd007500de005803700ab00040308ac6806f000465340178002298c6548571013d003600082f705c62b145528a75094a032a005c00100b600dc032800d00aa002c2238a4d002e31448c78c05055a01a45b7904724fe1f340368c2a80d30004942877b1855005e000801702b2301202dc001006e019400684bd00aa002c17186d3149a214406e80f1180900de02a8065001a002c25e82e300d21cec00080371596111c0ac8a75055a016c51a854d20be2a943e6806d80ba03f202dc00102120ab417692bd143a08f407983010f9a016c16740378002005c01b4069800212f4171873b158a01a418d8aca80d3131400082e3097a1cec56282f90d8a05647c28a750f9a1f3c156830b0d1e1bec3d2910b0b8a203c15d8aa525124a1451a40658002002c00680650fe630da032c00d00ca12f400582e30e750196000800d00162ac43218a4c80ab002c0068027000212f4171873b1899013636987110097027c56340238002008a013c001158d0036006800b009e00046098a87018601546a0804b1746019466082ad033e0c0c17186c50ac205443b88d1b221612bc01392170b0a050433f92231a4e0b0c95e40278d8a0274026802704423f2a032c30305c61b14082822b0cfa267c09887710eea1dcc16087ab0f7607bc49e404b80020bb402a8d411826030c2b087750eaa012c6939285257a000404e8d1b0c4a03641fe840300d634342b3838f06a20cfc32484e680ab000460980c30096349c00b8cc10002022c58c404b8002012c609404f800234f2026c19f05c61b143cf80a2801b00046098001097a00c404f800b0da6030c181804d1a761c44428800d1746164413887710f4e13144cf804e801b0bb494292bd013a0032029c00105c61b4c3628d3b10a2349c5d19255033e164413888770c2a1e9c262804f87363302026c00b00620004693804b846a4952018c001150d002e000804d009600c40058c4f05f231343018feb0d0230ac2c28b6f014a1754578404d80022934025c00100160b6c025800b009a0b6c01d404d800200c40058241009a2b2c3638ac70d02010c51a804f14ea041433e829d05f9013e0008a35055a08841488a1c809b1c0c17884b1000205641058a74806300040188c4f001600c416d800100972b2401dc4bd0e7500c6005803100020b6c52682f9097a0c5c88487cd0f9e02fc05d9105220204b407f803b18a20b4c7e286790cea0edc0008c4b18a24404526809f206a171c026804b03ae30da026c00112320904111804316de052c809404b800224649428c2b08121284253934680770004526809f0e023132018c00b0062000425d82db0e760c6c56240318016000416d84bd0e7600c401bc15914e900c616d84bd0e76000417884b11596082c0008701158d008e3e08b908017002c0118030804f1e7c15a4023800234fc5438c130182))) (q (ReplayFast.packedGroup 6 0xf2a006c007005e00240058003069e4d74359811e8017000c36b8007005e0bb428e835b1f4200340058111061e049c244844105ad002e176800a801f00045318a4d150e2b243218ab0801b00041768007005e000c004851d257a0d3c774835b1f4202648778439001a04641ac8863044a003c0f3856c801b001c017800305da1474005c485024d000e000800905da001c017800b001a000c34a801b10a20e2401680130352087c0114013800200b4005800d000e00bc00480030d2a006c176830f2296004c08c8117021608f42cc92bd024e1ac424388630076026c0ad874116ae2c245788afb02be2d0a009c00300121acc000802d0006001c01780090d2a00348a5800b0036005c08f8863011200ec00a82f904ce1abc24c8012806700040618c2b0ef6313a009c00120d6414c209400f800242247e590831ec2421a001c001001a005c0058007005e0024176802d0066006c4288003043e003c08c8117021608f4046855f01a2168430c861d0319000e000800b001a001c0178009002e00b4019801b05da0c3c01b8119022e042c11e8127090e026c00988631dae0bb495e810b088243cc0018048807700046098cc11632030c7bc4037800e00bc016800f8982003a019c111102609cc007400d802e002c003802f0012130c3468203005a003c08b810b250a08f4877923b083e13d40008a63149a2a1c0068ac8805b001c1ad802e805300040dd81331651008e56f808d03c602c4011810b2091008e10f82cb0059006e942800114c62a1c5648acb14ea2a9416d92b12605005e0038058801f1184242842d04cd002e003802f001212c4131835b0d92099a004c00b0012001c0178027001e182c00b400b804e0004258800b001206a41768023000200249428007005e0bb42b880330f163dbc9be80a90d3a1a5c116834f008e0b1c33680150036107c1c1852101120ac4708803f0e8242f486090c9075a2cda011c531043e16bc8674009804e0024007910d0012001c017801785da005c95e85c2802f02c41b285c280134a14004400b800201fa004c009000e00bc01382ed0016013c00092a90a6216bc9be802301860acc1f38b530f9a1f3c6558cf90f620b6c115824b013a005a011c0011899005e00080c307ce1d5c6cb8403069e35b2005c001009e15c4004937d000e00bc0138553013a0d3c0058c2b1b22354c061840f0ead002e0008c4d1baa030c20487568013001c0178553016202b408981a4800f000400380610002001c0058009055629d401b8001000e002c00482ab14ea04145438023146a005c3de92991589008e000800700c2000400392850016005c00482ab150e2a9453a82df094a008c0368aca80470004003800b150e00241558a75002e4a1455282df113a2b149838a1c802f005c01d8006802f001c00486d300d1003e000805e80130154003c001000e002c531800f0012005c633918f253232aa00bc001088e018c7f48ca9195631e425e801716fe400493f87cd0052323200bc0010c161dec646400f8002001c0058009001e319c63c800105ea463c93a8cab220a1ea43e686e11951003e000800718f20024531800b055a003c655885100ae02045bf400f8f524a5a004c001194e001e000800b000e0024007801700ca0134033860b095e0b8c22384bd01ba2e4480087cd0f9e4414885928724aa02e467185e9264e106402e8cf90662333416984451f720d0c0118b0902a601dc76e406780020b8c25e80dd0ef63362026c06700020b8c25e80dd19e601345c84067a50a0be400082e3097a037467981b319b1019600b8009000e000453a82e30b35005e007800b0012001c00b806505f2111c25e806720021f343e79105221604b4943925501f602e40008fe9055a0c242f4841900520cc46d98261107a3c72033c0010c163fa417c8bdd274a00a43e640658016003c004801705f2001c032806700020ab47f484bd06120b8c362807b24fe40044d88d970f9a0c64882827b0cf219d409681a30342040c07f8b370156052c151807480f700043bd8bb68033000400c927f1b2e09946be401980022edc00c8bdc80cb00040058fe915962a9400cc4a51fa9005e000800b0012001c3698017003200045629285146a01362c88fc90c72220a00fcfbf1561005e000800b0012001c369801700334a5c428401780022b14552880f05f2220c3ea88011439003e000800b001e005c3058009000e0b8c369801f0a96006438582f906261f345aa8ddd028e0b4c055904a803300042a586d305f2151c00c8dae803f00045ec40178002002400382e305f2152c7ce84a51b25003e000804d000d002600080170016001c02780091746003c00f8d1b0002330411593271a8200044318148803f0004660881d10ee440494c869b1a81005e000800b000e2a1c02780091746003c00b8d1b1fd2350425d8447003e21dc014c2ad06120c1c88086e90ce606fc3af8281095e10643e18f67051e0cf4083401f800200245d1804f001e001c54380171a362c640a384471f4e49542c28d270156042402e841910ae02cc14081530601005e9ad8001014a165c3d08e171631003e000804f150e001c005801f00021b4c98788508013000402780070016002444e8d41001e00a4660400f8016001c03380098002002c54382e30da6214469d8009001e4a1468d400f8002) (q (ReplayFast.packedGroup 6 0xbc00890ef21c2304c18180c300a5004600084c11a4e34fc4288d410256142a006c009095e0014003802f0016000c0078b85000a001c017801121de438417c83170f9e442c00980010019004e00083170f9e442c009801500e61a0c65240158002495461b8dad00f21842009c001062e1f343d28c4f0e76030c0cf847d22fe0afc2e2825b19ed004600082f9001e21440048007005e000c20c8b85002a0c5a007c009000e00bc00282f106b20d3432a86cb095e13041cc819b0dba0f7a004c005000e00bc2b5800880171b4443440098002002c0048ab1154a128400740098002005c005800300122e8c6938d0d1a7e346c0528597103a13849aa4009802e002c003802f000a000c00482f921de004c00c87cd0f9e0054885800121de0044260925108ae441458380330036236431486c30156483408e813315f62d5c92a8b4280370ab446a838504d50066000882500322f6a00ac4c10f9a1f3c882910122160f640084013a1de13045c2855d0ac60c5c3e687cf220a44048858011249240d4583925108b219cc2e280b9006610ac2ff85f50042186497f4011800232ac9828dde8013000420f85bf0e6221448708223213a429c00490af06de2eb46b5927f1aa5003e0078001150e2b2417c8003146a3bcc5628005000e00bc2808fd5159500365bf8bdb24aa2f0a005c001000e00bc0028003008e005c0058ab1003a000454b8aa5064a28d420f8ac50802164c86c86dd21a9002e003802f000a007400080170006010c20f800b002a3432005c003000e00bc002803d002e107c25886cb00460be418b87cd0fa244043aa800b00d61d0c2a9809d016e459404b84c124ae125c2e2842b0ca60d2c06c8001206a030c628400b8002001c017803d05f20c5c3e69101220a107c02384c10012002c6b69251160e40d4248835906b602e4152400980021aec04f40058012170c00480050232001c01784ab084a14f426d40098012001c017855321f6003482a83d5008a0d92006c00921f6146400282f109620464003802f22da01c40124009800a0464003802f00121c2c26185c3095610942a091b28013001c01784b10aa6002482a865f008a005c1ae855a8013001408c8007005e00242898036801300240028553013a000c08e829b002e1324387804f00460be418a87cf0fa21e7c3d88755001a004c00583fd0c5222a406f837506da424a006c001175a32141978b28801300142a982f122ba04640018007005e130c00490550d8227ec8d980450de200d2005c19506c6002c455836721b5002e1b981dc8013000438180050006010c178915d023a0464003802f22da005c26485690562089c01f825b07f200240b682d104f9002600082270ec61e444548b28800b006c0058009000a001c0178e8f0b86415428f866909ee00e2005c007005e001438584c30012045c2e1802b236500260008007005e003400480050006002c003802f0022005c8e8851309ee15ba008c0010022431c77f8861219500462fd90c70b8600048658361086241542348fb9102a063c03e4009800a001c017915d0e221c2c00b80090c1a130c2e1883b20aa1c7c37f82c3078d00260008017000e00bc002870b09861c44001811f0222170c255842520aa01440558541241a147c2ad87810e8219a4022822115c213c48be4005803600242a98743000a43ec28c80030962001c017800b0d4a0042005c00100950026002800b002e0024103908e8013001c01790fb0aa63b6c82a916d023e042c0888441021e000c02182f10d960024310802922e24562004c003008612c43658007005e00b40044025804a44bc2dc400b8002012c002c0050a261b2c003802f0016045c01b851520a900de336842b0c76136a005c0050a260bc4003802f002e002c26492bd023e011424783488017005c0028007005e41540054005802e00143a18e1a806b3b6405b809503a5004e00087b10f3e298c51a832f1439001617884b1000e00bc0028425257a415408f804506fe025c1a2845d200d00160008007005e0014006d37d0222047a002c007005e0014023848f023d00160018043000e00bc00b800d0e0600d430f8629006e00ec0028012807700046868a971ada1e1c60f4037832a0d8c862836d217500d600180170086003425886cb000e00bc004811f005b044422e8459241a17a424b83f3042d00360018043044e000401f800d218a3bec1b590bc804700049d44009803608840048eef2376003200dc0010be500560008ba3150e31e458c8d1b028e100c037401380022eb46428b291aa6051c0c9806f075a4072006c0011a1a2eb464282911651002e289916d0add002600085f32111000e0008007005e002417680030016003434682630d2a006c4288389043e2b7c164812301f1003600581a90006001c017800905da0d6c0068013221a087c00a80370232045c085823d011a4af42af8127006a161424c8001028a087c1ad83eb06b2218c7088023005a06241d78d7c805b00045ab8afb115e0b7c2814023800231e469f8cc105c608ac281401585da0ab408881c906120e7c34483e88027000400480030016003498e80b910a2298c5438acb05f22c1c8828a1d0f9a2002006c007005e0d6c35e800b8002000c00482ed000e00bc77486d700161a34131869500360c3c4288389001a043c979916b0792) (ReplayFast.packedGroup 3 0x1805b004e000c0008013000d000600380010006009c00b8005002a002401880410022003c0138003000a010400880150012197400684a30062000400b92851de6002a002c027000a0054004803105be0004001865d001a4ac47f34007800e029a00bc2f500610056013865700050046001805b0021003e0d9800e80270aac5c94001800229d2008c0011589003e0008aa4801b0004558400b800228d2004c001159100160008aca80070004003802f0012003c0018a8710f6000456482f9003d000e00484af000a001c017800b000200340078d3f18f2000c0048005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41553 : (runProg 6 (evenMask 217) (s41553,get4 s41553 0) p41553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h60 h64 h74 h76 h78 h80 h84 h99 h103 h108 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,Z7491,(R u1 Z3 1)⟩,⟨Z1179,Z4714,Z1179,Z1179⟩,⟨Z2042,Z5523,Z2042,Z2042⟩,⟨Z2846,Z6024,Z2846,Z2846⟩⟩,⟨⟨(R Z166 u12 12),Z3878,Z7625,(R Z166 u12 12)⟩,⟨Z1394,(R (R Z4850 u72 72) u96 96),Z1394,Z1394⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5607 u96 96),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3021 u60 60),Z6496,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4359 u60 60),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 Z1566 29),(R Z5353 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5705 u60 60),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3291,Z6840,Z3291,Z3291⟩⟩,⟨⟨Z988,(R Z4539 u96 96),Z988,Z988⟩,⟨(R u99 Z1848 99),Z5439,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2720 113),(R Z5799 u60 60),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3495,Z7101,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R Z7515 u108 108),(R u65 Z29 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z4796 u60 60) u72 72) u84 84),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2083,(R Z5548 u60 60),Z2083,Z2083⟩,⟨Z2882,(R Z6168 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z259,(R Z4003 u72 72),(R Z7665 u24 24),Z259⟩,⟨Z1418,(R Z4869 u72 72),Z1418,Z1418⟩,⟨(R u45 Z2334 45),Z5641,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3044,(R Z6568 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4409 u60 60),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5372 u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z5723 u96 96),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3325,Z6948,Z3325,Z3325⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4579 u60 60),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5458 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2764,(R Z5815 u60 60),Z2764,Z2764⟩,⟨Z3531,Z7146,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R Z7545 u64 64),(R u65 Z65 65)⟩,⟨Z1307,(R Z4814 u72 72),Z1307,Z1307⟩,⟨(R u122 Z2170 122),(R Z5572 u112 112),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u113 Z2933 113),Z6288,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z306,(R (R Z4037 u60 60) u72 72),Z7706,Z306⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4892 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5658 u96 96) u112 112),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3096,Z6676,Z3096,Z3096⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4458 u60 60),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z5397 u84 84),Z1755,Z1755⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z5746 u96 96) u112 112),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3363,Z7029,Z3363,Z3363⟩⟩,⟨⟨(R Z1118 u24 24),Z4615,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1950,Z5488,Z1950,Z1950⟩,⟨Z2785,(R Z5853 u112 112),Z2785,Z2785⟩,⟨Z3585,(R Z7211 u74 74),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R Z7574 u24 24),(R u65 Z126 65)⟩,⟨Z1363,(R Z4832 u72 72),Z1363,Z1363⟩,⟨(R Z2238 u108 108),Z5589,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u122 Z2990 122),Z6428,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z406,(R (R Z4294 u84 84) u112 112),Z7761,Z406⟩,⟨(R u29 Z1505 29),(R (R Z5322 u84 84) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z5679,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u122 Z3202 122),Z6801,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4503 u60 60),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1818,(R Z5417 u84 84),Z1818,Z1818⟩,⟨Z2662,Z5773,Z2662,Z2662⟩,⟨Z3417,Z7062,Z3417,Z3417⟩⟩,⟨⟨Z1142,(R Z4683 u60 60),Z1142,Z1142⟩,⟨Z1976,Z5504,Z1976,Z1976⟩,⟨(R u103 Z2819 103),(R Z5869 u60 60),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3641,Z7309,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3718,Z7499,(R u1 Z10 1)⟩,⟨Z1183,(R Z4727 u60 60),Z1183,Z1183⟩,⟨Z2046,Z5530,Z2046,Z2046⟩,⟨(R (R Z2866 u24 24) u64 64),Z6064,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3882,(R Z7637 u24 24),(R (R Z190 u72 72) u84 84)⟩,⟨Z1403,(R (R Z4855 u72 72) u96 96),Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z5618,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3029,Z6516,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z541 76),Z4369,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1590 93),(R (R Z5358 u84 84) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R Z5710 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3312 u96 96),(R Z6856 u108 108),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z997,(R Z4545 u96 96),Z997,Z997⟩,⟨Z1856,(R Z5443 u96 96),Z1856,Z1856⟩,⟨Z2745,Z5803,Z2745,Z2745⟩,⟨Z3501,(R Z7106 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z7521 u64 64),(R u1 Z36 1)⟩,⟨Z1254,(R Z4801 u72 72),Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z5553,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2886,(R Z6192 u74 74),Z2886,Z2886⟩⟩,⟨⟨(R Z268 u14 14),(R Z4011 u72 72),(R (R Z7669 u24 24) u108 108),(R Z268 u14 14)⟩,⟨(R u76 Z1442 76),(R (R Z4873 u60 60) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2361 109),(R Z5645 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3048,Z6616,Z3048,Z3048⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4414,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1729,(R (R Z5377 u84 84) u112 112),Z1729,Z1729⟩,⟨(R u49 Z2577 49),(R Z5734 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3331,Z6953,Z3331,Z3331⟩⟩,⟨⟨(R u93 Z1070 93),Z4594,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1928,(R Z5462 u96 96),Z1928,Z1928⟩,⟨Z2772,(R Z5840 u60 60),Z2772,Z2772⟩,⟨Z3539,Z7161,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3800,(R Z7550 u108 108),(R Z87 u74 74)⟩,⟨Z1328,(R Z4819 u72 72),Z1328,Z1328⟩,⟨Z2193,Z5576,Z2193,Z2193⟩,⟨(R u122 Z2975 122),Z6360,(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4042 u72 72),Z7718,(R Z323 u39 39)⟩,⟨(R u93 Z1488 93),(R (R Z4896 u72 72) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2446,(R Z5662 u96 96),Z2446,Z2446⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6700 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z898,Z4466,Z898,Z898⟩,⟨(R Z1761 u97 97),(R Z5401 u84 84),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2640,(R (R Z5750 u60 60) u96 96),Z2640,Z2640⟩,⟨Z3384,(R Z7040 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z1124,(R Z4655 u112 112),Z1124,Z1124⟩,⟨Z1961,Z5492,Z1961,Z1961⟩,⟨Z2792,(R Z5857 u60 60),Z2792,Z2792⟩,⟨Z3596,(R Z7219 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3852,Z7582,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1374,(R Z4836 u72 72),Z1374,Z1374⟩,⟨(R Z2264 u12 12),Z5594,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u122 Z2994 122),(R Z6448 u64 64),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4303 u60 60) u84 84),(R Z7801 u108 108),(R u65 Z447 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5328 u84 84),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2502 49),Z5691,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3234 u64 64),(R Z6811 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z941,Z4510,Z941,Z941⟩,⟨Z1832,Z5422,Z1832,Z1832⟩,⟨Z2675,(R (R Z5780 u60 60) u112 112),Z2675,Z2675⟩,⟨Z3427,(R Z7083 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z1146,Z4690,Z1146,Z1146⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z5510 u96 96),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u103 Z2823 103),Z5956,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3668,Z7314,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R Z7504 u24 24),(R u65 Z19 65)⟩,⟨Z1191,(R (R Z4787 u72 72) u84 84),Z1191,Z1191⟩,⟨Z2050,(R Z5536 u96 96),Z2050,Z2050⟩,⟨Z2874,(R Z6104 u74 74),Z2874,Z2874⟩⟩,⟨⟨(R Z218 u13 13),Z3939,(R Z7644 u24 24),(R Z218 u13 13)⟩,⟨Z1408,(R Z4859 u72 72),Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R Z5622 u60 60),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3033,Z6539,Z3033,Z3033⟩⟩,⟨⟨(R u76 Z548 76),(R Z4379 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5362 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2549 113),(R (R Z5714 u60 60) u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z6868 u64 64) u108 108),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z1004,(R Z4550 u96 96),Z1004,Z1004⟩,⟨Z1871,(R Z5449 u112 112),Z1871,Z1871⟩,⟨Z2749,(R Z5807 u112 112),Z2749,Z2749⟩,⟨Z3510,(R (R Z7111 u24 24) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z7527,(R u1 Z40 1)⟩,⟨Z1278,(R Z4806 u72 72),Z1278,Z1278⟩,⟨Z2136,Z5557,Z2136,Z2136⟩,⟨Z2890,(R Z6212 u74 74),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z290 78),(R Z4025 u72 72),(R (R Z7677 u24 24) u64 64),(R u78 Z290 78)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z4884 u72 72) u112 112),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5649,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u122 Z3080 122),(R Z6640 u108 108),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4422,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1733,(R Z5381 u84 84),Z1733,Z1733⟩,⟨(R u49 Z2590 49),(R (R Z5738 u96 96) u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3337,Z6961,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4601 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z5471,Z1940,Z1940⟩,⟨Z2776,(R Z5845 u112 112),Z2776,Z2776⟩,⟨Z3564,(R Z7202 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R Z7556 u64 64),(R u1 Z91 1)⟩,⟨(R u122 Z1337 122),(R (R Z4823 u60 60) u72 72),(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨(R Z2211 u35 35),(R Z5580 u112 112),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u122 Z2982 122),Z6380,(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z354,(R Z4254 u84 84),(R Z7741 u108 108),Z354⟩,⟨(R u93 Z1493 93),(R Z4900 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5669 u60 60),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6752 u24 24) u74 74),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z904,Z4487,Z904,Z904⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5406 u84 84),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R Z2649 u60 60),Z5755,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3393,(R Z7049 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z1133,Z4666,Z1133,Z1133⟩,⟨Z1967,(R Z5496 u60 60),Z1967,Z1967⟩,⟨Z2809,(R Z5861 u60 60),Z2809,Z2809⟩,⟨Z3617,(R (R Z7234 u24 24) u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z151,Z3861,Z7606,Z151⟩,⟨Z1381,(R Z4840 u72 72),Z1381,Z1381⟩,⟨(R u45 Z2297 45),(R Z5598 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u122 Z2998 122),(R Z6464 u24 24),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4325 u96 96),(R (R Z7822 u64 64) u108 108),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5335 u84 84) u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2508 113),Z5696,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3244,(R Z6819 u24 24),Z3244,Z3244⟩⟩,⟨⟨Z962,(R Z4527 u96 96),Z962,Z962⟩,⟨Z1836,(R Z5428 u60 60),Z1836,Z1836⟩,⟨(R Z2679 u84 84),Z5784,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3462,(R Z7088 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z1167,(R (R Z4697 u60 60) u112 112),Z1167,Z1167⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5515,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2830 103),(R Z5984 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3674,Z7324,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7510 u24 24),(R u65 Z24 65)⟩,⟨Z1198,(R (R Z4792 u72 72) u84 84),Z1198,Z1198⟩,⟨(R u103 Z2059 103),(R Z5540 u96 96),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2878,Z6140,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z232 65),(R Z3993 u72 72),(R (R Z7660 u24 24) u108 108),(R u65 Z232 65)⟩,⟨Z1412,(R Z4864 u72 72),Z1412,Z1412⟩,⟨Z2329,Z5636,Z2329,Z2329⟩,⟨Z3038,Z6552,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4401 u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5368 u84 84) u96 96) u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z5719 u96 96),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3320,(R Z6889 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R Z1011 u24 24),Z4567,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5453,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2756,(R Z5811 u60 60),Z2756,Z2756⟩,⟨Z3524,(R (R Z7117 u24 24) u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,Z7540,(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),(R (R Z4810 u60 60) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,Z5568,Z2151,Z2151⟩,⟨(R Z2916 u58 58),(R Z6248 u24 24),(R Z2916 u58 58),(R Z2916 u58 58)⟩⟩,⟨⟨Z300,(R (R Z4031 u72 72) u112 112),(R (R Z7687 u24 24) u64 64),Z300⟩,⟨(R u29 Z1472 29),(R Z4888 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z5653 u96 96),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3087,Z6656,Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4435,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R Z5386 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2605 113),(R Z5742 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3352,(R Z6977 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z1102,Z4607,Z1102,Z1102⟩,⟨Z1946,Z5477,Z1946,Z1946⟩,⟨Z2781,Z5849,Z2781,Z2781⟩,⟨Z3574,(R Z7207 u74 74),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R Z7568 u24 24),(R u65 Z115 65)⟩,⟨(R u122 Z1348 122),(R (R Z4827 u72 72) u96 96),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u99 Z2230 99),(R Z5584 u60 60),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u122 Z2986 122),(R Z6404 u24 24),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4274 u84 84),(R Z7747 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1500,(R Z5314 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2491 49),(R Z5675 u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3181 u58 58) u64 64),Z6795,(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨Z927,(R Z4495 u112 112),Z927,Z927⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5411 u84 84) u112 112),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R Z2653 u60 60),Z5759,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3399,(R Z7056 u24 24),Z3399,Z3399⟩⟩,⟨⟨Z1137,(R Z4674 u112 112),Z1137,Z1137⟩,⟨Z1972,(R (R Z5500 u60 60) u112 112),Z1972,Z1972⟩,⟨Z2815,(R Z5865 u112 112),Z2815,Z2815⟩,⟨Z3632,(R (R (R Z7277 u64 64) u74 74) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3874,(R Z7611 u64 64),(R Z162 u12 12)⟩,⟨Z1385,(R (R Z4846 u60 60) u72 72),Z1385,Z1385⟩,⟨(R u45 Z2302 45),(R (R Z5603 u96 96) u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3016,(R Z6476 u24 24),Z3016,Z3016⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4347,Z7844,(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5343 u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2514 113),(R Z5701 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3259,(R (R Z6828 u24 24) u64 64),Z3259,Z3259⟩⟩,⟨⟨Z982,(R (R Z4533 u96 96) u112 112),Z982,Z982⟩,⟨(R Z1840 u35 35),Z5434,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u49 Z2694 49),Z5788,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3467,Z7096,Z3467,Z3467⟩⟩,⟨⟨(R Z1172 u24 24),(R Z4703 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5519,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2835,(R Z6004 u108 108),Z2835,Z2835⟩,⟨Z3689,(R (R Z7382 u64 64) u108 108),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,Z7493,(R u1 Z4 1)⟩,⟨Z1180,Z4715,Z1180,Z1180⟩,⟨Z2043,Z5525,Z2043,Z2043⟩,⟨Z2852,(R Z6028 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R Z167 u12 12),Z3879,(R Z7633 u24 24),(R Z167 u12 12)⟩,⟨Z1395,(R (R Z4852 u72 72) u96 96),Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z5608,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3023 u60 60),Z6504,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u15 Z530 15),Z4362,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5354 u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2522,(R Z5706 u60 60),Z2522,Z2522⟩,⟨Z3292,(R Z6841 u108 108),Z3292,Z3292⟩⟩,⟨⟨Z991,(R (R Z4541 u60 60) u96 96),Z991,Z991⟩,⟨(R u99 Z1850 99),(R Z5440 u60 60),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2731,Z5800,Z2731,Z2731⟩,⟨Z3496,Z7102,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,Z7516,(R u65 Z31 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z4797 u72 72) u84 84),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u45 Z2084 45),Z5549,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2883,(R Z6180 u74 74),Z2883,Z2883⟩⟩,⟨⟨Z260,(R (R Z4005 u72 72) u96 96),(R (R Z7666 u24 24) u64 64),Z260⟩,⟨Z1424,(R Z4870 u72 72),Z1424,Z1424⟩,⟨(R u45 Z2335 45),Z5642,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3045,(R Z6604 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4410 u60 60),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1712,(R Z5373 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R Z5724 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3326,Z6949,Z3326,Z3326⟩⟩,⟨⟨(R u29 Z1051 29),Z4582,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,(R (R Z5459 u96 96) u112 112),Z1924,Z1924⟩,⟨Z2768,Z5816,Z2768,Z2768⟩,⟨Z3534,Z7148,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R Z7546 u108 108),(R u65 Z67 65)⟩,⟨Z1309,(R (R Z4815 u72 72) u96 96),Z1309,Z1309⟩,⟨(R u122 Z2179 122),Z5573,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u113 Z2934 113),(R Z6292 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4038 u60 60) u72 72),(R Z7711 u64 64),(R u15 Z308 15)⟩,⟨(R u93 Z1484 93),(R Z4893 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),(R Z5659 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3103 u108 108),Z6684,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4459 u60 60),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R (R Z5398 u84 84) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R (R Z5747 u60 60) u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3373,(R Z7030 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z1119 u24 24),Z4618,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1951,(R Z5489 u112 112),Z1951,Z1951⟩,⟨Z2786,(R (R Z5854 u60 60) u112 112),Z2786,Z2786⟩,⟨Z3586,(R Z7213 u74 74),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3830,(R Z7576 u24 24),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1368,(R (R Z4833 u72 72) u112 112),Z1368,Z1368⟩,⟨Z2243,Z5591,Z2243,Z2243⟩,⟨(R u122 Z2991 122),Z6432,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4295 u84 84) u112 112),(R Z7797 u108 108),(R u1 Z408 1)⟩,⟨(R u29 Z1507 29),(R (R Z5324 u60 60) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),(R Z5688 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3208,(R Z6805 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z933 u84 84),Z4505,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1829,Z5418,Z1829,Z1829⟩,⟨Z2665,(R Z5774 u112 112),Z2665,Z2665⟩,⟨Z3418,Z7064,Z3418,Z3418⟩⟩,⟨⟨Z1143,Z4685,Z1143,Z1143⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5505,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2820,(R Z5870 u60 60),Z2820,Z2820⟩,⟨Z3656,Z7310,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R Z7500 u64 64),(R u1 Z11 1)⟩,⟨Z1184,Z4730,Z1184,Z1184⟩,⟨Z2047,(R Z5532 u96 96),Z2047,Z2047⟩,⟨Z2868,(R Z6076 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z194,Z3883,(R Z7638 u24 24),Z194⟩,⟨Z1404,(R (R (R Z4856 u60 60) u72 72) u96 96),Z1404,Z1404⟩,⟨(R u109 Z2318 109),Z5619,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3030,Z6520,Z3030,Z3030⟩⟩,⟨⟨(R u76 Z542 76),Z4370,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1592 93),(R Z5359 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),(R Z5711 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3313 u96 96) u112 112),Z6857,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z998,(R Z4546 u96 96),Z998,Z998⟩,⟨Z1857,Z5444,Z1857,Z1857⟩,⟨Z2746,(R Z5804 u60 60),Z2746,Z2746⟩,⟨Z3503,(R Z7107 u24 24),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,Z7523,(R u1 Z37 1)⟩,⟨(R u29 Z1255 29),(R (R Z4802 u72 72) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R Z5554 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2887,(R Z6196 u74 74),Z2887,Z2887⟩⟩,⟨⟨Z270,(R Z4014 u72 72),(R (R Z7671 u24 24) u108 108),Z270⟩,⟨Z1443,(R Z4874 u72 72),Z1443,Z1443⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5646 u112 112),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3049,(R Z6628 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4415,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1730,(R Z5378 u84 84),Z1730,Z1730⟩,⟨(R u49 Z2579 49),(R (R Z5735 u60 60) u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3332,Z6954,Z3332,Z3332⟩⟩,⟨⟨(R u93 Z1076 93),Z4595,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,(R Z5463 u96 96),Z1930,Z1930⟩,⟨Z2773,Z5842,Z2773,Z2773⟩,⟨Z3540,Z7165,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3810,(R (R Z7551 u64 64) u108 108),Z88⟩,⟨(R Z1329 u58 58),(R Z4820 u72 72),(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2199,(R Z5577 u112 112),Z2199,Z2199⟩,⟨(R u122 Z2976 122),Z6364,(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4043 u72 72),(R Z7722 u64 64),(R u103 Z342 103)⟩,⟨(R u93 Z1489 93),(R (R Z4897 u72 72) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u64 64),Z5666,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6712 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z900,(R Z4469 u96 96),Z900,Z900⟩,⟨(R Z1762 u97 97),(R Z5402 u84 84),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2641,(R (R Z5751 u60 60) u96 96),Z2641,Z2641⟩,⟨Z3385,(R (R Z7041 u24 24) u74 74),Z3385,Z3385⟩⟩,⟨⟨Z1125,Z4659,Z1125,Z1125⟩,⟨Z1962,Z5493,Z1962,Z1962⟩,⟨Z2796,Z5858,Z2796,Z2796⟩,⟨Z3613,(R (R Z7227 u24 24) u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z7587 u64 64),Z141⟩,⟨Z1375,(R Z4837 u72 72),Z1375,Z1375⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5595 u60 60),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u122 Z2995 122),(R Z6451 u24 24),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4306 u84 84),(R (R Z7802 u64 64) u108 108),(R (R Z455 u74 74) u77 77)⟩,⟨(R u93 Z1533 93),(R Z5330 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z5692,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3235 u64 64),Z6812,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z957,(R Z4515 u96 96),Z957,Z957⟩,⟨Z1833,Z5424,Z1833,Z1833⟩,⟨(R Z2676 u84 84),(R Z5781 u112 112),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3428,Z7084,Z3428,Z3428⟩⟩,⟨⟨Z1147,Z4691,Z1147,Z1147⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5511,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u103 Z2827 103),(R Z5964 u74 74),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3670,Z7316,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R (R Z7505 u24 24) u108 108),(R u65 Z20 65)⟩,⟨Z1195,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1195,Z1195⟩,⟨(R Z2051 u39 39),(R (R Z5537 u96 96) u112 112),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2875,Z6116,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3986 u72 72) u84 84),(R (R Z7645 u24 24) u108 108),(R u65 Z221 65)⟩,⟨Z1409,(R Z4861 u72 72),Z1409,Z1409⟩,⟨(R u109 Z2323 109),Z5623,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3034,Z6540,Z3034,Z3034⟩⟩,⟨⟨Z554,Z4385,Z554,Z554⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5363 u84 84) u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z5715 u96 96),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3317,Z6869,Z3317,Z3317⟩⟩,⟨⟨Z1005,(R Z4551 u96 96),Z1005,Z1005⟩,⟨(R u45 Z1879 45),Z5450,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2750,(R (R Z5808 u60 60) u112 112),Z2750,Z2750⟩,⟨Z3512,(R Z7112 u24 24),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,Z7529,(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),(R Z4807 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2140,Z5558,Z2140,Z2140⟩,⟨Z2891,(R Z6216 u74 74),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z291 78),(R Z4026 u72 72),(R Z7680 u24 24),(R u78 Z291 78)⟩,⟨(R u29 Z1468 29),(R Z4885 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R Z5650 u60 60),Z2382,Z2382⟩,⟨(R u122 Z3082 122),(R Z6648 u108 108),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z830,(R Z4426 u96 96),Z830,Z830⟩,⟨Z1734,(R Z5383 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2602 113),(R Z5739 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3339,Z6966,Z3339,Z3339⟩⟩,⟨⟨Z1091,(R Z4602 u112 112),Z1091,Z1091⟩,⟨Z1941,Z5474,Z1941,Z1941⟩,⟨Z2777,(R Z5846 u112 112),Z2777,Z2777⟩,⟨Z3566,(R (R Z7203 u24 24) u74 74),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,Z7559,(R u1 Z99 1)⟩,⟨(R u122 Z1342 122),(R Z4824 u72 72),(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨Z2212,(R Z5581 u60 60),Z2212,Z2212⟩,⟨(R u122 Z2983 122),Z6384,(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z357,(R Z4258 u84 84),Z7742,Z357⟩,⟨(R u93 Z1495 93),(R (R Z4901 u60 60) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5670,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3158,(R Z6778 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z906,Z4490,Z906,Z906⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z5408 u84 84) u112 112),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R Z2650 u60 60),(R Z5756 u112 112),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3394,(R Z7051 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z1134,Z4667,Z1134,Z1134⟩,⟨Z1968,Z5497,Z1968,Z1968⟩,⟨(R Z2810 u39 39),Z5862,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3618,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z153,Z3866,Z7607,Z153⟩,⟨Z1382,(R Z4842 u72 72),Z1382,Z1382⟩,⟨(R u45 Z2298 45),(R Z5599 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2999,(R (R Z6467 u24 24) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4326 u96 96),(R Z7825 u108 108),(R (R Z481 u12 12) u14 14)⟩,⟨Z1553,(R (R Z5337 u60 60) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z5698 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3246,(R Z6821 u24 24),Z3246,Z3246⟩⟩,⟨⟨Z979,(R Z4529 u96 96),Z979,Z979⟩,⟨Z1837,Z5429,Z1837,Z1837⟩,⟨(R Z2680 u84 84),Z5785,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3463,Z7089,Z3463,Z3463⟩⟩,⟨⟨(R Z1169 u24 24),(R (R Z4698 u60 60) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5516 u112 112),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2831,Z5988,Z2831,Z2831⟩,⟨Z3675,(R Z7335 u24 24),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7511 u24 24) u64 64),(R u65 Z25 65)⟩,⟨Z1199,(R (R Z4793 u72 72) u84 84),Z1199,Z1199⟩,⟨(R u103 Z2062 103),(R Z5541 u96 96),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2879,(R Z6144 u108 108),Z2879,Z2879⟩⟩,⟨⟨(R Z244 u77 77),(R Z3994 u72 72),(R Z7661 u24 24),(R Z244 u77 77)⟩,⟨Z1413,(R (R Z4865 u60 60) u72 72),Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z5637,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3041,Z6556,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z599 76),(R Z4402 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5369 u84 84) u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z5720 u96 96) u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3321,(R Z6903 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R Z1012 u24 24),(R Z4571 u112 112),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5454 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,Z5812,Z2757,Z2757⟩,⟨Z3525,Z7120,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z61,Z3773,Z7541,Z61⟩,⟨(R u93 Z1293 93),(R Z4811 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2157 u58 58),(R Z5569 u60 60),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z6268 u108 108),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4033 u72 72),(R Z7690 u108 108),(R u15 Z302 15)⟩,⟨(R u29 Z1473 29),(R (R Z4889 u72 72) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),(R Z5654 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u122 Z3089 122),Z6660,(R u122 Z3089 122),(R u122 Z3089 122)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4443,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,(R (R Z5387 u60 60) u84 84),Z1750,Z1750⟩,⟨(R u113 Z2612 113),(R (R Z5743 u96 96) u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3355,(R (R Z6981 u24 24) u64 64),Z3355,Z3355⟩⟩,⟨⟨Z1114,(R Z4610 u60 60),Z1114,Z1114⟩,⟨Z1947,(R Z5478 u60 60),Z1947,Z1947⟩,⟨Z2782,(R Z5850 u60 60),Z2782,Z2782⟩,⟨Z3575,(R (R Z7208 u74 74) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R Z7570 u24 24),(R u65 Z117 65)⟩,⟨(R u122 Z1351 122),(R Z4828 u72 72),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u99 Z2232 99),(R Z5585 u60 60),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u122 Z2987 122),Z6408,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4278 u84 84),(R Z7748 u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),(R (R Z5316 u84 84) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z5676,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3182 u64 64),Z6798,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z928,Z4498,Z928,Z928⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5412 u60 60) u84 84),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R Z2654 u60 60),Z5760,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3412,Z7058,Z3412,Z3412⟩⟩,⟨⟨Z1138,(R Z4675 u112 112),Z1138,Z1138⟩,⟨Z1973,(R Z5501 u112 112),Z1973,Z1973⟩,⟨(R u103 Z2816 103),(R (R Z5866 u60 60) u112 112),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3633,(R Z7285 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,(R Z7612 u108 108),(R Z163 u12 12)⟩,⟨Z1386,(R Z4847 u72 72),Z1386,Z1386⟩,⟨(R u45 Z2303 45),(R Z5604 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3017,(R Z6480 u24 24),Z3017,Z3017⟩⟩,⟨⟨Z512,(R Z4350 u112 112),(R Z7848 u64 64),Z512⟩,⟨(R u29 Z1557 29),(R (R Z5347 u84 84) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R Z5702 u60 60),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3260,Z6833,Z3260,Z3260⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4534 u96 96) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1843 u35 35),Z5436,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2708 113),Z5796,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3488,Z7097,Z3488,Z3488⟩⟩,⟨⟨(R Z1173 u24 24),(R Z4706 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2027 103),Z5520,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2840,Z6008,Z2840,Z2840⟩,⟨Z3691,Z7390,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R Z7494 u108 108),(R u1 Z5 1)⟩,⟨Z1181,Z4719,Z1181,Z1181⟩,⟨Z2044,(R Z5527 u112 112),Z2044,Z2044⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6036 u74 74),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z176 76),Z3880,(R Z7635 u24 24),(R u76 Z176 76)⟩,⟨Z1400,(R (R Z4853 u72 72) u96 96),Z1400,Z1400⟩,⟨(R u109 Z2314 109),(R Z5612 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3026,(R Z6508 u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u15 Z531 15),Z4363,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1568 29),(R Z5356 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z5707,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3295,Z6842,Z3295,Z3295⟩⟩,⟨⟨Z992,(R (R Z4542 u60 60) u96 96),Z992,Z992⟩,⟨(R u99 Z1851 99),Z5441,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2734,Z5801,Z2734,Z2734⟩,⟨Z3498,Z7103,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3756,Z7517,(R (R u65 Z34 65) u97 97)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R Z4798 u72 72) u84 84),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u109 Z2110 109),Z5550,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2884,(R Z6184 u74 74),Z2884,Z2884⟩⟩,⟨⟨Z263,(R (R Z4006 u72 72) u96 96),(R (R Z7667 u24 24) u108 108),Z263⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z4871 u72 72) u112 112),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2337 45),(R Z5643 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3046,Z6608,Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4411 u60 60),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1723,(R Z5375 u84 84),Z1723,Z1723⟩,⟨Z2575,(R Z5732 u96 96),Z2575,Z2575⟩,⟨Z3327,Z6951,Z3327,Z3327⟩⟩,⟨⟨(R u29 Z1057 29),Z4583,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1925,(R Z5460 u96 96),Z1925,Z1925⟩,⟨Z2769,(R Z5838 u112 112),Z2769,Z2769⟩,⟨Z3536,(R Z7154 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3797,(R Z7547 u108 108),(R u65 Z68 65)⟩,⟨Z1315,(R Z4816 u72 72),Z1315,Z1315⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5574 u60 60),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2939 113),Z6352,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4039 u60 60) u72 72),(R Z7712 u108 108),(R u15 Z314 15)⟩,⟨(R u93 Z1485 93),(R (R Z4894 u72 72) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5660 u60 60) u96 96),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6688 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z883,Z4462,Z883,Z883⟩,⟨(R Z1759 u97 97),(R Z5399 u84 84),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z5748 u96 96),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3375,(R Z7037 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R Z1121 u24 24),Z4619,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1954,Z5490,Z1954,Z1954⟩,⟨Z2787,(R Z5855 u112 112),Z2787,Z2787⟩,⟨Z3589,(R (R Z7214 u64 64) u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3837,(R (R Z7577 u24 24) u64 64),(R u65 Z128 65)⟩,⟨Z1369,(R Z4834 u72 72),Z1369,Z1369⟩,⟨Z2247,Z5592,Z2247,Z2247⟩,⟨(R u122 Z2992 122),Z6436,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4298 u84 84),(R Z7798 u108 108),(R u1 Z420 1)⟩,⟨(R u29 Z1509 29),(R Z5325 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2499 49),Z5689,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3211,(R Z6806 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z934,Z4506,Z934,Z934⟩,⟨Z1830,(R Z5420 u96 96),Z1830,Z1830⟩,⟨Z2666,Z5775,Z2666,Z2666⟩,⟨Z3422,Z7066,Z3422,Z3422⟩⟩,⟨⟨Z1144,Z4686,Z1144,Z1144⟩,⟨(R u103 Z2007 103),(R Z5506 u60 60),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2821 103),Z5871,(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3663,Z7312,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3724,(R Z7501 u24 24),(R u1 Z16 1)⟩,⟨Z1186,Z4731,Z1186,Z1186⟩,⟨Z2048,(R Z5533 u96 96),Z2048,Z2048⟩,⟨Z2871,Z6080,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R Z7639 u24 24),(R u1 Z195 1)⟩,⟨Z1406,(R (R Z4857 u72 72) u96 96),Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R Z5620 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3031,Z6528,Z3031,Z3031⟩⟩,⟨⟨(R u76 Z546 76),(R Z4377 u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1594 93),(R (R Z5360 u60 60) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R (R Z5712 u96 96) u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z6862 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z999,(R Z4547 u96 96),Z999,Z999⟩,⟨Z1860,Z5445,Z1860,Z1860⟩,⟨Z2747,Z5805,Z2747,Z2747⟩,⟨Z3505,(R Z7108 u24 24),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R Z7524 u108 108),(R u1 Z38 1)⟩,⟨(R u29 Z1260 29),(R Z4803 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),Z5555,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2888,(R Z6204 u74 74),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z281 78),(R Z4015 u72 72),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u78 Z281 78)⟩,⟨(R u76 Z1449 76),(R Z4875 u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2363 109),(R Z5647 u60 60),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3050,(R Z6632 u108 108),Z3050,Z3050⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4418,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1731,(R (R Z5379 u60 60) u84 84),Z1731,Z1731⟩,⟨(R u49 Z2586 49),(R Z5736 u96 96),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3333,Z6957,Z3333,Z3333⟩⟩,⟨⟨(R u93 Z1077 93),Z4598,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R Z5468 u112 112),Z1936,Z1936⟩,⟨Z2774,(R Z5843 u112 112),Z2774,Z2774⟩,⟨Z3542,Z7168,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,Z7552,(R u1 Z89 1)⟩,⟨(R Z1330 u58 58),(R (R Z4821 u72 72) u112 112),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2205,(R (R Z5578 u60 60) u112 112),Z2205,Z2205⟩,⟨(R u122 Z2978 122),Z6372,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4046 u72 72),Z7725,(R u103 Z345 103)⟩,⟨(R u93 Z1490 93),(R (R Z4898 u60 60) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2457 u16 16),(R Z5667 u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6719 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z901,(R Z4470 u96 96),Z901,Z901⟩,⟨(R Z1763 u97 97),(R (R Z5403 u84 84) u112 112),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2644,(R Z5752 u96 96),Z2644,Z2644⟩,⟨Z3386,(R Z7045 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z1127,(R Z4662 u60 60),Z1127,Z1127⟩,⟨Z1963,(R Z5494 u112 112),Z1963,Z1963⟩,⟨Z2802,Z5859,Z2802,Z2802⟩,⟨Z3614,(R (R Z7230 u24 24) u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z147,Z3856,Z7589,Z147⟩,⟨Z1376,(R (R Z4838 u72 72) u96 96),Z1376,Z1376⟩,⟨(R (R Z2267 u12 12) u60 60),Z5596,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u122 Z2996 122),(R Z6452 u24 24),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨Z469,(R Z4310 u84 84),(R Z7807 u64 64),Z469⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5331 u84 84),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2506 113),(R Z5693 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3237,(R Z6817 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z959,(R Z4518 u96 96),Z959,Z959⟩,⟨Z1834,Z5425,Z1834,Z1834⟩,⟨(R Z2677 u84 84),(R Z5782 u112 112),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3430,Z7085,Z3430,Z3430⟩⟩,⟨⟨Z1148,(R Z4694 u112 112),Z1148,Z1148⟩,⟨(R u103 Z2012 103),Z5512,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2828,Z5976,Z2828,Z2828⟩,⟨Z3671,Z7318,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,(R Z7506 u24 24),(R u65 Z21 65)⟩,⟨Z1196,(R (R Z4789 u72 72) u84 84),Z1196,Z1196⟩,⟨(R Z2053 u39 39),(R Z5538 u96 96),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2876,Z6120,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z226 65),(R Z3990 u72 72),(R Z7646 u24 24),(R u65 Z226 65)⟩,⟨Z1410,(R Z4862 u72 72),Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z5624,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3035,(R Z6544 u108 108),Z3035,Z3035⟩⟩,⟨⟨(R Z564 u79 79),Z4386,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5364 u84 84) u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z5716 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3318,(R Z6873 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1009,Z4555,Z1009,Z1009⟩,⟨(R u45 Z1880 45),(R Z5451 u60 60),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2752,(R Z5809 u112 112),Z2752,Z2752⟩,⟨Z3519,(R Z7113 u24 24),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R Z7530 u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),(R (R Z4808 u72 72) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,Z5566,Z2145,Z2145⟩,⟨Z2893,(R Z6220 u74 74),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z293 78),(R Z4027 u72 72),(R (R Z7681 u24 24) u64 64),(R u78 Z293 78)⟩,⟨(R u29 Z1469 29),(R (R Z4886 u60 60) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),(R Z5651 u60 60),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3083,(R (R Z6651 u64 64) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4427 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R Z5384 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2603 113),(R (R Z5740 u60 60) u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3341,(R Z6971 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z1095,(R Z4603 u112 112),Z1095,Z1095⟩,⟨Z1943,Z5475,Z1943,Z1943⟩,⟨Z2778,(R Z5847 u60 60),Z2778,Z2778⟩,⟨Z3570,(R Z7204 u74 74),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,Z7562,(R u1 Z100 1)⟩,⟨Z1344,(R Z4825 u72 72),Z1344,Z1344⟩,⟨(R Z2215 u35 35),Z5582,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u122 Z2984 122),Z6388,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z360,(R Z4266 u84 84),Z7743,Z360⟩,⟨(R u93 Z1497 93),(R (R Z4902 u60 60) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5671,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R (R Z3179 u58 58) u64 64),Z6793,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z907,(R Z4493 u112 112),Z907,Z907⟩,⟨(R u99 Z1799 99),(R (R (R Z5409 u60 60) u84 84) u112 112),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2651,Z5757,Z2651,Z2651⟩,⟨Z3395,Z7054,Z3395,Z3395⟩⟩,⟨⟨Z1135,Z4671,Z1135,Z1135⟩,⟨Z1969,Z5498,Z1969,Z1969⟩,⟨(R Z2811 u39 39),(R (R Z5863 u60 60) u112 112),(R Z2811 u39 39),(R Z2811 u39 39)⟩,⟨Z3619,(R Z7252 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z154,Z3868,Z7608,Z154⟩,⟨Z1383,(R (R Z4844 u72 72) u112 112),Z1383,Z1383⟩,⟨(R u45 Z2299 45),(R Z5601 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3011,(R (R Z6468 u24 24) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4343,(R (R Z7832 u64 64) u108 108),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1554 29),(R Z5338 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R (R Z5699 u60 60) u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3255,(R (R Z6822 u24 24) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z980,(R Z4530 u96 96),Z980,Z980⟩,⟨Z1838,Z5431,Z1838,Z1838⟩,⟨(R u49 Z2682 49),(R Z5786 u60 60),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3464,Z7093,Z3464,Z3464⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z4699 u60 60) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5517,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u103 Z2832 103),Z5992,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3677,(R (R Z7336 u24 24) u108 108),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,Z7512,(R u65 Z26 65)⟩,⟨Z1200,(R (R (R Z4794 u72 72) u84 84) u112 112),Z1200,Z1200⟩,⟨Z2068,Z5542,Z2068,Z2068⟩,⟨Z2880,Z6148,Z2880,Z2880⟩⟩,⟨⟨Z247,(R Z3998 u72 72),(R Z7662 u24 24),Z247⟩,⟨Z1414,(R Z4866 u72 72),Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R Z5638 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3042,Z6564,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4403 u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5370 u60 60) u84 84) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z5721 u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3323,Z6946,Z3323,Z3323⟩⟩,⟨⟨Z1042,Z4575,Z1042,Z1042⟩,⟨(R u109 Z1906 109),(R Z5455 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,Z5813,Z2762,Z2762⟩,⟨Z3527,Z7129,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,Z7542,(R u65 Z62 65)⟩,⟨(R u93 Z1299 93),(R Z4812 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2158,Z5570,Z2158,Z2158⟩,⟨(R u122 (R u113 Z2927 113) 122),Z6272,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z303,(R Z4034 u72 72),Z7691,Z303⟩,⟨(R u29 Z1474 29),(R Z4890 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5656 u96 96),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R u122 Z3091 122),Z6668,(R u122 Z3091 122),(R u122 Z3091 122)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4450 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R Z5388 u84 84),Z1751,Z1751⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R (R Z5744 u60 60) u96 96) u112 112),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3357,(R Z7009 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4611 u60 60),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1948,Z5479,Z1948,Z1948⟩,⟨Z2783,(R Z5851 u60 60),Z2783,Z2783⟩,⟨Z3581,(R Z7209 u74 74),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3826,(R (R Z7571 u24 24) u108 108),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1354 u74 74),(R Z4829 u72 72),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u99 Z2233 99),Z5586,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u122 Z2988 122),Z6412,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4286 u84 84),(R Z7749 u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1502 29),(R Z5318 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R Z5677 u60 60),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u122 Z3195 122),(R Z6799 u108 108),(R u122 Z3195 122),(R u122 Z3195 122)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4501 u60 60),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5415 u60 60) u84 84),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2659,Z5770,Z2659,Z2659⟩,⟨Z3413,Z7060,Z3413,Z3413⟩⟩,⟨⟨Z1139,Z4679,Z1139,Z1139⟩,⟨Z1974,(R Z5502 u112 112),Z1974,Z1974⟩,⟨Z2817,(R (R Z5867 u60 60) u112 112),Z2817,Z2817⟩,⟨Z3635,Z7307,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z164,Z3876,(R (R Z7617 u64 64) u108 108),Z164⟩,⟨Z1388,(R Z4848 u72 72),Z1388,Z1388⟩,⟨(R u45 Z2304 45),(R (R Z5605 u60 60) u96 96),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3018,(R Z6488 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z524 15),(R Z4351 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1564 29),(R (R Z5349 u60 60) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z5703,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3261,Z6834,Z3261,Z3261⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4535 u96 96) u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u99 Z1845 99),Z5437,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2713 113),(R Z5797 u112 112),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3489,Z7099,Z3489,Z3489⟩⟩,⟨⟨Z1175,(R Z4707 u112 112),Z1175,Z1175⟩,⟨Z2030,(R Z5521 u96 96),Z2030,Z2030⟩,⟨Z2841,Z6012,Z2841,Z2841⟩,⟨Z3694,(R Z7489 u24 24),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,Z7495,(R u1 Z9 1)⟩,⟨Z1182,(R Z4723 u60 60),Z1182,Z1182⟩,⟨Z2045,(R Z5529 u60 60),Z2045,Z2045⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6056 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z182 76),Z3881,(R (R Z7636 u24 24) u108 108),(R u76 Z182 76)⟩,⟨Z1401,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1401,Z1401⟩,⟨(R u109 Z2315 109),(R Z5614 u60 60),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3028,Z6512,Z3028,Z3028⟩⟩,⟨⟨(R Z536 u12 12),Z4366,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5357 u84 84),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2525 49),(R Z5708 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3301,(R Z6847 u64 64),Z3301,Z3301⟩⟩,⟨⟨Z993,(R (R Z4543 u60 60) u96 96),Z993,Z993⟩,⟨(R u99 Z1854 99),Z5442,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2743,(R Z5802 u112 112),Z2743,Z2743⟩,⟨Z3500,Z7105,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z7520,Z35⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z4800 u72 72),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u109 Z2115 109),Z5552,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2885,(R (R Z6188 u24 24) u74 74),Z2885,Z2885⟩⟩,⟨⟨Z266,(R (R Z4007 u72 72) u96 96),(R (R Z7668 u24 24) u108 108),Z266⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z4872 u72 72),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2360 109),(R (R Z5644 u60 60) u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3047,Z6612,Z3047,Z3047⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),Z4413,(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1727,(R Z5376 u84 84),Z1727,Z1727⟩,⟨(R u49 Z2576 49),(R (R Z5733 u96 96) u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3328,(R Z6952 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z1065,Z4587,Z1065,Z1065⟩,⟨Z1927,(R (R Z5461 u60 60) u96 96),Z1927,Z1927⟩,⟨Z2771,Z5839,Z2771,Z2771⟩,⟨Z3538,(R Z7156 u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7548 u108 108),(R u65 Z71 65)⟩,⟨Z1321,(R Z4817 u72 72),Z1321,Z1321⟩,⟨Z2189,Z5575,Z2189,Z2189⟩,⟨(R u122 Z2973 122),(R Z6356 u24 24),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4041 u72 72),(R (R Z7717 u64 64) u108 108),(R u15 Z317 15)⟩,⟨(R u93 Z1486 93),(R (R (R Z4895 u60 60) u72 72) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2440,(R Z5661 u96 96),Z2440,Z2440⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6696,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z894,Z4463,Z894,Z894⟩,⟨(R Z1760 u97 97),(R (R Z5400 u60 60) u84 84),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2628,(R Z5749 u96 96),Z2628,Z2628⟩,⟨Z3382,(R Z7039 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z1122,Z4651,Z1122,Z1122⟩,⟨Z1957,(R Z5491 u60 60),Z1957,Z1957⟩,⟨Z2789,(R Z5856 u112 112),Z2789,Z2789⟩,⟨Z3591,(R (R Z7215 u24 24) u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3850,Z7580,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1370,(R (R Z4835 u60 60) u72 72),Z1370,Z1370⟩,⟨Z2253,(R Z5593 u112 112),Z2253,Z2253⟩,⟨(R u122 Z2993 122),Z6444,(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4301 u60 60) u84 84),(R Z7799 u108 108),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),(R Z5326 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2501 49),(R Z5690 u60 60),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R Z3233 u64 64),Z6807,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z936,Z4507,Z936,Z936⟩,⟨Z1831,Z5421,Z1831,Z1831⟩,⟨Z2671,(R Z5776 u60 60),Z2671,Z2671⟩,⟨Z3425,Z7082,Z3425,Z3425⟩⟩,⟨⟨Z1145,Z4687,Z1145,Z1145⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5508,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2822,(R Z5872 u60 60),Z2822,Z2822⟩,⟨Z3665,(R Z7313 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R Z7502 u24 24),(R u1 Z18 1)⟩,⟨Z1187,(R (R Z4786 u72 72) u84 84),Z1187,Z1187⟩,⟨Z2049,(R Z5535 u96 96),Z2049,Z2049⟩,⟨Z2873,Z6084,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z207 1),Z3886,(R (R Z7642 u24 24) u64 64),(R u1 Z207 1)⟩,⟨Z1407,(R (R Z4858 u72 72) u96 96),Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z5621,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3032,(R Z6532 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u76 Z547 76),(R Z4378 u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5361 u84 84),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2532 49),(R Z5713 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z6863 u108 108),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z1003,(R Z4549 u96 96),Z1003,Z1003⟩,⟨(R Z1870 u108 108),Z5447,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2748,Z5806,Z2748,Z2748⟩,⟨Z3506,(R Z7110 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,Z7525,(R u1 Z39 1)⟩,⟨(R u29 Z1261 29),(R Z4804 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2133 u97 97),(R Z5556 u60 60),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2889,(R (R Z6208 u74 74) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z282 78),(R Z4023 u72 72),(R Z7673 u24 24),(R u78 Z282 78)⟩,⟨(R u76 Z1455 76),(R Z4883 u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5648,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u122 Z3079 122),(R Z6636 u108 108),(R u122 Z3079 122),(R u122 Z3079 122)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4421,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1732,(R Z5380 u84 84),Z1732,Z1732⟩,⟨(R u49 Z2588 49),(R Z5737 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3335,Z6960,Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1082 93),Z4599,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R Z5470 u60 60),Z1937,Z1937⟩,⟨Z2775,(R (R Z5844 u60 60) u112 112),Z2775,Z2775⟩,⟨Z3555,(R Z7174 u74 74),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,Z7555,(R u1 Z90 1)⟩,⟨Z1335,(R Z4822 u72 72),Z1335,Z1335⟩,⟨(R Z2210 u35 35),(R Z5579 u112 112),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u122 Z2979 122),(R Z6376 u108 108),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4047 u72 72),(R Z7726 u64 64),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1492 93),(R Z4899 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5668,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6736 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z902,Z4478,Z902,Z902⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5405 u60 60) u84 84),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2647,Z5754,Z2647,Z2647⟩,⟨Z3392,(R Z7048 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z1132,(R Z4663 u60 60),Z1132,Z1132⟩,⟨Z1966,Z5495,Z1966,Z1966⟩,⟨(R Z2808 u39 39),(R Z5860 u60 60),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3615,(R (R (R Z7231 u24 24) u74 74) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z148,Z3857,(R Z7605 u108 108),Z148⟩,⟨Z1380,(R Z4839 u72 72),Z1380,Z1380⟩,⟨(R (R Z2268 u12 12) u60 60),Z5597,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u122 Z2997 122),(R Z6456 u24 24),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z479,Z4322,Z7810,Z479⟩,⟨(R u93 Z1535 93),(R Z5333 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z5694,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3242,(R Z6818 u24 24),Z3242,Z3242⟩⟩,⟨⟨Z960,(R Z4519 u96 96),Z960,Z960⟩,⟨Z1835,(R Z5426 u112 112),Z1835,Z1835⟩,⟨(R Z2678 u84 84),(R Z5783 u60 60),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3460,Z7087,Z3460,Z3460⟩⟩,⟨⟨Z1161,(R Z4695 u112 112),Z1161,Z1161⟩,⟨(R u103 Z2013 103),Z5514,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2829 103),Z5980,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3672,(R Z7320 u24 24),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R Z7508 u24 24),(R u65 Z22 65)⟩,⟨Z1197,(R (R Z4790 u72 72) u84 84),Z1197,Z1197⟩,⟨(R u103 Z2057 103),(R (R Z5539 u60 60) u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2877,Z6132,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z227 65),(R Z3991 u72 72),(R (R Z7651 u24 24) u64 64),(R u65 Z227 65)⟩,⟨Z1411,(R (R Z4863 u72 72) u112 112),Z1411,Z1411⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5635 u60 60),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3037,Z6548,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4395,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5366 u84 84) u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R Z5718 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3319,Z6876,Z3319,Z3319⟩⟩,⟨⟨(R Z1010 u24 24),Z4563,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1894 u39 39),Z5452,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2754,(R Z5810 u112 112),Z2754,Z2754⟩,⟨Z3521,(R Z7114 u24 24),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R Z7539 u108 108),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),(R Z4809 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2149,(R Z5567 u112 112),Z2149,Z2149⟩,⟨(R u49 Z2908 49),(R (R Z6232 u64 64) u74 74),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4030 u72 72) u112 112),(R (R Z7684 u24 24) u64 64),(R Z296 u72 72)⟩,⟨(R u29 Z1470 29),(R Z4887 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),Z5652,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3085,(R (R Z6652 u64 64) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R (R Z5385 u84 84) u112 112),Z1736,Z1736⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z5741 u96 96),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3351,(R Z6974 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z1101,Z4606,Z1101,Z1101⟩,⟨Z1945,(R Z5476 u112 112),Z1945,Z1945⟩,⟨Z2780,Z5848,Z2780,Z2780⟩,⟨Z3572,(R Z7205 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,(R Z7567 u24 24),(R u1 Z102 1)⟩,⟨(R u122 Z1346 122),(R Z4826 u72 72),(R u122 Z1346 122),(R u122 Z1346 122)⟩,⟨(R u99 Z2229 99),Z5583,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u122 Z2985 122),(R Z6400 u64 64),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z366,(R (R Z4270 u84 84) u96 96),Z7744,Z366⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4903 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2490 49),Z5673,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z6794 u24 24),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z926,(R Z4494 u112 112),Z926,Z926⟩,⟨(R u99 Z1800 99),(R (R Z5410 u84 84) u112 112),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2652 u60 60),(R Z5758 u60 60),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3397,Z7055,Z3397,Z3397⟩⟩,⟨⟨Z1136,(R Z4673 u112 112),Z1136,Z1136⟩,⟨Z1971,(R Z5499 u112 112),Z1971,Z1971⟩,⟨(R Z2812 u39 39),(R Z5864 u112 112),(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨Z3620,(R (R Z7271 u64 64) u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z160,Z3873,Z7610,Z160⟩,⟨Z1384,(R Z4845 u72 72),Z1384,Z1384⟩,⟨(R u45 Z2300 45),(R Z5602 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3012,(R Z6472 u24 24),Z3012,Z3012⟩⟩,⟨⟨(R Z483 u12 12),Z4346,Z7835,(R Z483 u12 12)⟩,⟨(R u29 Z1555 29),(R Z5342 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z5700 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3258,(R Z6823 u24 24),Z3258,Z3258⟩⟩,⟨⟨Z981,(R Z4531 u96 96),Z981,Z981⟩,⟨(R Z1839 u35 35),(R Z5432 u96 96),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u49 Z2693 49),(R Z5787 u60 60),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3465,(R Z7095 u24 24),Z3465,Z3465⟩⟩,⟨⟨(R Z1171 u24 24),(R Z4702 u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z5518 u60 60),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2833 103),Z6000,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3679,(R (R Z7342 u24 24) u64 64),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,Z7514,(R u65 Z28 65)⟩,⟨Z1231,(R (R Z4795 u72 72) u84 84),Z1231,Z1231⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5546 u112 112),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2881,Z6152,Z2881,Z2881⟩⟩,⟨⟨Z250,(R Z4002 u72 72),(R Z7663 u24 24),Z250⟩,⟨Z1415,(R Z4867 u72 72),Z1415,Z1415⟩,⟨(R u45 Z2332 45),Z5639,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3043,(R Z6567 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4406,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5371 u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R (R Z5722 u60 60) u96 96),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3324,(R Z6947 u24 24),Z3324,Z3324⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4578 u60 60),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5457 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2763,(R Z5814 u60 60),Z2763,Z2763⟩,⟨Z3528,(R Z7145 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,Z7544,(R u65 Z64 65)⟩,⟨Z1304,(R Z4813 u72 72),Z1304,Z1304⟩,⟨(R Z2159 u58 58),Z5571,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 (R u113 Z2928 113) 122),Z6280,(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4035 u72 72),(R Z7705 u108 108),(R u15 Z305 15)⟩,⟨(R u29 Z1477 29),(R (R Z4891 u60 60) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5657 u96 96),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R u122 Z3093 122),(R Z6672 u64 64),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4451 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,(R Z5389 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2614 113),(R (R Z5745 u96 96) u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3359,Z7022,Z3359,Z3359⟩⟩,⟨⟨(R Z1117 u24 24),Z4614,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1949,Z5480,Z1949,Z1949⟩,⟨Z2784,Z5852,Z2784,Z2784⟩,⟨Z3582,(R Z7210 u74 74),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,(R Z7572 u24 24),(R u65 Z125 65)⟩,⟨Z1360,(R Z4831 u72 72),Z1360,Z1360⟩,⟨(R u99 Z2235 99),(R Z5587 u96 96),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u122 Z2989 122),Z6420,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4290 u84 84),(R Z7758 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1504 29),(R Z5320 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),Z5678,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u122 Z3197 122),Z6800,(R u122 Z3197 122),(R u122 Z3197 122)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4502 u60 60),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5416 u60 60) u84 84),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2660,(R Z5771 u60 60),Z2660,Z2660⟩,⟨Z3415,(R Z7061 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z1140,(R Z4682 u60 60),Z1140,Z1140⟩,⟨Z1975,(R Z5503 u60 60),Z1975,Z1975⟩,⟨Z2818,(R Z5868 u112 112),Z2818,Z2818⟩,⟨Z3637,(R Z7308 u24 24),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3877,(R Z7622 u64 64),(R Z165 u12 12)⟩,⟨Z1391,(R (R Z4849 u72 72) u96 96),Z1391,Z1391⟩,⟨(R u45 Z2306 45),(R Z5606 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3020 u60 60),(R (R Z6492 u24 24) u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4358 u60 60),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5352 u84 84) u96 96),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2519 113),Z5704,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3263,(R Z6838 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z986 u84 84),(R Z4538 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u99 Z1847 99),(R Z5438 u112 112),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2714 113),Z5798,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3493,(R Z7100 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z1177,(R Z4711 u60 60),Z1177,Z1177⟩,⟨Z2041,Z5522,Z2041,Z2041⟩,⟨Z2843,Z6016,Z2843,Z2843⟩,⟨Z3708,Z7490,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41553 ok41553)
