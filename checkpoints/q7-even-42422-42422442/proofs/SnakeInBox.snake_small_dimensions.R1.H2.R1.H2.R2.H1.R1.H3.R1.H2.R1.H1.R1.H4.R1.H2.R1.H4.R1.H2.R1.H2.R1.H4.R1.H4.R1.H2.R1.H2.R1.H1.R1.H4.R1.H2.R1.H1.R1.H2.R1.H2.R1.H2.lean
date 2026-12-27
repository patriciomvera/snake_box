import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s38176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 7674674271766769500168) (lf 57349)) (node (lf 99517413499013) (lf 16912449603) (lf 1153052357631524902) (lf 99517413499013)) (node (lf 680003) (lf 16912449576) (lf 680003) (lf 680003)) (node (lf 139653010940118) (lf 1130517865075179532) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 13356032135) (lf 3359035) (lf 8560226076996030562318) (lf 13356032135)) (node (lf 130303739076749) (lf 954863187500105782) (lf 130303739076749) (lf 130303739076749)) (node (lf 630859) (lf 139652339056726) (lf 630859) (lf 630859)) (node (lf 7047274567) (lf 90170355646496) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3342691) (lf 8781478923887937257494) (lf 1543675923)) (node (lf 65424633258023) (lf 9297861658262689251352) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510223433) (lf 9298077842039919706156) (lf 6510223433) (lf 6510223433)) (node (lf 139654017663150) (lf 1130538757541249062) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 31337759301653) (lf 1143997876692082712) (lf 1071984262045827104) (lf 31337759301653)) (node (lf 1564851) (lf 109961632350236) (lf 1564851) (lf 1564851)) (node (lf 1745049) (lf 9298113881832055013440) (lf 1745049) (lf 1745049)) (node (lf 2023609) (lf 140753058881640) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1204363) (lf 3211543) (lf 8707908112678497615880) (lf 1204363)) (node (lf 127005875364007) (lf 112155286634531) (lf 1153052358839484472) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 109962840309806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942032) (lf 936833944174329870) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 3293509) (lf 1071938082556870676) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 918844288233209928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59929625468997) (lf 918833285130780712) (lf 59929625468997) (lf 59929625468997)) (node (lf 15503777959) (lf 129752774836256) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 3309941) (lf 1153051257046138902) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 819738698689347608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158293) (lf 8265006131814288850990) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1130537659237564472) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876937) (lf 900827138327379996) (lf 1153012775078117412) (lf 10268876937)) (node (lf 4094074925) (lf 9297933718055750565916) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 9372081019704308629600) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 140754334679156) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 1062926485121400844) (lf 4630814725)) (node (lf 57728185999369) (lf 900827139401121836) (lf 8781587036667273412678) (lf 57728185999369)) (node (lf 44535120453701) (lf 105565330604086) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 1130511268542185492) (lf 1892515) (lf 1892515))) (node (node (lf 10537246859) (lf 3440975) (lf 8707691946493453205524) (lf 10537246859)) (node (lf 31339638579221) (lf 1008918473160097859) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323589) (lf 1144024264971190312) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 882795697320525860) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626117) (lf 3359103) (lf 1044926379994693664) (lf 99516339626117)) (node (lf 11511056563710617616424) (lf 7822203197156533583896) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16443416725) (lf 9297978767246163886132) (lf 16443416725) (lf 16443416725)) (node (lf 9298262528114529304756) (lf 140750642962500) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 85835946946058649289785356) (lf 11544059948) (lf 8560226089090658467876) (lf 85835946946058649289785356)) (node (lf 9298023808193998979228) (lf 7896026204447548293148) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810525) (lf 747682759421771784) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 675614713043927048) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 882783596853854222) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 864790095440904244) (lf 1153052362060709992) (lf 11068316684945203691532)) (node (lf 128107132035271) (lf 116561655005256) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 738675561106538518) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154239495) (lf 3391835) (lf 1153055654958497812) (lf 3154239495)) (node (lf 134702591025317) (lf 1008923977362178134) (lf 134702591025317) (lf 134702591025317)) (node (lf 5033746447) (lf 7084360466799689891884) (lf 5033746447) (lf 5033746447)) (node (lf 1135037413930401964) (lf 1130538757407031332) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 84023517546404981246148614) (lf 878300893584719896) (lf 1071964470836232224) (lf 84023517546404981246148614)) (node (lf 499763) (lf 9298023787849274884120) (lf 499763) (lf 499763)) (node (lf 16577650839) (lf 9371954894725486215220) (lf 16577650839) (lf 16577650839)) (node (lf 16577650871) (lf 1044949473161969744) (lf 16577650871) (lf 16577650871))) (node (node (lf 1297089471455658008) (lf 13423108168) (lf 8707691956389057855526) (lf 1297089471455658008)) (node (lf 35738222010401) (lf 8265096193911231774748) (lf 35738222010401) (lf 35738222010401)) (node (lf 16980353237) (lf 1071941932593037320) (lf 16980353237) (lf 16980353237)) (node (lf 17249067201) (lf 1071931485487104008) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 1153022668803866632) (lf 155659)) (node (lf 1026919682631049378) (lf 17047249022) (lf 8781541992974418231352) (lf 1026919682631049378)) (node (lf 1728707) (lf 100067101294636) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600452128) (lf 1130533258238197772) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 9740061028098481635332) (lf 3350935) (lf 6051207677487115059220) (lf 9740061028098481635332)) (node (lf 34637770711055) (lf 900827140743299136) (lf 34637770711055) (lf 34637770711055)) (node (lf 1053954476615417994) (lf 900814488306286632) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 101165472088096) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013707411) (lf 3342697) (lf 7674728322658879438870) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 98966247473176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 9372080991117006307372) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449976913) (lf 1130511270958104632) (lf 7449976913) (lf 7449976913))) (node (node (lf 18143619751945) (lf 13087506460) (lf 1099008059235991584) (lf 18143619751945)) (node (lf 1466539) (lf 123155772080156) (lf 1466539) (lf 1466539)) (node (lf 1646745) (lf 9298167925027583557696) (lf 1646745) (lf 1646745)) (node (lf 16443580601) (lf 1099008061853302892) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597587) (lf 3408153) (lf 9003074032256896827400) (lf 1597587)) (node (lf 1035923583015338118) (lf 117658683621416) (lf 9076689904751377694788) (lf 1035923583015338118)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 1062934733740933134) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 3260743) (lf 6125057704176870785044) (lf 9597722763)) (node (lf 1581229) (lf 963880282359513160) (lf 1581229) (lf 1581229)) (node (lf 100344237589254090412032012) (lf 918834384642424872) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282128667113555558440) (lf 134150821412896) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83418980840614172431630340) (lf 3309943) (lf 891802890870751264) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 1134990677302902808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879364) (lf 9298077843139431333934) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329415221) (lf 891820488761327684) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269787) (lf 954870333855924252) (lf 8707691955289546227748) (lf 1269787)) (node (lf 8389107757) (lf 7895990175650529263644) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 129752774959212) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347516) (lf 5534689829625983565832) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 7674584201973245181964) (lf 13221568645)) (node (lf 3154468875) (lf 963864889196724268) (lf 1153051260267364422) (lf 3154468875)) (node (lf 44535120453641) (lf 117659958689846) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990851) (lf 1130517865612050452) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093899) (lf 3375445) (lf 7674728321559367811092) (lf 112710479093899)) (node (lf 64325255864357) (lf 1135019269370642508) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 1135019264605519912) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 936838887815544859) (lf 8389500973) (lf 8389500973))) (node (node (lf 7822122132367603810436) (lf 3473791) (lf 882806686598234144) (lf 7822122132367603810436)) (node (lf 106115288719541) (lf 6715425574329711493144) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003847) (lf 7822284277342989189172) (lf 65426781003847) (lf 65426781003847)) (node (lf 65428660084791) (lf 1044943972181000219) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 85837127663780156267462668) (lf 11677491246) (lf 9076734923155465437220) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 7527136358968959959068) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 882780298318929928) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 8707538817509052563464) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617434119) (lf 3375413) (lf 1071934784021987342) (lf 2617434119)) (node (lf 11068532865973856010252) (lf 918833290969448500) (lf 1153056760375722092) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 139651399532616) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 882790749182656534) (lf 15638241477) (lf 15638241477))) (node (node (lf 95667109314694) (lf 3539291) (lf 1071939182068498454) (lf 95667109314694)) (node (lf 134702322458773) (lf 1144031966183538774) (lf 134702322458773) (lf 134702322458773)) (node (lf 12322920488879407054862) (lf 8264952087519248678956) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 909415) (lf 1130504672680280102) (lf 909415) (lf 909415))) (node (node (lf 118209782161559) (lf 900803493190197272) (lf 1044943972181000224) (lf 118209782161559)) (node (lf 516147) (lf 7822338305145354944536) (lf 516147) (lf 516147)) (node (lf 14430150857) (lf 8265006136212335362102) (lf 14430150857) (lf 14430150857)) (node (lf 140204310323383) (lf 1130534362313244752) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 417827) (lf 13690830915) (lf 7305793449980110340134) (lf 417827)) (node (lf 1441187619047702560) (lf 9371954881531346681884) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16980353181) (lf 140747891343368) (lf 16980353181) (lf 16980353181)) (node (lf 141304224555201) (lf 6125057697579801018376) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 1153029265873731592) (lf 1138821)) (node (lf 1368103) (lf 95668450738216) (lf 8781587028970692018232) (lf 1368103)) (node (lf 46734412128261) (lf 116559775957036) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401323032608) (lf 698140415144149006) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 9740205152083657170950) (lf 3473729) (lf 738671705165398036) (lf 9740205152083657170950)) (node (lf 11142328850567594852366) (lf 954868679756505152) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551710789) (lf 819750793317302312) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 138001863180320) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465171) (lf 3457393) (lf 8560181045397803286550) (lf 29139004465171)) (node (lf 135802505339063) (lf 112160387203096) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309199059) (lf 9297969756748374245422) (lf 16309199059) (lf 16309199059)) (node (lf 1657385143260479568) (lf 936849887965347896) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10330428900450345598996) (lf 810737553593761820) (lf 140753461166112) (lf 10330428900450345598996)) (node (lf 2056363) (lf 900805692213231644) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 9371909869724328706120) (lf 761931) (lf 761931)) (node (lf 2105529) (lf 1108015258960576620) (lf 2105529) (lf 2105529)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 6051171644292049518604) (lf 1409359877)) (node (lf 22542605918217) (lf 139651063988264) (lf 8781587035567761784900) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 105565196386356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 140754333843470) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3457353) (lf 8781388850795878055956) (lf 1155085)) (node (lf 12282405043) (lf 1135017070347386952) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 1135007169977434152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 135248185573408) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 3219847) (lf 1071946878649925664) (lf 99516339626131)) (node (lf 31339772813337) (lf 6715389545532692463640) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726246480931749908) (lf 9298122879135705120814) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549875) (lf 1130517868833275972) (lf 16980549875) (lf 16980549875))) (node (node (lf 1286299) (lf 1134996726765027356) (lf 7674728330355460833316) (lf 1286299)) (node (lf 12953559197) (lf 7084360458003596869660) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 698136016694919176) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 7231790284410349322248) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 1153035863212032012) (lf 11074183301)) (node (lf 15772000427) (lf 1135014320024813612) (lf 8781713142954398154832) (lf 15772000427)) (node (lf 57729259970569) (lf 109964048269376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 1130533258775068692) (lf 7315726437) (lf 7315726437))) (node (node (lf 13758472325) (lf 3490133) (lf 8560181044298291658772) (lf 13758472325)) (node (lf 93091568025198314593337380) (lf 963886881576763476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 1135024762163740712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 1130531060825522212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309060) (lf 878287699444989976) (lf 1062950674377408544) (lf 7822230220957885309060)) (node (lf 12953526455) (lf 9371756720948718764056) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672326) (lf 7527172400960118521908) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13798700558169410289718) (lf 1130533262130511942) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 990895282651873428) (lf 13087703092) (lf 9003056033251550101540) (lf 990895282651873428)) (node (lf 12953575607) (lf 9298023790048298139676) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 891797947497889800) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106302) (lf 738665108095631368) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134560903) (lf 3506485) (lf 7231862345302922264590) (lf 10134560903)) (node (lf 130303739125901) (lf 954870335466537012) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495625) (lf 138552156323916) (lf 13490495625) (lf 13490495625)) (node (lf 15906676901) (lf 1130531059885998102) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171593) (lf 3440993) (lf 7305649325995941199894) (lf 1171593)) (node (lf 9002839869819446395028) (lf 85772107743256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 9298023798844391161900) (lf 6510223437) (lf 6510223437)) (node (lf 909359) (lf 936839992360697894) (lf 909359) (lf 909359))) (node (node (lf 963853893275631750) (lf 954852741401444376) (lf 1107994367903711264) (lf 963853893275631750)) (node (lf 417835) (lf 9371900836136794882072) (lf 417835) (lf 417835)) (node (lf 1843415) (lf 7896107289032050409536) (lf 1843415) (lf 1843415)) (node (lf 16577896681) (lf 140754334384208) (lf 16577896681) (lf 16577896681))) (node (node (lf 1466531) (lf 14228676692) (lf 1153035864956862502) (lf 1466531)) (node (lf 17248559295) (lf 12080021544) (lf 17248559295) (lf 17248559295)) (node (lf 794719) (lf 1130485979237498892) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 8707601867903835865096) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 8560226073697495678984) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 100066497314856) (lf 9003056044246666379320) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 139649520484396) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 738668412469018638) (lf 15101305041) (lf 15101305041))) (node (node (lf 10268778629) (lf 3178821) (lf 891794094777696276) (lf 10268778629)) (node (lf 11745419407) (lf 1135012670153392192) (lf 11745419407) (lf 11745419407)) (node (lf 59928820162629) (lf 1135002771930857512) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 114359611818016) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190542357) (lf 3178869) (lf 8781587010278994346006) (lf 46731190542357)) (node (lf 100617327796375) (lf 138548666662936) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929188018558074372242) (lf 8264961095818015064110) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 1062950677531951160) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893333) (lf 864776894858919964) (lf 7305658340891777351716) (lf 10268893333)) (node (lf 4362575925) (lf 1144000075715117084) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 9298167931624653324364) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 1130538762373087342) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 882782497342226444) (lf 2483134469)) (node (lf 57727112241161) (lf 819749694678155308) (lf 9076861041537218084932) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 117659824472116) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876131) (lf 1130493676355878932) (lf 1876131) (lf 1876131))) (node (node (lf 9887652997285959254020) (lf 3457357) (lf 9002758786880050085908) (lf 9887652997285959254020)) (node (lf 16308953267) (lf 954875284275494988) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871749) (lf 918844280247222312) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 747687708499165220) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339658901) (lf 3441021) (lf 828753594659684384) (lf 99516339658901)) (node (lf 35737953542185) (lf 9297933715856727310360) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832804037) (lf 7084369478396991160372) (lf 14832804037) (lf 14832804037)) (node (lf 16980549813) (lf 1130533261996294212) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 1335336) (lf 8707755005684329529380) (lf 18143888187405)) (node (lf 16980091061) (lf 9297969746852769595420) (lf 16980091061) (lf 16980091061)) (node (lf 1728667) (lf 85221278220296) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345000124) (lf 8707529810309797806088) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3457325) (lf 6051207674188580175886) (lf 1105927)) (node (lf 1417261) (lf 1144021519413788718) (lf 1153052360450097232) (lf 1417261)) (node (lf 13490512069) (lf 123158187999296) (lf 13490512069) (lf 13490512069)) (node (lf 7852630117) (lf 140747891441684) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093893) (lf 3424599) (lf 8781587009179482718228) (lf 112710479093893)) (node (lf 99517816152213) (lf 1135023667417153620) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449747527) (lf 6715398563727063498796) (lf 7449747527) (lf 7449747527)) (node (lf 139104127393965) (lf 1071946881670430756) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447000599) (lf 89620398538776) (lf 891820483057057824) (lf 47832447000599)) (node (lf 12416622745) (lf 7527136356769936703512) (lf 12416622745) (lf 12416622745)) (node (lf 16577650899) (lf 8265060178308352278580) (lf 16577650899) (lf 16577650899)) (node (lf 17114783975) (lf 1130538759688732742) (lf 17114783975) (lf 17114783975))) (node (node (lf 53328528777241) (lf 12885426211) (lf 1153051257985663012) (lf 53328528777241)) (node (lf 17114325175) (lf 7822338307344378200092) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 1044920334828765192) (lf 15101305037) (lf 15101305037)) (node (lf 17249067261) (lf 891787497707929608) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 8781388847497343172622) (lf 11208351879)) (node (lf 12684992653) (lf 1008905279020490804) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035209) (lf 138552693194836) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 1130538756467507222) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1712269) (lf 3539297) (lf 7305739397988488773654) (lf 1712269)) (node (lf 31339772796967) (lf 7084252369413516525592) (lf 31339772796967) (lf 31339772796967)) (node (lf 794705) (lf 8265042159511796252716) (lf 794705) (lf 794705)) (node (lf 140203773452463) (lf 1062940781927301158) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870385950048390) (lf 1134990677302861848) (lf 1071971067906097184) (lf 963870385950048390)) (node (lf 1548467) (lf 95667980976156) (lf 1548467) (lf 1548467)) (node (lf 15101239497) (lf 8265060184905422045248) (lf 15101239497) (lf 15101239497)) (node (lf 2105591) (lf 1130534363923857512) (lf 2105591) (lf 2105591))) (node (node (lf 88255274414894044227608610) (lf 15033720928) (lf 8781713119864653971494) (lf 88255274414894044227608610)) (node (lf 1153027620231151800) (lf 13690830888) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1040479) (lf 1130504670935449612) (lf 1040479) (lf 1040479)) (node (lf 3318163) (lf 8560036922513145774088) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 8560117987306438590472) (lf 155653)) (node (lf 125906229502117) (lf 16913031292) (lf 7305793459875714990136) (lf 125906229502117)) (node (lf 1614019) (lf 17046683688) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1044920335097200652) (lf 1843297) (lf 1843297))) (node (node (lf 7305658333200028598407) (lf 3391803) (lf 9076861011850404134926) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 1135007172595253302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 614411) (lf 138553498501216) (lf 614411) (lf 614411)) (node (lf 7047274535) (lf 137999715434528) (lf 7047274535) (lf 7047274535))) (node (node (lf 5570207763) (lf 3178857) (lf 9076626829067826954262) (lf 5570207763)) (node (lf 65424633159703) (lf 10200875032) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 9298122878036193493036) (lf 14027432137) (lf 14027432137)) (node (lf 139654017630382) (lf 140748629696550) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 18143619768329) (lf 1144021517937393688) (lf 1108013059601661984) (lf 18143619768329)) (node (lf 1564843) (lf 112160655638556) (lf 1564843) (lf 1564843)) (node (lf 1843401) (lf 9371900858127027437632) (lf 1843401) (lf 1843401)) (node (lf 17248985321) (lf 140754334580840) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1335435) (lf 3277079) (lf 8781695088973470040072) (lf 1335435)) (node (lf 127005875298439) (lf 112163272884264) (lf 7674737355146901635140) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 112161863598126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 1130517865209397262) (lf 942181) (lf 942181))) (node (node (lf 2885787659) (lf 3342661) (lf 1098959680723746836) (lf 2885787659)) (node (lf 12953444525) (lf 954873083104755784) (lf 12953444525) (lf 12953444525)) (node (lf 51132458639373) (lf 954862082686615592) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266164902) (lf 138004547862560) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83417800140907063963435012) (lf 3162487) (lf 747687700647411744) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 900803493189976088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995510293) (lf 9371846805035894243374) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 1130538758749208632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416393365) (lf 918820090991370268) (lf 7305739405685070168100) (lf 12416393365)) (node (lf 4094074909) (lf 6641611578635998052380) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 137998775836694) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 140754334695542) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 1071933684510359564) (lf 9463472261)) (node (lf 1400875) (lf 918828892922937388) (lf 8781695123058330501190) (lf 1400875)) (node (lf 57729259987013) (lf 109963377180726) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 891797948303196180) (lf 1990891) (lf 1990891))) (node (node (lf 11610988683) (lf 3457359) (lf 8781478922788425629716) (lf 11610988683)) (node (lf 64324987412517) (lf 1008918479804039244) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724033677) (lf 954875276826345512) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 1130511269615927332) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670533) (lf 3383707) (lf 1071947978161569824) (lf 117108525670533)) (node (lf 11511025036863824265240) (lf 7895990173451506008088) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134704470204565) (lf 9371765743541136310324) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 140754334285892) (lf 2023543) (lf 2023543))) (node (node (lf 85837127537679366701088780) (lf 11543273516) (lf 8707800041680603316260) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 8264961085922410414108) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1130494775062216712) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529086) (lf 6789077433839769534472) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 891790796242812942) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 864790088998453300) (lf 9076870070726705397868) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 117661166649416) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 747682760361295894) (lf 6778560549) (lf 6778560549))) (node (node (lf 1215997189164187654) (lf 3440987) (lf 828744798566613014) (lf 1215997189164187654)) (node (lf 134702591025301) (lf 1135024764781297750) (lf 134702591025301) (lf 134702591025301)) (node (lf 6375923727) (lf 7527082324569524437036) (lf 6375923727) (lf 6375923727)) (node (lf 9298226494919463764140) (lf 140748495478820) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256777044238889312262) (lf 819738699561877528) (lf 1107993268392067104) (lf 10256777044238889312262)) (node (lf 499755) (lf 9371810764144247308312) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 7527136373262611120182) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 1130531063778312272) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 303139) (lf 13422362691) (lf 8781478932684030279718) (lf 303139)) (node (lf 11806208975238779568160) (lf 9298113862040845713436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 14832803997) (lf 1130534357481406472) (lf 14832803997) (lf 14832803997)) (node (lf 141304358772929) (lf 1098953083653980168) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 548875) (lf 3260681) (lf 7674728314962298044424) (lf 548875)) (node (lf 1026915284114751620) (lf 94560953106467) (lf 1153030368606601272) (lf 1026915284114751620)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348640) (lf 1130534357749841932) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 9740205143286557491204) (lf 3375425) (lf 6789077440436839301140) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 918839882200670272) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 918828887084204072) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 138001057775648) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161191059) (lf 3285391) (lf 8560172038198548529174) (lf 14161191059)) (node (lf 101717107957927) (lf 100065759117336) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 7379508373079091216430) (lf 1728595) (lf 1728595)) (node (lf 7449944145) (lf 891813885987192859) (lf 7449944145) (lf 7449944145))) (node (node (lf 31338296188949) (lf 774708756574732316) (lf 1108015258624950304) (lf 31338296188949)) (node (lf 1466523) (lf 138548935098396) (lf 1466523) (lf 1466523)) (node (lf 1008923978503880856) (lf 9372081002112122585152) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2007225) (lf 1130537662727225452) (lf 2007225) (lf 2007225)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 9076861008551869251592) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 117660831105064) (lf 1153030369411907652) (lf 1035927981061849222)) (node (lf 5839069255) (lf 138550143057966) (lf 5839069255) (lf 5839069255)) (node (lf 843843) (lf 1130533258372415502) (lf 843843) (lf 843843))) (node (node (lf 11476770955) (lf 3293511) (lf 6789140490831622602772) (lf 11476770955)) (node (lf 12886327468) (lf 963880277192015939) (lf 12886327468) (lf 12886327468)) (node (lf 100344827885064449117683724) (lf 954863182198259752) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257865) (lf 138005084799008) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840616371656237060) (lf 3342711) (lf 936838887815544864) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 1143997876691861528) (lf 1515577) (lf 1515577)) (node (lf 12544200348022960848916) (lf 8265096203806836424750) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329169461) (lf 1130512371275055172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 963856087936163868) (lf 8781478931584518651940) (lf 237595)) (node (lf 8389107741) (lf 8264925057125391384604) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 138005084799003) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675216444) (lf 666607513789169672) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 8707691942095406694412) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1008900885470511148) (lf 8707908152260916215888) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 123157516910646) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 1044920335634071572) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 3391829) (lf 8560172037099036901396) (lf 112711552835723)) (node (lf 64325255864341) (lf 1144026468625399884) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 1144026463994478632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 936838892849070116) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230220957885309074) (lf 3506559) (lf 891813885987192864) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 7084360455804573614104) (lf 101717107974297) (lf 101717107974297)) (node (lf 47834326425623) (lf 7896071253637961613364) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975031351) (lf 1044943975603830854) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103914386137229) (lf 13087653934) (lf 1153035864822644772) (lf 103914386137229)) (node (lf 4228309039) (lf 7822284264148849655836) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 882790748243132424) (lf 6241820749) (lf 6241820749)) (node (lf 141304358887615) (lf 8781325793804024987656) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 1107963581577822222) (lf 4764917767)) (node (lf 11611234469) (lf 918833285130903604) (lf 11611234469) (lf 11611234469)) (node (lf 14027399365) (lf 116561923440716) (lf 14027399365) (lf 14027399365)) (node (lf 15638241445) (lf 891797948437413910) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722761) (lf 3318163) (lf 1107967979624333334) (lf 9597722761)) (node (lf 6936804533563976614036) (lf 1135030262339436640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12322920488879407022094) (lf 9297969755648862617644) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7449927727) (lf 1130511269750145062) (lf 7449927727) (lf 7449927727))) (node (node (lf 118209782145171) (lf 918823944382414872) (lf 1062958370958917664) (lf 118209782145171)) (node (lf 516139) (lf 7896125281440327368728) (lf 516139) (lf 516139)) (node (lf 1761493) (lf 7896107283534492270646) (lf 1761493) (lf 1761493)) (node (lf 140204310192311) (lf 1130537660848177232) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351843) (lf 13691805772) (lf 8781532975879558823974) (lf 1351843)) (node (lf 1441187619047669792) (lf 9372080982320913285148) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 9298167940976408625308) (lf 140754333794312) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17248821441) (lf 6789140484234552836104) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 7674737322161552801800) (lf 1204357)) (node (lf 30239724216359) (lf 107214061027368) (lf 1153035866164822072) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 117659287601196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321425) (lf 137998239006734) (lf 15101321425) (lf 15101321425))) (node (node (lf 9740205152083657170948) (lf 3506497) (lf 747678904554356756) (lf 9740205152083657170948)) (node (lf 11142328850567594819598) (lf 954870336271843392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 42336231399437) (lf 900815587817930792) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 108856349032475) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190509587) (lf 3482023) (lf 8707754997987748134934) (lf 46731190509587)) (node (lf 101717107859607) (lf 116558433779736) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 9371756733043346669614) (lf 14295916691) (lf 14295916691)) (node (lf 202317522370640) (lf 1130517868027969592) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10330428900450345582600) (lf 878300893853155356) (lf 1108019656671526944) (lf 10330428900450345582600)) (node (lf 2056347) (lf 918820090991149084) (lf 2056347) (lf 2056347)) (node (lf 1007709) (lf 9298167929425630068808) (lf 1007709) (lf 1007709)) (node (lf 1908921) (lf 1130538762238869612) (lf 1908921) (lf 1908921)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 738667307118886924) (lf 2483101701)) (node (lf 57727112241189) (lf 810742501865848876) (lf 1153035866970128452) (lf 57727112241189)) (node (lf 127008023044231) (lf 109963242962996) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925349) (lf 81366008160276) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888523) (lf 3375437) (lf 9002749779680795328532) (lf 24740957888523)) (node (lf 12148170899) (lf 1144024264971190339) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 1144014369366392872) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 138005219033120) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670547) (lf 3375485) (lf 1098968476816801824) (lf 117108525670547)) (node (lf 35737953558569) (lf 7084324427007554584600) (lf 35737953558569) (lf 35737953558569)) (node (lf 12544308438262509764628) (lf 9371909855430677545006) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443662517) (lf 1044942876092203076) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269907) (lf 1134992876326379548) (lf 8781532974780047196196) (lf 1269907)) (node (lf 16980123837) (lf 7379508363183486566428) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 1130481580922486792) (lf 1826971) (lf 1826971)) (node (lf 139104664527069) (lf 7305577260705321746440) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 8781713105571002810380) (lf 13221666949)) (node (lf 11745452171) (lf 1144021519279570988) (lf 9003074071839315427408) (lf 11745452171)) (node (lf 57729796874249) (lf 112163071557696) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 1130534358286712852) (lf 7852597349) (lf 7852597349))) (node (node (lf 11611119757) (lf 3539285) (lf 8707754996888236507156) (lf 11611119757)) (node (lf 93091568025198314593337364) (lf 1008922871206674499) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 1135030259721961512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 1062939682415673380) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 10939990040) (lf 1071957873766367264) (lf 1237015)) (node (lf 12416639129) (lf 7896026202248525037592) (lf 12416639129) (lf 12416639129)) (node (lf 12617996332616565440534) (lf 7822320306140008218676) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17114783987) (lf 1071965573368102982) (lf 17114783987) (lf 17114783987))) (node (node (lf 990895282651873420) (lf 12215148598) (lf 1153049058962374692) (lf 990895282651873420)) (node (lf 12953575599) (lf 9371810766343270563868) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 1130512367248523272) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 747672307484590088) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208302727) (lf 3522869) (lf 7305649321597894688782) (lf 11208302727)) (node (lf 12684992677) (lf 963869287243235380) (lf 12684992677) (lf 12684992677)) (node (lf 128106595131529) (lf 139651667968076) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 1062934734277804054) (lf 16443547845) (lf 16443547845))) (node (node (lf 1712271) (lf 3473761) (lf 7674584207470803320854) (lf 1712271)) (node (lf 9002857884217955877012) (lf 6346382606463792283672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 663629) (lf 9371810775139363586092) (lf 663629) (lf 663629)) (node (lf 8523735147) (lf 1130517866820010022) (lf 8523735147) (lf 8523735147))) (node (node (lf 963870386017198226) (lf 954870333587488792) (lf 140750776483872) (lf 963870386017198226)) (node (lf 1007659) (lf 9371909843336049639448) (lf 1007659) (lf 1007659)) (node (lf 1761481) (lf 8265042170506912530496) (lf 1761481) (lf 1761481)) (node (lf 2023669) (lf 1062977065811017832) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 14362632278) (lf 8707908129171172032550) (lf 1351717)) (node (lf 12953559225) (lf 12214255656) (lf 12953559225) (lf 12953559225)) (node (lf 8523620447) (lf 85221546655756) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 8781388844198808289288) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 8707800026287440527368) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 107214597963816) (lf 1153049060304551992) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 98967723868206) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821469) (lf 828747553117241358) (lf 17248821469) (lf 17248821469))) (node (node (lf 13490004101) (lf 3195205) (lf 936830091722489876) (lf 13490004101)) (node (lf 16040452263) (lf 1135012667535679552) (lf 16040452263) (lf 16040452263)) (node (lf 44535388872717) (lf 1144009971319816232) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 138002668584992) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801155093) (lf 3195253) (lf 8707908120375079010326) (lf 46732801155093)) (node (lf 105015642742935) (lf 139648178307096) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 9297978763947629002798) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1130533261190987832) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893321) (lf 878307490923020316) (lf 7674593222366639472676) (lf 10268893321)) (node (lf 4362575917) (lf 6715389547731715719196) (lf 4362575917) (lf 4362575917)) (node (lf 778267) (lf 9371954907919625748556) (lf 778267) (lf 778267)) (node (lf 1040507) (lf 140754334629998) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3244321) (lf 891789696731185164) (lf 4630618117)) (node (lf 31338833158153) (lf 878301994438541356) (lf 1153051260133146692) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 123157382692916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 1130494775867523092) (lf 1925351) (lf 1925351))) (node (node (lf 9887797112474035109892) (lf 3490125) (lf 7231952420594004721684) (lf 9887797112474035109892)) (node (lf 8929043885775664726162) (lf 963882481382768716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 954873077803057192) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1130494776941264932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525703317) (lf 3473789) (lf 882796790993436704) (lf 117108525703317)) (node (lf 35737953542169) (lf 7084333434206809341976) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832803989) (lf 7527091336166825705524) (lf 14832803989) (lf 14832803989)) (node (lf 16443547829) (lf 1130534361507938372) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477261) (lf 548904) (lf 8781541981979301953572) (lf 33537319477261)) (node (lf 12684992669) (lf 9371756723147742019612) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 137997836353544) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 8781316786604770230280) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 6789077437138304417806) (lf 1006706695)) (node (lf 24741897609229) (lf 819754099167117364) (lf 8781713156148537688168) (lf 24741897609229)) (node (lf 128106595147973) (lf 138551351017536) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 140754333892628) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 3473751) (lf 8781695095570539806740) (lf 112711552966797)) (node (lf 134702322573477) (lf 1144030864524427348) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436399631) (lf 8264925065921484406828) (lf 5436399631) (lf 5436399631)) (node (lf 1135037413930598604) (lf 1071946879522947108) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47832446984211) (lf 774708756306296856) (lf 936856480001851424) (lf 47832446984211)) (node (lf 12953526425) (lf 7822284261949826400280) (lf 12953526425) (lf 12953526425)) (node (lf 14967038151) (lf 7896161325630509187124) (lf 14967038151) (lf 14967038151)) (node (lf 17114783959) (lf 140750776483867) (lf 17114783959) (lf 17114783959))) (node (node (lf 53330676293661) (lf 12886237248) (lf 1153052357497307172) (lf 53330676293661)) (node (lf 17114325167) (lf 7896125283639350624284) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 1130531058946473992) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002337) (lf 936823494652723208) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 9002749776382260445198) (lf 13355835527)) (node (lf 15906349229) (lf 1135006073083625524) (lf 15906349229) (lf 15906349229)) (node (lf 15638012041) (lf 139652204838996) (lf 15638012041) (lf 15638012041)) (node (lf 1892455) (lf 140747554906134) (lf 1892455) (lf 1892455))) (node (node (lf 1712265) (lf 3162467) (lf 7674674279463350894614) (lf 1712265)) (node (lf 31339772698647) (lf 7379400274593406222360) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395977) (lf 7822338316140471222316) (lf 53331750395977) (lf 53331750395977)) (node (lf 139654017663206) (lf 1130533259983028262) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 1107999865461932064) (lf 1253401)) (node (lf 1548459) (lf 98966515908636) (lf 1548459) (lf 1548459)) (node (lf 1843413) (lf 9298077853035035983936) (lf 1843413) (lf 1843413)) (node (lf 17249001657) (lf 1099005862830047336) (lf 17249001657) (lf 17249001657))) (node (node (lf 88255274378863047984037892) (lf 15033172035) (lf 9003074048749571244070) (lf 88255274378863047984037892)) (node (lf 565315) (lf 14227767336) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 882790748511567884) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 8707610875103090622472) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3178761) (lf 8707691939896383438856) (lf 90119)) (node (lf 125906229436549) (lf 17046986878) (lf 8707746009480191049784) (lf 125906229436549)) (node (lf 1630403) (lf 95669054717996) (lf 1630403) (lf 1630403)) (node (lf 53332689952801) (lf 1130531059214909452) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1122313) (lf 3473723) (lf 1153051256509267982) (lf 1122313)) (node (lf 1433647) (lf 1135007169977540662) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 139653010145376) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 91269867290656) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422740499) (lf 3211625) (lf 1153022669743390742) (lf 3422740499)) (node (lf 93694038668630720082395158) (lf 94568200896536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206733) (lf 9298167914032467279916) (lf 15101206733) (lf 15101206733)) (node (lf 1144045712696983726) (lf 140754334040102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 31338296188951) (lf 10940022812) (lf 140753058463776) (lf 31338296188951)) (node (lf 1564827) (lf 116558702215196) (lf 1564827) (lf 1564827)) (node (lf 15101141145) (lf 9298122889031309770816) (lf 15101141145) (lf 15101141145)) (node (lf 2105589) (lf 1071986464089030764) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597579) (lf 3293463) (lf 1153049057083326472) (lf 1597579)) (node (lf 819750800901554310) (lf 116559171977256) (lf 8560181070686570725444) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 116559910174766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827459) (lf 1044920335231418382) (lf 827459) (lf 827459))) (node (node (lf 5033271307) (lf 3162439) (lf 1107966880112705556) (lf 5033271307)) (node (lf 1433773) (lf 954873077803057219) (lf 1433773) (lf 1433773)) (node (lf 59928551661581) (lf 1008905279020367912) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 130852286480416) (lf 1908841) (lf 1908841))) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 828752495148040224) (lf 83418980732527781374738436)) (node (lf 9076626847213796245654) (lf 918817891967893528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327672045589) (lf 7896125293534955274286) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 140754334187576) (lf 2007157) (lf 2007157))) (node (node (lf 12416393353) (lf 918841536836894748) (lf 7674674287159932289060) (lf 12416393353)) (node (lf 8389107765) (lf 7527055294175667142684) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 137999849668635) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 630578716770140168) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 1107962482066194444) (lf 10000343173)) (node (lf 3154485291) (lf 918841537910636588) (lf 1153049061244076102) (lf 3154485291)) (node (lf 40136939708425) (lf 112162400469046) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 1130512368053829652) (lf 1925315) (lf 1925315))) (node (node (lf 13758472331) (lf 3490127) (lf 1153022669609173012) (lf 13758472331)) (node (lf 64324987412501) (lf 1135019267223158860) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306155323533) (lf 963882476215304232) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 891802896575283236) (lf 8389501029) (lf 8389501029))) (node (node (lf 117110136348821) (lf 3408255) (lf 1107976775717404704) (lf 117110136348821)) (node (lf 11511056563710617518104) (lf 8264925054926368129048) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9003002017000365523092) (lf 7379562419573154644020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975260759) (lf 936857579513495579) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 85837127663781805736280084) (lf 13087637548) (lf 8781587017975575740452) (lf 85837127663781805736280084)) (node (lf 4362592311) (lf 9371765730346996776988) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 828747552714588168) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 7305586267904576503816) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 936826793187606542) (lf 2617368583)) (node (lf 11068532857727317475340) (lf 900818892459933748) (lf 1153052362329145452) (lf 11068532857727317475340)) (node (lf 15638012103) (lf 123158724870216) (lf 15638012103) (lf 15638012103)) (node (lf 15906709733) (lf 1130494776001740822) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222795) (lf 3473755) (lf 891795194289324054) (lf 11745222795)) (node (lf 103915996881045) (lf 1135024762163740739) (lf 103915996881045) (lf 103915996881045)) (node (lf 7449665551) (lf 7822230229749414133804) (lf 7449665551) (lf 7449665551)) (node (lf 1135037413527748780) (lf 140754334023716) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 100615582834835) (lf 878307490654584856) (lf 140750642249760) (lf 100615582834835)) (node (lf 499739) (lf 7822320290746845429784) (lf 499739) (lf 499739)) (node (lf 9076798001593970114710) (lf 7822284278442500816950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 1062963871671484496) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 319523) (lf 13423370312) (lf 9002839861568947552294) (lf 319523)) (node (lf 1441187619047702584) (lf 9298122869240100470812) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 1130537656016338952) (lf 16980353229) (lf 16980353229)) (node (lf 17249050849) (lf 1107960283042938888) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 8560172030501967134728) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 94568939094056) (lf 8560226100085774745656) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 109962706092076) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600452128) (lf 1130537656284774412) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 9740205152082650513412) (lf 3408193) (lf 7674521155976508391444) (lf 9740205152082650513412)) (node (lf 11142328850567594852390) (lf 918841539252813888) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388921925) (lf 1008900880973791272) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 107756703186971) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 8781532967083465801750) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 105563317338136) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839167571) (lf 7896017207143898185774) (lf 5839167571) (lf 5839167571)) (node (lf 7315726417) (lf 891813891691561016) (lf 7315726417) (lf 7315726417))) (node (node (lf 31337759285257) (lf 878296495806578716) (lf 140753326932000) (lf 31337759285257)) (node (lf 2056371) (lf 139648446742556) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 8265060189303468556360) (lf 778333) (lf 778333)) (node (lf 2105577) (lf 1108015258624950299) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1089541) (lf 3490073) (lf 1153051256106614792) (lf 1089541)) (node (lf 8486322024707295297670) (lf 138549404860456) (lf 8560226106682844512324) (lf 8486322024707295297670)) (node (lf 6912925767) (lf 139649654702126) (lf 6912925767) (lf 6912925767)) (node (lf 942147) (lf 1071941932995690510) (lf 942147) (lf 942147))) (node (node (lf 13624254603) (lf 3342663) (lf 7305649324896429572116) (lf 13624254603)) (node (lf 1466419) (lf 1135017068199903304) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 963870381587218472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542600) (lf 135247849324571) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321931657363) (lf 3449251) (lf 1044925280483049504) (lf 86321931657363)) (node (lf 35737953558581) (lf 6420241640352802766872) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509879316) (lf 9298113871936450363438) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936101522781798452) (lf 936856480001851419) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 221203) (lf 963877533110681628) (lf 1153022670682914852) (lf 221203)) (node (lf 12953559221) (lf 9297942725255005323292) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 138005219033115) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 6051198663690790535176) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 8781478918390379118604) (lf 11074117765)) (node (lf 11745468587) (lf 1008913530458210348) (lf 8781695128555888640080) (lf 11745468587)) (node (lf 57729796874309) (lf 138550679928886) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 1130531059751780372) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10537246853) (lf 3424597) (lf 8781532965983954173972) (lf 10537246853)) (node (lf 64324987297813) (lf 963886879429279828) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707800064226900869260) (lf 1008922871206674472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 936838890701586468) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230218758660702340) (lf 3539327) (lf 936849882931986464) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 7379508360984463310872) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 8265006135112823734324) (lf 52232641372183) (lf 52232641372183)) (node (lf 13798732086116386390102) (lf 1130531063107223622) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 846763051944411276) (lf 12080930868) (lf 8707908128071660404772) (lf 846763051944411276)) (node (lf 8523341879) (lf 7896071240443822080028) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1130511267736879112) (lf 8389369941) (lf 8389369941)) (node (lf 140204310388927) (lf 9076473698983914684424) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 6125057700878335901710) (lf 4765048839)) (node (lf 11611234445) (lf 918841538447507508) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035269) (lf 117661435084876) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1130517865746268182) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171597) (lf 3375457) (lf 140747554947094) (lf 1171597)) (node (lf 9002857885867424759972) (lf 1135030259721961539) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712209) (lf 8264961094718503436332) (lf 1712209) (lf 1712209)) (node (lf 1040495) (lf 891803996086911014) (lf 1040495) (lf 1040495))) (node (node (lf 118209782145159) (lf 918817891968114712) (lf 1071965570347876384) (lf 118209782145159)) (node (lf 516123) (lf 9298077831044803428376) (lf 516123) (lf 516123)) (node (lf 14430150809) (lf 7822338321638029361206) (lf 14430150809) (lf 14430150809)) (node (lf 9372058511608756486326) (lf 1130538760359821392) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368227) (lf 14228414548) (lf 8560226090190170095654) (lf 1368227)) (node (lf 1441187618913452064) (lf 11543085096) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1826911) (lf 1130481581190922252) (lf 1826911) (lf 1826911)) (node (lf 1157564759124213952) (lf 7674584199774221926408) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 8781541966586139164680) (lf 1335429)) (node (lf 56628540203047) (lf 98959536488483) (lf 8707908139066776682552) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821471) (lf 738668406630473742) (lf 17248821471) (lf 17248821471))) (node (node (lf 10268778631) (lf 3522881) (lf 828743699054985236) (lf 10268778631)) (node (lf 11745452199) (lf 963875884313002048) (lf 11745452199) (lf 11745452199)) (node (lf 59928551710733) (lf 918829986595848232) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 108862053597216) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801122323) (lf 3506545) (lf 8781541974282720559126) (lf 46732801122323)) (node (lf 135802102669479) (lf 117657945423896) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 7527091332868290822190) (lf 16309215443) (lf 16309215443)) (node (lf 202317522337872) (lf 1044936279022436408) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 84122774184073) (lf 819740898585133084) (lf 140753998102560) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 954848888546983964) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761883) (lf 8265096220299510841420) (lf 761883) (lf 761883)) (node (lf 1153056760913526968) (lf 140754334613612) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 747674506507845644) (lf 4630585349)) (node (lf 31338833174537) (lf 810742495423397932) (lf 8781695121958818873412) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 112162266251316) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990885) (lf 85222083526676) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3391821) (lf 1153011674492731412) (lf 42333143932939)) (node (lf 16308936883) (lf 954875282128011340) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323595) (lf 900825483422728232) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 17181138976) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 3391869) (lf 1107975676205760544) (lf 117110136283283)) (node (lf 35737953558553) (lf 7527046284777389129752) (lf 35737953558553) (lf 35737953558553)) (node (lf 14295916741) (lf 9371954891426951331886) (lf 14295916741) (lf 14295916741)) (node (lf 16980549861) (lf 1130531062973005892) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 1135014318951071772) (lf 7674737337554715590692) (lf 1269899)) (node (lf 12685058221) (lf 7822230220953321111580) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 1130484879457419272) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 7674512142180183867400) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 9076861010750892507148) (lf 13221798021)) (node (lf 15772016811) (lf 878307492130979886) (lf 9076861048134287851600) (lf 15772016811)) (node (lf 12101532530700077006856) (lf 116561118134336) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047258181) (lf 1130537656821645332) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758603405) (lf 3359063) (lf 8781541973183208931348) (lf 13758603405)) (node (lf 93091568025198314593222676) (lf 1008922877850550356) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436432455) (lf 1144037459110920232) (lf 5436432455) (lf 5436432455)) (node (lf 139104127590573) (lf 1130533259848810532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830433718291) (lf 10201096216) (lf 1107986671322202144) (lf 47830433718291)) (node (lf 106115288703129) (lf 8264961083723387158552) (lf 106115288703129) (lf 106115288703129)) (node (lf 12618104422856248672278) (lf 9371846808334429126708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 1130534361642156102) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414155484147122316) (lf 12214362166) (lf 9003074047650059616292) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 7822320292945868685340) (lf 17114341567) (lf 17114341567)) (node (lf 8389369885) (lf 936833943771676680) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 828737101985218568) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 7674584203072756809742) (lf 13355786375)) (node (lf 11611185293) (lf 963877534721294388) (lf 11611185293) (lf 11611185293)) (node (lf 15638077641) (lf 117661971955796) (lf 15638077641) (lf 15638077641)) (node (lf 16443547813) (lf 1071941933532561430) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155209) (lf 3490145) (lf 6789149499130388987926) (lf 1155209)) (node (lf 9002857885867424645268) (lf 6420169582758764707864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 7527172396562072010796) (lf 6510223433) (lf 6510223433)) (node (lf 8523735087) (lf 1044926383417786406) (lf 8523735087) (lf 8523735087))) (node (node (lf 7896026202252887867526) (lf 963859940656201752) (lf 1044949469739221024) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 10469310492) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14430052505) (lf 7822338327135587500096) (lf 14430052505) (lf 14430052505)) (node (lf 16577896633) (lf 1130533264412213352) (lf 16577896633) (lf 16577896633))) (node (node (lf 29140078370853) (lf 14362001475) (lf 9003056034351061729318) (lf 29140078370853)) (node (lf 17248559293) (lf 12885426216) (lf 17248559293) (lf 17248559293)) (node (lf 778327) (lf 738675560435449868) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 1153011673687425032) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 8781587002582412951560) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 109955995164712) (lf 9076861034940148318264) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 100067235512366) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345474257) (lf 1130511268139532302) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13490135177) (lf 3227973) (lf 1044916484389994516) (lf 13490135177)) (node (lf 16040452239) (lf 1135014321366990912) (lf 16040452239) (lf 16040452239)) (node (lf 51132727140365) (lf 819754091852234792) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577781959) (lf 127553751547936) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465157) (lf 3228021) (lf 8781695096670051434518) (lf 29139004465157)) (node (lf 135801968320663) (lf 774702701744554008) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 9371765740242601426990) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 1071957876786708536) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393367) (lf 900809546141335580) (lf 8560036937906308562980) (lf 12416393367)) (node (lf 4362575901) (lf 7895981168451274506268) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 9371909876321398472788) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 1130538762775740532) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3277089) (lf 936825693675978764) (lf 2483200005)) (node (lf 57728185999397) (lf 864785697394393132) (lf 8560226107782356140102) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 138550545711156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 1130504671472320532) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121270128132100) (lf 3539277) (lf 7674674278363839266836) (lf 9887797121270128132100)) (node (lf 1482805) (lf 963882476215304259) (lf 1482805) (lf 1482805)) (node (lf 130305886871693) (lf 1008916274136809512) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 828752501791981604) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 3506557) (lf 891803990382395424) (lf 99516071190661)) (node (lf 31339638497305) (lf 7379481339386699038744) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443416773) (lf 7822239241346715402292) (lf 16443416773) (lf 16443416773)) (node (lf 16443416757) (lf 1130537660042870852) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129505521677) (lf 1597480) (lf 9002902910864219226148) (lf 51129505521677)) (node (lf 16980091053) (lf 7084369465202851627036) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 738675560167014408) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 9002677715489687502856) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3522861) (lf 738668406630514702) (lf 1543577607)) (node (lf 33538124849165) (lf 819754092724666420) (lf 9076861061328427384936) (lf 33538124849165)) (node (lf 110514274869385) (lf 139650862661696) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 85222217744406) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 9076861015148939018260) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 1144030862041055299) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376005647) (lf 9297942734051098345516) (lf 6376005647) (lf 6376005647)) (node (lf 1135037413930598572) (lf 1130534359360454692) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10256632912558071889926) (lf 878296495538143256) (lf 1044942872669356064) (lf 10256632912558071889926)) (node (lf 864792845495992472) (lf 7896071238244798824472) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16577650887) (lf 9371909858729212428340) (lf 16577650887) (lf 16577650887)) (node (lf 17114783927) (lf 140750777180230) (lf 17114783927) (lf 17114783927))) (node (node (lf 53330676293657) (lf 12885450816) (lf 7674674288259443916838) (lf 53330676293657)) (node (lf 1581121) (lf 8265060165114212745244) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1062934733338279944) (lf 15101304989) (lf 15101304989)) (node (lf 141304359002305) (lf 1044909887320227848) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 9076536752677232869390) (lf 11208417415)) (node (lf 15906218125) (lf 1144013272338382900) (lf 15906218125) (lf 15906218125)) (node (lf 8560226109437932765320) (lf 123159664394326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 140747555692566) (lf 7449944167) (lf 7449944167))) (node (node (lf 114358739894408) (lf 3195235) (lf 8560117995003019984918) (lf 114358739894408)) (node (lf 65424767508519) (lf 7526974227183351070744) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436448841) (lf 7896125292435443646508) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696983726) (lf 1130534359494672422) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 18143619768341) (lf 1135014318682636312) (lf 140751447654432) (lf 18143619768341)) (node (lf 1548443) (lf 100066027552796) (lf 1548443) (lf 1548443)) (node (lf 1745097) (lf 7896161332227578953792) (lf 1745097) (lf 1745097)) (node (lf 2023657) (lf 1130537662458789992) (lf 2023657) (lf 2023657))) (node (node (lf 88255274414891845003001860) (lf 15033983072) (lf 9076861025044543668262) (lf 88255274414891845003001860)) (node (lf 581699) (lf 14362001448) (lf 581699) (lf 581699)) (node (lf 17114603743) (lf 1130512367516958732) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 8781397851398063046664) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548871) (lf 3211529) (lf 8781478916191355863048) (lf 548871)) (node (lf 810742502000967812) (lf 17046683715) (lf 8781532985775163473976) (lf 810742502000967812)) (node (lf 1663171) (lf 98967589650476) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 1062934733606715404) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 40134926082057) (lf 3522875) (lf 675621310113693716) (lf 40134926082057)) (node (lf 25841409253391) (lf 1144014371850010678) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 139654889193596) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 137999849668640) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3309929) (lf 7305793441184017317910) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 95667712540696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206729) (lf 9371954890327439704108) (lf 15101206729) (lf 15101206729)) (node (lf 7449976937) (lf 882806692436803640) (lf 7449976937) (lf 7449976937))) (node (node (lf 31337759301641) (lf 10469531676) (lf 1071986461069115424) (lf 31337759301641)) (node (lf 2056383) (lf 117658213859356) (lf 2056383) (lf 2056383)) (node (lf 1843353) (lf 9371909865326282195008) (lf 1843353) (lf 1843353)) (node (lf 2007273) (lf 1130534364192292972) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1335443) (lf 3326231) (lf 8781713103371979554824) (lf 1335443)) (node (lf 1035927981531652258) (lf 116561319460904) (lf 8781541999571487998020) (lf 1035927981531652258)) (node (lf 8412670172895966150788) (lf 117659421818926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827427) (lf 1130531059349127182) (lf 827427) (lf 827427))) (node (node (lf 2885804043) (lf 3211591) (lf 140747420729364) (lf 2885804043)) (node (lf 1581231) (lf 954873085252239432) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114947140) (lf 900819985864507432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047028777) (lf 138004682096672) (lf 7047028777) (lf 7047028777))) (node (node (lf 83418980840616371656237074) (lf 3277175) (lf 882795691481792544) (lf 83418980840616371656237074)) (node (lf 9076653869361651826838) (lf 1008889885857480728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 8265060175009817395246) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 891820483057057819) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 828746454143238280) (lf 954852741669879836) (lf 8560118002699601379364) (lf 828746454143238280)) (node (lf 4094009373) (lf 7822203199355556839452) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 138002668584987) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347548) (lf 8781280757807751200776) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 7305649320498383061004) (lf 11074084997)) (node (lf 7181017131) (lf 954857689941966892) (lf 9076861042636729712710) (lf 7181017131)) (node (lf 57729796874311) (lf 116560447045686) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 936833944576983060) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049483) (lf 3539279) (lf 7305793440084505690132) (lf 95118293049483)) (node (lf 31339638464533) (lf 1135019264605519939) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 1008918473160097832) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 1130512369127571492) (lf 8389501005) (lf 8389501005))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 140748628738080) (lf 6641530511650192507012)) (node (lf 11511056563710483300376) (lf 9371729699350954491928) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1761367) (lf 7527136372163099492404) (lf 1761367) (lf 1761367)) (node (lf 69826975260727) (lf 1130517868967493702) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 85837127663781805736280076) (lf 11678277678) (lf 9002947946860493013028) (lf 85837127663781805736280076)) (node (lf 4362592303) (lf 7379562406379015110684) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 1130504670667014152) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 7674521149379438624776) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764852231) (lf 3522863) (lf 1044913185855111182) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 900827139937992756) (lf 9076897092324469669996) (lf 11068532865973856059404)) (node (lf 13490512009) (lf 138551887888456) (lf 13490512009) (lf 13490512009)) (node (lf 16443580645) (lf 1130504671606538262) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222791) (lf 3490139) (lf 1044917583901622294) (lf 11745222791)) (node (lf 134702859460773) (lf 1135024766928781398) (lf 134702859460773) (lf 134702859460773)) (node (lf 12322920488879407054918) (lf 7896017206044386557996) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1957999) (lf 828753601303609382) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834823) (lf 900809545872900120) (lf 936857579513495584) (lf 100615582834823)) (node (lf 1007677) (lf 9371846792941266337816) (lf 1007677) (lf 1007677)) (node (lf 15101255893) (lf 7896071254737473241142) (lf 15101255893) (lf 15101255893)) (node (lf 140204310323415) (lf 1130533262801600592) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 352291) (lf 13691543628) (lf 1153022670817132582) (lf 352291)) (node (lf 11806208975238779568160) (lf 9371909845535072895004) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 14832738461) (lf 1130538755527983112) (lf 14832738461) (lf 14832738461)) (node (lf 17249050817) (lf 140746615422984) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 8781532959386884407304) (lf 1106053)) (node (lf 8412526040113556504708) (lf 107213926793256) (lf 8707800052675719594040) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 112161729380396) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 140754333827084) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 1153003977911222292) (lf 79791760605869319544422404)) (node (lf 11142328842320922066958) (lf 954868685058244672) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388921869) (lf 1135001672419213352) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927463) (lf 107762541953056) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 3408241) (lf 7674737329858134196246) (lf 1220629)) (node (lf 105015777091751) (lf 109961363914776) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430150867) (lf 8264952088618760306734) (lf 14430150867) (lf 14430150867)) (node (lf 202317522370664) (lf 1130512370469748792) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 31338296188937) (lf 878297595318222876) (lf 1108016358136594464) (lf 31338296188937)) (node (lf 1400987) (lf 810733698323644444) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 9298077857433082495048) (lf 761939) (lf 761939)) (node (lf 17248886969) (lf 1108015261108060268) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 872488965) (lf 3375389) (lf 1153052355618258952) (lf 872488965)) (node (lf 31338833174565) (lf 138551552344104) (lf 8707800059272789360708) (lf 31338833174565)) (node (lf 5839052807) (lf 100067638165556) (lf 5839052807) (lf 5839052807)) (node (lf 106994141370981130044981282) (lf 1130534357884059662) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3408201) (lf 7674584206371291693076) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 1135017065582231619) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 1008906378532012072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 135250333057056) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 3187075) (lf 1062939679260966944) (lf 99516071190675)) (node (lf 31339772813353) (lf 6641602569237720039448) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308434414017740820) (lf 9371900848231422787630) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13724904574675183108148) (lf 936856485035114564) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 221195) (lf 1008895937198424092) (lf 7305793448880598712356) (lf 221195)) (node (lf 12953559213) (lf 9371729701549977747484) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1130480481410842632) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 6789068426640514777096) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 8560226075896518934540) (lf 13221601413)) (node (lf 11611234443) (lf 1135001675037114412) (lf 1153049061915164752) (lf 11611234443)) (node (lf 44535120437257) (lf 139650191573046) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 1062934734143586324) (lf 1876069) (lf 1876069))) (node (node (lf 11610988677) (lf 3473749) (lf 7674737328758622568468) (lf 11610988677)) (node (lf 93089501971846011145191444) (lf 963886874261880899) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132620) (lf 1135023662652096552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 1044925283906158628) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230220957683957892) (lf 734172511369134104) (lf 1044936275599491104) (lf 7822230220957683957892)) (node (lf 106115288719513) (lf 7527082313574408159256) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426780905495) (lf 9298023803242437673012) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386390070) (lf 1062958374113345606) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 990878240020267148) (lf 12080144436) (lf 8781695104366632828964) (lf 990878240020267148)) (node (lf 8523341871) (lf 8265006121918684200988) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 891787497707888648) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099734106334) (lf 1153003977105915912) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9597689991) (lf 3473717) (lf 6789140487533087719438) (lf 9597689991)) (node (lf 15906218155) (lf 954862087988478004) (lf 15906218155) (lf 15906218155)) (node (lf 15638012101) (lf 123158993305676) (lf 15638012101) (lf 15638012101)) (node (lf 15906676933) (lf 1044920335768289302) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026924173) (lf 3408225) (lf 6789140491931134230550) (lf 14026924173)) (node (lf 9002857885867424759956) (lf 1144052856904466556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 8265006130714777223212) (lf 5436448841) (lf 5436448841)) (node (lf 8523735087) (lf 1130512369261789222) (lf 8523735087) (lf 8523735087))) (node (node (lf 819738705199775878) (lf 918841536568459288) (lf 1098987168514752544) (lf 819738705199775878)) (node (lf 1007679) (lf 9371864807339775852568) (lf 1007679) (lf 1007679)) (node (lf 15101255881) (lf 7822320312737077985344) (lf 15101255881) (lf 15101255881)) (node (lf 17249001717) (lf 140751447654427) (lf 17249001717) (lf 17249001717))) (node (node (lf 1400995) (lf 14227767363) (lf 8781587019075087368230) (lf 1400995)) (node (lf 12953575609) (lf 11677319208) (lf 12953575609) (lf 12953575609)) (node (lf 6510338135) (lf 1130484879725854732) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 8560027915313891016712) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1153030365385375752) (lf 1597573)) (node (lf 56628003266567) (lf 98966985670696) (lf 8781695115361749106744) (lf 56628003266567)) (node (lf 117111747322053) (lf 138550008840236) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490641) (lf 738675560569667598) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13490004103) (lf 3547567) (lf 882786895388737556) (lf 13490004103)) (node (lf 12819226791) (lf 963877535526600768) (lf 12819226791) (lf 12819226791)) (node (lf 51132727140421) (lf 1008901980485435432) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577847527) (lf 138001997414432) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004497941) (lf 3539313) (lf 8560226081394077073430) (lf 29139004497941)) (node (lf 135802102669463) (lf 123155503644696) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 7896026214343152943150) (lf 14430134419) (lf 14430134419)) (node (lf 202317388120144) (lf 1130531062167699512) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 101715094462613) (lf 864780749122306076) (lf 6789149506826970382372) (lf 101715094462613)) (node (lf 1548349) (lf 1008892084880736284) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 9298113888429124780108) (lf 778323) (lf 778323)) (node (lf 2056315) (lf 1130537662861443182) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 828739301008474124) (lf 1409392645)) (node (lf 57728185999399) (lf 878300894926897196) (lf 1153049061109858372) (lf 57728185999399)) (node (lf 963880284776317062) (lf 116560312827956) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876163) (lf 137998641659924) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3440973) (lf 6789149498030877360148) (lf 42334217805837)) (node (lf 12282388627) (lf 954875276826345539) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082829) (lf 1008911876090232872) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 17181925408) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657349) (lf 3416479) (lf 140748494503968) (lf 86321931657349)) (node (lf 31339772715033) (lf 7822194189957278826520) (lf 31339772715033) (lf 31339772715033)) (node (lf 14295916693) (lf 9372080992216517935150) (lf 14295916693) (lf 14295916693)) (node (lf 16980549845) (lf 1062957274601717828) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 1144021518205829148) (lf 8560181053094384680996) (lf 1286173)) (node (lf 12685058205) (lf 8264952078723155656732) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 1130485978969063432) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 8559955857719852957704) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7231862348606289805445) (lf 3440941) (lf 6051198666989325418510) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 1144009973803499566) (lf 1153051260938453072) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 117660629778496) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 1130538756333289492) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758734477) (lf 3408215) (lf 8560226080294565445652) (lf 13758734477)) (node (lf 101716973740197) (lf 1135023665269669972) (lf 101716973740197) (lf 101716973740197)) (node (lf 6376005703) (lf 1144052852273938472) (lf 6376005703) (lf 6376005703)) (node (lf 130307497500845) (lf 1071946878649925659) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830433718279) (lf 13087473688) (lf 140749836845088) (lf 47830433718279)) (node (lf 12953526453) (lf 7379562404179991855128) (lf 12953526453) (lf 12953526453)) (node (lf 14430134471) (lf 7822338320538517733428) (lf 14430134471) (lf 14430134471)) (node (lf 16577880247) (lf 1130537660177088582) (lf 16577880247) (lf 16577880247))) (node (node (lf 35736342732825) (lf 13087719478) (lf 9076861023945032040484) (lf 35736342732825)) (node (lf 12819292335) (lf 9298059818845317169180) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 1130517864806744072) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 882780298318970888) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 8560027918612425900046) (lf 10134610055)) (node (lf 15906218149) (lf 1008905283517022260) (lf 15906218149) (lf 15906218149)) (node (lf 14027399305) (lf 123159530176596) (lf 14027399305) (lf 14027399305)) (node (lf 15369543845) (lf 1130534358420930582) (lf 15369543845) (lf 15369543845))) (node (node (lf 14026907785) (lf 3514795) (lf 8707610882799672016918) (lf 14026907785)) (node (lf 1499191) (lf 6641530511643681980440) (lf 1499191) (lf 1499191)) (node (lf 663625) (lf 7896107278036934131756) (lf 663625) (lf 663625)) (node (lf 140203773485231) (lf 1130531060959739942) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870386017198214) (lf 1008913529116033048) (lf 1062963868517138464) (lf 963870386017198214)) (node (lf 1564861) (lf 94568469331996) (lf 1564861) (lf 1564861)) (node (lf 1761433) (lf 7896125303430559924288) (lf 1761433) (lf 1761433)) (node (lf 17249001705) (lf 1071984265065775208) (lf 17249001705) (lf 17249001705))) (node (node (lf 88253503491431971867082756) (lf 14362894422) (lf 1153049059096592422) (lf 88253503491431971867082756)) (node (lf 17248559289) (lf 13422362664) (lf 17248559289) (lf 17248559289)) (node (lf 8523604055) (lf 1130494775330652172) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 6789149491433807593480) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3162391) (lf 1153035862943596552) (lf 1597575)) (node (lf 100617059360903) (lf 109964249595944) (lf 1153051259327840312) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 105564793733166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821457) (lf 891797947900542990) (lf 17248821457) (lf 17248821457))) (node (node (lf 900803497552822404) (lf 3260741) (lf 1062930883167911956) (lf 900803497552822404)) (node (lf 131403384938639) (lf 1144021520621748288) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 900818886352863272) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 138004279394336) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509573) (lf 3277173) (lf 9076861016248450646038) (lf 46731190509573)) (node (lf 7010591510958326464662) (lf 810731499300388888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 7822284274044454305838) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 1130534360702631992) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 900805692213452828) (lf 8707610890496253411364) (lf 101715094446217)) (node (lf 8389140541) (lf 8264916049926136627228) (lf 8389140541) (lf 8389140541)) (node (lf 679963) (lf 9371954912317672259668) (lf 679963) (lf 679963)) (node (lf 2089211) (lf 140753864188020) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 1044912086343483404) (lf 4630683653)) (node (lf 57727112224777) (lf 878307491996762156) (lf 8707800060372300988486) (lf 57727112224777)) (node (lf 1646665) (lf 139650057355316) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 882790749048438804) (lf 1892547) (lf 1892547))) (node (node (lf 9887797121271134789636) (lf 3359055) (lf 8560117993903508357140) (lf 9887797121271134789636)) (node (lf 31339638579237) (lf 1008918477656555596) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510062301381) (lf 1135017065582231592) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501035) (lf 1130504672546062372) (lf 8389501035) (lf 8389501035))) (node (node (lf 117110136316053) (lf 3539325) (lf 936839987327189024) (lf 117110136316053)) (node (lf 35737953443865) (lf 7527055291976643887128) (lf 35737953443865) (lf 35737953443865)) (node (lf 14295802005) (lf 8264961099116549947444) (lf 14295802005) (lf 14295802005)) (node (lf 139104664330421) (lf 1130538759554515012) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 33537050976269) (lf 11543085091) (lf 1153030367264423972) (lf 33537050976269)) (node (lf 16980091037) (lf 7527091322972686172188) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956932425629850) (lf 1130493675550572552) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 1153002877594271752) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 747675606019473422) (lf 2617319431)) (node (lf 59926403915789) (lf 878301994975412276) (lf 1153051262549065832) (lf 59926403915789)) (node (lf 14027399367) (lf 112163608428616) (lf 14027399367) (lf 14027399367)) (node (lf 7852564549) (lf 137998775877654) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3359067) (lf 1153051256911921172) (lf 1171471)) (node (lf 101716973625493) (lf 1144030866671910996) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449747471) (lf 9371729710346070769708) (lf 7449747471) (lf 7449747471)) (node (lf 1067481769849749676) (lf 1130537657895387172) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10256777027746147745798) (lf 810737553325326360) (lf 1062957271447273504) (lf 10256777027746147745798)) (node (lf 516157) (lf 8265006119719660945432) (lf 516157) (lf 516157)) (node (lf 14430036119) (lf 9298167918430513791028) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 140754334302278) (lf 16577781943) (lf 16577781943))) (node (node (lf 1297071879269613592) (lf 13087801408) (lf 8560118003799113007142) (lf 1297071879269613592)) (node (lf 35738356228129) (lf 9298077833243826683932) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832804045) (lf 1130533257969762312) (lf 14832804045) (lf 14832804045)) (node (lf 17249067233) (lf 1062924286098145288) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 1153011674090078222) (lf 13355901063)) (node (lf 103915460010125) (lf 878307492667850806) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 138552827412566) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 140754333909014) (lf 7986815079) (lf 7986815079))) (node (node (lf 1204243) (lf 3309923) (lf 8707691947592964833302) (lf 1204243)) (node (lf 65424767508503) (lf 7822122132363240767512) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223437) (lf 8265060173910305767468) (lf 6510223437) (lf 6510223437)) (node (lf 131407344877742) (lf 1130537658029604902) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13745439023113) (lf 1144003925751349272) (lf 1062977062656868384) (lf 13745439023113)) (node (lf 2056381) (lf 105563585773596) (lf 2056381) (lf 2056381)) (node (lf 14295834777) (lf 8265096213702441074752) (lf 14295834777) (lf 14295834777)) (node (lf 16577798329) (lf 1130538761970434152) (lf 16577798329) (lf 16577798329))) (node (node (lf 88255274414894044026257412) (lf 16912769148) (lf 1153051258119880742) (lf 88255274414894044026257412)) (node (lf 614467) (lf 15033172008) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 936833944040112140) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 1153012773199069192) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p38176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f2e02e81610006023a9e4c18322554f1e18193b0a75710fc22c86a90caa46c2454d3ab11514f16344854f08614f0e9ce8061120e023c9e0c8eb10194efe0cd93bd80e2027a193c69d00ea10ea192c32507020c9a0afc06302bd4eee03180a100194d260f19348a76307949d853b98abe10ea9dbc013001e05ba9dac00f02e14ece0f2823504324dd404753b18d0601a410d53af880a10d29d6c1e50202060417d821b02c2212c9d5c90b10450bd603d843885e30bd41bc82f0a5ab020496a4d4f8aba10d2670cceb1a9e0ea46704ceb873e0e641cd8cea82ef16a42d183d90fa505ce0bb801b02e54ea63ae9316a74f4e9c9d4912d0476453a9d4c23f048244929d3cfdd1faa08f47e853a59f563f8c1668fd0a74707ac02682068dcb008406492948dc31b9431986e0a7430dfc1bb87db0fa94e7e49d88599226216242ec89710b94e7634086a8a737091414849358cee083a188c291126a24dc430430d86220c341ca539987ae0c7a9cbc10702e14e5631886330df94e463cf870090ab4e4442a41fb83c600e412f81faa727041c0a6535d86ea4d744995391926e2512116c69f04594e3e4a6888786ea225c44343098612251c43bc92d10ed4e362f183ec83a706c40e945118a221c8a48dc93112354e2e0f7824f00554e2617e821aa70f0a1437f5385803a19329c1c69b0dfd4e0614d86fea6ff100c211801109114df61fe806d0861247e485891ea6f70ac41ca537983da1a6c326537784364dd63818804a6e70234420c84126e324c4403536f8e06240a9b6c453088e374a9b5cf21058e39529b4c52926cf24e4466c92d11994a0e3cc9282a6cb100c2389363809210929b0c64d0f421c7c2df535f801a20fc49787eea6bb250c440535b878e0f923fdc9350ff623bc3055359873e1ea23d3c5c70f4d4d5e1fd8412a6ab24bc45253538b5616f4265535185fa329a9a7c1e303f51ea63cc87a8a69b06240c1818f21151e9e3cc87a6a6970fec32a844d08254d261638657007a07f29a3c343268b211c497887aa6871cfc3dc5341820e052299fc4810b8a12a2998d3310c154cf63cf85ff0ed61f4a985c3c726154cee1d486cd0f594ce6306933187d21eee47a88f7112516463cf83d50bfa1f8c3e986970766176c3dd86b102a112c62fe9330895712ac2c884b0a66f170c30353358f3a178439b87bca66717443639282a6631e7c3f1932f87aa1f5238dc5e50f7505463ce87b90f761c6c336864c8297052c0098150a65b07ac023867505c20832995c05308411fd600687f38fea1fca994c6b709114c9e3cf87530fa616b439153258c1a1f1c991d27f11d920ae496882aa6430f6c3eb531f8cd2107a98ec66b0d594c6e0f6831304554c6632b81faa5e3101497853038d424c0a98bc3d90fa14c562ae843aa62707b434a82288c471d4431186a8a623177c267530f85620c82986c05302994c2e1cf83e885cf19cc02a827305ce083a43ed2fb10f94c264978902a60f041c0ba5305873649e23ebc79f0fad21fe485887ea5ef101497b530388be4baa490c40303d60154015481b9262206a3fcc7f9124138b67178e2d0b7d4c0697d8904a5ff19dc02a8422a5fb23ac45052fb9262210297cc32d163d4bde2af845f086d4bd623092f38d264baa978c55f08be10ea977c109072902be0da80ae852f0a5c14a8394a5db101421b52eb880a10e2974c40525d14a2e010817891874a2c46152e98d4210e2973c1ed04594b961dd81d0917f22fc4a188ec83a3178c0e852e3880a10f2970d2cb0c194b7e20286a108794b260d892c8a5bb07b4350822c902b249440a52c783624b1a96dc943117d2076485881c90e717642654803900621ca96cc79d0f754b5e498889aa5ab1a8411552d391da23564a188d4a5a320c447747ff8ffe230a967c26311de4b3649b8854a5974a0447748dd91ee23723fec7fd11b14afe0d892bea593179c963c3b103a54b1645088eb108920de2f38836a58721b44968832a4f718bc93d8898a57f17a495f47d18f3e1f42960c89b1262241295fc3bf03a525064a08712a57b21b44968938a57718c431986faa573200449e52b7926a1b243fd890f0e2d25064a0894312194ad695086c912761c4c488c7ff12214a861d392a0a56749fc49952b18f3617e437687c0a55f07bc0f88394a4f31e6c3769278a55b1e741de86d90f794a463cc9290a5270f1494952aba5360f9a428c88d106324dc41847f1a5360f92125c7f110a2092a435c93710d54aa620384090b7d4a9e286852ca54b14342aa52a38d92099a950c5d50d921eb294fc2b104992f5e1cf839d17ad093612683b507294a760d585d503894a6e940888ca5332e045878c33252f0edc09c83eca52b074c0e783b702994a4e1578308a52317543d5528f8ce61092381c92f108d1c06380863b0e054a364a683e5112b200c44a48679006219a47dc7f111f618ba945c91312914a264a488639226218a943c90d10bf250c42f5285820e00aa941c7130f5a243c940c937126949fe4a18940a4fb1644274527b925e23ea93cc3c90bf21f1c93bc3e924eb25044a1888a906f06c406d83bb03a520064008836a4e713e4938c5f10c1907460d8813b03a10fb60d881d087d70fb41af83eaa4df06ac2e4839d03b60712308c6f10e29183e308858d0c1d49b619a83c507d549ae35d838f0b7d) (ReplayFast.packedGroup 6 0x104a454c5ff2641226e2f993248827469485791c1236a1a040ce8413088646c49e691c71136066c87981010ea2513a413c23727c11d4638c82ff0a9e05843a893ff104d226e85791a5033a47048da844323624f348e382cb05e20124201843f1d9603d4824912b03722bdca0a81cf0bce108220ac073013d104e8d290af238246d4340819d1d9a3b2445490f3033622ac8d886551a9e466c11b91c3273a00fc1fe8905120624c4497889b114a104c20a84310a46147c2fa848111b3168446c8554a38708dc0498feda6de1aa26a7c19d115243cc03891b5124e232e4659074924f03c40ce48cb83da4fc427282290d364712455c19d279a11c4a0e48a9a34a42bc8da819d020222a48e488ab233601cc46548aba38208dc45548cba36a1a7c46548a987fa22a2465c1ed28a922ae8e088ab27c251448e4482385fe153c6b5419da3823fb40ce824127ad1b960f683150d3e089a115c1ed045608a41858296887b179c372443583da4fe20cecfed2382067421f8451089646c48da8403086a016402f805d233643cc35093b8886b3fb48e0819d08a246c4201844b236a10fc411853f00a6109431c86310cde19cc8e191c7086a151c2ae855f239243cc33f843d0e321d44493890b10964ec48cd870701024f948e248239fda47040ce84512362112c8da843f1046157c201944c90473fb485780312382067422591b5087e43cc080817f1196151c2ae91c9087a0584411890b10964ec4974919a919747047f6819d089646d422891b1087e353c8e492d50102466c46593c6a5ab47047f6819d089646d421f84512362100c21b4d4f8806242634e8d4e9197211c4978805011120364778623926e232a18bc85107c508b603f92de833b3fb48e09453033a151c2ae855f239243cc21e822d1112203c4138316887b0bdc181942323350c5e9e493ca845b19fc311419da8a63fb41169449045a514c7f691c125aa43cc0ce8317239219fc9fd807f23824c1c17b8313233607949f4821a862f0674a2992d521e601fc1168fed062e4ff4a2b419da8a64b54879807f045a067420291c1101e203421e888911d6466c484884d03ca1a0c10d82f702ea004c35493ab0c9e194c32a91c727ba46c2a2cc52728570fec20a53e9909e222448486a90ca6516a96acfed25aa4f24a2b52d5845a470440688eb109a10f48cd93c70f02472221ec80f111224241169453080a47040f680810d4210ec96a8315285508b68d293e928a610147f691c1101e10f4444805900be017402d8909233643cc83a86a1053210ec116942a887b514c20291c1101e203444488eb1212213421e807f28b2472433f80932756466c350843aa8b3470434e8563275619f434191c528b2466aa2ec1e5043510f640688eb109a203c444890928a610148e090f32822466c04086a1087a10eca15d42b239150460f28683282110f621e9453a36a4f54a29545b8f16471aa2cc29b04594ff698393fca7d33fb49f4945780023fb2a2ad3f10451514e8d28fed28a6222440793e90001514e8e08909287e5112116c07d03da0c7411653f185320a6c9f854518ee6471a311c9091256188aa23c1ed288d10f634e84050879513e8e487792395513603f8436a893017ca2481ed233510f6040843ca897168446cc8d9125a238aa24c05f00ba466c879944786264b52a22d1c70f0a472aa21c52b119624dca20c8ef0c0d50fe329939ca7f31a7c9fc53fba15e00c49fd808ea87b4b049ce542b8cfe4eaa0cfc19f285550ee427862f11122402a06c07f281950e629b85be8ac7101403f856308754eb603493ac887310140408438a86f1a3c3565435831a0b2ca1854338cbe149c3975431846a0bf49a38092903324bc40c542f804203a2a16c1a12857011404f53eb8cd24faaa03c06d280d50a62fe8620a7d714fc9f54881928622041ba5405a80a4d948d848ad87fa203c406888911d622b4426843102b24fba321c6430dfd22a62a782ff1151509e17d93eea84b101434984690871508e0f692d4a8431d84192541f832a027aa0ed0af234a471c17882cb1699506e857817d225550662018424a82f42bc0c5912aa80f4fbc04982f7280e4722a0ac5e3039d504e31986fe903f24bc40f541185f6086aa04c403009e5022a02c53f0a8250148d8409383ca024a93dc6af24f5503e0808160a81b1a4c20284652771502e14c9312a7b318fc320802a91570ff418193c527de4f644555409898e108aa03c56102e94c56202869108ca4c52a02c65f238d500e3a9864ca803116c35653ff911224aa47ec93111fa18ba450c1ed04551fe63fc88a092471d4448c892f12454ff685793fb831244aa9c4c1e500be024e345938881231ac436f40018122000404953f9862a08aa9fbc3fb006a10529fac6b10dfd4c1e0cb9306a7d7100c9f553f384aa0e529b8d37111354fb62028465087147069f691c0a7e347142729074a7d7014c9f553ef83ca1a3410d531b8d2a4c6a9f6c78d23954fae2378424a6ef07940c382fb26ee02429f4c18f22554f9e14d9312a7cb0a6c11453e3920e1aa29f0c2fb05964d1c9d853df801e007c33993dd8a7a10929edd2d7114d4f66475884ca7af46949eac79123954d8e202845d26c54ba604092e8a7a70fec03584430a9e22a69e288a902c14f468d293cf830a44aa9e6c6730a7a4d92947c403251d)) (q (ReplayFast.packedGroup 6 0x319241ed3e726ed189e02486690845148e26d9198858316bc31041df8d061a348db412381ea048a092c3b107d9048e0bd933300ce35440d081a5107a4dbc3138e191c2a40c4838905920ae41748379073024641dc3c3907b05e20b2c29385811aa5048e03581b90202126c01d93ab264a152c2a6889d113e205441d881d017602fc092812309aa028c1d085230582168444383df03bd189e033936f0c4e42b626d90468c4f019c9998d51034205ec41e936f26520fec8de8063014200ec24d84db215a4e8408080bb10222054006889d0c4e4d5a994c4db235d20f641e932925424cea41ed36f09b646bc8239129274200ec24d80a10176205c41e84f503c14eae01d8681264a4f6c21852b580e64bfa8dec4db21e13546024931b1aa240c40d081a5279a415c82e906f20f60bc40dc82cb17664bc40e785e7084146e62c094189aa34c6c024806726de06840d293cd09b60bc48239129234642b48de91b9256a0b2c0e785e71aa14e868239129037242b29bbc4df09b646ea947c543251d4dbe03a92eca54301d49505349890e02ba9a1cec51d8e16fa99fc49b26ad4cf633286aca67741cc2209070a6674efc0098071033605c2997c79120fd46fe3c891bea6571a6421d5329a0ee1134838532589364d2a8dcc48b0936127c8d791b90cde108a990c7230c994ad619582f1215a411c95a91bca63f0304015531b89ee019a98cc5dd076e074a984c5dd039d41e626d84d920f14c1e2fe87df0bb2188297fc29b25ef1a6c11452b583720b2c5d952a38d4210ea950c69308754a562e4860aa527017c9d9526b88964f0a8e1c23526ed250e3cc9332926f06c494a49318f324ad2497c683238524b602f9430924b1e8c935491387524a8a0cec4030339242e02f943492030ff49e248ff80da509a47bc1e3263123d63cc933a91d71e749a145918b2212c2474c4f1267d07160d581c48f5f1e643d741f983c607e20ffc1e303fd07de0f181f683fb078c0fe41c78356071a0e4c1ab039107060d581c0838706ac0e148e7865a4a4a10ec1e5043910c61fe84308433079410c47c38f361f0a3e4c79b0f911f163cd87c48f831e6c3e048978f324a823d5c7990f551eb63cc87ac8f8f1e6c3e34839912e20e2442c8f71109234647b88f4918b23dc46848bb91ee2312444c8f7117520b647b882c901f222440747f791d61fda412c8eb104922e648988b89163244c458486d925a21b2441c93711051fbe49b87ee916b24dc45a48df9286237a43ac94310e920f6485883c9077249441d48139262204a006c92f001918be480862e91cb23fc31745a191d21682471c8e30b41238647285a091bf237c2d0488591ce1682441c8e10b410dd644283748fdf220c1ba400d8fde00323fbc7f700194bc60d89414a5bb1a649d7493580da4fba193c405064d0bd620282f48cbb07ac49a45118f4214420fdc65d03f54b562fe93a0a55b101c994471b8f3a1c6a94fc23d26914a46201932aa3971e7c99742e783d60b9a8e4c07f25ed471e201931ea38b01fc97851c18d2a4c72086c1b302191c8e3d0872284af07bc12b47cf8f3e1f3a3e9c79f0fa51f563cf87d4845307b4114422783da089a244c407091107360d881cc839f06c40e741d583620752107c1eb041d08360f5820c841307ac104420b83d6082a112c1ed044910862018420884f100c21346bb8f461aea3dcc79d0f711ede3ce87b68f6b1e743da443b880a10ea15dc1f1057514662048518840f07ac10347bd8f3a1ef28dac3ab2521108e2018422883f100c20f45638d3a158a8d8c07d2635469603c940aa1e70f6499e507581024b72493c40325fd1fce2f292ac833b130c21140ff87120e0c1904067833a46d407f8067124e41d221bc02b0c7e08a20ced0f3080a06743f980710abe10da8cdc7370fd943ce233819c84371a0c0f28fed043542be03981ed053208a23f9d0af033a1fcc03990f300d641248da50af833a1fcc03980ff20931a8423392ea8fe743cc8cd91a5033a01a407f807508ce1fcc0ce819f28351fce0ce87f3238d20862028547086d1fce0ce806901fe2bdc8e4830303ca06740d280ff08ce01d40cf809f01ea42bc0168049209204048d883fb02ba4eec3f98820a34b43cc8cd91a5238208dc03480ff033a2bdc19293d1238a068485793e1288947168cd91c52349471e0789074a38b0bec8e0823716413b3603a8d4f8d324baa57bc467080a157419348cb8d621b6a3a8c6810ea24c249ce487b8cde502207fd3d501fd10961eb929e81ff03fc8da91c1234a232c21f84432362505c0ce8049080646940bd853f084a108431c866f1d9a21ea465c8cb234a03fc8da8af7282d232e8cd819d00e6232c8da48a58d361bea43dd3cf21e5213e444884e908f08dca08475183ca0ff442388a5043610c417b84138a8e05d207fc413236a4f5c8e086811a9e10fc22191b1080614fc995819d279a471c9b286390cde47148cd81a11d9a43cc022823705f65044423892f10f60d0c15e91cb029a1de407f875123913b3602280711d9947160ce912b8342011420a4ecd820e4d0401580d50bce3b2e24384ce9d930c2c1ca4d4f9a9e466c9eb8af795ee06740d091c10d0208dc3548903125e211ca0890f300e2041ca034d4f833a01cc465c0f111952bde0ce91c10c9e1954a0248ab809211c49df4413a7aa) (q (ReplayFast.packedGroup 6 0x114492a92472472013c2619465124e108432786310ce6475c28d853f238a499c01990dd223e0b340bf81011087210c0fe422da65e4974a3091d70cae498c33e8461045a519c9f1d3c127c508b6a319247237a40ac02e805f223e47f42af822ca8cf519c23091bd011a40aaa35d1bd281640aaa30d263265e4974a30908301de4c92a30d1bd2056016ca338461011a01349e0890728c151a614584d2a8cf498c997925d28c6491c8de902b006a48e401991d70cee4c94a32c45728ad518e93184e509b2420c0779254a8c3498c997925d0cfa118413a820b0c9e1aa2a2fc53f2521516e33b846b28ad11b6334846d28ad5166029928ea8af013c0ce5455a8564d5c2e5850d095a22e447054538cd6514616f820ca89b0b24a2652f380fe4bcaa27c66326ad4f26343802f2791513633081fca67f198c99f544988da1ab235dc4850d7551161588322868721f41a14843908604a2a1ec687043150d68de902b283b063c8c554158cd248e29fec68700be4f26145808d26ea0862230d26308c24ff492e800f237a40ac9e4941ca81706248c553c9a34a420c27293c9248d4ff6016800f237a40ac11f91d700aa014491c90dd27fa502c92353fd8caa46f48158451047e475c120921d047247f47c98f8f282a511c3509083223e08ac02d817f04e60b740458209100e19d496b93b9a8b2499a230d263237a40ac7c98f8f27fa415423093b923ae50f492e82390482112c8fe921d286a491aa1ed3b923ae10fc8de902b0f26487411a91c123f94fee34986aca77346f4815823f047646c6a0d925c88c346f4815846127f649749dc91d7046208ec8fe921d23624ffc88f53b9a37a40ac7c98f8f0cd60834a1c911f283a01f49dc5439a37a40ac0c3817f243a0b7c86e53fba37a40ac7c98f8f0472090411f91fd243a475c9fd9425a86208ac318820d04160b5c1358297072a0c3c1124461a37a40ac0178f931f1e502c92394252106016c04588071026118492e8239048208fc8fe921d23ae50d604086a1045650c613982dd040d11868de902b014211848eb823123fa02049e4c4df2791118634991bd205600bc335820b04b202f424594272472126c92a84610d59509e22d8422a84b46f4815941524ba4694a0ed1fd046a506e90e94178f1e49a2a0ac07b237a40ac11c91fd053250463508228a817136492a84e501e6420aa04c20d04160b74a03c26b07294ff68de902b27fa475c11891fd047e49748d2908324c603e426f9254a80b46f481593ff8306462a9fed1bd2056501490e93fd23fa08e49ff5405a37a40ac12093ffa4ba09d49e753fd9f263e3c13f53fb810201e492384e5210509fe13f827504164e8c318863305ae08ac14b8019044e095c187839484ff0b7413f53f98f2649729f8d1c9248d4fbe3c39266a7d300fc16381fca7cb01a417d945ca7c3157c9b753dd919a238a9edc67504194f2e0208443279607f297bd2f712094f5e15883d706454f5631892eaa7a3035c26653cf8cd6082a9e5d2fb120a4e729e4d2f524a94f16163929f278721f41a3427f84fe081a9ddc4c324a94ee634a866b27672284114820d084a082a9d0c67704194dde33b820aa64b1c2c92a51bd81f603c48419255264a46f299dc27504154c960789083264a119c23b9329a636491a992d329264a437407d80f524aa462c82a933b243a0694997925d26ee05f488f93bf1156011c91c84cd23ae126c1198cb8a6ef43748c5905503722c8c57d8233039a475c1dd83b72697011c103533ba6524cbc92e823717ed4ca699480fb24a94cce17d815ca6534c9486e932924ba4cbe3c69268a65310fc223844d248e48e403a8049279a22ac04f9267223e05ec0d2882724394c9602281a1264a491c03a8467013d4c96078908301f64c6e26d9254a5ef4bec0fe52a180ea50928dfc4db248d46f68fe92b509be498a421c81d108546de09c9073876e40c62f383ec8eef195c35444d38d0608e410c44cd899a169c26946b58caa50f470a429f853e4bda29dc53b28710576080818102b909c6398864c8247048c95a903100ce1ddc83c9072815709c435a80aaa35f182c44188eea347041c98651998d3e08a2856c2550c9941de086802aa0e3150c213506d8c761b6a82bc6b9015702ac12b503180ce048c03992ff0eee4dda291c68f27e9077e24c934a8247048c23d812300ce1ddc0ef906d20ee41cc23890710caa10fc07a90310a4638526a8c3d90729148e96b890520ae4e720efc7770246019c238852309b6077c21f91b7235e354432a82370d52241496b8e1501ea42b2894c5db0f6943c633786daa0ff20c4937507d80d2211a82ec3d307f1411e32a86a8907b1764264477788ce048e09180670eee01cc951907325fe41e2091c77700e6048c951883d00cd048e3bb80732546048c033809f005a0124021804509b646dc8d790471c2a126c050889d102a4e8405d4135826a043282cc6530d51385601d93248eef4ccc82e905920da01a470a92a120e64c6c03380f5206241e4a1b864f0cd241c401d849b26ae226483f93550eee240483e507b8cbe50aa82ece1525424c6c091933300ce136c82e506f98c60564621505da1e244a458781850f26468a70ace1520da41dc98d8bf720af08dc997906e9c3314fca0c4e15a6de4c6c03384db236e46645fb82371aa346fc8d1489f83ba) (ReplayFast.packedGroup 6 0x1a0c8de902b0472420c050805b045a14fca0c84210c6218cc33b848b23ae06fc4249387043106fe8de902b005e204c97d80bb289a07f40db921d057a068c0a5415f84fe47f48de902b020649743419083047210fca3388050e06016ca2e93c1120e06fc0af921c85cf18f432141bf84fe47f434191bd205608e405c805305f6447c35481070c9e195c32991d724ce0ba42a1820f087220dc0a7415f84fe47f48de902b2106040c92e86830472519c9e0890728ed040e9f580b984fe47f48de902b2106016c86e803102be487411a818d0112221c88f9479210646f4815805b04fe47f486e803102be487411a818d0112221c88f88071036040c92e80b9247206fca0b925485b7013410541bfa37a40ac0c6803101f2462c82a81b927de149c165812a817309fc8fe91bd2056057c90e823521ba00c4841805b031a0224402870302064974a2e880725f602e48df91d6817319a4116868f01721ab422d9254820709fc8fe815f243a46f4815908300b643740188235031a0224402870328ba0be410c8289050e4f04483880b10fe201c97d929f23ae137491c80550cee02e492a8453037e0d1c35482bd0c4a040c10741bfa37a40ac84190dd02be487413f91fd046a016c018818d01122014381945d100e4bec94f91d709ba48e405c925508a619dc02a82f904320a2414382852782241c11686e71f1a3e4c7c78f910d52189432992690206499c10782e705b606fc058905723160e541f087cb06ea22043f788591266251413087a90f861ce468441bfa10643740af921d04fe47f48de902b046a016c018818d01122014381945d100e4bec94f91d709ba48e407e80b98cee01548de902b0062016c0c68089101621fc403881b102603e48c590550372028405c80bb04b2122c0df8427065a127226ec27f23fa46f4815815f243a08d486e80312106016c0c680892782241c26e54798d1a4cce3419247281a4972443c805103e4cca26ec451208d06fe02a81bf0cb9127628d812a837f0af41a34103a37a40ac86e803104fe47f40af921d046a420c02d818d0112201c40981e51f1a3e4412c827520aa028405e80b90fea123c24e81bf0206221c26e85a0a82f136ca06924682bf4374a0b925d04fe47f434191bd205608e4018908300b6057c04693c1120e411c91c94778d52193c32b865323ae499c02a9462a79319dc9e454758abe4b8a0afd1bd205600c402d822d087e114c2259255248e1a648e293af223e151c080817f0112201440f815ea8e74f04046541580a2514aa04c00f04191c7638e82baa37f51349f7445b88b646fa9f8c67700aa4eca50ad2d7237a40ac01793b910260824106825900aa02e491c83fb0caa50ac0908113142a1fd29dcc64f0cee19d49dc9238a7cf014433a82e904194dfe46b8550a64b013c2104e1988b2386298dc6530062063493544398cee01542134345815a4ab213fc27f045a0a6c34d9413045a0a6c34d8229001e089c8de902b1f263e3c1a2925d048208fc90e91d7061e0c2ca044345a37a40ac1168f931f1e505c90e823b23ae082c106827304d60ac41ca83d90e0109fe116829b0d36420c21c925d27ce003c040807d044e491c230827f101621fc99286ff0e021ae41ec941b05ee447c8de902b0656061c191834506f20ac41ee820d05560a0c07c931aa64b504c1164461a37a40ac21f8445282a1ab221cc22d0d36420c8de902b08c209fc21f844b0872491a13fd1bd2056016ca33905504fe475c019808c84ff08b414d869b237a40ac7c98f8f04ea0134114820b04fe01f433b921d223e48e40c39303806a023a230c22d05361a6c7c98f8f08c2475c1148227001e1c0437f83d90c661ae4105820d04e64dea230c22d0d36195c230924724c70204971857325d511869e08907237a40ac225939c845b4fc4981911f24c64cbc92e91bd20564c948de902b08c208b482a937f120e4f04a3853f1a4c611849bf932f24ba4fc48eb86570cfa1aa2a38c02f011951be9f19467805e016c04653f1a6fe498c997925d0cfa11849f893c1120e519c8239238a8db041c16f814ca8cf498c997925d0e1649549f893c1120e4dfc33e84610cee015423594190a7a416493353f1a606447c931932f24ba46f481593f1264b017c03091fd248e519c99254698abe116495154678d4247129f8d37f237a40ac1169055005e11840465303a6fe46f4815822d20aa00bc230805d27e2498c997925d26064c92a31c2e104194f2602a9418a607201438191bd205601749bf822d20aa118493180f3210613949e4924723fa518c98153f1a7fe023a9bfd32f24ba4fc488f946723ae195c9bf5467a37a40ac9f8911f00ba08b482a843f265e497422992550896491c2289239005e11847c98f8f0cee249c02a84b3097e5064a30853f21ba05fc04492ed100a1c0ca3153f1a65e49748de902b08a6495422593f0a6ff08b482a91bd205600bc230805d26fe51969ff8088a6ff46f4815932f24ba114491c844b248e114c92a843f045a415401784611f263e3c403880525f61c0c0fe946328ca519ca3084b325d618c431d937ea8cf12fc29c841f252219cc86e82cd24cd518e997925d24c646f4815808100f6518aa32d1bd20564cbc92e844b248e10fc9765463a3fa51a484154618ab6155c2df422da65e497423091bd205608b421f84530896)))) (q (q (ReplayFast.packedGroup 6 0x181a4a0c9410f8d46f65c08c5103ae2c3a8dcc6c9112e46c69cf826286eb0abc10983752317218c14648ff8f361d2c15788fea23f0f441a883f8a1bb0f3c6105083854e314283dc69d275d230e46184e6a0af1bd43e35055822e0712815d2bd05a53e4e9db93be9f2305141f64f8d8e721ee2684c8cd0a51231e05b88c6942b1cdc3dc48ffa71e1f22470c5dd024923763a587c4918f1034433880b0955219e1d085cb016e211e09081c890531a54113481b90ce231a405c8b910691ea646e894a8c87222449e454d8cea08222a5c4890b7d149606981d289bb20c441444d780a2081a26ac66b041112762ee92c6890708241038631001e08a2230c5dd03a5116e03f92ec869f0f441a783f887c30f5c76482a0868f19ac023820a868719a4a00425da89a0b241a1422d80ee4a12084c68d0431040e08482ba81734f0448390588013195c0198807100a4bec38188f703fa134c1d082450d06017c269834728b9000608180b901be08b437391bd20563e347c8815f23fa017c00091d7006600240468807100a4bec38180ed20aa4cbc92e86830cae23dc269945d03fa097412d8347855e0f2c3f78861052109fe9e08907273906fe2fe87d2801302e411691bd205610fc09492470896002492e412980f6353a004c22d0d1e1182000c22d237a40ac0008009087e353c923844b24ba1a3c98e4009800208b400492470d32353c2b992e2801304a400493f8825346f4815812921ba00c411680b902be47f43468001243a06349498285285e08b405c815f23fa1a348de902b00be04a486e8031020648740c6808f100a4d5421885470e0624d417b880725ae09fc004925d000205d40df9239053e4fba0dfc66b00aa06fa14fc52720f506fe23791b88253002492e822d000246f481580b902be47f402f810300a2514c90e827f020e04a44029435037e023a094c107045a02e40af91fd0d1a46f4815805f02061c0c9aa893508620bdc2a38178801346f4815810302520a7c00490dd00a24f9c16f9267041a194c1f04009853e04a411680b902be47f434683fd237a40ac02f81030062023c403880526aa10c400482e124ce194c93540098bea46f4815803125ae4ee411680b902be47f402f810301be1b9c7c68f91041a0154026923920aa1954a158e15142a14340048346853f04a411680b902be47f43468001237a40ac02f8103243a09fc14f90dd0062023c9498805050a1c0c9aa893508620bdc2a3928b01d202e214fc001020602e48de902b27ce041c933865324d606fe01a802f247241540548920825346f48158129283a4872094d1bd205604a416f940b21b904a60bd9405223e04a4a3590dc825300048de902b045a02e40af91fd00be040c0288107041a193c3a84001a37a40ac05c8077223e4ffc05c807700f6491c8de902b037e4974225827f045a057c8fe868d223e017c081800124aa116c16f90dd0062023c40287030432040449a83cb237a40ac225810300be0b7c86e8031011e135c403881b05c2499c15e81290a420a7a22dd1bd205602e403d9247037e49740078103041a193c1f0c677247200d4935429fa37a40ac225868d07fa017c0f281030172037c11686e71f1a3e4415e82df05c243749338031011e201c402881b0fea1c0c09482190a4a092426a829110ce1682000d1bd205602e403d9247037e4974225822d02be47f434683fd00ee447c02f810301be1b9c7c68f9109da0a7c42689350002201c4029355086215342a5815b068e48e42358bf6868f4b5c02f81e5006a19543fa942b26ae120c2e584e90ffe238214fc103237a40ac9e0808f006a00bc91c945b20a909fe11680b902be47f4346911f237a40ac02f91c3243906fe11680b902be47f403d924700ee447c00781030cd6083415e94390f26487447f82fb268d040e05c822d02be040c8fe415f80f20a7a081d1bd205608d411c91b0817346f4815827f23fa02e4081823102be01448eb41638d061aa2081c1bf237a40ac841805b020648e401a808d2782241c1a38163208e49720b1c79302c50d1e0b1827f23fa1a0c9fc4163837e46f4815908300b6040c91c8035011a2014381827f23fa058c17b832528ba24d49994163868e48740df91bd2056420c02d8103247200d40468805103e1c0c13f91fd223e23fc17d91c3108e491c33d925d02c6487413f91fd223e0bec8de902b030e2c2a1a3c3e1243a06fc8de902b2106016c0819239006a0234402881f0e0609fc8fe8347223e23fc17d91c3108e491c33d925d02c705ec0b184650a8e4eba1f0c0b9020e06fc8de902b2106016c0819239006a0234402935504fe47f40b7817300fe151c923868d08610d1e0cc80b8837f08b48de902b020648e4228925d0d1e1114923843f275e151ca06911f04fe47f4841805b037e201440f918b0306058c17d941a837f040c91c91bd20561114923845124ba503488f80352106016ca324103817209fc8fe91bd2056420c02d8f8d1f22014c081905502be4fac29f925d037e475c01982f9011a10fc22993bb25210be632b80330d06016c403880525f61c0c47b81fd09a6517415783a1050e0a24440885304cd06fe05c80530a7e040c82a90830cee10e470c84c32651057e05c827f23fa46f48158231046a08e48eb921d28a64972081c10324ba02e4029815f251e499c329827f23fa) (ReplayFast.packedGroup 6 0xa46148881b09d1470e08791c2a9130e9c433872b107224fca4454918fd24b62390c5d10f59042e085871f8e3e1462081c7210205523e1d683f8a8531f8ca14546b8e720bb29c6c35707f14b2603e8224a5330e84157832f03ea0b3ca358268988719c410448c583ea09148dc489f8eba1f4a401c3b1223d164644f8c0d0b22319c4018c51118a4b2419586c907520d441ad8c4317ee2c3c15781f5271a0b3c437886d10b224e494c8268a71b043c08b811b170231841d8938ca80b12b42cc8606a7ff07d4131837105a14b261ab8c32a5331eb444b80b10b8e2e0424e8c64a1bb0f3490e48c5900631444628c6907aa2fdc2c88c67113e303436483a921ba24ec42c929907f20eb461981f504c609141538c20a533200c62888c527fd46f61d883f8a1bb0f5436483a90f5a225c2e38b8118ca0ec43f183f8918b2fdc2c88c67113e303436483a9100631441538c2121ba1bbc84187ad112e2e041d888c4a1070914499893b10be2164488828d04c608cc38748c58b8217440e980d518bd164644f8c0d0b220e9c5c083a1186617a44018c5121062314632508387661fa47c648c5913e30342c883a717020e8461985e9100631441d99299118a317c15394931f1916464018c510fce164282ec20913c319d433887bc918b200c62881d91702167e06a92c88b23164463288c5100631441d985e50f721cdc88f873918c2310c61985c3055e420c634879b079a167c4f08b0f18420d6c82e508387aa52524f0c89f181a09142c88c65118a200c62883b30e361af42f287b90f3617cc37787c7128a46f43f780b10356523a2c8c8c5100631441d9871b0bca1ee435e889f181a27944f0859118d2420c61090dd048a1bd488f85710e72310c6318c330bee1d2c47f9491035625145c092cd259202c4a4548c5900631441d989e513c2317ca028945118a31942c887e90bb631a43dc911f0ae2310c63185f70e9652441e994958f160fe2a48cc2121ba1bd43e448c5a92231a43cd949518c21714a028861100631441d9889f181a1f9c88f8c43079a167c587835b07f20f4c610824517ee084c377828c8b3f200c62883b30fce447c621889f181a07645c085e907da0a9c3dc810f18421c9439c824518660abc19882d310d221c444088c50b3e14b2a48d49518c2227c6069491100631441d983d50fba0fe4195911f06b60d5c6218b0f18662fdc15781d9023607d45c082cf0bd20a9c43792d91842216435e948aa92b178444f8c0d100631441d982a7142a524e61087dd18d21b2c27f86ef0be643744a05405913e3034a48880318a222d4a0287e918ca52362e286cb09fe5192a45c24504cd501644f8c0d0d964b34418889f181a52444018c5107665014a4587b90bb617a42f08c65170231840ec8867161e0d54619548b913e30344018c5107664b34a48940510d61c94a468b0f2916176c2f48c6503b22e02a45c89f181a52444018c510766522c8de8c64a92302c405b948fa57e2e028dec72510d64b344018c51113e3034a02832b291a2c3c0ec8b8107da043c17191bd1865522e392886b259a20c41d987e90d96522c5c080b70ba60724a02948d161e045c08c8c3311d63182a46c32b069e0d546218c3317ee0abc0fa82d0a80b0fe41e9940504cd522e1d983ed021e1c9431187370ae2318463185cb254d522636685d10f5d521e1df92d8a90b174447a5483877e0742a3cc2d328d721b442b51bda59a21aca354803a37a31940ed8803113e30342bb858118c631842f7850d073651e463385c30d921eb4a40c93d28ff2344a3ec4f90c0d51ee087852aa8f3170c5c0817b073617a41df92bf25320fb405880d5021e317c36584ff0c0e23bc47c92cd0c46225413482670a5a0dac16483e4a8cb12042565405848a30828dec5871007227c1ee91bd161e0774632940518ce2c3c2ee83bf28ca4afc06a83ed181a0e6c40187db18d251de1e4942e9007317c08780b1181a1ee496c86bd0e4a15c439c873718c630cc630850d0b9614b446788d310b2200ca35c26706e20b4aa32c33b1866514e3f28f8ca87319b4048541787921bb42fc8940a80b0f748de8b0f03ba319444f8c0d280a31a41e4839b0d92505c3d6941b1265505e2e6940b8af63182a02c5dd0fbe17f41cd862109da141462f940b1285227ea0283dd282e46f458791fd113d50d6466852ca85f0f94a0ec88b283749fc90e5399843e4e62a0bd4050b0e31940ed8b8107764b9429280d318c217042f481cd18ce04e41cf8c330f5224fc44a82a518422fdc19c935aa8171b9c37887d507b6308290ec5f92439152e282854aa80b0aa4628540189e2181a3d4c3a50e561eaa2aac7a90aa94ffe3f08c68a7f31bbc4a153ef8776034c0e6812d026e14942d3809500564e2c9ddc0f1015d49562ed83bd0bfa1f6c1ec92d90fa61f5436892548187033c06153b986720f92061c0c300554e1e2d784cea68f132c999c66f28314cbe3f887aaa653200c46952bd87ca4a4e94d87aca51f1bb44a0528b8bb61ee2942c7ad0c87190c25352698902129a933c6c7094d40ae1d2902b0f55497634d8226a3fb0eec8fe52558d2e0542923d27f0f8d48e641c88d2a43b1bb43e351fd8bba14923bac3d50bfa0fe43ba87d2a3af034c95f51c38e4a0bba183c213060d04fe09f82ee90f31bbc4a0486390c621e28dfc93d11a2)) (q (ReplayFast.packedGroup 6 0x3d3c0ad8819816a03b47034215816a381c2768275042910c63c982ef0419085602685bd036216ac0da80dd26ee13220adc4db1c5102d610a8e2902b602d44928ef882b720649958ddd09da16f42d580b1099e10fc22789271e6d02d69958ddd00be084440c802f042a38a405a82352aee3c64a0a8e4f02b601ec03b8f4f1ce605fc045880526aa24043bf8f8e82b72064a0a8e4f0cd64cac6ee802f036606d44908f3709363a840dc81890116201c96b8813053e02fc7c4825929f902d640c81eb2656377410a8e2909da16f42d580b1099e06cc0d881b5016a248479b849b14462e4c015805127da3a8205ac02f00be023440293550e06201c0f285bd0b5602c426781b100f601dc7a78e7307fa1a3449a843102b62fe45ba80b50fe94c862be843890334cac6ee802f042a36a40d48ed310323dcc229823f26423be402f870b00120232990c215262b38a4492c2992ae52066769957d1e6e55fc33484032656377427685bd0b5602c426785b3071616e421f84491032108c8e38f4f124a003c00a8693262a14f4990557f88de5442abed32b1bba00bc10a8e29089e4cfc45191a5101e3be402f957b84620232995c21501e238a210ac1b3036a08546ee932b1df2137c26d8f851e9e101434c807525d611a47b9809b005607ac76982331371355e16685271aad4cae10a8ddd256a4caa9f6c1b91c9d4ec634a808127d9085610a93b12655509e03e831304494ec614d941126eb136c7a742159df2085411a95770f263c62995c4df1f09085605884df1f0a2064a3393750429206627685bd0b56133c21f844908a6113c7a78f731e6e19a4a1391c7001e15ac99542158142016c77c84df1f0a206473984ed0b7a16ac05884cf070a0e2ca338807100a4f0496b80e3120e136c7a78699042a51749d8868b1ee600043bf831f068632a424d8f36842b13b42de85ab0162133c17d821506063c64000877f1ee6385479b957b0eee3b4aabdc459124d51d622484531e9e50347b9481989be3e1426d8f4f00fe1a64a3a40e39032038aabcd3d925d555de77c82391ee555d600780e89e5f36e46ec8f2f0b2155ce0da957180f203a2ab7c5d507561eb2ab6cef505163dda70fce25088e387aab5cf531c4126be0d981b50b22026c04e802b0362265eab58997129e07744d7556b93b655a60eb8952aa8b5514aa4d54913bd50460409410aacf098cab2c85911213d4e26f84db1ea53b6676c823f1eed38862de85b30b5616e47108e2d09b2387aab1c38507160d743c08328aac31e2c3dc4789803a007c3478788aabf1a649fa555d8926237aaadc6370c7200aaaacced909ca385aa85d50b1d1d555e223844d1e51555626d8f4aaaa71a5499e5551813a1ab2aa7c35302d255363b08322aa9755144ef95472a93075c4ab55479d323a5426c8ea4aa8b06c44c454db8236536aaa1c1b3036a100c024802aaa831f643dc552f88823cca6fdc1b3036a54bc4908dfa83ef21040fb553f8e621ee2a9ec7310e4554ee0c682c716991e26332838b0b721ac432687890efe1c8aa9cc1b30362014416f81a3028d548e2359522aa6f1eec93955358cca0df42d586ad0c761e1c3c687b90db537ee01780351bf5540e1be838b09aa540c02882eeaa670df41c5869509aa540c450873900a254c61a682eeaa5f00cc0178df4aa5b10fc2228d4f1e95534602894d0aa57151ca9055298d1e1bea6e5cdd10886372a797d52908a2114c79755299baa11346e55527a782241c823552588d61304a91c53d083d54860308430aa3f06cc0d8805102910ba6174814eaa3b1ac49bc55138cde544aa8dc63b0dbd54660d9855f02e1545e33f86a8817302e404655158cde11aca89c4c108454f660d981b527b154462c88ea0aa1f117c6a7550d80ba05fc044550b9d2a110c74e5509a6ae4dc404655079d821114762540f8a8e0bdc02e817f281d54162ae8322aa0706cc0da820b03d618dc015550180c21a0432a94ffa7c60232475c5e1077223aa9f8c6a101024fc2a7ec2e1041153ee05b81c6901713c42e280b7038e202ca77488f878a0c141f38877111d53e63d186b70b7d53de2e49054a9eb4afc02594b0a9e717cc3cd81ab0b92220aa68c2e929a153c62018407099153be2e29464a9db17bc2f98d86a9d71ffc46d54e9a5a2182aa73d2d10c1909a606c81d484cb09a41b18264a9cb17cc62e54e3a45a4064222923ca9c3113c2269024a9bf48cc8088453246d53762f187e50e6e5362a6dc5cd0e561ebc9b392a6a9b30efc3dc45598ab216faa43c5e9290d52c62f494b0a9af04e417854d58736522aa69cff1239a08e48cf54d18cea083aa5bc5e9296d533e392852ca99b0f6ca65c75b0bfe1f4aa64c13b25e1525e1db949691eb17148df88f4a98f143446f54c58d92505aa61c6cb282d530636594bf89e6505aa5ec5fd0fbe52ee1ed87d4a973177494b54b7827252c2a5ac0d5257d52ce2ed85fd0fb61882a58c3bf07d913161df92bf098a1c6aa57c0d5039d52462ed9490a95b1a7c11354ab86b652a63f383f88eeb1f8c1d985db0eea1ee28dec35b2379529e1d992d8a94b0eb41aa83f8a94701e411254a1848a1b2ca4fc0b704cd52761228213051950d6a1a8938a9370f543ee83f8a93317fc8e5549782720732a4ac4ff1281524e338820a9037175436490830f5913a60fa832f2355) (q (ReplayFast.packedGroup 6 0x16f42d985ab0b724d0c223806d11564eac76040ef81de010c037807300ea01c47088e631cd608cc737878909ca39d2077c0ef008616f42d580f50f2606740dd81ff06260854455815b08ee15bc265843f013606f413f86df055255144d7415b8b2203ec0ad81a9068754bc7a54215808603bc3c9819d2a3207fe2d985b91cde08cc7318435209215920ddc1b30b6616e40b78e6f0466398c21a94230ac906760d981711cde08cc73192df03da550c73492b51cea39ac2218591037642bc0ce41bb81364f620cec4e51c2103be071804303663974038816f06263a043c9819c81c7011c0534043837600b402480470086011410a86330c761ac41a1825901c637cc7408e8f0cc603ec74c849b01de07fc42292fd289e385421f86ad1d3903be71a82cd0f163aa2071c0fb001e010c02280490136164407892eb1c4203bc7a980e2868706ec1a181bb00860114023804901f616f42d584cb0dc20df41c585b91be63a047478e351d32126c75a87b105e615146ab8ea8842b06ec10a85bd009216ac02180fb099607863c881e086870d0c07d85b30b561e44310434380860114024809b01f616f42d584cb0b2203bc0be834301c705f40d880e31bfd0d0e58b84fb16210ba633293fa81df38fc723844d01dd08560dd8043009216f42d580fb05520a9426582150c621b6c3c5837d0b560a1e3c887b8842b06ec0228047001e054c1be838b0452085433682f32ac5085600a801706fa16ac1c585b90c9a1b6c39887b90ef61c8a0ddc1530b7a16ac07d80a70376027c07a81bd042a11c4265827f0dbe0a9404f93d908e20a1c23393d9045206f413f85bd0b56132c36d809f087e06cc1be81b10b660e2c9fa95632a8e26bc31085790f620a260a482f2850f10149fa954a84ff06cc0da955a842b0aa41fb81e108e24d4a0f0c37d0b561b8436f866d0f7106f60d981b50c8a191c01541bb80ea01cc07880a701f616f42d985ab0b72025c3c981bb00ce4d0c7408ecf088e16420ddc15b033a164470f9555035308cc2238eec833b3a141198e9c82b73bc41198f60820b1a5c37f40ef8f26392a071c1b915e1029e13b94928107029c7b28083020a056c7a7806101c63cdc0778ed30082020c21f80a71eca11d47b9823f011a03bc7698083014e3d9423a8f73047e056c7a780e31e6e198c21f827e82b7020c053845f1ec903be04180a71eca03bc23a8f7281df020c0538f6501de041623b8ddc81df020c0538f6501de117c7a740ef8d4a03bcabb82411e3254e472781051f0a139498a41158cea518a082c0e31e6e4bfc34d829b00fa089c3728e7305ee0004080817f27a503be34080e31e6e1954041843f01de51bc05382151ec903be0538f651c0e04140778e28820b038c79b8083087e029c6d481a900c200d40468807100a138c27092d726aa5154a9040e38106029c2358f64816b150c1744083814e3d9405a800f022a3cdca8888091df2020c714807b00de01dc7a78ddd1ce6112c7b9846d0cd24fac9ef8e072832393c7c480e3005e146c080817f1da608c433082cd1085020e4048ef92a22045479b80b500b2003c0538f65010639cc038807f1bba3d3c2258f7308da4fac9ef8e07005e038c3c9815a81c74fac334837d071610c2044c79305dd020e08a8f37016a003c0538f65010612346ee8033005e3b4c70386770339020e0538f6503c220240a980b501be021404181151e6e0224abb8693068502264048ef903ca045479b80b500b2029c7b28da903520df40d885ab01f23a847038183014202244dd8b75100e20140dd81b9037a1fd40718e4f020a0a24143945911021ef449987ad18012026a8881151e6e02d404080731e9e37742258f73092f19a434a86ac822b544405a800f003e12346ee8451088a00d47b98f4f022a01fc77c8e73092e3b4c11887930f0e3c647c4818705f6097224bc6932639123605380fb1ec90be640a88088177210494f40b585f2381c05a8f73014e3d940d981b501f603cc6ee8ea11c5237ec2c880a100b6112c2288f4f1e6e24847698657047e55e40298e4f031206e4044880710264bec05d81fd09160b347c4845d8ce6548a17cc0a701f23d9205ac0a71eca03ec6ee92f51e9e02d479b866928921a3c7c284e5042b03cc71441e181f637720adced30462393c78c818d0112201c40292fb0e0651340498f890ee63e3a05ac4452a21029e40c8e2926ea029c05a8e07009e056c22e80752af1056e05a8e07014e013c20188191c5208547698da903523774019805b02b64dcc08a8ef903c23c64246808d100e201417c92fb0e063dcca2680931f121dc47c7448d83c23c640538403016a381c027815b022a3be46ee9373103238a402d82151da600cc22994751ee639cc3348e19030e393c443808883c337740f084530f263dca0f0c0a7080602d4703804f02b6045477c8ddd26e62064714805b042a3b4c0198da9035202349fe82f91f0a3dcc34c8342822b06cc0da81ed010200aa053c8191c524dd410a8ed31e6e198c02083fb09da16ac2de84c9103238a40f180b51c0e36a40d481b1036a03d46ee844f00b64dcc046932b100e202412c92d725f620ec06e944f285607f40258497091a0e84727851f0236048408a87f5014e3a84133885303c2181446f5373842a3b4c118823f1df24ec47b9532b8cc601049b9934e82b7) (ReplayFast.packedGroup 6 0x16e633985b89bf701549bb4df587665242313c5e929b111ce23986269bc30204951465d80aa19726eec5c51bb313fc3064dd58ba653ea6e8c5f309f24a3a6e2c2b1028a54c26e0c3ab0baa20c494081c5238646d26dec5cd02320eac0e248dd8bee23726d8c5fd07b21f4a6d4c0d3292d355e06a94c8935f16a40ea49258eba0c8a3e1c5ef2529166e27c8924860349fc3e387c30b360c04440492583ba183a443c60b26461f12421c3c910f1168624085cb0b41210639c87b6907717540e348198bce074a409c6d90e3520263ac940285030134140820e8ff319b4a8e47898066195c93544d380be134a2dcc05320e115be34c86fa8a87112c2288f2889c70b340fe44e185160a8460e44798cde5492236c2fb0435119603b80e88687198c02083428863007c9c24343a6ae4b149a7428783b62bc213fc66327d1058641f881f02c107fe32a935683c3115ca8941bb88ae06ea0ded2e10f5906ee260892683531a6437f419d869a0d640b940ef809a06f2048c055014d010e041804306fa0e2c0d480ef0ce2029c13b805104120bbc3c3819d124a02420cec1bb1bb2370411b8dc4812316f404885ab01de029c02a804d0996003c0d4804325fe067413f81ff03c23c441208f6083ff3c741208f7683c3137c71282411c35067613b95330dc103be0d480910086078449280ef1baa36c46e2819d1bb2554c23284db1ba103be04880430352078449280ef09c6386c788955308ca136c78640ef8122010c0d481e1124a16f42d985ab0b7208ec07780672aa611949a187f520f107862b78dbd1b8208bc6e241a98352003c053809100861e4c1a1808100f21fd4218956b1ba906a604881b306fa16ac0da81e10352029c13b892129fa07fc14386e083531e4c0d4443581d203f20d4c09100860d0c21a822928224f640218343124a03f40d4804f08f910d63c884348353010c43d81a8886b010c1a18091124a07b40d981b5086a100c015804f01f910d6021834303da02440d981b5086a00ac202847d035110d6152809106fa16ac0ff95610dc109fe6ea8db109be37820f0c091008618c4319866f0cca19c413f81ff03c20d0e27083431bb107fe2de85ab01a2132a0d4cf2f1026150a048c043035220240ff84750a06024407784e109c610d4318863303c308a415281e0886b20240ff847503520244270804301de138c281837d0b5610d415282290c76085436d443583fe11d40d48091008603bc271850306fa16ac37082158f160a1a048c1ff0a06117c23a81a901e60df42d5867104ee0244370821529fa0a1a10ac215048211b20ffc809035203cc07c84790ce2029c13b805103fe1e4c3c3950283ff082415e81b5036624846fd81ff1d1e3a7471a8239048211447428e89086a53f47578ea90e320a7c246c7f9286507fe2c886a70b2206d40d98921071e06c41c285ab0b723ccc7018e4b1c4a54b422281b91e9607fc78a94fd25d215147bd956d0542149c5d34479901206a4079878909c2150c97f8ed9091a389497484e508f1204e2c88813047e114476048138b22138479992e9088a11e23c4c789035120260d4800f014e545440488130f131e4c3c4481389c2150c040859108f211142258f32901306a400780a701e611d422f84e108f21fd476c84e51c4a08fc70b47f58d360a6c9fa44799e9608fc76241a981e6010c6d881a91bb21fd422f85031ba220246de82331b82204c14d84789027010c6e884e51bc21a6c9fa4809808619c413b809108f11fd602181a91bb236e4246c6a70b2106a60218db906fa16ac332879308ea1ab43c38dc50b220ba43c6863b0f7206a413b86dc837706ec2464789aaa615be2b7823b046a3ae22b7cee704623af22a1ce81047e3a72218c431047e11b2271cf15047e3af2077c24101dd13862708ef504623b3a270c239047e3ae2246cf1504723b9a23cc4e51bc10d0e6e082331b7907fe1c2838b0656090411a8ef50d42508c04091c52a0a10ea0ddc241046a3bd20d4c043033a03bcaa99535098206a4117823b1b8106a6a838dbc833b08f41208dbc81df376411d8ece808703bc07181ff037616440ce81ed00e6550caa980430d420d0a021c0e30086067403981bb01de1644aa981ed2a8607fc45081a9068703ec1a1823d2aae019a1a1c3431ec106a60398385071612320cec1ff01c6010c0ce81a908f21e34781447981c607fc021819d035208bc3c68ee2837707fc07180430376067423d81a88377119c0ff80e3037603ba236ce251e9613947bb44318b7a16cc2d585b92ab24d0a0ddd2b5124a11e4039843f037611dc23d856f024655ac11e8f6083ff03bc0218431256a3c7423681ff0b22119c78680fb09b23c420ffc07303da550c1c2838b03fe508c246d2df0abe541223cc073054e026c9ec822888db4ad43328695234a1ab470d847908d23d4c7884431808610c40788e1a8863010c071819d1e2a199407d843108f650da218cf1109be3c7210ace1b1e1a139478e41ff9e2a3c342218f06837b19c4140820a837726bc0d8815b93be26240ed89fc81df056c077869508f64cf2077ce8500863a2411780ee83533b3c1178ef4833b067411e82371d71067675e82331dcd056e0218e891d3a08f4077c0e31d01010e0d280430366038c0778e6100e205c40b7831301ea3ae46fa87931d9e03ec03395190a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x563e2a68c430f6d563605892beab171bbc1228374a5870abc961558987662852ac3c39905a5036606c81ceab0b343c1968d18ab07222cac0d27f2a2155fe1cf87aca6c31a749b0557d82364a9aabcc33105a555dea5894f502990b0e96687ef0586098a6cccf111b321b2c6824f118d8e3c42409c3bd10253b8e19d8ee31c3d54fe1de953eaae719c436d52c387464b0ca96556d8eba1f5aab5c7e1223d558e1d181172a32387a168c2af05a1049e1e48126911f0abc196888eaac3190432386faa0571cac2e6811b2055556e1cc9278aab3046c5f05557874a1c82aaad52d25721ea2aa5c8512a59551e19d83171c3d551694e888c942b178450a55438dda1bc469a52c382424b0a184c15906110ade15b8322aa731794a9c55418d7a529aa9cc6d30e6a1ed282bc3d920ad09c62f2871b0f721b3c3698270aa6b1a4c326553386f20c8a6ead48b1ea63752a98c3d90eba1f843e95449a89220ca94ec3ab253923fe1e586ef0bee23fa184c3cd0e960c2446e482d905a21c2a97c66b041903fe14a80fe85271bbc910428f85260dac147529d90624a0494e82cb236954b61d185cf02420712a92c3c507cd548ea56925d0fad547611f921aa74301549d05519906621b41674d69aa3234fc19c8d68aa330cbc1998d4ca5874b0c16953b1a762453a7c6c3b91f190b8e1dc82e307f1545e1e994a987720d5ca54551387a638a2a88c3c9243954361cd82629d531bdc75455078cae07f2a81c39b04cd53f60078148a9f70ee49fd87bca9ef0bbc02882eca9df4fec3db54db87721cfc2f087bca9b3177c26885b50a8952aea48804705d542b68568d6916be0cdc65b4fff846e3ffa064c25301924d22a4dc15918f908160a0820505e1049e09387c6a92717fc3eb549185d6500c10554758ce21b72399c2b10e761ccc73553f38f464fcaa37c63b0db951a62f2946387721ce4aa04fd19fba3f4c1198fd085c70b8c31354558e721f6431342698bce0edc13445178a2e16fa93ad275289f0e6c1f4544990560642a19cabf158600aaa09c5f70e96237428681590aa90b6ea0182db05d53a263928e88913f0f6444f540385d619d417753fd80fe05d2121c2ed072a07cc1218262a7f70bb43388f189ff33fe43d64301879e217c18053ed87920fa2130c24504c14fa694d83e8a7b34a6c8da4ff98b1a1f1a7fbc3cf19093fa67fb8fe9047a3fe298ad3151faa44e411c914e89bb069c2bb817885c70b8ca58419389ba064a9e5c5cf27954f4e2e7839d279704640e253b1846644e29ccc16727314eae19f8bfea70f046495353858c7e191437d5377802e00a40a453758d361bf23aac3ab2539145628a87550e660ad27e6c74b02b23f32809c44320254dce4999353a4fe23728e1c23d1c8d3b4e8e18ffe935f0ed4769827505be26ba73ac5e31ce94d0e7928f83047a3b9299fcf251f0609046f5533ba67608ec11a9122a6773f4c1178fd0a62b4c5411b82351fb94c568a082411fa50b6616c8394a5fb08f489152f585621d7419052eb8d8e35e2970c07102e94b7e03e92fea58b4974a5687d0a54701cc4504ebd8bc63af294ac88b24fe04aa947c5d1093e1eb28e1cff5046640927c7c2b11df210943d08f8ea3730f1419a83e6a15f0e7493c50ada15a0cfc19a8caea15b2d541998b26a0f30acc08382eaa0e30e7c3d550578ed61f5a82ac211064941261ce839b173d3e462fb8e3e9f1f0ac421283d70f4639aa7c4c7d90eba05dc3dc4e8983e60bb2095c5f920ad049e744894c800704ac00181269e0707c47814f85a57220ea7bdc5a3270d3dde1cf927884a31e8c12883949df30ed4101873b05d90c06180828c81b7036c77c4f7384061cec1784f65a5021eb2134c14104d13d86a6a8f5390b220d27a7c07d04513d2e098814100553cde2d181d49e670f1c6144ef1816253521c7c63128250e261c4837b071e3bc2797c6390c6e0e241bd825305de0bb4028812f00550ad615a8722891b123414f4f2980623c760c6824124d53c6617682ef00a2082a526ca4b149a193278ac191105a224a788c6c919fd3c362e885d517b922a63ad88a89e0f1c846374f03856600aa1a1c22f06853be62f381d48ed303bc17947658ed21d9277ad17500ce08cc89f4ef1a55e42b41ca4eed878a312a773c04d279d3b661e38ed89dc721441f54ed9878a3462731ce6305e53b4e1da82d7280d3b3e02784269d8b1b1c8c64ec180e6089275ec14503a93ae61cf87209d531be432647658eca1932750c3c525553a2644a83e69d0b013499d4e07876e381a73ac3b5028a036c0ea47218d8e1c82739c33522ad39be19f83ea9cd719343af8221064139a6364918c9cc70e24141475f8eae1d7c3264e61895a3976444885a9c9f0edc1f64879879e21e2725c3ab2371226e3cd889a90170e9c4054e478cc64f2a35ac4470d6910f6008843c9b8b1cf46e24e3f879e415a330c6532a2d138e33084e29c6b0e94a6d4e29876652aa712c4f129dd38860ec94f69b9700c4a8645438a86372a70fc3a320a9386e01c933e8497079c12548278302209a70cc3a71ba923761e688dc90830ee4420483b875620ea084c06d0211385e33a94fc8f5317343d44e118766526a14fc03f053d14961dd85249c0f178c7c84e0380a638626ffc07f28d124262028908920301ac48041d187620742140c6710501) (ReplayFast.packedGroup 6 0x59fc6f1490bacce51d4b388eef1ea2017c32887071eaa1a5c7ac892f087e4f2429f853d1c8a242c7ab5671acce19dc20187a30b760e4c2d885a903d64d8434c96711f321c1c0005671acce1a64b448f871dfa194402f892f087e4f24b38853d1ca6242c7cb568988161c1c38596851ece115c9e496710a7a39444858f8a9a471bb469156878f3e4e129d6c4a526ad208600780511c9a20849d656859de63bac77781bb1df55a0e02f892ea8eb1e8c3ce9474ad031e8c2b7c79f0add59fe3d1879d0e0e377ca3ac27728e9157634e855ca6071144981567d80be10143d187a10f3e07acb33864d0c9e59f4b3f855d08da39e2b3fc7a10f3e59fab3ec7a10f3e59f4b3fc55d1efd59f63d0879f08a23cfc2aec55d0ed959ee22584511e5559e629f93c8acef3d0c2228dea9ccf0bf41818e66aceb0bec73c56739eb2110c79f56718cee380ab37c287162e59b662c81d7171159aeb358447089a3caab35cf4708863cc222dc55f08b51c1634c8704a7c3119c9f056699efe1de47c156678f461e840f584030cee1932b32c7851e85598e7a68f35088a376ab30c6550ca63cf2b1ac3b32c69597e30c9460acbb0524a52814eacb713fc36381bcacb31954221939cacaf0ec40e6565585961232b29c3f70555448e7e8823f0472448aa24c11928924f2a44dc6ef113559461d486c90379514e1dc85db28a5593e08c81d90eaa4b443e1424d876a093412886fea83f01c4022941e9a7b149c69e50e1858e0b24870557b806655ea9bec2751bf53b9e13a8ee6a5471a349be513985ee4a8a892d125227208c47ea564d9062592e4779272ac93177c268554baa960f8ab23c3b1217d59161fc911f07aa1db2b21c0f509995906b208ff1200a08bc7fd5641ac8208ec11a919eac8346a411891e0ac7f487c8ec822f23fd53f600d94fcac7b57cca52563b87661edab1cc80d0c1158de3f28626ac6b1fa43dc4309855e0c2209fc2b1069604fab19c39f0d924a4ca2756318fce529aafac7392be958be389891111e558b63dd860eac570cb41f255898fce5622b14c3db0fa1589e0fa8066ac4b1a4c9d746bb8d9e1aea9c7c79b048a4e3c71f54358f521caca1a5623879e221aa04c227044a18c4a045621912a0faa97ac34d25e91e2611f8788887b06c421e4cf1873a33c2ad0c3bd2b413c362e38f0c82570f3c0954dc5876e3712271c03d09c538861d18e20801308e4004475180da1d421bac3cb06e94ffe1d093fe837b171c0de561f931207644ab561d971a586e0ec8b1aaba72a3454e95d3147d586658181d916e9491e2f992470c1557f62af95fcac2f0f241e383c51a39585658581d916f9584e1d487aaac23171c2e489b4ac1f0e9c0e34cf1874e33c2b06cb7d11ba2e32b05cc4111ba31728ced19d13b53d961cf8f64ac1316242bb843a886f07b421b560793be076c4c456058be617bc64056038a7a0bbab00d2b9290957fe03e9396abfb01fc21d55fb8d421932767c4c71d9d398e7318420abf31eb494083c9111a0f92afbc39d267157d61dc87bca48f491c47655f387020ddc17655f18be60f2499c55ef8f760faaaf6c4a5207957ae2f487bc9d7b0f2444d4cf1875633c2289c3b71d7904d62898134abd34f2413a84ccabcf171c2e18ad8a7db0e7c9f655e58ce21b8aaf1c6670cd60bb2aeed5dd084136062e385c31b0157861cd8c16a7d30f249f44bd98b9217142e18bd89cc7015473155df8b8a170c55c48878be6221aaeec3b70282013c0e64f03876e3c0c17782ed03d63d2aaedcc532bb3302c70c8b7ea763304c63f86cd18d904d6159813497bf171c2e485c517bd477e9d89124a34f2fd40ed8b74a33b076c4c24be38b8e17242e18be2a32f20c470c50038bde304a7f7cc5303b62e0a143c287161a07645bf428783ba0a1a7f5c66f083d3b3e3378ece97430e741cd839f174135463cf82b11aa13fa67f790031fd608cc11f8fe8a0073fbc12082371fd13fae7f58239232d3fbe7f79003045e08ec7f45003a3be08c48014fefa34e467411a8fee9cc70ed402780531cc5575e2e385c518e157561cd839f149d574e27d88f49af7171c2e28d7aaba34a6c1f553e9873e4fa4838481981aa2062ae7cbef06663072ae6c9eb138a521450155cb878e4c2ca278c16860f0f2c18355c98b8e17142e18d96ab8f234430755c58bde1542ae1c5e30a49570600d800f029d56fe70c8851289d2156a4588551c7d56f61e48c84ab770ddc3e94dd5816e1b2c6ea55b98d964a62a1cc6272872521aadbc66d0dbd562e1e683a10f36562aadac6ef2939206e37783a71035310e6fd8c4327461332aa0c5ab2a82010aad9c6cb016e0992ad8c1212a3254b2ad7ce3f2b5b4acc3904f0798b230ec1cc83eb111a4a047838c82ab57059c10f8324ab534e8c26b81ccab4f30ecad2cc1503ea2ffaa4dc6c91c694bae332866d0f2942de85b8c4aa17f178c0e94d89a5d6362285bd49b162d35a66b48caf194a0cb465b4fbd8e5604847de50aba16e42fc11990aaab470aec1ca55a18daa1cd43db559f8a9a310c3da559d8b0231daacdc6bd1085211e1d185cf108d56660d58b88ab2f25142868882a52b4a541f241378b12164206cc5e7026e0362946d28d11b956562bb8c7cab271cf409f4293865e084c149925d23cd23fe12288fe81b70eec06d5591875e447aaacc1172ab1)) (q (ReplayFast.packedGroup 6 0x11dc3f687910afa0f742698f791efa376c78b969b1dee0c8411a890b05fa212c6588cab10fe1cac1a044d3914e1e443cf84770f0a1a243d1966109a649ac4528f3aa4d71e8c3cf88a51f2f378c78f892d1d4d134e45387852cc21e4423b868900423c7426993911e3e36cc77e4f1d9dd636cc78444d3850a134c6e18ee91b6f24b474344d39b66371c26982390e06240cb2c4db380da24ba480c04708ee4efa453c68910423e0c7cd8f4328ea3e543cf92bb0caa00844538e851c1e12940ff889925ae4d544828901273a39fc6d992df1e0936ce11c8d1781f637aa4bcc2391e09229e016803b041609d470746898d12229c38394751f2924760289450914f1a243c289788d131d0c41086890c6200847c187850f223c5cb2a805104161e7c3ce88a68d1320843d187a103d61a2432680170416247468b87851f05345e383878b27ce03ec68b947504ea3ce478d8e511bde195478e491d83d61e843d1864d104225e448e4d17a8ea377a4bcc70728ea598468b491d802e082c3ce879f1f06229e30f82a90fd91a26344874310420ff4010879d0c9e19c433a8d170e0e1abc79a8f7d1f061c643c88f171d3e595407d8ddb006a063c48e88a7026e25e248ec6892a5624724bcd2d711fa4d5c36389789a2f20847ba8f391f2a1e4478d8ea3125a03ecb3f492d848200d40c7926a923b24042728e711c4e01dc0cc9396904311d4410490b846a4e22410c0f30cd650dc010859103773a9c2728e1281871aac32640898f461e7436d4021818600849d0843f27924fac0444021818606ec6d280c300421e34b3b481d8b7616a4a3a8ee709a106e62dd85a9099603bc264408986fe0e3439e80888187030c01081bb087e598c6ed8f4d1bf64e8449393c90892096415e848b0a363d8ca2d853f1c0a39346f780bf9d3e000e0dc8189017e000c40e8816818700840dd843f0e8a4f242c080c28e8b59ec6e984431b9910ce74b844b1b750b6e9b68dd708963d1a061c1bb00424db421f80c30896110c6e68dd71bf64e8449393c90a0a39d4154966f1b75030e0dd802126da10fc6e98f4708a23cac6fd93a1124e4f242828e75055259bc74b4021804201bc0dd843f01f60b6c18180c30cd650dc21984411c4613947b444339c3a139479d43038de6249a061d66b01850b6e07d81bb05b619ac33b966b1e990b6e0dd80e31ea203ec7a38047087e16ec2d4820b04ea133c493966b1e9a50dc3848f548043011c0dd80210c6e083421f809f080603ec21f837f071a59ac4968787043b3d34061cf3508823d8a010c43f008e0874010809f06fe0e340f5942d034a0c0c06182db040d0c0e2dd839127760876023843f071a16dc0f5821c837710fc1c885bb071a16dc0f5840503760c0c023807501ea03c4057821d80564efca16810c837708740d7843f08663cd449393c901221bcc7ba81bb0cb214f47be46f38b7616a4048937d099d06ee21981af043a3cd433b843f28ae381401796670d323de40dd8f750d5e37ec0f595fb1dee07942d884050b521e8c2dd839326c23dfc9e4851b124e122c33d93a1057a096429e8f7d0e32002e3978919123a23ec40a800b017910ce10e843f08a610cc353862e8d170204a87462f880a10a43d185bb072616c42d481eb0c5e19dc9d09667279257ec9b082bd0d32146c34586f31ed23e6429e8f970e321cbc48c8703278e472473b46f383d619dcafd84290e0e02444858f950f223c6a345d6850e0e3bf2317d6811e761c1cb464433843a10a421f84332cca5982219d3a127921cf4b484303843a3734b3386991bc606bcb3f8dda843b10143d183910b761e841c985b1070e16a43cf838d03d60fec345865508a218bcafd93610c9a19ec34c882100b201fc03d8075086636dc19482a11b66370c6f38de306060a2c0f28d171a3a0874379874528752086345845103d618bc21f88210f421e8c20296710c9924b6a1681a505dd18be3458451087e19d433886310caa0fec1c3838d05ea4f5402c807f010201d46db8dc31bbe37946d986832d02378c357828b0c5e379c3c0831f0ab918be0f28719060618bc427821c8d1706bc21f868b1bb601d49ea81af0d16376c21f80751043011c20283910b760e342db81eb04164efca16810d0056030c9dd41af83d619ac0d7468b889e0fec21f8f6310421e2c3c08f7d1efe197c38c91c91ce2017449694231dee0c0c345968101e6389c77b81e507220e1c3cf8f7905420a2c10e8d1d10921bcc47e492d8f020e1c1c692e90651208621f91c91e2e0e1c1c68e71030e541477b831f046a0bec2ae8f7f0d16208411a879d19622c844968581057a32ac9ed872b1ef915763d0879f0ab95416a1195051bc14c0e02e818726055a7e22f969d8b223a7a960d2c1053d59567be8f351efe393438c965483bf00d40ef55fb8f461e8420295fa8df71e7c37d431d8ac20c72b01d3c90a7e580ab4dc7a30f3e2292b4cd6592d2b4b04b4a431d8f421e7c34f831d0ed95a5e3b98f3ea8db0144a3656958caa11449fb569388a23cc2b48c6510ca63e2c7b581bb1ead1c163d1879f0e095a3e9608162aa6b3dfc3bd8f82a7fb041c2af819927f936963c68f5e835f1e8c3d084052a6906b60d681af1b4a07943fb568da8ea3ce2b45c18d26055a2614e87009bdf00bc0188deea6373e5c98d8e52816b015405a56718d32) (q (ReplayFast.packedGroup 6 0x13640d681b908221c347c3406b835a06e43d1879d01863cd4335806b01863cd40d68f310f461e7c38495291e75030e0d68f31007e136426d8f3b1c3a057c775823901e23732035c6db1e7100fe0d6803f03721e8c3ce806b2ae63ce2035c1ad007e3cc4035870d1e69025e9aa870307fa079449a92a30e921d2c47d8cd70d82332a035c66b035a00fc79887a30f4207ac3848f3b0d1e5a1c326403f835a06e401087a30f4207ac207803f0cd601ac24c80c3197101ae01f81ad143d00fe207806b021e06b40dc85a90f3a16dc01f86750a8a025c3868f6b0a4e21fa04bcf631efa12642938cc2807f103c32d806b007e06b40dc83fd00421e8c3d0879d0f3e07ac04b8f63093233245118a2119964d5c35f864d11321c2433d87031ef223ec9bc86971dee3dfc3a38934812f103c386840f0cb606b40108e851c02025c3e0440f835a06e43d1879d081e1a7eab98f66881f01ac0d681b90d3e229c35a88210822103c7ba4821821e0dfc2d480b1093607546618b930a4e048408c8f7d19422c941ac88208d6b01ac45380210d6a59649608daa914f1e143c38f830d6a3e540778e0e8d3f06b40dc802119120084278847b8afa15ec65e4097a5ae2414b2c406b835a06e40108097114e01ac24d8c8880d7229c34f8097035a06e40108cbb00d6247416f867109ae09d4704406ba7ce36ac6b58da30a3611ec2be806a88f711ec6ef96991ee911ee01080ef1b5e11ec7024dab9f1603bc7064da38caa197c7be4d6b881e008465dc4991911229e0d68097037200842088f671976380407a88a699771294644c57d197111eeb4a943e812f1a7c02881ad037210a4010809708f632247008a1f08fa32e425280a71ecd030e51180c2991306b407788a71ecd287e3c68f70914f06b40dc842900421e7474282750cd611f465f8cb90d9a322223dc097035a11ec07a8e0088f7025c0d681b90d3e10447b393e71ed6197c01084a50f8232e496b890508f659647b1487f999e1b1c66147c180764eb2208c7a30f3a55ca04bc69f035a06e43e084990936025c207c66b1d0a19ac3d1879d0db6382204bc49b0932008445380971976103c208806b10fe3814a808dae925b51cc483487f81de3c6c7ba8ddf125a3a8a035c021283e164403580ef1d4501ae6fc8e0500d637c204bc4990936229c9f38051035a10a4010847d034221fc04b93411ad637e47068e051be2197c035c06b08da136450f8df702be382a6b5c0ef01d6331626d8e2a943f136c6f64097a7ce01442d480970c6e1494105487f8b5221fa453c91d05be19c426b8e090346034c0a547c18d3e06b40dc85a919861f0416f81a310ff135c292814a8f831a7c0d681b914461e74664802119724f9c02884290f461e840f5887f0e5632842b985830b1233146638b252c9e2e4c45387c108f9229e511809786fe16a404b8f030182074a43fc69f035a06e43ce93e70f4620847be870d2ae63e2a411c50d27ba4a9a410cf2114461e8c3d08387071a07ac335864d0d2a1a441908eff1f3a0bf465447c18cd6030a34fc7c10d3e1e4472d47c1835a39240dc85a90b6e151433a87871c9a1e8c3ce870d0db6394234fc1ad0372392434f87c10f0a396a3e0c1ad1c9210a401087a30f420dfc3ce838d03d639541778823041a005c023864d08fa13643478e528d3f0dfc2d4879d071a16dc33886752806394472a85450932330c664872b1941134e07b81d2835b35ac3e08477114e208499f88211ad6229c34f87250f2a287c32984d310fe06b4792487f8f8235ac23b8dea835b1a0401086a912064d5448292d7120e3d0c03093c107fa1e5c981887f006a368c18e81ac9ad71f0423b869f143e194c45384d300421e5c3bc8dad1e7e3c8c6d58de72cb22414481890725ae4d549e0887e8f83287c45384d309da00843ce879f1ad6187c3e087791b573c8c12080fb1bcd1f0665f8cc1197a171c2f9860711da23bc93f92810f8a1f041af87070f5935ae010926a943f134c410966891b34b4c304468980421a2234fc4d310421a7c7be87731efd1a7e269869f0caa5a5cb30469f914e134c01087971b6e2414481890725ae4d549e0869f1e4236ac79e8d6b10fe379423b85911d5521fe340803527ee4c0ca9093570a1a17d424085cb11b11a7e45384d3004207ac33a93e71e3a21fc79f8f091c821a7c23b8dcd00630184018818d011d1a7e38187a30f421e7c50f8cc10c9a1a7c34b8eeb1e761bd4084487fa7ce00843b98f231cae3e5c43f8de69b6f1a0445380211b6e3c74354526b8b223ada7cbc0612d153c7645384d31e3a1dcc7914f1d848203ec3b98de69b6f008479086a91ad7090407d8de4914f134c3c087911f4521fe23b85911d65208e65f8cbb0e56327a344c4772d39134e01087a30f3e1a24453882309a63cec3c287912cc2229478e44d3914e1e4441184d30d12008443f8d6b2d3636dc2c88e8a9b6f19546d98db71b8535ae32a8f9690ff008443f89018b223a9a43fc6550e8600841c3838d12020c8c2c88e8b004224042c88db310fe0bfc72f487f8e8616c42db84290aca35ac2a792b51cc9208e26988a70d121d0c4108429004216c41c3838d0b6e3de43c88f1710fe240473885650646208a43fcf170e860e1c1c68ddb2d363bdc425c321046a4d42269c8a70d121d0c41083870f3a1e7c1c6861f0f0a) (ReplayFast.packedGroup 6 0xc9bc8021017e3da438380911ecd02fe01f80030f46100c3d0867726f21e447cd803f00aa54543c88021012f1c1c7ca4021807e599c0018695017d000e3c0803f27420b843c980bf012e1e4468b803f27420b843c08793017e025c3c8846b00d6599c20580030d4610a4b4889790c5d000e01f879101223e5401f93a105c21e043c980bf012e1e44782805f0f2602fc32886e7007e19dc48e937d1bde11ac9e4851b124e122c3c893a107260e1c6fd89af057a0964010879d0f3e08e465f8cc11722175472d8e0f08f6086c00183cd248d025e01f809100d6599c33d93a1057a00843ce879f1ed63bcc18186f31ece3db4329871908e2116421c8dd71e8e146c11c872f012e246205fc03f274237ec9be8677123a01ac15e82591ec63934702846b0d1200dc49393c91bb6122c28d80be81730eac955956e811700fc37984390afa0c0a035c4ed007e01ac379932081133d3426c8f7880d700fc2768302807f00fc03586a124c501ae045803f035e0224035802103d602e479a8ef7006a196c24c81e500be4d5c44c88a3101e023411a8f170f163df416f8f79053e1a1c0d642df880a1e8c3d0879f0d324aec326429f9c4e137c7bc41ad9e6a196c1fd81ad1ef21abc47d87192a6906b614e8704817306b4045c03f035e101404480210f461e840f583471e723dd401a808b1f0e1a6432686751f160a7c77d86830472017c05c429f868e00fc0458f870373020497f408b868e00fc0d782df1ee900fe03584ed037200fc04584111ea1022e01f8f2b01163d3403584ed0112021423e81b900421e8c3cf8499197208e477788a50e0e3d52045c03f1b490226044803f035e01ac27681b90f461e7c2088f510e12022a044c06b007e02247a683470e1a3d42044c089053e0b7c1a387a30ade3e1a1a3c06b09da06e420842df8e1601aa14fc08900d613b40dc84111ee902260108089035a119cb4e41ad8e1a01aa044c06b0e1a376a035c03f00d606b4044829f01f6376a14fc1af01f6374a044c1ad00d600fc14f8f4d01121e3c7af4089807e0b7c355803f1e1e19ac04487a30f4207ac32683470cd600fc795881d1d0a288c2528dfc868f07ac3d087a30cd6193400b93cf00520094218803f046a3bbc152843685bf008498e8f0f070e0e3434886951eb2212c777429f80d606b40d780212d3d06b60d6806b053e0d1c01f82df1ba50d1e1a396811bc50d1e01084631d9a240216fc02108ee164474b429f835a01ac01f829f1eaa0224328803f00423d7cb4d8eef00be1e44787892f0ef23d6214fc1ad053e5a043c88f9a853f06b403580890ca25a0422f86a500420e1c1c68f1f04820a7c8e29505063e39dc77e8ca705fe59f214fc6a10d3a3bf4b418f98835b01ac3838089807e0224a3a8f50811754a47aa4089a8ea008422f85911d4501ae3d1879d03721a7c01f8f47035e3d8c35a80891e2600fc7a381af1ec601ac798865500421e8c3cf8699081e1bf413a829b1c023bccb4787c0811300fc7a381af1ec6022477980810e0e4bfc7b44089807e3d1c0458f6b1e6206b40d78f630f3e1c1c04441ad835e3d8c34181e50caa0fec20280210f4616ec3d083930b6216a40f59361123a19347b68e490d321c6414f927b1ed1022e01f8f47035e3d8c20287a30f4207ac33a864d0d321ad2035cf31007e3d1c0d78f63037200843ce806b1c020b7c7b384a501163dac3428cc90d92322a045cf310caa12941fd81ad1e261c1c7b483470116103e12082371bae4ad477943478f3a33246c7824108ce375a16fc7a30f3a57920d6c7911ee101ae7988021009a4e8c10582bd0cea3dac03582df1c92123438c8f6d0ef63dc2035c03f1e8e06bc7b1804d041619d47b580ef1ece3cc432a83fb1b4e06e401087970f3a1e7c789806b011632fc66b8cc908ce160c2c4857d092212842b98dd719a62ca46678cd10be6061c28e944b0aa5022e7b8808b0ef23db2045c6610e3219fc481808b1916282c36088fa81171b0c3668a2111f500fe0d681b901161044207803f1c020134105879f01da388c2728089a5763da2035cf13048203d46eb403f835a06e401f806b011602247b183470822103c7b387a30f3e1bec26b82df1e2608dc7798707114a3da237dc4a51ed616a43ce85b71c9215142938cfb0d92365a207c1ad011602247b18f67081e1ad63838f68881f022c0d6840f04ea3802207c08b035a3d9c12c806b01123d8c32a803f00421e8c3cf803b094a1f0444e88a5102a3bcc11c8dd701e2103c71143478f461e7c2088f670e0e3da44528ef3047208dc1a346858cea082c70b80471e2609046eb43479bae4cb47894089835a06e433580890cd6022c03581ad00421e8c3d081eb1ece0d1c7b486850d5e1ad432686910d2a3db477986fb1dce380237dc1e50cb60ff43e0889911f61c643c38f6a8d6b022c0d68f67068e3da4035866b03721e7c7428e01094a1bb456543478f461a3c37d408b8f461e7c045952901160d1c3cf968901850d1e045969b035a06e4208803f0e1a3bec11c8ddf01e23312061c4db1c4d022e26c81ad00d600fc0dc80c31ef219ac2088f870932196c0108e851c1600ec3e0889d1146205440783471bc6018404584db1c5e469477e82351e3e505472981891d4d0d1e3358e851c1616ec2d885a90b6e0d1c12c80f11c5a103e05080bc8187)))) (q (q (ReplayFast.packedGroup 6 0x10142018ccb29c6110c66bc44b201533463f091bc999f1f644094ccb880a100c911851f2479064e9e5811903252ac645c88f28d0f10142018ae7156210ac3439158999307d40914cc58856139a661c8bf0c0d1eee3dd83e6997b465c4774a6d83ba076c4a84a3783b232f24c9ca6d146e38644c94cc18b8e17145644cbd8c124b447104cbb822e064265cc5c90b8a2692653c7390fce189a651c6df2be9328640c8a41a3ae2902644d52d247214b25cac72b21452e4e06a84ca964b1cac8994b1f8c0225da570c4f328c92b6636f963095ab191431b84070806179c06a84d10a4a1b72561c0d50a25053e0148017029e16040a34ab983ae3b8a533c2451c95290636f9486944f0efc0ea4919875a2462511c5e7295d12ae39086c7127622e42554a2187720bba492c2b107b2249250fc4451fb9282e7ea9149088a452a4d7c39f265d25e61d287f10f5125de3ce81b10bd24aa2497d233094a414248cc2b106920bba480c39f2371229e45a8e24914b17c444cc4f111e921fe1ab948e8d5710148b9864308864612344d2d10c1d197e4d08aa1016e29021c2cab9023225ba0d1c3cf248d00fe01f92a903460e1475a44d395b211ec4d4438583621aac2bd84031e8206c401480170292134c72c41a3880600fc9548f41080a3d741be81b1070a197c0d081a31bd20fe475a844502b616142c8465f88063d042048e590a8a134e29389f0807f1014201838d06fe000c7af803f09a6197c0d09677026e3ada32fc0031dca100c7a184091cb6151434444d385e6068c176403f88063d0c001837f071a00a400b803f0a36149c43f8e5b029a0bb40018ee5080a3d7c2018f430c7e007c1a687931f06228444c8e46807f100c7a1865f00063b942028f5f0052007c00b8409114a15142be88a7028e134c01f8a6725ae0b244828f250f263e0c9ce823f013e37aa269c4051ebe100c7a1837f088259dc2698f70914f000c772837f071a0af41768793033e3e0c6f5823f1c8d22960018ee506fe0e3431f801f10fe29c4176834d0f263e0c51388a1113308cc782487f80063b940148017057a0b340a68e5a90fb101c2048f9f1f4216fa425cfe70462451a410c4f92c71207699d9124901b191431b840708061fbe26484cb04fa1b723e0c8ef25021ea23cbc33907d51d261ec92f48e8f224c468870589f2183237dd3230c0d1bce4cd960708f515be0d885dd0add1b0e558847b13411b0636386c914891ad600f8017013d0d0604982fd268a0d02355d61f13f91a8ea26887d06811a7e406852a8d3b05644fb4691abe64c3a344c527059a29c2343cad9081a2b22342cf6511dd196e2c189e48c3b1764a7845df880a187432d85df1d2a1104250465b880a3a5c22186431d3d177e30a85df094118762018e9122ca3a3c30a447b8cb6100c202915908f61874321915d08963f5c07d915a8cb711ec30e86430cb6110c2228fdd01f645d232dc47b080a18748b3864322d2114407d8fd88c8710fc317c63f0c6e1ab230ec47b0bbe1e3430bc4050806185c8ac844722b9185e220844d22d1177e202840322ca11048b9451f88a2404a248c65b0ea907a6b008e1883cf079c0f487ee891b1754321956e88f7177c2488617091a27940db847b0a3e426c2c493768a3f2b5408c858912ed11ee24886170bbe2b5423d89e5075617540db81ab0f4a1e6432286370052007c00b80250a0650cc2f586db09021c843638933127a020c751880125521d542f6851f11bd185e24684a189423a6474d861522f9177e2be89e4892312342ea92710bbe12444f2840311de20c4940883b2ade02c435e85030999177e23d85df11de20c4940883b094a55ba2efc48d0baa49c2248c48d0c1e11ec4f288ef0c5e1a1a23dc9e50afa185c248848d08f6177c56a46178d12140c4f244918d122794281848d13ca17540d587990c2e17c430688ed11de20c49408755107646d4ab7852111be125424845df8bbe2ae230bc9e50756175434245df87561754b2d87210d8e1664321447b8bbe11ec20186170c3a3a4474792a88d1312342efc40322b512364f283ab0baa12342ef86858ae6160c2c4857d15c225dc56a850d0d09185630d861525511a169e581190cd720cc466852a8bbf17542ef866b2c95177e2ea964b09da100c418883b01624a04ab786bd099a1a1c248cdbd0b1225ba246c9e5091a13b434285df0922175493988ef250255bc2018831107602c435e84cd0d0f15f455c45df89da15e43438ab889232b5456185df09211a1624689e509da0eac2ea86450c7e18dc32484030c5e23bc2c1858924e62b0c4bb868527951a1e2ec84908d0b20e449f956f112e1af49e88a4c8ceb127c8af466b875620c4940928f1075123624d84990919196e95c956e8c5f20c494087550a4e46d22d0c8390b4115be3cf85fd2551128630f8eb50c3e184c30c8eb725511246203840329e2132c35e80b1091b3e14ab7447b88064592214c30f1d911046318951a881f046c08b8b948727328c5c78119163d0d1e039819e8607016c229808c85c3017401981870476023a16fc73f027d0a7e1d486c90b8e1eb210dc1d7160506be32d87c0835b136c83540bf82024d7a048c03d04b9022e968860680d7469c5ff403f808250aa010c5db2c69000e01f93a106fe0e34001808b08d6580a001c06b007e19dc20187a30f42) (q (ReplayFast.packedGroup 6 0x1b0c66540eb8942275c075863f0c6e1ab4361892e93af101c20184cb13ae1332497c385080a26f4353924d247a139484046c3807e1ad627a89fc8baf1eb4ab783a91319150e3fd87ac894318dc00b85d70942082c03344a18c8a18dc36f85d70a8612843f385438806101435a86450c6e1b7c2eb86c10d8648fc917924b0f221e14907854324a5128600b8403004a521c92b80dd125e128482846c38c8a18dc36f86c294371b2c43c46b58f1a191431b86df0bae1ad4361c6c124ad1ad632286370dbe1e1cb1d4649936e2b2c70c8a528c5f407c11891f08baf00fc27c89fc837706ec74b45438592470a250c25f148900fe3f5803f0b0e160c35a86190bba176c2a187930941150e2c1863f0c6e1ab42c385710052007c0b88543070a12c431f86490f2a1db4b2283d106f20c7c15382288a8700fc2ee8a2b0bb6175c31b80170c921d041d683f907020aa4a48403f807e00843c5803f00420ecc6fa863f003e005c1fc83d307a24b9c05385870b061ad43c38fe9137900fe2c385830d6a286c01f85430943334425045438b0618ba250c5910d8500fe2c184ed0c261ad4250803f0f0e1644202840315ce150c9544a2b8052005c2c3857b0291286e1d8849d01f218842d885fb223e0a9c00f8029002e009421b8637093a3a1407a859f23fa191436f8df50d820e14258863f0c921db4000858314be1ab41f78fe9146228ac3a58a1a9b6f08c49954cd1880633426d2c57b029921f62e6850d023650d201fc03f10f929b65368ebc9b2f234499b4aa189e22a826c7c4f113d52a8627a8aa0998320c44779270934b07643448e2092af33045648aef136a29442f981d929ce3862406d0111b6e405a30ec49b093241021c2d385070a1a1a2b7c4070806255a1c2cd8f09da4e142b7861d070a13cc4d2461d8c3a52cc40643858b064e146c78d970b0e15bc20284031b4a13f42bd838526ee425c22090989b4b363c2798aa09b2f363c9c28d9709da52cc40684ed0c3a27ac27e8dac9b471f7c310480d8c8a18dc36d85d91019363e9c28da51b1e368c3434ddf9406171c6eac60711de4a04ae64da38ade368a6e9c6c1231936de221902493af191431b89d70dbd36be2068dad8b0616426d2c6451b4936ae4e286c914051b063608a510d962b226d3c407080659226d2c63f054e1bfa2a0c6270a8252c22a1c5431f01368e2c38989aa9226226cbc6872709363e9c2816f094227f268bd15b2bda45da67dd62f0c1d334666594e129bd32e63228637077e475c36f87bd0f0a4b625c9ccfb13112b9e3a29662947728ec3ce8cc0951b0e9c6ea4a898be62822405c6cb101529d63f3911e93af179436e49578bce2e4a343c16f13f90aee1cf933082df05bc15d85eb0d0d21fe2e48a368d0f1a744ab89d113be197e19d95ef0b3505be2f5879f0c7e18dc014801f002e197c1bb837d076e05bc3ae834d124a4c3c0b890f30ad61e140a493b305e105be2f582bb0d3a197c1dc83b70d0e00a400f816f13ae21fc53a468792fa11ec4a8465f8bd60aec34e86870fb2197c3cf863f0c6e00a400f801707b21d741a68925261e0ac40b8856b0f0a0bbc176951f276521fe3ec85eb05761a7432f46878bd621fc1a68957003e17ac014816f13ae1a1c00f85eb005205bc15d869d21d929d634390ec93af10142048a7490ff17ac15d869d10fe0f644ab89d713bd29d62ff875b0ac9275e2f582bb0d3a39cc4eb469d8d3a255a43fc5eb10fe00a400f94cb02e2249415d865e90ff191431b945511d6518c420873926ee179436f827705e11a760ee89de8d0f1a744eb465f89f217c450185c70c1a23e444a895713ae24044ef42bb854e1f841ea887f0fc217ac1ea94cb0052007c0b8865f0f3e29d4322863f0dfe1f444ab87d50b664b9c01280e90c920aec54489bd075e0fcc00b8637041a1df498a91df01f6048c19b86869513191401283950552095a52fc645005219240128a5e94eb19140148649004a587c52fc1b107620a9c1fc82a906ae290612b95a29477170465c81b1255126b6476860e8d0f297c50d81f51475197e3f086450c7e1d749d4835127020c922f5c65f0bd629d42c485810aee180c34387d90de713e4355c50922f91a1620186ab22c9197e2f58a750b1215dc322863f0c6e101400b8403004a1e9436d86850de61ab415480dd0d8241048b5915f22fe110c32f46f388f61bcc4d689a5073e2902342ca750c8a18dc3d286db0bd616242c0857713961a141cf89f713d629062f7965a8d0b100c5448a93151a1034363915e8bd729d42c485810aee16442f589cb13d629043428a029483191431b87d914811a1628085c50d8e27dc4f889df0bde1a1499b49cb87aa33422f5ca750b021e7c301815b07aa1f841ad83f91c520a9c154837d0bd64aa42f684f9139626d44c688f51349272e4e58a03138a2b56378893094eb16242c086030c8a18fc31b8029003e005c324840315a229d40ad83d50fc20d6ca52965d1c521ab415487410f2a1b743ae84dd01f6590a53acad109f229d2568c0d5257e2b5253ac5811ad615dc2f8860911de20c468b8ad1135a54b453a847b28d22b9a68bc5811ad617c430488ef106223b446a85f10b12160420289f113ca2624215850d1a2e54b42a995c513a2054c1ac892513ae0bfc9054d6b8b92170c4d44d178fb233ee23d8a029997) (ReplayFast.packedGroup 6 0x4d4224fc0f52aa6127a174cf711e4a000c77285bb070e16a41c689511e0a08bc4ab895d1e8611047af940d15ee0ba473f83231f463e5426482ff093232a24aecf7112a2255c79280031dca3c141178f2500063b941bf8387071a4fac9e688ab0efa0bac8708e7f06463e8c17f8c9c92af3e0c223844d1ebe3d0c57b93cd0f2925467b88387071a4ad44a88f83088e11347af8f43115654124a8cf9b1ee2469426f8e30925f1e4c7c1489b9ee2136c718449f9f2a3dc40018ee5072216ec1bf85a9099e383c141849f04be33d20e1c11903851fbe1ea94928bd717ac60a470583ea0992066c017019a4c7a35ac6b521c63f540bf90948d6b4d347d7817d1f850e4e20783928d3b004c9da465b9fde31ba31bd15f0a4e462230ac6cb173d17ae5bb81db1815007e5bb81d91609005e31b89fd002e17ac00f456f86964f5a00fc0170b12196c47686150c6e27f4544801f002e15bc4d08581154e170c3068ad1154115be32d888b0ade28241e4801f073a0fa2342c73929ad196e2b795811411185630a86370d6918562b7863713fa282400f86148c870e649dc416f90261e143f9401f8c6e007c4fb8577002d007e4fe801f0c8627c400b8ad12bbe17bc0b78a030cb6181c6ef88ef1b524a043d489d08cb7007c5688d8e82df27f40b78547163e007a0add47f1295007e00f863702b51926a3d94b08c8b233445b46438b02005a31bc587002d185e49e88d124e51856ac089ac8bbf0f242f985418b8e0aea23dc3c9084b17cc204c39d0b924cc2203d07f11dd10161cc833b07cd005e00f84070bbe27f40b780170fda1a7434244038be6053e28080298df638fa00bc017029e00a495f95770bd2475c06a8648829f177c4fe816f080e15ac0a786450c6e005cae184030a821a1420280d50dba369a202c40503ba1022201c0170bc6177c4fe816f0805102600f95d2880b25bc27d895c8807007c3f692bf01aa32e200bc0170bbe27f40b78407003e587c4cd89b70d0a0f243c686170c1e506c47640178bbe27f40b78407003e10142018409036e1724b0f86150ad6053c342860b0f0a1e3447688ef2a1649fc418801724de043c2a285e10fd9005e23d81b7003e00a400b840308122a5c54f8a9d0f3a17842a2810f028e23740e28f9114fe0e9c52a8425147d18562ef89fd036e587c203801f080a00a400b8403029218544b28a930232425c84c84430c86427230ac5df080e27f40db961f02de1a143c686170c1e23b4477927f106249bca88898302322b7a2efc4070af6007c32286370052005c20185df131206c42ee91fd126e03544a886e3140627c44f589c5081a1b3479c86152475177e2ef8407880e196c4fe46c18bfa1f3a203c4070adf007c4ef44078d822794203857d113615cc0b786030c0225dc4ab8a08880f2e4c20385a30e0a05bc301856f054a1fba203c16f0c06101c4978b9292af13e43768a6c92a300a429286492aed24be29287ef8c8a18dc371801f0fda374a203c6450c6e101c20185030fdd226eaef856f1ad521e637692468e0b05bc38288ed11f249fc44a88792a22296243cc12b26162bba382c16f003e17c430187050ade584430687ed125d1c1651d87048d83007c6d6869d13f919263228637194515be281856e8c7f13648bd401f8552007a2ebc7e71025134e1e8897c89430d2498743858be638fa1afc3cf113503ae8a2918f051641aa01fc10f038900963ee91ca803f128400f803f13fa587c07584ed007e27f4012835f2b12172432286370dba11ec5288cc11c32583c56480b11b4d0d7e250803f13fa0d7c0b789b686bf00fc4fe84a1004a263407584ed0be65944ac489b4804b00fc4fe816f007e27f42508d6b01d613b401285f1070a0d7c26989a90bca1f9c51b8f8d14e10e1601f89fd094235ac07584ed003e1824477883112a221e44b985e50fce3e344b0435f807e27f42508d6b01d613b42f8860911de20c4476927f06be26dc71f82a7131d0d7e9e5835f074e487452940dd874e4f2a012c03f13fa17c425086450c6e1b7c6b5801f01d613b430488ef1062192401289d70c1223bc94088790d82175c4ab4025802e009406e86450c6e1b7c1c2820f132625cc4c686ed0c7d275e3f3884092fb0d24a2249739c4254b44b944a18c8a18dc25085e90b3e2b62250c59f007e27f425095e701d613b42f88dd48943167c2be84a092bb25bc4ae88f512f926f67698231047e47da425c84b226d21e64ae965112f91a1e120823d1fe918fe821913104be461a21bc3cf271d053e2f985ef15d1007e0a787e7029e0fdc00f8029002e0094153843701d603ec31b820b09da00fc4fe86450c7e1b7434388791fd2590435685030d8121e65078a2f1462284c36485f310f1053e00f8029002e0094153843701d603ec31b820b06b6053c1e8834f06f20c844de877d1fd1053e07580fb01f2007c0148017004a0a9c21b89d706b603cc5158a450052007c0a74a458c8a18dc36e8385080a167c360908524ca13949244a2b86b600a400f92bf029f053c26e49d786b6005c31b820b0c8a58f439c86dd137a36acb1f46c387aa1f42250c0eb007e1422075c4a10b1203aa343c03f0d0d128625086c3007e27f42cf961e925f0e14202917309b24642361c03f13fa13e425089d7070a10148b3917909ca03b483240eb93ca18fc31b80eb0d5a))) (q (ReplayFast.packedGroup 6 0x14fca0c863109864c3400d810725ce1de419144c3800605ec2c88e971d061e246dd4433853201dc145806d25d21a94001837f0b620e1c2d4879d0f3e0e342db856305b62b9c3c2861f05da1fb4219877907ba193c02985650a7e0664a0c8421064618c426192e703a65702327c003109a112c7878ec70c9e39140c793c4909b000c6df8dc71b6a08f40c593c48ac70e1c1c680730ac622ac07d821c8f471e8c3cf9374853301dc03692e903da1a941c885bb0f3a1e7c1c685b705360a6444d807301ea50b405788a1109a08740dd48a1802e22ac024907691370a6c03b806d25d20a643ce879f109a0b6c0ddc5910375213630f82a70fd91e86286876f8b9a50d22b2c53f261a162c08385648ea30124210464f80063c3c11e8ec68ac7466419182248ac34c0494f42cb800615841658ebe8ac3000c11e82371d75127e196952485d33dac7898e6d104e3922165c23d04663ba213fce8b05923aaa0fec2ff1cc901b6036878d00ed030e00180c31d7e3b7c1658e3881874dac16482cd1c7901b600b80031da20a2c78b80770f461e841c3879f071a01b46ed823b0066030c77b805f2d3a09fc0fe8f7f06420bf40498a191966212497d944d1efa0ba432686990dda3de2174c79d1962000c76880330c9e19b49a786c91ee907f677b80031da200cc78b823b0ac639c40c382fb0ede09747be40c3ad3a3c5c0618387071a541413f40c38ea2000c7688ddb00663c5c11d8f4d00c209fc061817b011e201c97d944d0f0a3df2061cf1704fe376c0fe80c284ff000c7688ddb006608ec3ce879f05d2187c3c28e9f0fda3df40c783dd05924f0ca2641fd80060dfc1c6827f03fa516417682c780a6127a0fec0031da23c5c1bf838d05d607f213fc0031da23c5c1bf9079020e07f6a9d8e4c81872b9cb4e40899c364dc4a38406d8516030c0fe808900063b4478b8ef7045e4ef400980450092393479a827f107e1c0c16392e10ac23dfc049806d27c23d32163cf1700063b4477b822f070e0e3417b8321126a158c7a641fd8186000c768828b1e2e01dc1bf838d1ce20b1c15e82ed05d651640228f35082a198c0208ef7045e01a40fe883f0e06024c3b78f7e858f39c406180031da20a2c78b85bb070e16a41c6884d05920b1c7be8e4d28b2011479a8415063e3bdc17d80fb01ea3d8c70284cb09363112426c0c305162134044d2b501f64ba4044484d9ce23c5c1c3838d063e3bdc17d8b49030a3a7a061c19b051603ec7b180031da23c5c1bf838d03420bac72682c7109a3d3407880c2909b39c478b8387071a2bdc7bf832305fe30ba3b8c6c9189919fe02f957a8ccf007c60a44e189c2114c2268dcc89c35a4c6eb44318006195c3298ede8827000c76e823f1bc50876b35821c85d30b6c7b18ddb08923d32170cef71dde111c779408981123d8a145c79100ed042637886ed1a65025e3788d2280ef01dc0848f8280ef01dc7af80971bd6112c935409780ee3d7c07880fb113501de03b892f051601dc93580971ee2114c6f580750092069404f409785165a047cd80970f461e7438390f11f29025e2608096851749ac7a181091f0611442268deb01f63dc2084c79300ef3c941748deb05160b847c180770212000c7728657047600cc225939d120a4bec270407780063b941708f830cae0a2c03b8f2505d237ac11d8fa30cfe10c49748f5f08961e249ce817b030e06344818e7f1cb64d5408384132a4110c61708fa30f2a3e0c79280031dca0ba46f5823b1e0a242c264884908a24bec7a1929f28b2396a170c951051601dc79280031dca0ba46f5823b00661e1c7d0944d107e1c0c4858f050d2a2282145c28b05c23d7c6f086a1070e0e34afe954c85c3005c14581ed0f461e842188f830d2a0b8432644e192ae07f2218c0031dca0ba46f58f250f12063c75b428b85ee3c940018ee505d237ac11d8033070e0e347828321063e158c27040779e4a000c77282e91bd608ec0198387071a01dc17b828b08623c1418f807f09c33d7c49a884925f651347d0877112ae541c7c1443180ee3c940018ee505d237ac11d87a30f4202041118f5f08620b847c1844b17ed0b8679280031dca0ba46f5823b06fe0e3433386692bc63e84b3b82c9193d0a2e1c3838d064201f419140779e4a000c77282e91bd608ec2d885b700ee020403e8f5f1cfe061c1458fa30aca0bfc2a78cac851702047af8deb00063b943be87891f0501de1708fa300ee04262ae8f5e80ef3c1434682e11f463c940018ee505d237ac11d80330f421e7c3b98fa1289a20fc381810927ca39fc03b85611c621db414586971f350b8678280591e4a000c77282e91bd608ec019809310924beca268fa105c201fc7af895d09910b8679280031dca0ba46f5823b00663c1402c809310924beca268fa1109a4f0417e8e7f05c225742708f5e92bb4f7cb3b44e19e0a0e441c3807b1c625a042708f9a92af000c77282c90ee63e823a8c6a12bf9127e29f814c85d303ec79280031dca0ba424f93431f06195c3a88fa30cfe1aa4482890325f61c0c94f8e5b22563c146d993c71ebe4f8473f47519ee21d4478292b50e163e6a3a8c0031dca195c34186a9120a240c97d8703253e41f472d8e7f020e01c42b181950ea23d7a24fc2e91e4a000c772849f1e0a08bc7828f25099225463be8fa289930e1c1c687430642) (q (ReplayFast.packedGroup 6 0x15ec4f6476382d250823afc94b24391d161d181d72a8d1cce00a802703e207ac17682eb0e7a052238cc1b10f3a0efc95746bb8d9225ea359ca690e562ad2357c1f516491a8e0fe93168d270cb4961467b8cf63f1c87d818d211919ee33d8fb5030e42f233dc18102fe4002330c2b106960bba32cc7990b9a220a328c4a90b3a14aa327c42b09d5095612a86ba8c9b17f46d1407f80fe1f4a31ec5ef063916de3b3876300ed16d61cf929307d116c621585528acb17f43f183d50fa5158635e93348abb043c41887548a87103425344e18bfe1f3a264c3c903ae0e642ea9546898717a4a438627071256da25dc6bd2c6112e62fe85db0fa601fc3ea44898b9e04846444089889e0222219c5fd0e0110c63dc85a30b561f4c95781f8815300d4227805f2a11005e054804b002d104e1dc873929dd054631d834d056218f43188150871b0bc46fd94d887130ef4a9f95a125b21b4403b407f8d2e4b64358807e870f1d746d8437f80f64bb21a0c6b10d3201da18ec5c30c150bee28685ef0aa50ba62ec85050c410b8634d829b0852089a16dc04f1d9e109c33987bc845b1acc0568488802f005c11642cb802e3d2a138c01704e10ad600b87328517005c754427f802e0e22123c0171f1d07f600b876483f3005c40441bb802e1fe20a8c0171cd504d600b875e8187005c92a4093802e4fba048c017271501fe00b815080ef005c326402b802e00aa037c68300be195c11d803300de517403b808f06624bdc0b140778cae4f8a037c6830cae08ec7f6400980be002433f402f8bfe1d6c3e7400b924e121c25d848b1bf609649e493a10a7e002c01788ab026a248402c807300ea01bc89e903b2132439483181e5006e040405080bd102226ec006402f924e12cc25c802f00ee4f244938487096612ec9d0845b026a248403d80fc80ef459c8b5870d22d1002e4938487097212ec24593c90a3637ec12c93a1057a14f429f800b115604d4490805900e601d4037913d207645ac8b7909921ca418c0f28659006e040405080bd1022205c006891f0c5a1cba005c017279214fc29e8927090a121c25984b9097616f42da848b0a3637ec12c93a1057a015433b800303d600bc03b890927e2116c15a81350c9a248433d869900f601fc7ee8fa51fbe3eac7f18fe51fa63f8432880370e32002a03fc07f0472460483384df22e901fe8a1913f09be417a03bc0031fb245a41208239229644f4a12807901f900be00b93c90a7a249c24284b9097616d4245851b1bf609649d082bd0cee07ac03b877d207645ac7ec916f22e20ad401786590e32193433d868f0d2a45b489e800b8d5e07940054077802e249c24293a10cee07ac349864d0a2a4eba036c1990abe01fc9cb403980ee0a2c03681bb063a1de43c281fd00720244791967308b62bdc03a8e791e020bec12340918ef2024a01cc077051601b40dd831d007207f404880fb0186371c2288f08818707f418e806d051606ec01c80770122187c07d87450596030c1c683870e860c845f993fd03f1030e3a1838d070e0c84001837f05da0b2c2d483ed018609fc65281db171d09fe001838d06fe0bb416585a90b6e1514061827f1c7238ec72a8e4100820bf4351427f8006062c9e28ebb1d863b7c17e8d3c83fb01dc145806d03760c7401c809101f6000c1c6837f05160bb403b806d03760c7401c80910c3e0b2c1c385a90ef20c8404981fd04fe0fb40618b8f194a076c22d864e84ff14fc0cc91a283fb2fcc0fcce6703fa3ba2049c38d070e0c84001837f05da0b2c7918f0103f2024c64e845b2ce9024e6f3844b1eb10246048845b0f0a02441c3838d063e15740498ee91e023bcc732845305fe370c03a8246812702441c3838d063e157404984e100ea091c73396751e45091e001838d06fe0bb41c3831f185e50b4061421d8af6052a049c003071a0dfc1768387063e1574049821d1cce30bc061853f252220640a5421d80060e341bf82ed1e4639e40fc82fb030a2d22049c093034e380c3188577275d07e60018f231dc20b247ce409380ea1604b04863126c5024616586a500060e1c1c682e105b6087402493cd0ef20c849df809302f6068417484471e1e3d647228f571d8e399c04840938ef20b6c352821d279a000c1c6837f05da0b6c352821d009216a404f80f50036074c0a382e90186111c64e8e671eb100e601c831d00da03cc74d845301e236ea01cc28b00da06ec03b87850ef20b2c001803907ba3a1c7418e8b1c263acc13f8065068100e63c2843100060e341bf82ed070e1de419082cb0f3a1e7c7438e831d16384c7598eab03ca1a0c13f806505fa1c640498d3914ba35046a1884927da4bec47e888d289a07e412392cd0072244a18ec28b00da06ec165859100ee3a1c74584c90ef23aca14cc5c70be6150a0ddc43325d20a6495a80f103750a6614584c308660a6403b806d25d21e14001838d06fe0bac0618d0b0f3e35542b2831d00fa158497f86f508251596001838d06fe0bac0d385911cbe2d346dd817f1c6d158600185651e1e3b1c7ab8f591c8a158433045658862000c9ce890525f615946df8dc7253e36d22b2c6f50f464c6c78f44c380ee0a2c001837f071a44ac26185638f0a0bb2261c077051601b414c843309861e1497485910d4a000c9d38e971d063a4413f8e4689874ba41c3838d00a6) (ReplayFast.packedGroup 6 0x25d627a860e80ff17fc1d983d5004b1f7403f802492e71f6450a497187aa1f84a6547bb8f76182a25cc7db0971158eaea8971296e1f1a0f8c7ed05921e440f581f10ac525c61cd839d13151bf60f881eb28d5198e33180a88abb15744ed43ef8fce0ecc3ce81ef03e20fbc1ca954113710fbe4dc82a70c8e19041ea86fd07a207b41f78a57150e084c378920087df191c32083d50dfa07b40f589c70dde476c900822f07de48824b7c6470c7232824b3c32d055e561a4acc1ef03d625624b2c7390fe5250625d894092c320c44778ddc92bf25fca5f896a8fab17f43ea495da8a60b224acc6d90505255eaf78ddc92a3172493948ad8c8e18e48eb88370db51f163fc878f10391d9e1d581db0e670ccc1f3401d8ae200722aed569130912aeae88896862309143788311112d0a263789152803b00741ee84ab0fbe17f42c3855d2b760a222aec015004e07ac2c3857b02921572144c733002a009c0f881eb0af61e2c14442f385e61e2c175455d8f021dcc178431f8a1a1222148c6f1052100761ee84ab0ece0cac2c38733076a007418f8ae312f6293c2fb88ad066a2a0c4a88743079249d43e2431f803a0f7425587670656161c4c281eb2ad217549f493ed0e4a22342ae82f0803b0f7425587670656161c399837703da007401381f112fe0cd418f8a868fe320e449f88968ecf27fc4c2876707ba12ac1ac839d140a0f244ab89c10fe2225a4abc5d503e207ac1da82ed0e4a26ba3b3c3dd095619040f6801d004e192c0f887670eda0d343998377063f05c418f4767930a55a41ee84ab12a226141ce89f30ece28141f3888b24fe23744e9495183da0d3447e8324929f54dc1f549358b8e49ca3b2c76506d240aa497c2af205524862e3907092174f641f34317873a0c5c9e948a1878a274a44dc3b703e207ac0a282f28f8f0e641cd8a328f1317cc3e347418fb6189a371c5e9144d1ace1d4965a8d5f09149ae468d8d1a293c3638a428d1b1b243658ac48c6f2bac3648a4a8a971e1c7f44527a33a27e21d7c81d03d607b43c987f88593161c25586390c960b242bd87410a4e0054013814d075e257c4b8895912f61cac0f681eb0a961764092894f1f7a048485982312171152e4bd86470c7207b40f586db12d61b1c8fd91d5046240a2293c015003a160c04f43af802a161c00e8583013e161c293857b002a009c0a68571075e1e4c47e934d0d6a061421dc18b1f510ebe00e86410b0e12ac29386390af60054013814d0b0650642b8843b03da07ac1d781750b2226e40438fe90f0215942a5878914b629f47e68a728a972a0456d8fcd15990ebe16484ab0af615c43f581ed03d60d4488f8fe9075e28b45128a171452526c50645278956161c00a80270a4e17746d281248a4f160c2a58587059218e432581eb0af61d04293895f12f6256c4b886af12b1149e0138015028e18e432587410c6e226c31c8015003a10fc043809f2832149a31bc6390c961d045168a25142e103c5ca454b855212ae25585870592191c31c8015004e192c0f588a10a96177431b857b0e8205341f683bb14461b8c34686b312161b344ad811b148d242e4b5811b15691ace89782cd23111a3684f90a30e561acc3668a468c6f152c45084ab0b0e0b248fe857b1466191c31c8015004e192c3a0814d14de288c53484270dc61b3431b909e8a9722842558587059218e400a80270c96051c2bd87410a96242c3468a6e9217242c08d8117134d242e851872b13d923f600e802702e1228625588a10af612ac164868d15ad22862c38015004e15ec0a68a2305922b1453d858712f618e400a842715ae046c84b8583081a2ab2255c2c9114223f448589ff0bba005401385870af605341f683bb072e24dc05885830ae212ac5198a4710fa2922255ca230d9212ac19d891f0f521c8455a491f927624fc42c88952a060dac1f244ab94de299453484fd081a12aa485c8fd11420b245308a9923fa28f4364857b0ae22a3c71a8a9491fb22844c281d713b522b654c81d7136122862c389528a4f07ac7eb8fab274a3f8c2938a6e91370054013814d0c72192c3a08967155a2994551811b1729152e2c3854b12e121363539022902f0f24ac193b890131c844f347f9a2463f448a0823122591e8e4ff86c913811d9e1e48a048ecb1ea494d84048d1b0b244c289cd2aaa27fa2a5c2c912be25ecaaa894e8593190400e80270c96161c2bd85710b06146421d87650592152c4ba895f002a009c0a685db0f3a55dc4a781210856390c01184f7219d152e2c3857b0ae2160c3b282c9003a190421d8639002a506432580270a3205342ed879d0a960214abb868d0ece1e8c72180228a970b2431c80152832009c0a695770a961a3608c811b1321152e00e864108760054346809f1f65008e32380230a951a3600e80150d1a027c7d8468d803a190421d8015081a1a34282809f0ecd1a362158aba8a97184c2a542c9802a009c0a681eb14ca259c554811b0a1a55dc346899d0746164424490910592064a346caa90a1a259c532801d0c8210ec00a8027029a55dc4ce85910746046c0f681eb091242448499099059219fc02f82310d1a22b4a2447a38896111484b90cb031e1e4c85d4789810e046c19e8fb31f623ebc22187931f6d1d9e3b38789219e113c8634789888a112486447679f663ec42208fb48ecb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e00b803122e1005e4e68017226a00cc0718000806726c44e29182802f26c48c18233002e24140194017806245c40049163008226c48c1823325ae4bec0ff88f70916096401e89030e06011c0008411002e45ec70a8070802f084423182f520d6019400b40479362460c119800922c6010497d88f725ae1b2c0ff403d9362460c019c00922c619540b1403181f6274200bd145231e03aca1e400ba2f606b48b840098016005c019800908e23f92004c00b0012005e9f591828013002401e9144801300cc23580330062106400b800b0012247489a4009a2f600c404280090e1a000426380fc806300c49e08907047200cc21f800b0b72464c3298162806300cc21f80310cfe44d2018c0170062002a00bc239006610fc005915500de44d40f58059008e411413a94d12326194c03490eb002e03e4835917b09b611648b840598d0600cc21f800b100a4f04381890720fa41648759193020e16e4a6888370169011e02f843f28e100f60198047231e11ac01e4047808e45c4019846b0c7d011e019845722f605840198457007b45ec3fa899c8067002c02994592326194c01e804700b201b47f280bb226a00cca2692fb120a045499980010e0e463c0ca939d22e202046a741958896114c8b8868b22f5045629f800a817759e4005406d80b244ac0054059801651648c980470ca6451429f93c9226a01b4034806f21d63f940ca805880db002c29f93c9226a4514023803d28b2464c05d8fe5089600cc8b8944d00da20fc875870320f902ee8a2800b0a7e4f2489a805326660004023803d03420164875907d10924bec0fd807181ea411202cc053283218e408380710056014c948843d2681011e8aa8791232900f6005803d22aa00c489a823f04663f941a39144806319dc48e400b9362460c005915500b200c401ec241047a08dc7f29135228a01249e680470cee4f24105820d04e60a9409f8ec0806300f48b88059022a43ac0d2800b22aa26c48c190a50062464c79488271fca451495a918f01f618fa018c059007a45c400591551362460c85293cd0a7a3f949e4844b006202ec89a4059807a45c402c800b22aa26c48c190a5087e11c47f2824100624f04483905923261e148ca4115822a06964d891830cae194c89a89bb2325045601e9171001645544d89183214a3ca44558fe4807b002c8aa89b1230642947578459007a44d44c693c9228a14f48c9882708b643aa01ec459001645544d89183214a00f411e81151fca4f348c981a521d6209c0c0914504ba1a8489c41a5abfa03ec34c917b02c31c2c8c7411580b2002c8aa89b1230605848a2811500dd058622c92e880b3002c8aa89b12306429475786810d0619f48b89145231e11644c68dff1bc24ad414d913521d6151c7f29075253e01740bf810105ee0582005c9b12306002c02ac681037245c2005ceaf1d66002c8a28059226a015433b9431131a25f4105917100f209ac83580bf85c226da02cc00b228a02fc7f289b1230608fc02c40bf809211c40d2841480b301643c5919280b3002c8a289b123064294271883f103e01640f0843f089645c4a2394231bc2503c8754059a14a138c97d890513621ddc8c1400b9362460c85281e5001644d4119821900b23f943c5919309c621149e0867e80b3429401e804908e24f3407881a51156027c07a8a1d232641ac8758059208a138c05080be8433002c89a89b1230604540f0cfe5009226d208ac43f1362460c119821100be112c229917122f60454007804f2a1e41140f0883f0e06086407980ea83c3429427181fb232611e4000411583c2000408a825f05f303e4822411583c200044d891830466429401e8eaf1d6623dc41f870304320a144d086990dfe4ebc319855b0845002e4d89183214a3abc75980550cee3a14105904504b200dc08a843f2792249c29c848b136a3f9411c844b22e2002ca30837f20d6116c05090eb1b960be405e49b5887e069404f80fb00ea45ec2239170822b01544d89183022a08e47f2847101e2069404f80fb20d601d44da411580aa19dc05380011d0a411408a91931362460c85289d31fca271607d89c493a7194c02f803729fd06e6341867d228a06e48c749d181e206b48bd49cda5d245124e2c70d22f526ee29e93c8936f13948c749b5a2e2136c8bd49b18f1a4652004c0df1d5a3ac40788fe508a61c2c00449af84823f924d4c9a922a926b623384770c7e45c24d4c23d226a038c00089a7a56a2686383918e933b1c34000499b802e429229ac75705720c8a25bc5cf024214b2056c0ad096e4ab225fc3bf2bd5108e2119419097e12cc29a85be808f011c20a410d86260c2c0864993875257443d649919c424b444c7421b96ea086c5fa481b8bfe1d6c3ec83db0fa511b61e7881a80d301a423642b5869a0ad24c7c1d90f85263600193f08387173c0e1495984824c0a28fc44d0a3d0c2619883088dfb0ee437e4925877a25623b1c3530ec512f60eb93d289430f442504383869a249216fc3b905bd065e0cb946c84ff0e0c13f43878fbe0e1a116c4bd0459118e2318ecc9317000c76a42c387420b0a180c79b060123fe1d088fe88db08dc23642b587ae0ad24c4cfeb1cc5260e13b95e892ff0f2cada488f8732223a123c34d048d25f6001942492f7381caee439186b2564a13fc39104fd25de2ff85b70fa5) (ReplayFast.packedGroup 6 0x534c020c04123e608c48104041847e08cc7fd4027876e206200ac6470c8218e40f681eb002a0a9c15486ff0082016402a8027010a029c36e86ad01c61a3438485030c5e019a02ac0410c8e190400a82a70dfe0aa431c8a0d14221bc41f786dd00aa28b202cc0410c8e190400a82a70dfe0aa431c80fb01e20fbc36e805924ae499426f908480b3005415483ef0f4501063238641002a0a9c37f82a90c720fdc1fa83f107de01ec36e8101016a03ec07a804100e24aba020c6390c8e1b740f685bb00820162080ca2d141a284436486f101063e1c95740b583da07ac3c68fe880e316f40218041899e1a32013c3ef002b00544ed401d8d92008a00ac0b5004e0074020801513fe27e41cf85c700e2019205ac027003a0104323864112ba27e405a86ff07b61c644dc8953067e0fac44988d112a2261205ac041003a009c08080b512a504060f681ef03d60f6c15080f113721f1442540b5808200744ae89f9016a17c427c8101138204a44dc89e7067e255a080c39b267217242e1898513da03ae1df8972808f185c14f4027834a27e4013801d00e2011c4c281ad0ac60fa4446928113fe0a7c4e04071816a27fc15285f109f259444e040478b920e7403240278082007432086390fb226e4023955101d5007600e81a50082009c29387d902c1009e293801d008206b42b187a313fe06e403886e7004d01c64dc83db13fe1e8c31c86470dba158c0f681ef054203c407980ed01c6040419583530ef622843eb83e50b4616bc44684cf00e106e64e386f1004f27e4011c4f90b8e4a0a00ec95303ba27e402081b9002b00743ef85dd036217f43cf8015004e188407c8023261214dc49b41b98fb605842ae4041940a06e44ed83c903c206b4020895b03ca077c6e886cb0d7652d44b541e5835a256c4ae82c90d760edc40c895e8083276c5029511129a2254ab081b900821bb40f081ad0792191c31c8015004e07740ef895d0592177436e95d51c0e0edc49b83e5103203d40c7868d204d010650286ed03c2276c50295610082257416483b703e24642020c3c92a2249e44a5894d07360e7c1cc88d1112a0fac19581e51ba249cc35e85c30082291caea87c70e6e226a0f2caeb0dfa29da0f0c1b913b607944cb81e1140907964ae801c83c342bc4c241b993b606e44c2839d034a28142939278837306940dc81df835a2814ab086470c8218e43258a4d0dda077ca5a94c1157d077e32386390dba1fb431b9264837328141e481ad1382374436587a3296a279a0d6c8ad008106964ae82c9297200720d0c3590825040631c86470dba07b40f58100832b187481c4163816e3d8470c4161877e25ba020c1ef03d6034c020412981ae249208acd170c3a19d2080c7a32c8103ae0f681eb226e4614119914681c707b40f591ff23b208c481640bf845e47da05dd21b23ce08cc8d640b5878e271a053c1ed03d648048ed8231205d023e1d494850d9a46c2042c9bd1da6468411c91d281031b24941407b8b5216ac95740798b8e46fc3d44071a5022022036c8b5121e1c4a034c3db0fa901962f8933080bb0da41f2405993163bec1178f1a80ab1b24932404783da07ac1d7404187760a0a01ec5c70b6900ce3f383b304e100c62f287bc80334974a5687ce802f1f94894400b86360c641ca40098202018c0064001800200248b189b1230611348bd845101f63f92000c00922c626c48c18655001600647f28035008245ec0189155002e201c9e092d725f6246c48381ff03be38542458001208a465413e86e10f4a1ec48c9944d20b244d4314872d057a0a0200bc9b10012006400b804108fa45ec8b18fe5006a002c8c1830320d601ec019805f228a1a8401e40339362005c0048019008211f47f2803122aa458c8c1895921d6157c01a800b22f60c0c835808f28e205ec0c6904511fa266a018c9b1002e002400c804108fa458c7f28035001600cc49689b1001200c48b1800b208e460a020c0191fca01048b88061001600248b18035011a26c48c1804122e21a0400491630016549a020c45f002d00f602e92e30abe43aa00cc0170032005c233917109b603c4835400b80160004020803d1fc9010602391451362460c7578eb3048208fc8aa8041226900f60058001002e00f44d6918e808f26c40239182807b26c48c1803d228a011e11c82331fca038c89a403d9362460c7578eb3007a010495a9135047e3f9200cc47722f5002e00b89b1230600648a282391fca119c23b80f1001500664d89183003244d411f89a71fc900664d8918300324bfc4d0403d9362460c8aa89a9135d00664d891831d5e3acc00c800f00f201cc040906b1fca45c41209155286200f413580be807b50c4103820b05ae18c43198297044e095c2144017802e3f9401e8eb31d5e26c48c1824122aa08e48a2823f226a01040008707232a463c97f829b24ba003cb29830b061e50c4a0340418ce209dc05382090022003c16e82d704560a5c31d82570852089201ec03d008e45c40049163002e3f9401a89b12306241c9e08055008245ea02ac2f90012458c00b8fe5006a241c9e0804722e2519c83582f50d42451402f808c808f00248b180171fca00d44d8950123050106181906b0252058201ec00922c626c48c18655273a1aa48b889b123061a0c4e6403380be01748a2944721d500c64d880552305)) (q (ReplayFast.packedGroup 6 0x183a13ec12504fa27ea164c3bf0bd20b6c37180530b72109c33784be84fb09f428d8547024a0fec1fe83af05923c9c2c5846706fe3722164c51b0a8e0494164858a86ff0dfc26342c984fa0ebc16485c308b20fd21bfc5c307f610041fe818303120dfc17d43f587fa0fd41b6846f1e921c2c7ad92470f22063c78543f588b211c46e743af8b8617dc3cd83fb08020ffc29383af119214ac0be91ae8593170c13e85f70f360fec20084e30592149c1d788c907e90b2628d8547024a0fec1fe82c91e5a3c9c22f858a8593146c2a3812507fa14c41648f448a6311ac28d8547024a162a271c27d0b8617dc28d85470c1223b4263852685030d3414044c7824a0fec1fe8e9305923a3225cc5c307f61004b2b810f288509f609283fb07fe09f44fd89870bde07742e189dd0b3e27a425c84c50952129c05892bf0d8e2802262c12509e227ea25cc3fb08020ff445988b711aa23342a983f582fa14aa13ec98704fa280450385cd024a10041fe89fb0bde0fac31e89cf11da23542a9815302b20e0c4ea42c988b2162a13ec3fb080217a41df81510bde170c41083f482a327ec092c4c5024a14c40a88a070962138c2b2412582a212e41fd84010f3613142fb81250356173c29388c904fa14ac294874b021e048439289d51232273a092c987024a167c0a841258592131c50089e90592054425c83fb080214e445b88cd130e1774a3d81248a7314c41fd83ff24cd131e298815100421c946fa86bd09720fec20083ff0a52233c45c84a713d10b2626285f70a620ff41ff82c911924b6c26342c9898a17dc29883fd07fe0b2446d87ff098d0b2625c85cd0b8213142fb853902a20fec20083fd0aa21d2c29d83b300421c94164810f024a447c4ca453b9366200c54245398fd60542298c4b90a6217342e785cb02a214e44d98ac701aa127229cc5310972173c2c1853909ee267a29cc5310972172c29bd4b513d114c60a887eb09da15c42c184f7155614e455985370ae2160c55585f70bba267c2c385308a7315c42c184f7155613b40a887750aca50a455787430bba1e644cf81ab0bea09f229bc6210bda054425c83fb08020ff42c38531130e04941d8810f223e14ac46488d50aa21d2c4ea45318f36054425c81ab0a6209f41d783d106a2447c3a181532a6514c63cd83fb08020ffc0d588e304fa23343a5852b0232258a297c2d71535138e373874309c5149e20083ff0f3617dc46f44e388020ff41ff85f509ce53ac2a8427d88020ff413e44df8c261774092849d03621e7c25880ad0a75131e37684e6898b15c44fa44b98af627ba242c4a90c8a14aa0a8c15113b90fc6242805887db13dc2c843af88020ff41d7430fa9661f6c26241518b0e0c3c25c83ed02a21764282864d140d05460a889a30af60fc455b43ed8b060fb44f144b982a225b428285d90b0625a432684b887db13dc1f644b989ee0fb44c0430f8af612e42b88583098e2a945678add0bee13dc18744c782a227a4a5a881914020edc261c5cd07d6273a25cc1510bfa1f7c17489e8891b4b6c27344798fca204a1f6c5f9061f0ff41ff830e87d70fec20087a90e564da213ec27d26fd0f0e25386450a510b861fd83ff07d50b76180885282a3160c1fd83ff13c613f40a883eb140105460a8898705ba53744f742dd82a2261c1df85dd07da043c0e980b10b06278c27e83fb08020ffc2e584a9116622dc93f88cd2a2214c450387250e8105460a881d705c105460a885d30356281c1e4879b08020ffc2fc82dc862b0f243a2415189e60542170c58712a905461ce85d307f60ffc170815106ee0f0c50085db0fb64b6418a83e882a30b842e983fb07fe28040a88387077a0ee423c88bd095202dc4e14479873a225441c8e191472127c51a42e187f60ffc1704315911a1af418a446387b6054222bc7212b0224ca211c39f09e6108a21ec6ed024d108e37889428827075c18b43f5a8f60fb21f5c39f0ba20faa1f8c3fb08020fbe2e781190cd612f21f5c6c725090ebe13e88d70aa50e26a4286cd127622e4257437f91ae188c29543478d7a12fa1a0cabd296a26aa18ac8b5094d0c3ea8886ed11850c2e2e886c70b690c0e04e80fc85f31b1cab742e18d8e123216ec8850ebd0b5e54594b513310b2e68488e2859314bc2c78532856b0ee439c8f8885430c5414d87d6852f536c39f87688517486c812823523ed0a0e1419237088a4912141c451089648aa140c2b1144109f61ff8401110509c61d581bc84bb1ea43b7893d0b2e234418e4247a292453c221914a84571f6c2ed878b0f021ee41bb81be832b0e7c7509070822b04540ca421989823faa106c39b07c9082e3448dbc83fb0e6caf8402587aa0ecc2f2802483f70d5cac4814a818f00ac0a3814d018e42fa0fcc0512a5d07c68eb94b50822521a0f7c7e10d8507b63ef86c083d72434487927f25023fe20f2c6ed24c900ce01981e515f604845b241e5822e046c5ea403397662d3408c8d52802b00540194025802a009203fc01500fd078600a897683bf005435141b9802a0d020d6c0150b6d069600a838882c300542614151802a12e209ac01502a1033600a80cc825300541654101802a09c2071c0150569030e00a828a816b005412340a7802a07f2049c01503f101ee00a813480ef00540614071802a024a02cc01500ed00ae00a802a80ab) (q (ReplayFast.packedGroup 6 0x6f22a2c6d50da20162180c6ef048a0c04499453f8dda007229ecc390e5631d229dc8970a734e7c48944e1a5661ea2269c4d309c114de2e3860d0a634b2ca42452f84823ffa293c26b04e60e52287c50f289d14462e6957e8a1f222c93f84e3aa223202004c3c91901001e0038008801b001c00644e1800e239226fc00711f5134e00387f6898f0f1c6134115822a345a262d2810f3255fc9ac85950585130e1cf83ae897723bc47c929d2c4112e63808109232112be2f882fc860f0abc183401d87520072253c3a52cb511c62e48be488cf0f14624445987aa1f849c64401856237021ffd1e7281246b2085c8e1093a17740d8879f0bfa12c42b29429015a137c08585be87fb134caff84a087f7225c94d820c87d702dca6a43d3867606b61e481ac871356fc36580b71c320dac7a9950286ff0f2493b8e3e85ff13dc353861085fb0f1c99c42d78dea3af20dec4f90dda3af20dcc6c9075213e40de415d997a37720a8c7eb223d04961cf8942800f04941bf81510b9206ac20083ff000e27d417e8a010f3212ba003c125037227741c4837f02a217243168007080218ac1fe85ef0f860b5c47688ef11aa20c42a995c524de0bfc1f5815c85fb15ac1c48a070fb20dfc4f782fd139e0ee40a883d307eb17c418e43d3837227741c48a0721e627541e2837f05fa273c092839d02a217241fd840111de23e44188623112a49bc29483e7021e1c9419582ef0702532a0dcc3d307ba0dfc4b881b913e90f4e1c48a06875f17c4b2d438982a204942e4837f08020ffca79964a86ff0dfc092815103b2076c2e481ab08020ffc4ee8a0712aa1e6c2f994f3110a251449e8e3f13920f4c1518e291386225c500437f824a05440ec81db13ba25541ea8e2909f2280415382a913922b544e143418e7a24620dcc15109f227741a0812502a217241bf86090e8623b40f792db03710dfe09281510b9210041fe88d92b890d062f8815085730ae4a9e42fd82a20494a9681211066233423841df8bc21ee43da83790da61b3c05381df0a22030a170c3b30fba1ee20f0ce5d291507561dd80d303a906b6ac1820c835306b40f084e107b606a213ec0cd257d0656364899282770cb40ca412584fa261c0928151027627d4170857712a90b86170859f0b8e0fec1ff82fd0162034c1c442fd8b3e27a496385e30be627bc27884b885c30bf417083af0a361e6c2e385f308020ffc8d784bb021e177c53183b707f60ff440c8e8d1d26073422c932485c30b8417ec1dd13b90b864ee85c708020ffc3cd85f3235e0d9430588ef25021eac47c889506da221c316862b0c4a0fd448089230e5d04ee13e8987024a054409d8ae506820efc2f983fb07fe171427f82fd0c0e129c567413b824a05444c3813b14024afc05885f307f60ffc2cf89e90b8a0dfa09dca01027604940a8898708ce130ca5a82e088e30fec20085c30a550b861e4810f0be60fec1ff84c505c2171430388ef116a11c2170c96d03ba12ec3078ab711f20b8444a840514d5131627889e8898704940a8898709862a2c2e283bf0be60fec1ff84ff05fa181c54884a791de22d42b084a68987122c2974467a962261a09dc12502a2261c233813b2962280209dc5f3021e04ec4f784bb87f610042e1869f0639119e0a8898704fa119c572948306822b3c27882fc88cf2804a4194b513de27a417e84fb0aea164221ec39908790b8628785e30ad21cfca6d81450a2621ec2a241b98dce119a092c98704fa06e4503812513ea25c44ee4125940204944fd84bb09fe0b8225dc5c713ea27a425d8377103112ee2f8875b0bfe1f5c37384f91986119a257c5f1235d06e60dc87d9140d12a608790308373281c4fa8627290e0efc50a85e903723b3c95f42fd8b8a0fec1ff82fd08e3563425442fd87f6100445b88cd0c9106e6398866d0c5a0fec003862b07fa1d6ca65802f07b606e40dd8523245247a4912874d042a24ac901884f05fa08dca2e446787fa0ffc27c84e684fb09f44c343eb904a24a43a742cb916a510213ec3eb04fa049416594832992119c2388ac70b8a2bb2238c1250b8e1744560446f82ca059c066446788de2802165c27d07d60b2c233815113de52c495f810f01620fec200852b119e22e447489e888cf04942338ad30b962b02165c12508e217042c685952b924a5c1658aec88e327bc500846f292e130a237c0b101a60fec1ff838993860e244f444678b86171455b42cb824a2b4c1658a7887d709f42f38d5701aa4a5c95f8a23021e280420089ef0ede273a1d7c5cd07d50b2e3cc83fb08020ffc2e6872b059509f613e895486df0ec4ab5427d84fa261a16bc40107fe182c1b788ed06ce0d9446f427d8a8e05442f782d704fa0ebc4ee846713de11bc0ee85ef07ea171429b8a0088df381c4e7446783ba0fec20083ff0f32171c1cf91af06de131c74681810a7e38ca1fac39906760dbe20083ff0f760db41b791ae875f17bc1fd83ff0b3e27bc4f485e30b8a4b1c058837f898a181c55884a885af09f40a8898707fa10042f7855311ae22d41fd83ff06fe07741d792bf01620fd416b85c509fe12a21fac59f13d24afc05885e907fa10042f7855311ae22d41fd83ff0b8a12ec25743af87f60ffc4f78a0113ba178c2e3859f2b864b1c4f489c301621b34257437f82a217bc1fe84010aa61ff447882db89f2) (ReplayFast.packedGroup 6 0x2de446192bf23ae02c460286cb0faa01b471248c38eee13fc2f98c2b118623d460248c3855209323bbc8d911ae09343bb91d70fce329c46148db8b8a234444494048eef13fc64382a918321bc43bb48d78d56235c58d88d989fe0e142e288d891af07642e28b8d09fe235a46cc5f30df5235e2f98028919f07d404748c995e22c6458494891625230e1d99487223e52c495f8c3f189e306435e8c03021e02c494c48ad82964282450d2d101b91aae45086ab049a25c463948a18d56308c12681a30c725624aeb46ab89e21aaa44dcc87290a3062355c5730d5522162f889608d570934355888512e230b42f98c2b0a6e0aa46024885849a25c430185090e021bc48bc484f9b822e32422c3ab1089212634d8f4e908b0e945bd483f963230f44d28b8a904f1b1c3658b38904b1b1c3658c1690430e049fd481f8726429a355c4f1049a1f9c2b986030d5520365b3840d16e1202660c8e191719200e37686f1168d1fde2f88ddc8fab1bb461647a787360e7c68047658a02317a1d7c1d9075d185e279861684170764105429787720a5a150c3db0541198e11886628e0f0cec3b242e587461c1a16cc2e505b116f63ec85bc8eaf17c40dc41fb86b607ea323c1dd0c8d1a161ac868485731d5c15c4459875a116209ac3d7026910c63ec84308f470e6c48f4767873a242a2ffc3c50ecd0e4e0bd83928b73170c2dc458d878e308a28ec3c7079230b2261c5c7073e1eea1a3c3350f450d1627f8c52849b13e412642d78b9217145d2424d868e0b5c12683451846156c6164347983e0b5e12684c305ae575c1a385c50b92163431c8b830e6e566c25f43478b8a31ca16bc4c3068a0b5c1a384c3049a0d141e38c87007a31ca1a3c4c3049a0d1416b8c730be2376437882fd11e60e641ce8911187e2e343898739068d130e26185c518a5130e1a2824d29ca1834476927f02563172126c24d068a130c611851d2bae1f54638451d96221a84622962d24d9130e12683450a3a17fc2618c2a8bff2c1c35087d9183a532c1e2833506ee25cc61283170c1e2de447c9455112a127c60d451d849a0d1428e85ff078e171401e92730ed723e444a86499cde30022ffc3c7163200f6363803c8a3b09341a286a10be21714306851d11f22254737926d17e5147630688f9112a23cc4888b0b093e1bc417e8b090e260e7435e8af10bd257d2126c24d068a0d8e6bd85f118a6316c3cc84810c1a23bc94088b50d8e1c8417c84a71c4a49a43d3836516fe30c405888830a26147462a424d983e1a841b1416d83620f643b585ff20ae1e7c1588d51028204c412680910d3605b432447ef96fe387c618436398a60d145868c410c060d8c2f487d928c6189c61885730f160cc4284921286c717c42e2860d11da2c3462086f1079623cc48888ef1062217c5bf8e1f18621c4c35e94db18aa4f2c1b1828d04262fd23eac5f1073e0bf23e3c39b23711f161e3944e8f7b2cb470c8af48f470e74a9246178de2185a35dc1191a91185e36587128a2f185c99b43458a2e07741438b11160e0d1435d8b18868b07745888345257e475c58d80b1160a04ac1228945259a1b2ca81477b87364d6a3bbc3a912851da6ae18c548a2f145c1438c5b18a6307c6bd86c70de216a462a95c3003a302a2d4c5f10c0e23bc45a9269081a15cc2c84517868a0a1ca7291d7183e314c62e8a1b18150d163ce87d90bfe00bc14385e9257e52c4a7a83450a2e16a233cc67900b1083e920924d088648c2026c20f00a20134371471997421c6467047038b8a1c0a0d1c6ef0345184630891048ebf1a1c812452f8bfe415a05fd1df017e08dc97e40bfa25a08bc8a040bb817602fc11b823d23410a2e145852f201208e48f3475380ce1d4c11e822f23d91d4e906823323b902fe05f91d28e9f061c7d5474da2ea453411b913e8e8318c483641b383664bba39fc5c70b8a2db2397c21f02da5082396c5f1094d1c661d283a317a11c1e15781172af11c0e27f835e875f0c749688dbc85df0eac1d7416985621d841eb834d02d2511417794f726811bf627c95c68dbb4edc9a046d5873e596a35dc6f102491ab620f867313111aa61e483c5189d1a8e5de90dd17a51a862ff87d9113d1a7e00688108d1b3154618868baa5a2dfa344c5c70b922f42341c5c90b862f2a340c5c90b862e1233ecd6f178e54b46a24675a49e1c1c92b456f8ade19ae3358443143d19ae8b484511fb115be8ac915d08963f5a28bc1b30a2d032e2b780cb0055195e363957e8ca70e64376833b024d192e1cf8641878a1902324c2b1065115be2b7802a8c8f0f24202452f8a5e0a2a322c3650cb10b6600182d88a3f538c28f8cd72445097608d825c85070a0c406456f81224d220b4c1690add127e1cc849e8c8317c431fc3350f7518e62e185c518d518de3958c6a8c5f0d54a54873913ae18b613b95f2860b084c182462ba4ba52b43f74629874a56b41c24625866224ba165c2cb1c4918862f983850a024c8c99b4617a6460e12309c01b001e0532308c17f218918263768b728bc71b3c03d45e1877a28522ded5a1012516ee04996288b730e6c99845b797ce54b46ce41a58fb256840d2953f01861d64b14450f8012143c60945618ac21c4a2d5c753018516a61df945512e605322cac11b0321162e378939a8ac70d349eb455d8b9217145ed455b8b8a)))) (q (q (ReplayFast.packedGroup 6 0x55f45d343658c2e2dda0e1c5c50bde182c4778623106223b470c81c31c3e562467240b580ca02d4111c5f104450d865bb94851715029e05382a906c201941438e070b8a475c62b8c5518b617bc28684ff0c0e23bc940872106ca246a1b0c0a705520a1c03295c323ae30c462b8c5510fa316a127c4ff237e555a053c0a7049e12e428a806500da171462b85ef0c1623b447788752502515462d82a51882056460f872106c22fd4182c3cb06091456053824f09721452218c3b50f3e1f6439c88412b421b44218451580da01940b985c518ae17bc620860b02b223bc87692810fb2240a25cc45900d9093e05380650552236462b80d30b8a17bc30588f1105630c446f86e3021e31040ac855a844717146ee820391de20c428a412996fa387c61740b58b8a17bc30588ef250213fc25c883e814f0a9405a88f700da0f643cf83b5056206c41ca824f014e0d341c1874905d63d3c1118128814f034c1ec879f076a0ac40d88395049e094410180a7069a51149878f4f04461a6c0948f370fad246e240865891ef0aa405a806d00ca23dc03682b50b8a17bc30588ef2502240e62d82f916fd23de5e682ef056a361246cc8d90b8a1fba46cc5c5110a23621b3c1770a4902d6036806506ce0aa462b83bb0b8a17bc30588ef0c4630c446f89731f121c9405a48df8b8a17bc30588ef2502555c62d436780ca237a0e1c1ab0a1a4f2c0e1811906cd237e2e288df05521fbe2f7860b11de20c43f748df8fee17144778831055223665e68e1f1a95202612985368f8f1474202476198321f1c627406d80ca01b43b088089137224c46887f69013320460181dd0b8a17bc30588f9112a39ba3d3c1dd0da91d8648d806c8e5f4a0432b4645873207d4a868371059d05369c982b702990a0639c8280860b0cdc18243678a560d9caae45558e9615520b8c07d02e109361d98a7482131714084406d80ca01b4126872f29da361c2e284ff0c0e23bc45a84810c8a33cc36588f51c4a56346c54645a502475cae18d8b1b061c8428686448e5f019415396050b8a13fc30388ef25024b3461682a91136306495f86cb048a02c413383a1194e30fa2a4d35311d909362a480650be6171427f824d18ad15262a485f30b8a13fc397860711da49fc1c288dd054e3072397c06511b20a9c613454980da0aa41d885f30b8a13fc30388ed24fe0e1415384ff180a23d453a8c2a86db13e4084424d8c0e23b4477927f25b604263cd84810dda4ac490e84e70a920db4441406d80ca01b41268c5d0b8a581430588ef10620aa4404406d80ca58142e2806d050e2dfc27c860d11da23bc93f88311c32302c1c282a5183d01b63cd80652c0a171408484f10c0e23b493f92db25624874376848100d912e64228720821301943838109054e1f9c25c410980ca0424383c1d9170d158e3ab8c128213019415482a70dc21c0408493b1230d14565c38e1f18710b6661880b5aafa3152036c4e706da152446f4065816a2c4449781dd11ee02d4036890305b2206c3d38515128215acae480648a2b206c0ee81350ad631c4635870718690b6605a8c73016a24bc48181dd260a303a102c33b125905ae1e48c72826b1d841eb81b1076e0d3409a82b10a2a158c39793f300b205ac0719403040a00ac176825305b125061e28c44926f593471048f780da02d447b89370c06196c639881b18e20a943ab8c0e926f02d45c1892f0c0602d447b865b08f524be47b80b518a524b619a8d3a92574a0414f49298fce3e32492d2cb053d248e5c18e1f1869247e0fa82628b2b0cc42ca491d878a0c2a48dc5c503ba06f22adc331032102d605a88f7161a01b42ad84f91152206c37381251631156e05a88f7161a2c6c48d84ff0ab60a1c8eb94c31609156e05a88f7161a156c58d491b96362c6458685f312331714489c4ff237e195a480c3c9289d14de1eb937a86c7222443840b586c624641b180b500da23e444a8901103613c415285f10a6d240647c889511da49fc4804905a89e301a480c1dd0b8a240419a9525054a0e6ca888c18920306f4627453783ba14dc19a89012bc2549229bcc090a6e31321b1c5c506c61da627f85a98be2181a1b1c0b511ee310448285c500da23b4477927f250213fc489881b18b60d8c363829f0b521da46054913a1ba317205ac0b5122624660ee87f6922702d447b85c509fe244c35094e50c0d244e47b806d054a13fc2f888fa816b24142e288ef11f24a0444a80b503ba195c7378c0123ae1a845f6944f0792300a05ac8ef250222d448281b111ee01b405a8c5b23ae4afc60580b1291902d6a42872118160e9405a8c308287050c09980e781ca039c015490b881a49a2482c8f7050e240c48287f70b8a23bc47c88312502225427f865712162ddc5c5839b24da57c45be86a11719242e25e8e19120f15ac6084905910a5762481c2a500d923f61cd8b7691f7316c47a8c0a91ef0a9c03648e9a1ba2fca472c86b259a0b0c9ff48e39c3e3864603424d83b22e32036c24d12e201b200ec6f10039235e58881d917050a4627f85f109020a42461c6cb0eef13fc46d885b29151aae1e5949c80db01b43bb86ab18451dde0368c728d571aac0368b108d57093403686ab03b22e0c2f98385129623443bb84f90dde0f3c2f485f312811ddeaeb947c80db1ddc6168777160e1aac3bb84ff03b2) (q (ReplayFast.packedGroup 6 0xe7c22b420590c61aaa07fc145040a03fca2a830901ff03fc0368065052e0c5463685ef18a625046228335098631c2217d5372a490dbe19a839f2a4a224c4688934852f081422c8144840b0a5c07f814500da01940b98309077e17a405587d918da10bc10a9105040a314a184c0ff00ca05cc0a2806d11ae1f64636842f21d90a5e07f814500da01940b98297061207746368c45186a31c4629842f0c4a31acae186e1181e1b243f09120861303fc0328173028a01b46368c35085e0c246298941040a0dba217c15918890dbe2f783992bae1eea184c7e121d90a5e036806517be235c14b40ff80da03fc18a842f06120514a2a836e81ff05142178309076e06c46a880b586921f843ae93a901fe1ae405a442f861205140368065085e07746368c3518a602ac5fc8c7110fa31acae19647181e02c4364829f273e1c12217c06d085e30d432f8c52885f051418480ab06df575c032806d028a0c24636836f020a23bc47c9281112a31c414f8c53181e4c2c1528c22861301b446b8309028a0ad40368b8300da01942e48296861301b41848b82885b10b421784d286132f7c032806d18da041447788312502248c638956f0d9211d214bcc6d020a23bc4188922828b01b4639806d00ca17cc25084b9052e10f40ee81d91aee358c5e4830908ce52c46a3850d028a35d221ec06d00ca11ac2898d6308f62efc21e81bd0b86142a21ec5f3040a10f469d45138be60f343a584670b1e221a285ce071ad911ae6bb850b23ae4c1467e429780da12e414b831583ba314a14bc4b909420c54235806d18a6144c14b8639020a23e444a8e6f17f1144e0368c35080f17cc32943158a2612e4250806d062a0a040878515170604142038c52862b0c5428ac5c917050c565c18c53062a30d2289c4b900da01946bb850b8aba06f225cc06d00ca12e463685f300da144c28588d68a2717cc289858f08ce3112289c1050a92311225cc24d094301b425081dd0972314a0adc15b1c7d12e603684b88a17311446e830902b21d2c4a38c350ffa381c9528c6a897331c41548c0f053e24cc93f8385054e308a250d5d700da11ac63884a10bbe314a250c06d020a23b493f8385184631c44779281053e0a8c60744778dde420a23acc0f076a1002235c06d00ca31b2233c8dd02b21552200c34d0801117e19d8cba872b016c995436589f221fa1b0c69d27250b8e1ea82e301550d469d4874910920e0a1a2c3ad223d080e157830483870f543ae911f06a254ca094c42b0a16154a081c1591881029e395957c80db029c0ee889b00ca01b40538103025207742e28203020a23bc3119281038617a41df94550fb225cc96c862708221c940b086b127520d141e28c2f2afa311a1a2c4051209070e0e181dd0c91080e0ee85c50fee23bc940865718fe080c3ec86270e621cd406193a908ce513c6094203898e1014101945519ce1f1468642039a061f1469841298206029c032820301a64afc094420383ba226a094c1290b8a17bc0ee860b11de4a04737820285b349b462642038cae3002094c1dd0b8a17c46ee88ef250204a415286571a6104a69858c7e820b17bc305410380ca01b40538103020a1f640ee85c50c062e1c2f7860b11f2225416c410582060414053806d00ca1f640ee85c50252263c47788311c3212f447188eb182104a644281288207041405381dd0b8a019410181030bde182c477928106c1040e0ee8b9d02062f92101c105014e019410181dd0b8a263c477883111f2225470c872f1cde323a101c1dd0b8a1fdc47788312502386432b8d02820b019403680a703ba04142e28603040617bc30588f9112a1f6416cc4ff1cde45f4284847708d611d422f843f1fce45948c29173006a5402101c2d909e207742e285f11bba0bf447c8203073a225415a926d17810b661528c26820b029c032810505b217bc3d342d98b8a17bc0ee876b0c15088e1e3803c8387171432b410583ba17c436a8c7e816b041437f869b0941029e05a80a703860a1c11192bf0162019462b85ef1816093e2e284f90d960b2a111c065016a029c0e18c570bde0d1447d41c380da1164032806d038617bc11180ab00ca01b40e185ef04461b8412784f1076217bc47a86cb0fc2447c0b98c4d02b24482127c5c5182e093c603422383b21714301866716f60e841538b7916ea091427f86cb03ea4b3c30341c388b2304c38386cb09fe02ac63f9485127224f446688d10b8a181c46d85970162595cb23810f18ea14f429640b580da088c05a945503850a5e1588145052e144a0e1c1c3014e171403282d918ad088e0e180a70b8a019462b85ef0c1623bc9408222821b043406642d98bde182c47788312bb1070e25c80b482532e1c70c8c12820717c435940b58b8a01b405380b5020604a42f7860b11de188c0e183bf0fb22854313872505b1070e09480a7016a040c0e1422398b6521460541c38bde13e447d4129814e02d4081806518ad040e03680ab0dc20a9c05583b107aa13fc3f0911f231a45f496295a90d961b1c07d884b191d02ae1d883d503621e7c3ee948729624afc1538e1103e24fd405586c3072a0c3408140b58b8a019405a87ef18ad02d6053806d00ca02d411181c30b8a17bc30588f1105623cc48888ef0c4620c41b295890a2a04a45bd8b8502b2165228ad58907663e2415387251746) (ReplayFast.packedGroup 6 0x52c4096827d06a656ac3b987790c4d0b762c7904907d6156416e8c970b2a346216ec55d05ba32342cac33328ed163e1e492bf296e02c46148c1517fe30ec1cd86cb0c865594a4542dd8dde0b721f5d049079230a460a8b890dde1b2c12280b707d6215442985f710be31f414682110ec50b7612282dd07d51576a608cec87d71b2c1f5455b8ad631f22acc615297d0dce60a95bf171105860b08c5885731f6415c4161800205841b986c71905155697586da86e7320c5ff839f0e4213cc49d89110e2e1a9c1b9454f97fe0ccc62545458ba24af225cc3d92ad90d8e07c806683370254015416182c232140cd81a587b61f640d2419ba3ae00040cd8c291db20004625846318760d8caca44638fb210c439c83590c5a21021b1c7d90de213cc2408b890ba6178463b9599077a048419682af03ca01ac109836310d222ccac387250f6e1af4934840d06e71624632436390be118c1b9828c83c31624284419b8fb20ef41a9875d1f124ea40bb873125b206ec2918325033609dc7f48bfe82c300040f08161036e0d8c2f584b886c7174c0d580b7190a1b2c2798481095a22f442e950306e622cc40d8c7d08c656720b0c1e102c22e7c68383db0aa905860f084f309021b2c0b08be90bd24afc94b9483016235846cf85cb095a22f442e870519a905861ed87d905722e240d885e929624a5c1df81f10c4e0584096854e83c313cc24083631a6a341c1cd86cb0a8a2fa42e980b703c212b22a2c6cb257e520c0588d9f2916172c730436386c630541ce85d3016e1b2c57088bd18522174a454363982a0e6c36587d906c62e242f492bf29624a5c2a286270162043c61d8c4b0e4a535419682af28f10d8e5d585e9257e52c494b94830a8a189c058810f1a1e34ac68c95850e4a172c15782d306c62b822aac1b10bd252c494b83bf025a1f6415c81f10c4e05842a7c71d27e504f6097813d005515160f894870a2b4fd49d441a5834a168ca5d87d30dee16f2025c04b182912e61c48c148573227c3ae93a906a616b42d186f90dee0ae402c873525d61ed222ec5a50da215143d985bd0e4507961ce832d2a9631da07bccef016e2f3a000cb170ae20002034c3ab07522bca000c069055211740348b170002160c2c88b110fd603dc37082a7104e1efc38081e481ef1fac2c187bf054e37d4ac494530e02104499e8feb275e1bb427e820f01ee2c143cd8af1162a2c4c25c8b0881ef127407b828288bb01a41548069162e00042c1859108ba2dac5b78b3508561dd42b280ad08b21b845b6857b20f62bf45a7814b0d922da409090d288bb2c6c3ba80ad08b215ec22e450ba6e6521222ec8c9160901a658b800108ba01a2231c5f5298d1176586845d16220e7c390893b11721b1c2e8857b162613cc6d7926888bb2c3458c8b1108ba47f43f285710bc22bc40d585d316362c5458984812a2217e43cd959688bb0ef42ed94b30fb61ee422e83bd0bb61f6c96c94b30a0e16443dc84630ee61e1c0f6955f01f60a0a277c5f92b5d12e62fb847a80d32c4458680690f4a209c2e88657127622e425c8b0515e202dc57044b980d2174432b893324fe000458b95110f4a209c2778b0516360e1c25c83c5161512e62e88657127e225449d88b9073e083428584ed0a0e250c2c886e7097252f4934857b101912e6934857b0971142e2ee864d15c202c40e98b2b076e0ce45a844ef88462c32034cb11162e000428a850b16322c1458d8b070d9652cc3ed84ef00d213b428383b9077e1b9c2c88b0915e2174c05b88c715c22c4c459856725b6134c58a4549877e13be23184ee8a172c442858515961a5304582450b96360a1458c84ef8fbe17f4277837725aa1f4c34b877327ea005a277c5db0fbe4b643dc84110ee64fd40f644d38bea12042778cc488f706ac433850d0b4111d62e983a7016e522c42d888915c10b8e3ee82e288cf244430b445788ae0ccc97c445796420ce45a44315878e1cca085c72b09110336087864480ef0edc7278131019a074a025c5d30d96119a000cb17062a000402582a30fd21dd423d404b9bea008433686df0d6210443ba94532b120a9c025814b00ee2cfc5b78afd169e2da43778121214101dea29958902960ecc53a822708ae2cb45798b2f166e042c090909280970a9cac494531bea0084336841107661274470804d0592012c3098a750ae24b9c9718583013e4cf43fc847480030c5403b8b11160a0004269845788ae2a3457844578d962bd422b87bc89a71f940009637290e1cd436f86b108f61dcc36044b9881a2d02250c0f922f100065868b11000209fe1c48b0480032bc43f29637290e1cd420886df0d6258dc39a873104fe0efc23194dd0fca514c3ce94b129ea15c4abb93930c2606cc97183d70eda00048c890ed094245ca22bc8350ba602dc22b4077862a1f9403b44a18a9e182203bc077054a11ee3808803232111de57c8b5b02422d2a03bc31523fa01da23ac56f164501de1de85db0fb61ee4392807728a628545848b0d15e22c4c3498b0a88d70f3c23b4315962e0c5458c82a90dc211ac3f58e69166911ae18a82a90dc22c643f58ec482172cc41098b1c815b15942fe84b10f3e06c42ee849d021650a4056855888cf386405b883508af22e4570431596322c5c18a8b0d16220e1c48e8b0a887b1d6c0f6431596362c645868b110613))) (q (ReplayFast.packedGroup 6 0xfaeb3793a687c705ec13b826f04f61e7c7f480fb017e1d4cb368c3b039a0cf43098045013e031c9c981b307b21f2c2b98375a16e440438590fc86ab334c65b8ca5198e325c1e3839f0676151216ec04b0dc105beb3780be8097012c0b782dc862b528c76080fc85bb012c154804b054a0f8c1f5837500960b740bd87390c4e59bc2f08c4b171231646148bff18ee0e7425e885106290b761ba817b07c642b43ec835518b22e246428c4b08260e7416e855a87c7012c15282a900960fac39c83bd05620d341768ef929ee0dd41aa83e327563162213c39d06fd0f8e0bd966f077a09dc13a933522a240dc2139149094a0f8c5ee443988720452209cc59171231dcade841287c735e42c683e287d7012c15483eb054a012a1f5cc5907d60dd41aa8191879211ec24481d703222edc1cc92948913556c8578bb688f711ec69343eb98b20dd402583bd07d625cc63b8c6f187630a42e583c70e8a475c5c443eb86ea012c6cd8d611a6a0f1c8eb83eb17d111ee5d583eb1a1d11d61e3841287c7104c6ca4375809605bc02582a902c10d568eb804a861352ac0d342e5a5121aaa0d0c5f508f5064619d81d7176d012e0c8804b2a26012c0c881a1009606441ad81911c220ecc17287e714ea563c60a95430e020c246878c9709d23462184d5430f3609145ff83552b320c241d38c3b06ea312a1aad2bf0c4e07c407a82270a950b960c88e111909012e025819105ab0d5c1d982e483cb07940c781851f95079680381832201012e0c882a7032207942cf804b0cce06440f2859f1876566416a85e507664174ac4814b07c625c464287012a8611d41aa8bfe88eb2c9c5a2958b16a90f8e0b990b7162e2ffcaac81f521110dce472886083cb064415381e486ab55640fa90b083cb07940c883b3182a30ec6148c6f190a0e8412286cb17fe07d4131885310be25fc53a8c4a86132eac5cb8bb717d2562c5e142d5849a06420f2c191009607941718667061230a463786cb08e90a261d394a08097079402582d519de0ecc144835505cb1ce44eb882129510a260f282d519de0ecc0258ce914ea38a41ad82a719da0f543808c8d19b60cbc14442d58096079416a94b718b22e241538c29151a077c63741a18fce52a41c081a085ab012c0f28c5918760ecc3f3835b054e563c7088bff0e0230a40fa86f1226101fe89894372259012e60a8191054e0644614804b0fce329c7c68b890bca2a34637404b80fe321461486ef162e064461d958918ee046c380804b0b3e22b2025cc6f009613cc5c484a1257d077e2f2892880ff01fca3481910fba01fca3189d70b46104415393f5239506460f28c5880ff30541f181e503be30ec2f28c590b3e01fc1708725162e2e24625811706620b94416819083bf30ec1f185e503ca0e841b98c590fba529c17086bd0e4a2c5c5ff8117067a07d416a886f10e22164400826301ba091463b81df18510f8e1b9804b809631ba1b9c1e5061331640558b8883830f141cd83e303822232169d18b129107960f28c14838306ac08b82af0381079616981e50a860dcc244830884b70d3412d4489818631ba184c3dd2cda0c22169c3dd0555084604e850301f90796108854320923214ade81e5243a253444a854f07c907962a181e5042256f464283dd02c248744a6889520920f941698c3b0656179412d42d387ba0ce403542c389ee193a12fc3e526b60f2469a421187ba05840618b170aee0f740b085e528c608446148c4b18760cb41e3854303ca0f74106888b10be1bc4355806a84230f740b085e528c630ec61483c70a8607941ee82110c8601aa108cc3b07b231f46148245078e150c5c48b171116223442f86230de20a34108875d06a616041908c7706f2173c2868121299e3e220f2c30907ba058406183dd02c21794a31854303ca2e2412f8ed90a86412461d8c4b065a0f8c44688312a5a15ac63b425f8d4207961ee81610bca518c2a18b89162e097c76c858118760794625425f962e150c5c483d9185231f461d83c7048a1f643ae93a906a616043738c772a5a1434417885f051a084419083791f121c94244425b8e720ac4a7d41c190d620c40e281c1059e0b4c2c9825f04b60b0a061c3db0fb254e42ae810106f2163c061825500b1163e3ec8731264d157631d86f90b75077e39b81de8a870efc40c837318dd06460bd90b7032114de12287c52aca54321b9c3731829125619a82dc891f13f42a143eb8ba61d121b9c3730d960faa1b9c3dd0916058429b848b091e12541b9453789160f740b0848f092a1f640bd9455077e189ca1c8a150e4a00bc0b990b71cfa39ec61d8c7d18ee17d424085cb0236208a24ac7d9275250e45c4448f83ae0e221f5d4bf19090dce1ee966d1dda0dca184d305190901361df85e913c2013213ec867024254620b0cc6f18b2058413e8309190509f662c8161000209f4152827d23ae0fac5c48bff06720e742e981ab0f3630a42a78c3b0aee0a0416f8c7d021e31dc7c885f70a1a251441888830392123c24a884287d7475c5c4839d28ed0b761e4928c84fb0f2416e827d2092560c1f2832b0a9e1e7460a8bff0d96190c0218537187509f695f94b1296e02c4087827d1ad20fac60a8bff2b7230ea29bc3b90e720ac429b8f1927323cba2acc7b127f50fae67683eb2aca08321f5cced195e34fc365870484fb) (q (ReplayFast.packedGroup 6 0x25e4448891102f20a940318837022301acb3780a3985231dc2bf82ff18c9018e0bc8d6900220964776839907ca2234445848b106e4a04418885f1dda1e641cc959903ce2e24ab791b510761d5435f86c50e52047408882c51102028c05e88110496137c00686eb042e0a3c031888f189505e60bc8c1483230e6406a81cf021e569c16741799dda0e646b483e5111a21ac966897917fe569463b86c907f605de1328645171202c408792f082c301ac5cb954507d1026e6ab8b2680831334988841b07e1004602580110082026c15482a7191a334c6528cc7192e33541d084ee81370044025809b1ab235346b0829d297d026e008804b02c2010404d82a51b3232346698cb7198e33540b783a10365026e02581610082026a0a6c4c511190106008804b0082053415482a71a0a33a467f8cdb1a0e0e94277414d8022012c0b0816f029a357c6ac8d4d1ac20e7c2e8829d2bf105360b0816f00820044025814d054a36646828cff1a0e33bc1d281b2829b0aac008814d02c205bc0258c8318de0e942e887ad127e225412f8c58829b05840b7804b1b120e6412f888d250205343d486c71b363654ae18190829b05840b7804b28ee3682020c011009609643708d9902f20a9c0a680411abe35646878d61075211aca424041854e012c12c8d990dc207d48ec81cb07ee0cf400080410f0647546418c6f011e1caca4282451a5624ec0e888592b662eaa020c0410aee05da0a6c209272a550c0a641cba3b20fdc8d44179809609646cc86e102c21fb40bd816f243e0d740bc91d903ea357c6ac8d4d1ac233840d9c5d12bf105e626b84d52696437c92f902d02fe08e4890831323fd053626a934b0906496c813823923f100be80a90230886403a00dd00522a20624860401180360aa45ff8011269603c407d95a7005d031e063814d047a08bc8f9414da39a08dc8cf40c7a42a46a411991e08023006c15480c709aa004402586e11b320a9cb208695044e3d3c3f081c2818f006c3f080c6821b0ca4086823704823fea086d1f3046a4082020c041021a08ec11e9020821b401411f9214818f0044025801b0552366437082a717fe569c0208209040e135c31886330026003c37f82290d865264194875d02f2069c000833d187501068d491cd04823fc2008c793002100be4b881228023012c00d82a9054e0fdcad38bff07e636643708011269603c407d812321e618ac1ad897102e642dc09190f70466446a008c08307aa1e7c017804100aa082410386310c66004437f8257061a1b0a020c79f0dca10a436186b9270500be041879f258a0104a698209040e18d431980110026290200dc161005e012c0b780c71dce006c15286e11b321e4c13d401b805e031c773816102de05ec07a879f00960aac04d80d304f2033c136810d26261a5400d807d044e051c35a878f085216cc44f410d82f659bc40e878f1095031e0b0816f02f600bc07a80f901621e7c025814d054a1b846cc93a30106072c0d980c7021a0d720e5cd9919a6323465b8ca5198e1e8caab410d854a03b43cf82950536087c15083e10b5a0f040e5810c8367569ca69414d82c205ec07a804b0556034c13c826d04ea59bc04d87f9029a0fac214835c829b3a746dc823f1d01026e1378354805f026c0b0802f0096320c63786c7029a0a9426a95a702de1e4c8d4417781e203ec091414d82c20b74637804b19061b1cb36809b02f600bc0a6816102f6012c0b783550556412c1dd95c3039a07e430993132c8203ec2398375241d05363bf878f05560d9c1ae409b82c2074c0b782a502f600bc025817705ba59b41dd95c3039a184c6418c6f0d8e0d5490a904b0d4e16441b081b30136466411283d902990d860b0816f242a012c1aa91e106c208cc07d91a9241e4e841bac49b24090d860b7835506534854802823923c105de0e9816102f60d743ae817705bb012c0b0816f1e0d0a763638d5e84df334c3638cc682ef59b4292879102ed074e0b0816f0096366401781d3053a09bc0d98508853b05bc9a5827bab4e46a2137c04b1b3200bc0e9816102de031e06381b304dd074e0b0817b0556012c6cc802f06ba09ec28487910eba0f6c0bd94cb0fa205dc14d857d231a59b40e981cf06f2184c9cb832884f70aac13d80f1053a1e44a66429da696569c091427b82c205ec1ae875d07b61e4413d426f9b2633e42c8826e84f71f4414e80fc84df36346b985d1032906ce0bd900522a206240c190c121fe15cc2be836082df30ec19d8c58818f48549078453200901ce008800f0869010e0089574805f012c01782dd054a05843a0817b06ba010c9fa84b88087012c16e8741005e0a940b0817b06ba14543c7879f04f609bc35e8355008610a413b85a303a659bc3fc80fb1dea13cc637402f8d7a012c16e82a504ee05843a0817b06aa104c039933d0cca1b6c358878d275200bc11390b702e643d488090ef04623f0c078846920b6139487c407380960b74152874100e6031c28a8226818f01cc16e816100961af41528355082609dc0bd826f04f61e7c7f4816f01f602fc3a9966d0a4a07342d18613008a227c063939303660dd43e686b10aa90dd6017837480e7012c16e82a504ee1d040b0817b0d7a0d541f1816f045201ccae183ea88270cf419f8d4c82df570c0b743e3854a09dc0bd827b07c608a43098073039a) (ReplayFast.packedGroup 6 0xdc60ac810306df302408e8c4e82c70ee409f945528d21ce43ec80ff0f6e1af45888b0d160a058c578435d98aa03745bf4309961a2c1458983c70b710b5e3838b14806f0d7401b813f06de31b416b837106120adc5c34309a96e525c1848c7e86df0dbc1b8c2a918250dbe0ef801d18fd0d9e42c8288846f2ddc11b8b8c86bb15dc1ae42e5879e0b943c44361990e188463c435fa56e0a7a1aec037027e01940ef89710b3e0d741aa961d070a2514940829f0552007a1aec97100ca077c1af859f06ba068c105c06516362e34105856b18f5082e6de8119075e082c41988390b2e13b4466893f0a560a7cab7840b18321af49e8435f86ba0bfa184c0b106110d762b5828e86ab2c640ec8b8a86531d5c58c43138eae49cc4508c78861b17c45c68b8509f2145a184c2450a720a7a17fc1a3190d0bbe14f8c0085af01b458a41cb83b62e1a070c5c70b922e2a01ed331039623f201bc037027e038462b8c6d078e171416c82d718fe1b1c01e865703b624ec5c388591b52525c7788c1285af0d6427f85c5078e52dc5c381db151a074460982d72c090b6607f8b1481c300dc070813e8493171c238416d8b86068a070cc57004e05dc5c34037827e00dc12480e10aee05b215acb77053e2e2a12fcaf1160a225c58c416d84be05b42f882b509f20d7c17e839f190d0ad62e4828f1c0e0ad20b6c25f0ad605b40bb82b482db0a3c17783b5206205b427c828f078e17c4306933911f20e7c44a82d916310bbea9b95ca851f171c2e18c7884bf0ee439c80310d7a098201bc13f006e0384124c57700c903863018577052100de12f8b7f05fe316c01b82ef18a500de17f8c5b04be2dfc24585c913b217c427c96510c1a1bc460588ed11de0ed442f883108022fd43aa883b1882084c01b83cb051a0a3c2b5824901c2315405e81130d3d0bfe12f8b7f0b920bfc0328c5306b213fc546835f18160b5c62e42ff84be2dfc2e4946905bf068c62e425f8aee097a15bc3a70d9602dc3bb42b582222e2a12fc02700c904fe60d8091812202d409f82a9027e116461685f304be301416e82de84bf30ac09f862f05a904fe15b8c1f03b62de46d491b7180a229461140b5812204fc05a82a9056a301461685f304be0b7e2c48c20856b30ac6028c2d194e077c2f98b7902ba308a05ac459027d002e1c195310e9202d42d9800a85371604612413f81220ad414d8c1f073e0ed42e382df184a1cf409f8c1d2b9e10ba16fcc1f076a15dc613863d11de23e444a8da916f22fbc20085ff18390b1615883b70272525c237830885370a6c15ac091058a30ac6d482b485af1ce43ec946308622104ad085a307021b4422e80930f2a1a3c3e742b592ca0b5c60f8b7918460e7427f82b52be230b215ac3590fb20ad4ae79156858b02441628c2b077225cc2b682df183e30146168c27183a585c93a88dc858b0bfc1628c1f18562de46028389184651a40de8c2c85ff0244a5b8c2a85bb171c14f8501237d0ade60f8c2b03b60ada162c5c90b862e9a15bd4b716f102460488c1a853b077c07f409181222c1c14b829d004e0a5214ec459185a0a5c0ef8c2b0b8e0eb42cf8b7924e617cc1d78c2511de10042b58c270a263072048cb0701220a741438c1f16f230ac0bc8c2517de39bc449856b11a21f0c61342a1880223ba14ec0ff28d20a1c60f8b79185a147421242698be64cc2048c0ff0c0602441488269183e30ac2ef8c2c84d32b0c4b28c1f185a3094602851d0be616e2048c0ff0c060a441db9031026251a413481b1183e30ac1b78c1d070635443a4807d01220a6e3ab8c04852b07645bc403f874e00fa148c0272cdd09ee2f8948084f318440c68187211d09be7e7900903023efa136c6a70e29098627c86f119f5097e280965084af234445d927d0c0d092e5998237879e081a113c5c7034508969408831075620ec3aa87ad0162043c35e838c842f091414842078be61bbc365949483f313d430341e78b8606f20e9c5c92c9907460ed95f68397076c20441b38c0e119c4794191873609820bbc39d03b605da0bcc5f1075d05de2e4816482df171c2e48bb882cb17c427c82fc82c317bc489411d87360dfa088c5c72a6e4c2a064c5ef078a0e7c2e3863e80c70dc4ab1401198762ffc0258c8300c60aa4008859f054e30a45c48c1501470e8c462406380c6316204dc165056d018e61d804b1906018cade809b023a0e64152825f112224444bc8011106e32145ff8b890146132458b409b81360ce45ff409b8136018cade81768137018c04d839900d6205c642406380c60a94799801100c60a941cc811d01920f944bc8891106e244408840c98192018a08ec39900220ce441b816081930044152883707320fa444692810f5222444888b890baa2ae45ff80a3162d018e008809b00c60e641b5836907be3054ad286c904c6215c42c886d12760b3c44b810f14462e22031c0630eba0aac1cc8011023a0cac0b7833902c22c9c06a85e7039e0364ad5812d00560394064411d823a05de60a80110bce0e641f2888d10d61b240c88371098904764bc809b0bd659bc1fd858117c1026e04d839906d630545ff95a50f2e1b24ab3409b80220e641f4888d25021ea408e816f0672058404d8ccc823b0e641f4888d25021ea443592cd182a2ffcad28c7709561b240bb4063873200446b48eed07ca))))) (q (q (q (ReplayFast.packedGroup 6 0x315c298863c823f15dc609411382720edc0d882b107ae094433040a586960b12003c0a5000e044c60c4007814a1a04003800b01ca047c60440a58d02001c0b4817916fe05740528b8c82d31a0400381690016039405286a902e2581401e41698d0205a40034179800e544c0054169801603940b48c4103be202c6224169814a05c4b02860b02d223b40ef927f18ba237462b41718aee002a0b4c80b026b0a9c629411f879a21e2072c35907721e7407282808227001c052c00b0c061f6406185890de5001e5f181691822305c2f88b77075606ac4df800b2cb649cc27c88ed11de09c496d88d510624a0436286bf038a071c09a811f0226148439385770cb2304c052842d017a154c408800709be1ba427541698eae2f8c0058c79054e316c0ae8c870be249cc01e88ed078a23546268577070631fc0a9850d0aa610ac2c48c6682bb17cc1e4803c827b16246064135a36a584c5bb413182621d7c8044131826254748d6413184761a1c8e940e585624e6409e81b51011037630181e0818b05cc876403f8ad60922005c2bd00160a94072803f018a17bc07f8b1116321acc58240c996222bc40ae8b04807f0394194803f01920394703828f01ba04c42f882db11de23e49408895053e302c7378bec82630af400581350eae302c3258c0881bb00fc064907302620394703828f18b6305c1cd80dd0be24cc41e483c5190e31341c181710e91037615e800b026a190462640c98b3e00fe0728329007e03742f880e501c205a414c8c1318162ddc4c7964f019223bc6088c090e7a0d34112416981ca31fc5c58c5b0ed6263a06ec0dd0ad605a43ab8b7682d31d5c0bc8c1081bb03940708b8b182e15ac189403f81ca116419483ad01ca038413f8169007e304c5bb8c170542041201fd60501c20a6463f8b8b190e041406e88ef068220c401f416984fe0ac41ab83ad01ca0af4005820b0be605a41298f1916ee305c39e83af182105a61d6873b0ad605a213fc0e501c20b64b02827f0532304c604851318310a663fd829e84ff0f6463f40dd84fe03741d486c905310b66072820b0be6094c5bb8c17075e241a13fc831107223bc49f831d053e31e2129c0e50ad6094a105c0e501c2082c643425381c20c4c3ab8b8a81cb0af4005951701ca094ca2a80ff04fd096e39c84bf07720ac41a682ed0ce2096a13fcb11161a2c1458d85c509fe07f2129c2bd0016545c07280ff04a5096e1a682b10e720ee478c425396222c3413f8af081cb51a40ef80e5161a2c149828b1a81cb179412d81df28d2094c70382d901ca30640f38c1081cb039444988d1260a0fd463d42d99882317462a83cd0b8621e2129c5e504b6077ca348253068e0b64287898f06e10b6647688f924fe225416c4347871a315a16dc31d020a31d216cc76101ca304c46e8c0884a7179412d81df28d20b6c47c889504a63024605834716ed094e47c889511de20c4072856b06b90396354944e818b019416c40af84a6039424380c5015d0bbe1778bec86530ca4582430591d2300a14ec00305d909e63638ae084df36446b8930519ed097e3ec884084a34fcc071424b84f209ba113d5e31e31081e0c0874e80db00dc09f800b040e01b422c8b1b1f2225144a592cd250223441138af104962c4414482a91609092e0ef82a904bd089e2f78ca71c0e167c14794011621081e03685ef0c060a44103873f161a2c644898b10840f180c148828728aa475c12583c716222c6c1038b0480db01b414e822708b207645c68f91128a4a0415482b4844f01b422c859f028901b60ee8603052201b462941638c6a18c43b640db9616237458d400b827e00dc0b1800b08b2089c06d807b03462c6a06dce0701b5089eac480db962618f4476927f1f222c6a03dc5c70b922c02005c163027e00dc182800b056203fc0ef8357075a151c03d83411b8a0ff40708743020a0bfcb11884f11dd01ee00582b101fe077c1ab83ad0a8e0a3c08282ff11da23bc6e0927f044e01ec7c88b8c80f70ac41ab8ef907a20eb40d880db04a201ec1fe4227820a23bc9408227053e3062005c3ad0f3e002a182c0ff02c604fc01b81df06ae11641ec85c7020a23bc94088ed10ea0eb41e081a3189e056414f8c191cea2e346e082ad060a300a1eccc4d0a26321a1e0c28f05fe068c63d964f0b3e2e3206ecb8b18f2037460b4163806e04fc0b183d907822c341e385ef0a822c621e0c3df078217bc070810511f222541e3930b08122e2a1efc0ff07821a240828c5b16fe23bc479964f075620c494088b118aa07140e387ad0f56043c05886bd0e4a53645fa840b082e314428080870d4e11521ecc13f07b20f7c586817715e10f7e7038b130b86068ca2a8b1a87b3058c4b280fe878320dc07f4163806e04fc0b183d901c20f021ecc3c11c0e0a3a1e0c10511de23e494088952b96302c0b6c29f18b5058e01b813f02c605b439c83b90bde0f6407f83c10bca00c4158834d0ab23e321b7c68106de0f1c01e43d995e22c6c2138b0c878317bc1c683c708120dc65c6851316f9092e5ac824b16c50c267c88d8282db17a40b187392bea1af41dc8037027e381c18482b1069a0bb40f9836f0a6e30440b68c1886df31540b68c5c861304fc184814509520dba184c5ef06110dbe2f78371071a0dbc19a8f1524d90e36620851318b90dd619f83371881) (ReplayFast.packedGroup 6 0x23bc04d4013829e1a0c009809b8be251f2009c0070062053c5bf81910c0617ac00988ef11e620c431192811222026c14f80b102d208442f285910a02030c60f86f10e261af42bb87d902c21ed42868725096d053e009814f02ba1a040ccc199036b49cc0d3c8ef11f220c444a952d0f2e2fea0cccb8502f218f44ba8b870aea2e020bccb7711de23e49408895056a127c3e28b7d05722de20aec007186e301c0ae863d12ea30e42ba8c3282bb23bc47c9281112a0a7c3e28c3d018604fa0a7c013032213e430185eb000e00c4094c3a103b615dc2c481610b2217bc28682dd266e2e2c47688f90186217c46a889516f210ac9ad86f1048a0f1c2a995c506560cb414681530e8641540d1411d8d020574280858918d104060ae8b8c802713e400940af800e057461f4057800e2dea009c01300ae183c4778831015e014c0098057015e183c4778681007a2ddc0fe8b8c815f001c61880070071015e003805681372dfc423819080af00c430185eb1886589c8d340518c86469a01ec8312a5a30440fe8c7a8073301c9828c3e802715dc00985f117c6181c4778831000e1c6401c8051007a014e5bf952d18a900f628185f117c6181c47780070e3200e430187ed00a24a0401e835322ae0ce41774051800e30f44958c068073140c00381f90061004e2bb85f10026014430788ed11de23e493f8831112a014c01c8b7f2a5a347c1848d7c8073147401c405380a60146028868318ba00a460f405386de04fa028c1db0d0205b40148b78806300c461840138aee140c057801301a200f402b802a80730e641f44013815e179430185770c02140c01c803d06a60f5c02b95ab0056026c009805100a6066429a8323064a14641bc838b25fe088408085bf04aa1e343c284b50cf1015e2f287790ee654e42f187b4807b001c01e81610c1e23b447788f924fe20c444a80570b6e04a40a78d6680af356c6ae81e71a9500f601e80570c1e23b447788f924fe20c444a81290d160472094c6a90732127c1f381b5067254b465540578d0205e201ec5f1000e015c01e860e80570d4cad583d7013600aa01ec5f1000e00f461885c90d52074202bc591234e0784018c1db16f5004e2bb8503000e004c007809925da072c26e83d700620de41cb837d064204a461c81f904de015c32e8497274e2ff2094c00f0a064bb42f285f1000e077c0fc860f11da23bc47c88d510622254094867d0f2e2fda094c099034e054c281800f25da180c30085f10072001c02b84b3025216fa0fcc5f10b22469c0f0833928ee05b20f0c6830c0e23cc4888c5d0dda09b20efc099034e054c281800703be078402b865d092e4e9c5f8405780ae13542b741e1800e30ca0efc0070b2210ac0ef88ed0c0e4cdc2e48bb483bf235417d81908063179482e805704321c6c3c28030839717943c8878b2a721ed410484c100ad071e197821307fd06d65e28b9b260a2ef20d5c1db093d04e60d588fe823b360c0a78d6481cb23bca3e403d91da00f493f86a2807b23b447c927f112a54445cc8bc517760f143214007807a17242e185c501ca0474013800701ca180cb3782bd0271047607f8afd1c0e2da2072c03d0b824a5c06dc5c30b9216045c2403d807a039403280ff023a001c3018b05162a2c44b3784ff0bde181c47a88ed163249fc12d945501b50396003803d0c060474148403d81ca001c7039497236e52dc08e86e10b1215dc2c8897b036a00f46388c6d038b17bc16e403d816213ec01e94850d9a236c49e403d98f21b2c01e41b5a006302c60b8913181d06ce27f8c7082b7315c636891318fd0396003811d02b60af407280370bde024430185eb0b12164428082dd02d206cca348fee82b7001c08e816d057a039404880370bde056a0d1cc4103b62df2072c0e50c06047400385eb0b0215dc2c4819102c216442f7850105ba181c0b488ef0186097c45a8fef0d7a242a0b6c16d18b906465c281db18a90396003811d02e2180c2f585770b1205842c8817901ca0b740b441798b2205c40bc894b11a207e20bcd60b03b658320b8c5f329ca05b60ed8b8c82d3316c0ed8b8a82c3072c62b414f879a1bb43c4411d857a047409cc2a700d904d614e8242823b001c22c82bd054e00dc048811d003a17bc60c814f026d02061d48080823b001c22c82bd054e0b542c0809106c204da05ac2b7046d00f620680f9245d001e005803d0b82001ca318134800f00f42e185c90b820af400380370bde02d4005811d026b575c8db80e0823b24a40b0811d02721b8c3428581016207cc09a8c54823b2dfc08e8b8c82c31604608403d82d2058415e8007016a00f401b85ef0c1623bc47c9281112a1f140b6416982d2058401e82bd000e00dc2f780b528d2515430588ef11f220c444a87c52bb505a615e8161007a001c01b85ef016a182c47c88950f8a0b7a0b0c03d057a001c01b80b505aa11642f7860b124a0bfa01ec2bd000e058422c8c0b007a305c1cf80b5078e00dc2f79330807b0af400380b502c2116460583c7006e17bca2a803c82c3306415e8007034602d209ac7c52aca0642003c00b0b02001a089cc4d190e237463f40078016001c08994b70272288c2bb813502c20a3c93988ef11f24a0444a944f053e0f146264161851e305c6078161182504d6003800b0aee04e451182a7296e04d46058c5518b6)) (q (ReplayFast.packedGroup 6 0xa9c028403d800e162401e403180260d6c0038589007a04e408987e1054e00c414f8939119a0b742cb85ef170e31d429e84b6806331340188c01038e30aa09ccb8118ce31842c8955482272f8c089412d82421e82089d60505ba140437d8112807b30e461e81c5186500ae00983b3000e1f9cac7835b1c220ecc1538a750fce1a0427c96050c0e23b4477927f10d600f40158b8318da31cc6228139184500ae2f287b90e4a00aa066c3a100ce3dbc90981f5057e300c21b8bee80571c0418281f501ba476c62786ef1839004e0158013181500e62f78c56802715dc0158c570bde00ac01c80131132316a009c039002600aca5892bf0162043ca418c55019a04062c48c50807300ac01c8c5281bb0e840fa80dc8057004c0158039181e040408f8007180e0e642f7812d2cb6305a096d48329624afc608810f0162033409e41018056040460b8007180e0e6401c8c0f0b8a1c840c8893c8203004c0158039181e520ca5892bf1822043c05880cd026d039695e836b011d03362e284fb081a030447786070b32165c24240c1916a188c328402b8aee160401c86390056004c00380e50202033461c814f18fe030449f88950f2e2ff2066c0390c72004c003813b09e217bc0664101986a31b4635812d0c7a23e444a87c5093e040461140e5807218e40158013000e039461c814f02c218140ad41618be2001c01c80e5002600ac31c8c39029e31fc47a8c6c829f31b42f483bf29621f6495f87b9021e521c058872509e2120435e84ad116e22f4436885d12ce535462482b9184d0396015814f007203942f786390026001c27f80cd873623d43038c3d11de23cc47c86cb259a21ac45a8911112a1c4c373815d189a12e42d18e250162073c0668c0082bb0f14b15414f81ca04ee01c8013257e02c43ec94870d7a17bc31c84f1059503962f780390c72004c0038c3518d614340728c7100f301e42c4876481cb52c43ec810f0c4e1c94296862301c900ae2c0802a825b30d4635813b18e10306a4289210c6e30d2018cc3d03ea3002015c039005618e4018893d11a20302018c29f006213e4a618c70805700e4009863900560306b02947c805718e4b0288ed11de49fc96d802b18d631ec1b68c74805723e444a88f3122223bc31192cd11da49fc301860129624afc06080b1025a043ca7a85e90f3a18e41cd81b109f2138c286852d0e4a12fc35e822d29aa1c4c133871704ca16fc3ea836b0e3e00ac106823d060904ee3e0863c81cf1d5c61e40dd865e0b4206ccd971229017614f893d11a2171c04d40478e561ea49b385328073004ca5a8d57007217c440c837b144604b406c80d5000e30c46058c5518b61ea449e88d1029e0374073801d183d00e602e801310320ddc1bc94b51aae001c1478039180e305c608872b0f5204ec49e8c0911a2553c31e8c128073004c6ab94b5051e017440c837b072e288c096810f01b2035401c804702ca30aa01cc0e70422037427680390eae319a02ec013296a355c003805d180e305c60885f1025313e403c405d8026355ca5a828f10320dec1cb8a23025a043c06c80d50252037c073815d053e017449c88cd02c21cac0bc85970a5905e60098d57296a0a3ca40829e82c3007409f415d98f230ac2f884f9078e162c6cb88648253084406e859109da00e202ec01d184900e6003805d053e24f446880390be24cda02ecc3d18f230042f8933703ea0ce447788f910d6225402e82ce81bb4d240cd80fc81b71384a8840af8de21f52028c361185500e601c8bfa80630a7c6434013806217c400980510b92001c27c860d11de20c42c0868c802700c40098c5b00a2172430185eb04f60a7a009c0510c0617ac2e4815d015e00c42f884f90026037c09b80c3183e1bc42c08c55266e23b496d857705860582057c03118ba01442e4801301be162437685f10b2215dc0b082c3117e026a02bd24b245a1294827405180622dfa01cc6a706bd00c601c803103b6001c06e8051033200c401c800703b603740d1805183b6172493988ef11f24a0444a81ab00a2303c6048657037a305c15c8c1880a3076c2e4927311f2225447788311c321e5c5fc4039806200e402981db0b0202ba01ecc3f070a04fa01cc1db0b92001c01c8051180d00e601c8007007a076c2e48051a4e616040d3403d83b600f201cc5f1000e076c01c85c90e8e076c2e4944f2c960f24418952d0b0231ea018c03102f2001c5bd805700622e0c5bb8179000e2dec00980df01b601445bc83c7042d01460da812900a106d6449819191a21da2094c36b078a064206dc4ff16ee530c0b640318062001c5bd80db00ad00c62f8801301be06d45c686030bd6001c27c80310b0204a45c241b589f21bb4a888257129505767f786cb016e229c0ae41a3871205dc611419982ee30120c8c1a3057205a446791a682f317242e28b8280271604009414f89da4cda08ec8671ea60a22066c3390199040615c8c4481bb301c61a838916f502be34081b500af2ddc939930502f22e32029c177027d00f63ab80c31879004e029803d00262dfc605880b18a500f6029801317b200f40cc800700ae301c1c48c34807b02bc080811d0c1e00f447740538c0617ac0098fef09fe2f642d48fef0d9606445ec88ef116a03742408e25091e02c418185908027004c0a780070d0630c4029883102bb) (q (ReplayFast.packedGroup 6 0x24e00a80651b0200e430588ef2502316c3d48c5480f32bc40bb8b06804b20dc0034015854e005200ec0e7180d004e0098b04802b00741d987dd002a04fc01e800705c6014438d86bd04c204dc5bd4015804a01e400e87dd07661c6c36986cf0bca0b84409817b002a0af417195890e62024c0a581ef2b1e148c0dd810b216a103c10a80ba804b005400e803d05c62bc200ac5c902b60074ac481b7057a1f741d983d5002a3844714824d160e2c4c58181fb0552585496281210426045cac790a8802b0074ac48971036e1f741d9803d000e00942eb80150bca1c6c2f6875905c21af40f787250dce04ec18f8b12803b00740bd807900a2167c04d8b7b12e230f461c898f11de4a0414f82a9180d026e00e80790b3e026c0ae8971170d05760ae801d1c4220c447781d91269057604d801d00f2167c0ae897117c905762e4815b83b224da04dc15b0b8e026c00e80790b3e26445bc88ef250223b443a87e113220ad4ac88b7516fa0564101415b803a264403c859f17150076154814f023e004c00e411f8b3e001a00ec01f06aa007408f414f80260ca20a2c205065e0c1a09ed3a309ae073a09dc13b17520d945a1413b970e09345fe8c13048a0e8c0fa826310a6216c42f88010d5638845a9411d874207d408e4139903259ba09bc1d901a5047e14a8b06823b0abc197827c822f034c58281f51605042e5bb81f516e9042623b86bb0203045c08d8bca81cb143408540d98b3a139a018d4b50061032619d81dd078e130a051c6d927a1013601e804c805700ac5c685ef0c1623e444a802b0c8e2dfa047c1dd18b50196a5a80068057263c2e492d11c3d001e01e80650056001c005808f16222c5458485ef0146129c58c80d916360b8c0d280c881b300f40158b11000e019458a85ef1bba23bc47692db24fe13fc08440a3807a00ac0328b150bde001c0058b091622023c58380a30e06129c58d82e31631028e01e802b00ca2c542f78b11000e002c584808f15e2377425388ef163220c4a9695891625023e01e8007001601940158b11162a2c3458485ef1bba23e444a8797160501363cb8b28800f00ac01e80e505520a9c00380d301462c445838b05160613fc12281f5009a023c58c40a3807a00ac07282a701a60aa45888af12c322c1c582811d0146036458940e5805600f40898101054a001c5888b0d160a2c0c58485c5073213fc36581f5067201340728b18809b4afc02683628203044c01e80650056034c5888b15161a2c1c2f783990201044e01e82868203246458c92bf23ae02c44618b0481b3562458c40d380a22c2201ec013055200a600982a50052307c2f88bf509f20404378858104da036462a40298be200a401e84f9073a076c2e482fc807b00a40ed85c9027e13e430688ef106254b414d40378b021ab2014c0290552004a014c013005200dc6d491d7106e00f46188c5b0e5a314a01ec0370052004c06983bb039a043c29285c1106e4b948eb82a51b5200f41cc813b09fe12bc00992e5027900f609f8c3d044630d201bcb7f006e038401b85c5170600f46678012807b00dc2e28b830026180c3f9881323361a0201bc029006e044c1cc816516f100de0148b7b022600dc01e85ef078e047c07082bb1715047e089803d002625945c1870308c62e32014c013023e475c0698da925ca0eec0e680291862043c62d8c550f4215dc62b4029823e00a400991d701a636a415292e50776073408785250b8204e409d813d026e15dc2118c7e826f13fc2f7860711da4b6c37884d3026d04f66128c2b0f4215dc613413b98e231ac3d0857718d904e661a8c3d084604fa08fcb7f023e15dc5c3411f80523fbc09c85ef09fe1714009813b16f21bc430388ed25b6134c08f413b8bde069448c8b8a82732dfc5c680291fde13fc0b885c50df65442014c013106e180c245802902262de4378806b09f217c42e3860711e62444136811f8b122e02089c2a50025011e2e6804681ff172c24740cd874656c205ad61917fd02ae0eb845e814f0e640ae40a58b9e4e1a001c0030a4d02462e680a6811736a4052407982f60a5a036c17b0015014615e806c806f0af401b403d857a0242018c17b028900ae0bd80fe8053180c015865b03b6316c00988130fb2076c00984f90be20a9460f85c9005205b2015c6030cb605a400983bd0db20a945bc8813266a1f6418640138b0200ac608802b007a004c2cf8c0f000e301c1ad89cb00620a9c60c8c170c52301201ec02b0026001c6038b7702420d6c0188c170f42047a018c3b30fce29d470882a717da302460c8293180900ae2bb803d006200ac00989cb2c0a0a9c44c8078807b001c0158031007a01442f78b8718ea522463f405180a222645c540518b8a122c44c81b300a231e203cc48b190e06cc50d8c2a807b30e42f78899187900c60038013005600c40559605257e02c41274031802600ac003803100260d6c708803c80a3022c433403d802600ac1538589007a2e1415b8c24807b1b2c27f80b516f2231c610403196f60adc153813e805700c4009802b0b3e001c61a8c6b18e231b42f78078806300ac0188007002602ac02692bf2c0a0d6c3f382a701f213e40664031800e004c2cf8c34805700ac009835b00620f4401e875d0fc24ea40e1834f02ce0de497f8320807b00f4028858902710146009960505ba) (ReplayFast.packedGroup 6 0x5662096c0071e2104ae0038d988253001c8564127800e3fda08fc0071dd9045e0038b168227001c6ca4111800e31da085c0071afd04160038c7c81d7001c62540e7800e2d7a070c0071af1036e0038c8c81b3001c66940d3800e2f3a064c00717d1030e0038b968177001c66340b5800e3482053c0071b41026e0038d068127001c6c6408fa3ea4744117921880f7001c6374079a1364274223909880db432486b8443219d0196003800103ae13cc629405d8bea1f244a389490ffa1ffc06c855080a713dc28f40518e960cdc881403d8fbe00f4026c3db037d00fe0038bfe807b16aca5e40398bea14342d840318bba393a015c0072b3900a60038c14804b001c5c44011800e0042011c7711811007e0038c64803b001c6424015800e320a009c0071851002e62c80078016004c0ed81dd007a2bc4003803d0016004c0ee80271612002c00981dd007a0054003801f106e007458a8b0500462c4c2b4859109ea5312011c013003e036c00e401f8016019401e801303ba2c6200ec03d0016004c0ee8022802b001c01e800b002607741ee86032cde009c0328a23106e2c24087809b1609004e005803d002606dc012801f002a076458d853f0039009601282a300510096005803d002606dc01582d703b22c1c01280d3003a0e144a292810f5215ac589402b8016004c0ec803d160e0094069801d0b9204b45898403011d00a601e800b002606dc1434025802a00f4005961b00250076009803d036e00740058603054e59ba00ec013007a001c00581d9036e0054301966f06aa2c1c58d824d0bae1bbc01596148027004c01e801d004a0a9c0058af10f4a0a5400a8b8d0be60aa471f92b305690096012801d823e001c41b8c0b00ba004e005801d002600f41aa4013803a00a41538013049a00f4003800b0c062de43778b7d0bae00ae00f82e5016900a600e80258226002a00ec11f0125004e00a8013007a002c00a80652c39004e6c5811f17d5002e009803d0015004e00e82a70026009402885c9037a30c2012c01300522dea009c01d004a17cc01585c90c1623bc4188e2111f2225415282a7007a2c34480801280570094018802b0be600a400e80e10c1623bc94082a3056900ae014802b00da00c40128039007e0132015c053006200a400a80e10055014e0188025007a00a403d8052806301e4ac48031004a101c01c4079803a0a9c036c02500521a040268b7e8063009401e802900622bfc036958915f101b601e8029003a0a949828af28063009401e8029003a170c02682a715f1009601885c9126e0092029caf9009b0f241cc8268807300a45bf4031805200545c6402980a600c401c804d005201b42ef8c3c80a70134014806d00a3005461f404d807200a4026801d002a00a401c833b0062321c2e38195054a3062018c029002a00c2026d5830c8d00e608f8093007217cc00e81b9054a302a01cc11f002a3172014c0250052019401e801d0072171c98282a5167100e601481bd004900a608f80ba804b00f4011c0151635007600a803d003a04fc6168b070be6008c5bc85c90051008e00a801d185a17cc01e8b07027e047c60f83990676049c00a80ae803b008c00e812a804700f40288015163630fc2f88023190e171c0128b8d005353a47104025802a008c64385f1007a014461f8b1b023e032462e4023802a17c40128c7b007a00a45c685c92b12008a014c0150be2009463d803d00a230fc58d811f077e317405787c709f222444888560804b00f40288015187e2c6c2e1831d11de23e441888951c3e1f1c5c6811f18b9008e0288015163630fc62e851d0e89007637e894a802b007401180150c0600f41488006804700f4011804d03ba2c2200ec01d002a00a4005401d807a008c012801d02de0134584927311f222547378bf0803b00940118007106e0072012c039004901360118015186100e60618006804b008c09f8025007a014401c8111187900e6011813f004a00f40288007078e333c60384f900a60e6c2f88b7b267203ac2e18c36804b008c00a803d00a230c2011c02502f6008c00a86032cde009401c81d31c4100e6012865f002a008c5bf4025804600543018025005259ba012c025004600f401c85c715e212ec9394039804600f400380250072030c03c4039807a008c03d95370099009600a80ba804700e401281dd000e20dc009803d00ca2c64511810f07321b2414f893f112a029c585809b162a14bc3738022813700f458c87a1038a2c4c047c57d0b21009601c80250136039c2b5808f020a0a942b141058be2171c26387470809023e04d8039011e0092073c09b004a097400385e70a4a1d5c608402581361e94012814e813700e407380eb01361dac2cd40e78072026c19d8065051e253a04dc03d00ca2c62047c5c7067657bc0824039807215ac01e80150136019404785f10252315204dc015013602ec12e8c5481370054049c06518b500e6003803d002a00e404980eb0136023c41b857d0b220b74605409b8136039c00a80390372302a073c09b0126005401c8c57002a001c06a83a50bce075409985c7057a041447688ef25b64a043d682a5183e1af4003803d002a13e437882c727a21344281847f198a314205dc03d1619026e04980eb002a316a049c007007a005403280931446043c0478c570f423152047c08f16c1)))) (q (q (ReplayFast.packedGroup 6 0x157c86d817d223901863c992428093000c1528701009201846d6844d089e1e4c811406180820794030843f089e110422d901480c301040f284ed001e47f401b82a50b2215e4030941100fa4c4c23e406183ca01840c4818f2186478c08381490296033c100904d2356126c331406183ca09647fe900703163eec08381490296033c1008fa71fe6126c1a1404980060a94380800f008247f401b806f011e018402481e5087e02143be92f30132401c0c58fbb0f0e15ec2b881070292052ca7e817504021a4204cc18f088a4822047c2a50082003c380800300de0964047901d02da47bc0c490d9013210fc222845b2481026602f85910af2065c6db8066811f000c1528701008247f401b82a900f3141c03c4085a39200ba03cc21b0b22021c3c9884c80df5044037802f262601f43c981e480df01bca13804902d901be0248061a03a063c90840498a0e1642001c2a50e02003c12c91611d4a012403c915300c245e407d80f30a0e3f84834845b00b645b4222808522864b2403e831906364c4c00193a7011d01868a98ea5054a09640378fe1089e02148a19411259201f418c831b262645b400193a700c2023e9959130810b00d412c805f046a0234995880722624b5c13a8277208606bc8c340798092003c152870122c247f401b8259011e45e403c806f81ea03c40374079854a1c0401b91fd001e0124047916122f23f84227857b00f242842c185710109023e195870101f6141c8e4812f00f215ec2b890a1010b06740194079843a06741a685670db9012600782a50e024584020825921d201e4024915280f3061c7f0807181f603d4078917900df410c834803b0936028405e8815113a38548c092a102b5012615287010f224642007c5830af6003a021c74d0196453c8a5844720dd003e007804301ea0124210807126ca19a4152838f006e027c8fe94fd26664f2403a8415011e010415487910ef23dcc192806f018e1d4c05f8375215605f4384910080df086c1c9807917ed010e047800f008247f401b82a50af64f2404280d70bb2026407e878d008650649998631071e3b2c17a80e92ae253f43c88f7303560e4c037408f801e0a944558583011e186c2bd808501ae03f4021846526663b2a047c8ab001e0a942bd8099010b10849928072801f15ec00785050a0e00dc21085710d39003e283850528be187c49380fb008247f401b82a5055215ec20f84210d5a471c318800f04520214125406f8d6a023c037909d269a3eda037c6b50cf602747d5909300f201ba04ec1e5269a061426c8fc4811f3eb40c79090808300dc00085050082023c13b817f27a1023e01b80010a0a176406b91fd054a0aa40b384cb27a2028c24380930d7a2c0c00085050bb215c4326857b0b061e443bc87850f1a2c540d580f102464dbc047804505e2069c04e8b56834f17d40d38591167a2d9c5eb837e834f10ac35381a6811f2c0c04f841529fa023c9df8324811f0bc40478b0c835703f4ab88fe8834f13dc91e41a5a8ee2c6a0bfc0d7054a011a0afc15f256a03f20b3c2a5006e0104000850501ae011a04ecb6116762d8c353809c808f15ec2c1936500e65062020c037000214142ec80d723fa0a9436b8ecb27a2133c20c841d012615c43c8877916060104ab8841501f9010601b80010dae4f4433987f3083a10643348677081618c406b863500820aa47f480f11156048c04f832529fa3dcc0478b61169611dc0238b5a811f115c855808f059a2c22047d1e50466023a042c14b0f2202143fc881e810b021410d4153a1ce05fc84e4131a22e4444220910a825f15bc3c98a0a82172fcc5fa833516ea2fbc23a8bfa820b09d413b843881ff06140c78fc88197438c7c99314813b1bbc1e7870f108a07aa01bc587006d026628280d701fa010c038409592124b7436040378aee162401b4039a4ca49843869258806f00446d48581006e0a941548099012a0d6401c803f027e1c04910902f047608d48ed91c12401026600885811b52012c15282a90fda00e600f803f00161a9c00380130de213dc38a890d122e235444a8025022204141ce803907ca054c1c1813a812b0d6400f803f02620a2c9e494110505024e2d382c080e317641748f7b0b5e4d1a01bc587009603d407d809d00e20aa404a803702ce11cc04984f7002a1e348be92570d8e196a01bc09d003e0254008809d055201c407d804b006e160407a82a509ee042c035865b0d4e48b4827849301fd025600883b501e203ec04e8099012a032c09782b306b20bac1c889828347176c494419ba75e41ec34c81ec833352e4013800082a30ec40a8405d8e9601720cac177267906463648490805f00bc0c8844b088a48d20c8d24308a2489a0c6c6c907520f1419a92bc829f12040a74179854e004a086c10d279e59020bbc63128dd05c635a817108763f020b8c18d269a421a0b7c825181e1b24638416da03a060c88c401b803605b47ef818b1f7105b60c6818f213d05a68a182391fc1042e00a800b00f63c3436380070b6903fe32d8591002a3c343638717121e22d494080ff2afe042a049c0930b2204520b3c7412679059600a802505f201ea0b0c39f257905763c6919082b7136c8b6414f8b960f0a003c0071e6504fe00395428097001c025413b800e153a000c007000103de00380f6826f001c85b4133800e) (q (ReplayFast.packedGroup 6 0xa2002c013048a012c00a8007000a108c18889310a7601ec06f84f70162084400f401d82f200a402180eb003a329c00a401d9c0e04441d485cd005e116400e404385620d2401482451c0e04441d8804b0b3e005403d812d0b9a010c4878616803f017c2c8806f003e019c0308b81161e01c46338dbd281501c600f85db00e224a4619407180de01845c0952d2b123182037c06f1866007c0d18c670006303403087f1170101be0338b0f003e20cc466807118ce01bc6318091281501c60378833119a007c033806117020084ac48725161e318c0528c6080df15c400f40678b0e007a030c05f0b3e018400f405f80be3142030c06100be15c42c3800118a2164415381510e02025c0b9906f21d1017e02f8c69003e01862c8858700c22c3a02fc3c900be2e04a0e839d079216441f4405f80be20dc0378c0c80bf019c1e4859100bd01be2c8930480cf019c00f406d8bfa1f8c174406780ce01ae2c3800080cf019c1e483990b220cecac183e680cf514c619406582b20cd4a2440418d6a05c40c282068067052c0b9832700660104032818102fa091a032c06d00ca434422090ca80cb111c03240418082445c8848443221d019622690c680c31f7c2c383870ae241bc062405f98ce0c2c62f403b80d600ea02dc3cf05a61f2202bc0f701c1010e94092cd07521ebc7448262808304c42268447220d00ce0b980330b2241bc843403b81b2036c06181e9017500e60848101176100de01c86750e121c2c92f402f8d920c043d64019878e09140a6877a800b1bc400940038032000c0258037054a0aa400280d7106e002c00a8007007e045c0098025067e4c2c37880b9062e1d9c44688910d7a0444392883112221d5408794d9082e007c27b826c800b002c002802d80960052002c005002500660018011076a012c01b82a5055204e4005800f80260054002c42300f5000e15282a923fa0104001800500060a94057800f00061b9c0208037054a0aa42fe87df097210f40f685830032066c016861906ea1df43c08042805b193407d877d0f024c52007c57b054a000c05780030dce01048fe82a5055217f425c810a800b00143788b78800b075c3788c1e8007160c15491fd008200142c88003005e0a941c7803b0bfa003c01b87df0af60ba402d94b3119615c496e805301ea086c01680450d4e015a02dd1fd006e0aa407d821b008a021c02c840d0d4e403202ccc5503ae2e12017c005000617f400791fd006e0aa402c87df087a0ba401685830b22066c01780fb041d016602d8002800b000c00280592302016e3be81ec80b30a941c7803b0fbe4612024c38f0077160ca1b400580060014276879f001e0a9412c86a50076113432a805900e23f840248bf70af211f4a08914300be02a4995848b020a44c2024cea509da0a947f0816900920904898915304ea09ac139842906290166226858317ee13b4226858300b20a941c794b3260e232c62f861d093209d47ef823f225d0166152838f2966003c07a8065260e317a01dc003000a003c8b0858309da52cc3cf800f23fa0a94154805900b63f5c01d8cb51722324c65f83c70e1a17542da405b854a0e3c27680f501e201948308c5f27a2557c26d915880b3114c2238fd71d9a4562002c0030bfa1e7c00782a5000a3a3c8b0915b071e03ec28394371fae457401d8bf70ade187c96e85570c3253e40d4403b9d1e08fc1208239224e452403a913a800b000c007806100b252cc2c182a5071e0014a1b9174800b001422884431fb63b348b34005854a0e3c12c805b207a057c01d913f00ca07fc44e88a3102a203c05e8005014241940788fdb04720232032c48b1196045202dc25901ea09d40768fdb00ce419411f839480b30a9403082e7071e000c3cf804123fa00dc07d80f901e61414283943700b6016462f80610a0a141c001879f054a0e3c17380fb286e00dc8fe804101f203cc02d805900ca0aa45fb823f048208e403790331be640d481b807584d609cc214925c80df141c2518b811842314430c83c7024a1d14633946318650196152838f286e03e407d8fa518be12947ef82770fea1fe45fb405988a219ac6dc92dd0d32597c35b805880b750dc7ee903f20ce016c032866a80b750dc7ee805b04b2317c252917f04ee1fd403f87f92655019696e8d4f08b6159ca7e815280c3000c2fe917901f603e407985050a0e3f84821906900c211448c0877d0c3e1f3a030c05b04b2317c252918704ee44c49958231047e450caa991808093057411f9180808b2e0c0eb8c52805b01942798b8280070a94380800f008247f401b82a9000601240229207005a48c407d8078808b062c0c2818f219a4434022900e805b012400182a50e02003c02091fd006e0964030900f0312060c866910d284e041c8f5806f0b2215e40cb814b029246cc15e802d046207dc33f406f887e112422d922680c3012400182a50e02003c2c1859100c2489c22387932469018621f857126dd012600182a50e0201048fe8037009203ec030806f0b061644226844100ea485c950920880eb062c0c28075283e436c95090d480eb4474950911480df48440c5818521b24464022c107008a507c2bc814880c3012407d8003054a1c0400780610ae2160c2c8936f0f26083a030c04900060a9438080410b061644226844100c24a849b78075033e) (ReplayFast.packedGroup 6 0x143406e93290a59007e01280050b060a9c001859f076211844708571016203d407c810f0b0e00042bd945f008237d464c8d291a5a025c021805f003d00ae01582a716f200941538005005a00fc61580510a0a308a028c0210e6a09342b883b30bb61fac2c3809302e6011c10a877310e6349464a8d1500a2000201fc025000a160c153800301ea03e461585db076600846fa8081049a08543c3854d10f600fc7f48bee805b00940028583054e000c24586cb00be02dc01680f501f215c42c380010af64c940208df52036010c64c404188224cf401dd3af005d00b600287eb000600b437085db0af60ecc0408571049a161c0a5800102e6414407d8215008100b615386ed0e02414a012c025005315c40024025854e309c0028587000a160c1538003004a2cb4000806100d21b240368af5168e1754376808f2505009600282a7004a00a42bd8c2480570a9c0018c0480530a9c43e8c1a804b00143f582a700060eb41a2835708b200a41fc838100561c9439e8c25004a326ca098c90804b001422c87eb068a0a9c001802519be504c66c4025800a160c021809700521e9400186c9004a03ec28286e1204100ae0158794804b00143f580930d920ea428685cd075a0d5c1fc83810b060a9c00187af1272233405292a70a52043c00c803105e600945d2402b82c63c62014c005075a000c3f5835707f20e043c38226800f1b342e880071cba019a012cdfb107a03bc4394015848a084c02d40118086064a007c01518f6009463c800318221b240088c55001e30dc1d082a7184a0f3c37781eb0e1e2fec0888583012d00960088c55004a093462340258022315415380150e0202bc61281110fd2176c63d80031822003c61b8bfb2b3e0076ac581f51dad00460018c11002a31ec0d6800f186e044419d8010802b04442fe800f186e0e1c3ef8075188e31d400a8c550b060ba4635805f003a3094a5e804d0dce1d0c24085f500a6139c460887711ce0564008401d8de2000c608801518aa04441c38c470fbe17f40078c370b060ba4635805f024a31e404c8587170a01fc589401582220e1c62380031822003c61b84b10aca0a9c373874317f60514612400f81022fec007801d18aa00540018c11022231e4364802518d652143d180b1016e4c645c240258006304463c86c9003a31545fd800f002a04440138b850956225c02c893b162624442c2809e803b1164007c00f010231e2007c01d170a003c62a8c7b000630445fd846d054e309200ec111001e31540018c110b3e127463580b1010231e4a42893b11720212007cc7b000630440078b85004e5304635400f8102003a00ac11106660e1c623400f801e3ddc63c40118b0e2c4a007c1d71626161c088400b80be4fe2003c3a7293d00160258015002200b4003808b00160f74002802b0a36012c001812b00fa00ec2c4893b1222027a003c02b0016001428d804b0006000409586e100fa020c49d893d10b2200425e800f002200b41a6800b000e0e6c15883d7004a0edc9f980788017000c014804b002a000c002804b02560044016802b0b9a0ea43d6893b10b2002c0458057003a522a02bc011005a002c0458003000a012c095802b0b9a0ea43d6893b117205e407080570109002e0018005009604ac01585cd07521eb449e8801127621643708083002200b4158800b02f202d404e83d7076e4fcc1a6807981c604d2005c003000a012c095802b0b9a0ea43d6893b10b20044a45800b003b01e402b400b8022000c00e800a805b01ec005813b000600b401585cd000a00b4025816f023e058203dc0050022012c001817900f300740b2807b004a00a41b3893a800b012c002801480b717d437a874b00b500fea0888291d8200ba002c003000a1b240144005800600a400280a1050a004401f8127079603ac051800a807f028403c800301360014015800b002217343d6828508b200fc09f9082800b028403c802b0b9a000c1ee83c700521b24b19966f01420f741e3800300f200ac2e685b50bd60a1400240a1800600ac03c8179001600940148897127a200425e81171276244401f86c90b12027e04780970e2d0276069966f2796039a03cc027002100160028024805700ac03a80790139026e1d583a916ed00ae015809b014204dc0b9811102520044703966f21c61e44876409b8022116403cc17900220d5c1d6804b0006049c0888e070e7a04cc04f81f305da0ab405480a7013601e406440a9802a00fc014846d00490286008804b000602740bc81111c0e0282051c7e106a102861d682b1069a1cf417681f3013f009400a8a67005102760258003013a002c08885812cde009400a803f0052045c19f84aa813b0044703811080cf02dc36684ac803f006400f8067115d0266001830f0a91023621f808c803f115400f40978d4e007a048c451003d023e27b801e80a30564028406583ae0192043c3a1123d00e601c847680ff075c03f40858ba209e2040d453009501fe19a81c080fb3ae40958511022501d603a8571009615cc4548003003e15ac3738015005204442e684f7010101e61d587990d5e225a03ac97100e3000c155406f8d3a041c0b9815107fa051a033c5cb0181018624e80d50001017e27e801e80a710ac00f403982f600e2021c087003d00be23e8053003d0066206801e80271b2400c40078006))) (q (ReplayFast.packedGroup 6 0x53a009c547000205ec003800516fe2e2c5bd833b00262e341c3801502e62df40a5801b02b2005a009c00716fe00045bd833b000606b45bb400b80220034000800300162ddc5bd86c91c6a0092005c7a500220004001801f002605bc01187bf0792002c2e88161067e0cec5f840238022007c00080030046301c43e8025802a003a011c001000a005400785cd10fa063461f8387185d004e00f80050bba151c00080030a0a0354511864d004630fc60c833b002621f4616800f0286300c09e8cc901f9008e00f83c900061e9467580010046301c19d942e804700142c186c9003e023ca0b401f800a1e94012857b001d0046006800700060014040801118162dfc62d86c90bba009c03b803102824c641d486e118a603e407a864d18ba17dc28595af1882307c1a6821f021a2fd2008c081001a0014008801f05620e1c011839f00562e340008b75067e51da015c081000600140138e0700620edc98c816f001e043c058850d0b9a55fc49c893b119a2164296852b0e4a0bb40f98265181e160c00c402380062e2c60b8c87004e5304638401f802202042a3800102f6000c0b9801f17163134013833502b205bc37090fe803f151c000817b02e600440408003000a007c2ee80271c0e4c640b786e1001e03e407a85cd0c9a1aa42da80ff02c1007e1cf854702f605cc5be833502b2125488287df17190046008800700e20d3419580810002000c002857b0f221e04007804d0b9a1aa40b0816f0046009ca098b8c802302040008003000a2e2c6008027263205bc63880f901ea160c00f400d801a0204008800103ae000c0038cf1000a15ec2c1800f02320084600819117d900460408007000600146058c5b0d92225c49d891117ea160c04f400d836e151c000817b000e001400a800f0296006c015800d1862004462e838702e6040c6208331002f08ac8454011800e30c40018c0b000a06dc000801b02f6052c00785470f3600440d086ed008a14142c18053011e433c96e90d88023001c0008c31001e000c60581b70036005c35e85cf0d1a20d442c8bf5010e07d419e8062801b0054007802b036e000400d8003000a0e740eb84bd00ca20c4446800d180e30bc4808387187d003600287e50b9e000425e8833119a4a9c392928b105620d448888590a1a0fbc1ce81d7002e1af4001833b0e8a02ac0c9836b06d20f240aa8157006a03340f1801117da099c0598089001a201404680910e221b9c96a8c028023000419d81d7073a00142c180108057173c0008003004a075c25e8839127e00b419d874501ca00ac1b48c1703ea0332016cc3d112e301a015c00103ae039460040258002001c0018c0b1862526c62d40178b9e06dc0008007000600142ed87e5002e4b643928397254e234c41c84bd2796072460580b1016e01142828f7b05d100562bd8004800300142c38015000e00ac62d80070056009457c8001000a160c0018b330dda023c49840258056001c002857116ba15ec5ad850d004a066451194b51696043c3b78c5a805700040018b05000a54444a29281005a2c240cc8af1112e00aa016c003160a06b419c8b028057020458c402580d60012010c1d7067e004200fc48b00be025c021901b2032104499e401d873a23f200dc00f0232046c5bd40019636045c2fe87df05d2000200ac08116122c0c00380150002012c23c94b50fca02042f2959f166607d42bd8039029642d200ac04b00021f94a9c8071007a0ce41cc81a4801731cc1cf816b000600540058c8b102e338a00ac16b00162fe40d683391869002e0028e070332002c19f8bf8801705842e6800e800f001c00a801f000a0a9c001801b01f61414370816f001610cc3808049071e0f541c384592a46082402a8bf280171fac005401b802a00142c187eb003e0a9c0018093003603d401086e102de007402486f124a20fb48c3401d800a160c00d87eb0af60a9c04980f500421d442c38001002a000c370849d0ae200dc3808565070e116400e401b800a1fac2bd80930ae200542c182a70006006c370802501a2008200dc0050fd6024c2c38571002a160c00f82a7000600ac41e816f0002006c01792dd006d006e02487930efa006c378806f03ca461a015c02b009e01ca015c7eb0af6160c210941900da4e543348036804b05dc0ca9333007500862ec850510e6133c3378046803b1e040194007802a00143f5801f054e000c00385fb00ea0ba438086e102de002e3789264800f007c1e582f7002a00142c182a700060084378808f0bea014c003850500da161c3808173223201740ac8b1a800f023c0b7801d18022fb45fc83a9048a12040058007180602b45ba401d811e1bc404b801d0e22303c48684810919008600a80050b06007c0018c7f18262ff4364801d812e1bc404786ab250e1c4200ac003003e00142c187750ae20a9c3808081004215346fa86bd049a009400a83cb0de200ac00e808f00590076609801d17f900b6029805c80570f2c60c8c03048a07d4355832f1dae3b6c1b9401597e230fc61c8015180d00962a686f1185e30246248bf300a6025c0fa91bb2c4a473a00fc025000a0a9c001801f005601b43ba83870af6116464c8cdd175a34a468d8d2d023a3442015c01f004a00141538003005634dc64d8cdf175e15ec01080810ae2093469787251a2634cc68e85cf0242) (q (ReplayFast.packedGroup 3 0x31fc0018c13000200141c3818d18910026014800b00020024009833f17f9004e00180290016304c1cd83e5111a4a044bc94851872009c636400d8026000c006801d0052002c0008005001e2ff42c180208027002c0148b86802300a40408018801b002c003802918ad002e2a38007001a004400580130032316c2a38019187a000c60b801707a6000200cc005000205ec3f294dd296a4afcb1b94b103e20b2407c80f50c264b8c3c3802e802f005c0028547000205ec0018c870bfa1f7c1c3858305d205cc626809502de1b840ac80532225005e00287e529ba52d404c9637290e003c63987250d7a14342c1801900be) (ReplayFast.packedGroup 0 0x540058029000e315c00680290016003c0088c7f0b9a0024014800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38176 : (runProg 6 (evenMask 217) (s38176,get4 s38176 0) p38176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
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
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h56 h64 h72 h79 h80 h84 h88 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,Z6831,(R u1 Z3 1)⟩,⟨Z926,(R (R Z4247 u15 15) u79 79),(R Z7629 u64 64),Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5206 u15 15) u79 79) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6072,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨(R u65 Z130 65),Z3589,Z7146,(R u65 Z130 65)⟩,⟨Z1140,Z4486,Z1140,Z1140⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5302 u15 15) u79 79),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2578 49),(R Z6294 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3774,Z7349,(R u1 Z408 1)⟩,⟨Z1375,Z4919,Z1375,Z1375⟩,⟨(R u56 Z2047 56),Z5479,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6444,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z568,Z4119,(R Z7475 u80 80),Z568⟩,⟨(R u93 Z1489 93),(R (R Z5063 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5736,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z6670 u64 64),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3424,Z6869,(R u65 Z28 65)⟩,⟨Z980,(R Z4277 u84 84),(R Z7729 u64 64),Z980⟩,⟨Z1760,(R (R Z5225 u15 15) u79 79),Z1760,Z1760⟩,⟨(R Z2485 u80 80),Z6138,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z7198 u80 80),(R u1 Z195 1)⟩,⟨Z1200,Z4556,Z1200,Z1200⟩,⟨Z1941,(R Z5343 u84 84),Z1941,Z1941⟩,⟨(R u113 Z2617 113),(R Z6330 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,Z3848,(R Z7391 u64 64),Z478⟩,⟨Z1408,(R Z4940 u84 84),Z1408,Z1408⟩,⟨Z2146,Z5537,Z2146,Z2146⟩,⟨(R u113 Z2934 113),Z6524,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u108 Z606 108),Z4152,(R Z7500 u64 64),(R u108 Z606 108)⟩,⟨(R u29 Z1505 29),Z5100,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),Z5868,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6708 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R Z6941 u80 80),(R u1 Z45 1)⟩,⟨Z1009,Z4332,Z7772,Z1009⟩,⟨Z1819,(R (R Z5247 u15 15) u79 79),Z1819,Z1819⟩,⟨(R u113 Z2514 113),Z6196,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3683,Z7243,(R u72 Z275 72)⟩,⟨Z1310,Z4603,Z1310,Z1310⟩,⟨Z1962,(R Z5381 u84 84),Z1962,Z1962⟩,⟨Z2742,Z6362,Z2742,Z2742⟩⟩,⟨⟨Z502,Z3880,(R Z7417 u80 80),Z502⟩,⟨(R Z1435 u60 60),Z4972,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u108 Z2178 108),Z5596,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2997,(R Z6566 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z692,(R (R Z4194 u15 15) u79 79),Z7540,Z692⟩,⟨Z1552,Z5132,Z1552,Z1552⟩,⟨Z2329,Z5978,Z2329,Z2329⟩,⟨(R Z3232 u64 64),(R Z6764 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,(R Z7072 u80 80),(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),Z4426,(R Z7839 u64 64),(R Z1116 u24 24)⟩,⟨Z1850,(R (R Z5270 u15 15) u79 79),Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6238,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3735,(R Z7291 u64 64),(R u39 Z319 39)⟩,⟨Z1348,Z4676,Z1348,Z1348⟩,⟨(R u39 Z1990 39),Z5432,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2784 u120 120),Z6396,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z536,Z4072,(R Z7449 u80 80),Z536⟩,⟨(R u29 Z1469 29),Z5010,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2225 108),Z5646,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3035 124),Z6606,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z799 u8 8) u15 15),(R (R Z4214 u15 15) u79 79),Z7583,(R (R Z799 u8 8) u15 15)⟩,⟨Z1618,Z5173,Z1618,Z1618⟩,⟨(R u109 Z2361 109),Z6014,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3297 124),(R Z6789 u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,(R Z6838 u64 64),(R u1 Z12 1)⟩,⟨(R Z931 u84 84),(R (R Z4252 u15 15) u79 79),Z7701,(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5210 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2457 u44 44),Z6084,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R Z162 u8 8),Z3613,Z7174,(R Z162 u8 8)⟩,⟨Z1165,Z4516,Z1165,Z1165⟩,⟨(R Z1920 u103 103),(R Z5317 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6306 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,Z7354,(R u65 Z440 65)⟩,⟨Z1383,(R (R Z4924 u15 15) u79 79),Z1383,Z1383⟩,⟨(R (R Z2077 u103 103) u120 120),Z5508,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2843 56),Z6496,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z576,(R (R Z4124 u15 15) u79 79),(R Z7480 u80 80),Z576⟩,⟨(R u93 Z1493 93),(R (R Z5068 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5745,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 Z3093 124),Z6678,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,Z6875,(R u65 Z32 65)⟩,⟨(R Z985 u84 84),(R Z4290 u84 84),Z7739,(R Z985 u84 84)⟩,⟨Z1765,(R (R Z5230 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u49 Z2496 49),Z6150,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,Z7202,(R u65 Z221 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4566,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1946,(R Z5354 u84 84),Z1946,Z1946⟩,⟨(R Z2652 u60 60),(R Z6338 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z483,Z3856,(R Z7402 u80 80),Z483⟩,⟨Z1412,(R Z4950 u84 84),Z1412,Z1412⟩,⟨(R Z2157 u44 44),Z5557,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2953,Z6534,Z2953,Z2953⟩⟩,⟨⟨Z618,Z4164,Z7517,Z618⟩,⟨(R u29 Z1509 29),Z5109,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),Z5935,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3180 u64 64),Z6748,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z6951,(R u65 Z65 65)⟩,⟨(R u29 Z1056 29),Z4346,(R Z7790 u64 64),(R u29 Z1056 29)⟩,⟨Z1825,(R (R Z5252 u15 15) u79 79),Z1825,Z1825⟩,⟨(R u113 Z2518 113),Z6204,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z282,Z3707,Z7249,Z282⟩,⟨Z1322,Z4616,Z1322,Z1322⟩,⟨Z1971,(R Z5388 u84 84),Z1971,Z1971⟩,⟨(R u56 Z2749 56),Z6369,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z507,Z3884,(R Z7434 u80 80),Z507⟩,⟨Z1440,Z4979,Z1440,Z1440⟩,⟨Z2203,Z5601,Z2203,Z2203⟩,⟨Z3015,Z6577,Z3015,Z3015⟩⟩,⟨⟨Z696,(R (R Z4199 u15 15) u79 79),Z7544,Z696⟩,⟨(R u29 Z1557 29),Z5139,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2333 45),Z5989,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,Z6774,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,(R Z7078 u80 80),(R u1 Z102 1)⟩,⟨(R Z1121 u24 24),Z4434,(R Z7848 u64 64),(R Z1121 u24 24)⟩,⟨Z1854,(R (R Z5276 u15 15) u79 79),Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z6254,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3741,(R Z7303 u80 80),(R (R Z352 u79 79) u103 103)⟩,⟨Z1353,Z4692,Z1353,Z1353⟩,⟨(R u39 Z2001 39),Z5438,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6408,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z548,Z4083,(R Z7455 u80 80),Z548⟩,⟨(R u29 Z1473 29),Z5022,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2270 108),Z5658,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3043,Z6616,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4219 u15 15) u79 79),Z7588,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5186,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u109 Z2365 109),(R Z6026 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3306,Z6793,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R Z6847 u64 64),(R u65 Z20 65)⟩,⟨Z936,(R Z4258 u84 84),Z7708,Z936⟩,⟨Z1730,(R (R Z5215 u15 15) u79 79),Z1730,Z1730⟩,⟨(R (R Z2461 u44 44) u64 64),Z6106,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R Z166 u8 8),Z3617,(R Z7188 u80 80),(R Z166 u8 8)⟩,⟨(R Z1172 u24 24),Z4527,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1930,(R Z5328 u84 84),Z1930,Z1930⟩,⟨(R u113 Z2603 113),(R Z6312 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z465,Z3829,Z7364,Z465⟩,⟨Z1393,(R (R Z4928 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u109 Z2115 109),Z5519,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6502,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R Z588 u44 44),Z4138,(R (R Z7485 u64 64) u80 80),(R Z588 u44 44)⟩,⟨(R u93 Z1497 93),(R Z5078 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),Z5778,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6683,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,Z6887,(R u1 Z37 1)⟩,⟨Z992,(R Z4312 u84 84),Z7744,Z992⟩,⟨Z1789,(R (R Z5236 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u113 Z2506 113),(R Z6168 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3656,Z7211,Z247⟩,⟨(R u93 Z1281 93),Z4584,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1950,(R Z5361 u84 84),Z1950,Z1950⟩,⟨(R u113 Z2708 113),(R Z6343 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z491,Z3868,(R Z7407 u80 80),Z491⟩,⟨Z1416,Z4954,Z1416,Z1416⟩,⟨Z2161,Z5575,Z2161,Z2161⟩,⟨(R u124 Z2973 124),Z6540,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4182,Z7523,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),Z5116,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),Z5958,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,Z6754,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R Z7015 u64 64),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z4364,Z7808,(R u93 Z1077 93)⟩,⟨Z1834,(R (R Z5258 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u49 Z2523 49),Z6216,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3713,Z7259,(R u72 Z286 72)⟩,⟨Z1329,Z4652,Z1329,Z1329⟩,⟨Z1975,(R Z5406 u84 84),Z1975,Z1975⟩,⟨Z2769,Z6380,Z2769,Z2769⟩⟩,⟨⟨Z511,Z4052,(R Z7439 u80 80),Z511⟩,⟨(R u124 Z1446 124),Z4990,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2210 u44 44),Z5608,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3023 u60 60),Z6584,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4204 u15 15) u79 79),Z7554,(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),Z5146,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2337 45),Z5994,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3259,(R Z6779 u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,Z7085,(R u65 Z116 65)⟩,⟨Z1131,Z4444,Z1131,Z1131⟩,⟨(R u108 Z1859 108),(R (R Z5283 u15 15) u79 79),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2555 113),Z6272,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3760,Z7311,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1357,(R (R Z4904 u15 15) u79 79),Z1357,Z1357⟩,⟨(R u39 Z2032 39),Z5462,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6418,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z560 u79 79),Z4094,(R Z7459 u80 80),(R Z560 u79 79)⟩,⟨(R u29 Z1477 29),Z5041,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5711,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3080 124),(R Z6628 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4228 u15 15) u79 79),(R Z7611 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1641 88),(R (R (R Z5195 u15 15) u79 79) u84 84),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6040,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3318,Z6801,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,Z6857,(R u65 Z24 65)⟩,⟨Z959,(R Z4266 u84 84),Z7720,Z959⟩,⟨Z1750,(R (R Z5221 u15 15) u79 79),Z1750,Z1750⟩,⟨(R u108 Z2472 108),Z6115,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u72 Z178 72),Z3632,(R Z7193 u80 80),(R u72 Z178 72)⟩,⟨(R u88 Z1180 88),Z4546,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1936,(R Z5338 u84 84),Z1936,Z1936⟩,⟨(R u113 Z2613 113),(R Z6318 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z472,Z3842,Z7373,Z472⟩,⟨Z1400,(R (R Z4935 u15 15) u79 79),Z1400,Z1400⟩,⟨Z2133,Z5527,Z2133,Z2133⟩,⟨(R u49 Z2895 49),Z6514,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u108 Z595 108),Z4147,Z7492,(R u108 Z595 108)⟩,⟨(R u29 Z1501 29),(R Z5087 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z5809,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6696,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R Z6936 u80 80),(R u1 Z41 1)⟩,⟨Z999,Z4323,Z7761,Z999⟩,⟨(R Z1814 u103 103),(R (R Z5241 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2510 113),Z6180,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3675,Z7224,(R Z268 u8 8)⟩,⟨(R u93 Z1293 93),Z4596,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1956,(R Z5373 u84 84),Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z6350,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z497,Z3876,(R Z7412 u80 80),Z497⟩,⟨Z1424,Z4964,Z1424,Z1424⟩,⟨(R u108 Z2173 108),Z5587,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z2985 124),Z6552,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z682,(R (R (R Z4190 u15 15) u79 79) u84 84),Z7534,Z682⟩,⟨(R u93 Z1533 93),Z5125,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2324 109),(R Z5970 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3207,Z6759,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z7054,Z88⟩,⟨Z1095,Z4420,(R Z7814 u64 64),Z1095⟩,⟨(R u108 Z1846 108),(R (R Z5263 u15 15) u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2527 49),(R Z6230 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z291,Z3719,Z7268,Z291⟩,⟨Z1341,Z4668,Z1341,Z1341⟩,⟨(R u39 Z1983 39),Z5419,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2780,Z6386,Z2780,Z2780⟩⟩,⟨⟨Z522,(R Z4058 u84 84),(R Z7444 u80 80),Z522⟩,⟨(R u124 Z1455 124),Z5003,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2218 108),Z5620,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z3030 124),Z6596,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z790,(R (R Z4209 u15 15) u79 79),(R Z7560 u64 64),Z790⟩,⟨(R u93 Z1592 93),Z5158,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2357 109),Z6006,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3291 124),(R Z6784 u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,Z7091,(R u65 Z126 65)⟩,⟨(R u88 Z1135 88),Z4451,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1863,(R (R Z5296 u15 15) u79 79),Z1863,Z1863⟩,⟨Z2574,Z6288,Z2574,Z2574⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3764,Z7344,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1362,Z4910,Z1362,Z1362⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5468,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2831,Z6430,Z2831,Z2831⟩⟩,⟨⟨(R Z564 u79 79),Z4113,(R Z7464 u80 80),(R Z564 u79 79)⟩,⟨(R u93 Z1485 93),(R (R Z5059 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2279 108),Z5720,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6660,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z905,(R (R Z4234 u15 15) u79 79),Z7623,Z905⟩,⟨(R Z1655 u80 80),(R (R (R Z5199 u15 15) u79 79) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6060,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3326,Z6812,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,Z6833,(R u1 Z5 1)⟩,⟨Z927,(R (R Z4248 u15 15) u79 79),Z7688,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5207 u15 15) u79 79) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,Z6078,Z2435,Z2435⟩⟩,⟨⟨Z139,Z3591,Z7165,Z139⟩,⟨Z1146,Z4506,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5305 u15 15) u79 79),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2579 49),(R Z6296 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3793,Z7351,(R u1 Z415 1)⟩,⟨Z1380,(R (R (R Z4921 u15 15) u79 79) u84 84),Z1380,Z1380⟩,⟨(R u72 Z2069 72),Z5497,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6446 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z570,Z4120,(R Z7477 u80 80),Z570⟩,⟨(R u93 Z1490 93),(R (R Z5064 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5737,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3089 124),(R Z6672 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,Z6870,(R u65 Z29 65)⟩,⟨Z982,(R Z4280 u84 84),Z7733,Z982⟩,⟨Z1761,(R (R Z5226 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u49 Z2492 49),Z6140,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R Z7199 u80 80),(R u1 Z200 1)⟩,⟨(R u88 Z1229 88),Z4562,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1942,(R Z5345 u84 84),Z1942,Z1942⟩,⟨Z2626,(R Z6332 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z480,Z3850,(R Z7398 u80 80),Z480⟩,⟨Z1409,(R Z4942 u84 84),Z1409,Z1409⟩,⟨Z2154,Z5550,Z2154,Z2154⟩,⟨Z2942,Z6528,Z2942,Z2942⟩⟩,⟨⟨(R u108 Z607 108),Z4155,Z7513,(R u108 Z607 108)⟩,⟨(R u29 Z1506 29),Z5102,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z5890,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6712 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R Z6942 u80 80),(R u65 Z62 65)⟩,⟨Z1042,Z4334,Z7783,Z1042⟩,⟨Z1821,(R (R Z5248 u15 15) u79 79),Z1821,Z1821⟩,⟨(R u113 Z2515 113),Z6198,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3684,Z7244,(R u72 Z276 72)⟩,⟨Z1316,Z4604,Z1316,Z1316⟩,⟨Z1963,(R Z5383 u84 84),Z1963,Z1963⟩,⟨Z2743,Z6364,Z2743,Z2743⟩⟩,⟨⟨Z503,Z3881,(R Z7419 u80 80),Z503⟩,⟨(R Z1437 u60 60),Z4973,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2182,Z5597,Z2182,Z2182⟩,⟨Z2999,(R Z6568 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z693,(R (R Z4195 u15 15) u79 79),Z7541,Z693⟩,⟨Z1553,Z5133,Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z5980,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3233 u64 64),Z6768,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,(R Z7073 u80 80),(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),Z4427,Z7844,(R Z1117 u24 24)⟩,⟨Z1851,(R (R Z5271 u15 15) u79 79),Z1851,Z1851⟩,⟨(R u49 Z2532 49),Z6242,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3737,(R Z7296 u80 80),(R (R Z321 u8 8) u15 15)⟩,⟨Z1349,Z4686,Z1349,Z1349⟩,⟨(R u39 Z1995 39),Z5434,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2785,(R Z6398 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z537 u15 15),Z4075,(R Z7451 u80 80),(R Z537 u15 15)⟩,⟨(R u29 Z1470 29),Z5011,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,Z5654,Z2235,Z2235⟩,⟨Z3037,Z6608,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4215 u15 15) u79 79),Z7584,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1627 u24 24),Z5176,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2362 109),Z6016,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3300,(R Z6790 u80 80),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3355,Z6840,(R u1 Z14 1)⟩,⟨(R Z932 u84 84),(R Z4253 u84 84),(R Z7704 u64 64),(R Z932 u84 84)⟩,⟨Z1712,(R (R Z5211 u15 15) u79 79),Z1712,Z1712⟩,⟨(R (R Z2458 u44 44) u64 64),Z6088,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R Z163 u8 8),Z3614,Z7177,(R Z163 u8 8)⟩,⟨Z1167,Z4519,Z1167,Z1167⟩,⟨Z1924,(R Z5318 u84 84),Z1924,Z1924⟩,⟨(R u49 Z2590 49),(R Z6308 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3823,Z7356,(R u65 Z441 65)⟩,⟨Z1388,(R (R Z4925 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2083,Z5511,Z2083,Z2083⟩,⟨(R u56 Z2846 56),Z6497,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z577,Z4130,(R Z7481 u80 80),Z577⟩,⟨(R u93 Z1494 93),(R (R Z5071 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 Z2290 108),Z5752,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6680,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z6876,(R u65 Z34 65)⟩,⟨(R Z986 u84 84),(R Z4292 u84 84),(R Z7740 u64 64),(R Z986 u84 84)⟩,⟨(R u39 Z1770 39),(R (R Z5233 u15 15) u79 79),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2497 49),Z6152,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,Z7204,(R u65 Z226 65)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z4567,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1947,(R Z5356 u84 84),Z1947,Z1947⟩,⟨(R u124 Z2662 124),(R Z6340 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z485,Z3857,(R Z7403 u80 80),Z485⟩,⟨Z1413,(R Z4951 u84 84),Z1413,Z1413⟩,⟨(R Z2158 u44 44),Z5567,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2965,Z6536,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4167,Z7518,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z5110,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),Z5942,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3181 u64 64),(R Z6749 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,Z6987,(R u65 Z66 65)⟩,⟨Z1065,Z4350,Z7803,Z1065⟩,⟨Z1828,(R (R Z5253 u15 15) u79 79),Z1828,Z1828⟩,⟨(R u113 Z2519 113),Z6210,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z3708,Z7251,Z283⟩,⟨Z1323,Z4620,Z1323,Z1323⟩,⟨Z1972,(R Z5389 u84 84),Z1972,Z1972⟩,⟨(R u56 Z2750 56),Z6370,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z508,Z3885,(R Z7435 u80 80),Z508⟩,⟨Z1442,Z4980,Z1442,Z1442⟩,⟨Z2204,Z5602,Z2204,Z2204⟩,⟨Z3018,Z6578,Z3018,Z3018⟩⟩,⟨⟨Z714,(R (R Z4200 u15 15) u79 79),(R Z7545 u64 64),Z714⟩,⟨(R u29 Z1564 29),Z5141,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z5990,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3246,Z6775,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R Z7080 u80 80),(R u1 Z103 1)⟩,⟨(R u88 Z1122 88),Z4435,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1855 108),(R (R Z5278 u15 15) u79 79),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2552 113),Z6258,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3756,(R Z7305 u80 80),(R u72 Z380 72)⟩,⟨Z1354,Z4702,Z1354,Z1354⟩,⟨(R u39 Z2002 39),Z5441,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 Z2794 56),Z6412,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z554,Z4086,(R Z7456 u80 80),Z554⟩,⟨(R u29 Z1474 29),Z5023,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5666,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3044,Z6620,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4220 u15 15) u79 79),Z7593,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5192,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨Z2381,(R Z6028 u64 64),Z2381,Z2381⟩,⟨(R u124 Z3309 124),Z6795,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,Z6848,(R u65 Z21 65)⟩,⟨Z941,(R Z4260 u84 84),(R Z7711 u64 64),Z941⟩,⟨Z1735,(R (R Z5216 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u108 Z2466 108),(R Z6112 u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z167 u8 8),Z3618,(R Z7189 u80 80),(R Z167 u8 8)⟩,⟨(R Z1173 u24 24),Z4528,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1931,(R Z5330 u84 84),Z1931,Z1931⟩,⟨(R u113 Z2604 113),(R Z6313 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z466,Z3830,Z7365,Z466⟩,⟨Z1394,(R (R Z4930 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u109 Z2116 109),Z5520,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6504,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z591 u44 44),Z4140,(R Z7486 u80 80),(R Z591 u44 44)⟩,⟨(R u93 Z1498 93),(R Z5079 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2300 45),Z5781,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6684,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R Z6932 u80 80),(R u1 Z38 1)⟩,⟨Z993,Z4318,(R Z7747 u64 64),Z993⟩,⟨Z1811,(R (R Z5237 u15 15) u79 79),Z1811,Z1811⟩,⟨(R u113 Z2507 113),(R Z6173 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z255,Z3671,Z7212,Z255⟩,⟨(R u93 Z1286 93),Z4587,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1951,(R Z5362 u84 84),Z1951,Z1951⟩,⟨(R u113 Z2713 113),(R Z6344 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z492,Z3873,(R Z7408 u80 80),Z492⟩,⟨Z1418,Z4955,Z1418,Z1418⟩,⟨(R Z2162 u44 44),Z5576,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z2976 124),Z6546,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4183,Z7527,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5117,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2321 109),Z5960,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3201,Z6755,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,Z7027,(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z4368,Z7809,(R u93 Z1082 93)⟩,⟨Z1837,(R (R Z5259 u15 15) u79 79),Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6220,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3715,Z7260,(R u72 Z287 72)⟩,⟨Z1330,Z4655,Z1330,Z1330⟩,⟨Z1976,(R Z5410 u84 84),Z1976,Z1976⟩,⟨Z2777,Z6382,Z2777,Z2777⟩⟩,⟨⟨Z512,(R (R Z4054 u15 15) u79 79),(R Z7440 u80 80),Z512⟩,⟨(R u124 Z1449 124),Z4996,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2211 u44 44),Z5610,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3026 124),Z6586,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4206 u15 15) u79 79),(R Z7556 u64 64),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),Z5147,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2338 45),Z5996,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3260,(R Z6780 u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,Z7086,(R u65 Z117 65)⟩,⟨(R u88 Z1132 88),Z4446,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1860,(R (R Z5284 u15 15) u79 79),Z1860,Z1860⟩,⟨(R u113 Z2556 113),Z6274,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3761,Z7312,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1358,Z4906,Z1358,Z1358⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5463,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u39 Z2801 39),Z6420,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z561 u79 79),Z4096,(R (R Z7460 u64 64) u80 80),(R Z561 u79 79)⟩,⟨(R u29 Z1481 29),Z5046,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5712,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6654,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z883,(R (R Z4230 u15 15) u79 79),Z7618,Z883⟩,⟨(R u88 Z1643 88),(R (R (R Z5196 u15 15) u79 79) u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2385 45),(R Z6042 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,Z6802,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,Z6858,(R u65 Z25 65)⟩,⟨Z960,(R Z4268 u84 84),(R Z7722 u64 64),Z960⟩,⟨Z1755,(R (R Z5222 u15 15) u79 79),Z1755,Z1755⟩,⟨(R u108 Z2473 108),Z6126,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u72 Z180 72),Z3633,(R Z7194 u80 80),(R u72 Z180 72)⟩,⟨(R u88 Z1181 88),Z4547,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1937,(R Z5339 u84 84),Z1937,Z1937⟩,⟨(R u113 Z2614 113),(R Z6320 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z475,Z3843,Z7383,Z475⟩,⟨Z1403,(R (R Z4936 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2136,Z5530,Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z6516,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u108 Z600 108),Z4148,Z7493,(R u108 Z600 108)⟩,⟨(R u29 Z1502 29),Z5090,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2305 45),Z5810,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6700 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3471,(R Z6937 u80 80),(R u1 Z42 1)⟩,⟨Z1003,Z4324,(R Z7762 u64 64),Z1003⟩,⟨Z1815,(R (R Z5242 u15 15) u79 79),Z1815,Z1815⟩,⟨(R u113 Z2511 113),Z6184,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3677,Z7238,(R Z269 u8 8)⟩,⟨Z1304,Z4598,Z1304,Z1304⟩,⟨Z1957,(R Z5375 u84 84),Z1957,Z1957⟩,⟨Z2731,Z6352,Z2731,Z2731⟩⟩,⟨⟨Z498,Z3877,(R Z7413 u80 80),Z498⟩,⟨Z1425,Z4968,Z1425,Z1425⟩,⟨(R u108 Z2175 108),Z5589,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z2987 124),Z6556,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z685,(R (R (R Z4191 u15 15) u79 79) u84 84),Z7535,Z685⟩,⟨(R u93 Z1534 93),Z5126,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),(R Z5972 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,Z6760,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,Z7057,(R u1 Z89 1)⟩,⟨Z1101,Z4422,Z7833,Z1101⟩,⟨Z1847,(R (R Z5266 u15 15) u79 79),Z1847,Z1847⟩,⟨(R u49 Z2528 49),(R Z6232 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,Z3721,Z7279,Z293⟩,⟨Z1342,Z4670,Z1342,Z1342⟩,⟨(R u39 Z1984 39),Z5426,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2781 u120 120),Z6387,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z528,Z4062,(R Z7445 u80 80),Z528⟩,⟨(R u124 Z1458 124),Z5005,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2220 108),Z5632,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3031 124),(R Z6597 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z793,(R (R Z4210 u15 15) u79 79),(R Z7563 u64 64),Z793⟩,⟨(R u93 Z1594 93),Z5159,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2358 109),Z6008,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3293,(R Z6785 u80 80),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,Z7092,(R u65 Z127 65)⟩,⟨(R u88 Z1136 88),Z4462,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u108 Z1864 108),(R (R Z5297 u15 15) u79 79),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2575,(R Z6289 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3765,Z7345,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1368,Z4911,Z1368,Z1368⟩,⟨Z2041,Z5474,Z2041,Z2041⟩,⟨(R (R Z2834 u103 103) u120 120),Z6432,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z565,Z4114,(R Z7466 u80 80),Z565⟩,⟨(R u93 Z1486 93),(R (R Z5060 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5723,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3085 124),Z6662,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z906,(R (R Z4235 u15 15) u79 79),Z7624,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5201 u15 15) u79 79) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),Z6062,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3331,Z6813,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3351,Z6834,(R u1 Z8 1)⟩,⟨Z929,(R (R Z4250 u15 15) u79 79),Z7692,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5208 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2444,Z6080,Z2444,Z2444⟩⟩,⟨⟨Z141,Z3594,(R Z7166 u64 64),Z141⟩,⟨Z1148,Z4507,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R Z5306 u15 15) u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),(R Z6298 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3794,(R Z7352 u64 64),(R u1 Z420 1)⟩,⟨Z1381,(R (R Z4922 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u72 Z2071 72),Z5501,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2839 u103 103),(R Z6448 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z571,(R (R Z4122 u15 15) u79 79),(R (R Z7478 u64 64) u80 80),Z571⟩,⟨(R u93 Z1491 93),(R (R Z5066 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2286 108),Z5741,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6674,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3428,(R Z6873 u64 64),(R u65 Z30 65)⟩,⟨(R Z983 u84 84),(R Z4286 u84 84),Z7735,(R Z983 u84 84)⟩,⟨Z1762,(R (R Z5228 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u49 Z2493 49),Z6146,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,(R Z7200 u80 80),(R u1 Z201 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4563,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1943,(R Z5347 u84 84),Z1943,Z1943⟩,⟨Z2628,(R Z6334 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z481,Z3854,(R Z7400 u80 80),Z481⟩,⟨Z1410,(R Z4943 u84 84),Z1410,Z1410⟩,⟨Z2155,Z5553,Z2155,Z2155⟩,⟨Z2946,(R Z6532 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u108 Z611 108),Z4156,Z7514,(R u108 Z611 108)⟩,⟨(R u29 Z1507 29),Z5106,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z5902,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z6716 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R Z6944 u80 80),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),Z4336,(R Z7786 u64 64),(R u29 Z1044 29)⟩,⟨Z1822,(R (R Z5249 u15 15) u79 79),Z1822,Z1822⟩,⟨(R u113 Z2516 113),Z6200,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3686,(R Z7247 u64 64),(R u72 Z277 72)⟩,⟨Z1317,Z4614,Z1317,Z1317⟩,⟨Z1966,(R Z5384 u84 84),Z1966,Z1966⟩,⟨(R u56 Z2745 56),Z6366,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z504,Z3882,(R Z7421 u80 80),Z504⟩,⟨(R Z1438 u60 60),Z4974,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2187,Z5598,Z2187,Z2187⟩,⟨Z3011,Z6569,Z3011,Z3011⟩⟩,⟨⟨Z694,(R (R Z4196 u15 15) u79 79),Z7542,Z694⟩,⟨(R u29 Z1554 29),Z5137,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z5986,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),Z6770,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,(R Z7074 u80 80),(R u1 Z100 1)⟩,⟨(R Z1118 u24 24),Z4430,(R Z7845 u64 64),(R Z1118 u24 24)⟩,⟨(R u108 Z1852 108),(R (R Z5272 u15 15) u79 79),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2549 113),Z6244,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3738,(R Z7298 u80 80),(R u72 Z329 72)⟩,⟨Z1350,Z4687,Z1350,Z1350⟩,⟨(R u39 Z1996 39),Z5436,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2786 u120 120),(R Z6400 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z541,Z4080,(R (R Z7452 u64 64) u80 80),Z541⟩,⟨(R u29 Z1471 29),Z5014,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2241,Z5656,Z2241,Z2241⟩,⟨Z3038,Z6610,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4216 u15 15) u79 79),Z7585,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5181,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2363 109),Z6020,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3302 124),(R Z6791 u80 80),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z6842,(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R Z4254 u84 84),Z7706,(R Z933 u84 84)⟩,⟨Z1723,(R (R Z5212 u15 15) u79 79),Z1723,Z1723⟩,⟨(R Z2459 u64 64),Z6092,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨(R Z164 u8 8),Z3615,Z7180,(R Z164 u8 8)⟩,⟨(R Z1170 u24 24),Z4520,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1925,(R Z5322 u84 84),Z1925,Z1925⟩,⟨(R u49 Z2591 49),(R Z6309 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z3826,Z7358,Z455⟩,⟨Z1390,(R (R Z4926 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u45 Z2084 45),Z5515,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2852 56),Z6498,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z579,Z4132,(R (R Z7482 u64 64) u80 80),Z579⟩,⟨(R u93 Z1495 93),(R (R Z5072 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),Z5756,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6681,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3437,(R Z6877 u64 64),Z35⟩,⟨Z988,(R Z4306 u84 84),Z7742,Z988⟩,⟨(R u39 Z1782 39),(R (R Z5234 u15 15) u79 79),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2502 49),Z6154,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z7206,(R u65 Z227 65)⟩,⟨Z1254,Z4582,Z1254,Z1254⟩,⟨Z1948,(R Z5357 u84 84),Z1948,Z1948⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6341 u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z486,Z3861,(R Z7405 u80 80),Z486⟩,⟨Z1414,Z4952,Z1414,Z1414⟩,⟨(R Z2159 u44 44),Z5570,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2968 u60 60),Z6537,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4168,(R Z7521 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1527 93),Z5113,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z5946,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),Z6750,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,Z6988,(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z4352,Z7804,(R u93 Z1070 93)⟩,⟨Z1830,(R (R Z5256 u15 15) u79 79),Z1830,Z1830⟩,⟨(R u113 Z2521 113),Z6212,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3710,Z7253,(R u72 Z284 72)⟩,⟨Z1327,Z4650,Z1327,Z1327⟩,⟨Z1973,(R Z5398 u84 84),Z1973,Z1973⟩,⟨Z2754,Z6371,Z2754,Z2754⟩⟩,⟨⟨Z509,Z3886,(R Z7436 u80 80),Z509⟩,⟨(R u124 Z1443 124),Z4981,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2207,Z5603,Z2207,Z2207⟩,⟨(R Z3020 u60 60),Z6580,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4202 u15 15) u79 79),Z7552,(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),Z5142,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2335 45),Z5992,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3255,Z6777,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,Z7082,(R u1 Z104 1)⟩,⟨(R u88 Z1124 88),Z4436,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1856,(R (R Z5279 u15 15) u79 79),Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6264,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3758,(R (R Z7306 u64 64) u80 80),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1355,Z4703,Z1355,Z1355⟩,⟨Z2030,Z5449,Z2030,Z2030⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6414,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z558,Z4087,(R Z7457 u80 80),Z558⟩,⟨(R u29 Z1475 29),Z5027,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2272 108),Z5673,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3051,Z6624,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4226 u15 15) u79 79),Z7606,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R (R Z5193 u15 15) u79 79) u84 84),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨Z2382,Z6032,Z2382,Z2382⟩,⟨(R Z3314 u120 120),Z6798,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z6852,(R u65 Z22 65)⟩,⟨Z954,(R Z4261 u84 84),Z7718,Z954⟩,⟨Z1736,(R (R Z5217 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u108 Z2467 108),Z6113,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u72 Z172 72),Z3619,(R Z7191 u80 80),(R u72 Z172 72)⟩,⟨(R u88 Z1175 88),Z4530,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1934,(R Z5331 u84 84),Z1934,Z1934⟩,⟨(R u113 Z2605 113),(R Z6314 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z469,Z3831,Z7366,Z469⟩,⟨Z1395,(R (R Z4931 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z5523,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6510,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z593,Z4143,(R (R Z7488 u64 64) u80 80),Z593⟩,⟨(R u93 Z1499 93),(R Z5081 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2301 45),Z5797,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3100 124),(R Z6688 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R Z6933 u80 80),(R u1 Z39 1)⟩,⟨Z997,Z4319,Z7755,Z997⟩,⟨(R Z1812 u103 103),(R (R Z5238 u15 15) u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2508 113),(R Z6174 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3672,(R Z7214 u64 64),Z256⟩,⟨(R u93 Z1287 93),Z4594,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1953,(R Z5363 u84 84),Z1953,Z1953⟩,⟨(R u113 Z2714 113),(R (R Z6346 u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,Z3874,(R Z7409 u80 80),Z495⟩,⟨Z1419,Z4957,Z1419,Z1419⟩,⟨(R u108 Z2164 108),Z5580,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z2983 124),Z6548,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4184,Z7531,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5120,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),Z5964,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,Z6756,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,Z7029,(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z4380,Z7810,(R u93 Z1083 93)⟩,⟨(R Z1844 u44 44),(R (R Z5261 u15 15) u79 79),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2525 49),Z6224,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3716,Z7261,(R u72 Z288 72)⟩,⟨Z1333,Z4656,Z1333,Z1333⟩,⟨(R u39 Z1978 39),(R Z5411 u84 84),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2778,Z6384,Z2778,Z2778⟩⟩,⟨⟨Z516,(R (R Z4055 u15 15) u79 79),(R Z7442 u80 80),Z516⟩,⟨Z1451,Z4997,Z1451,Z1451⟩,⟨(R Z2212 u44 44),Z5616,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3028 124),Z6588,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z722,(R (R Z4207 u15 15) u79 79),Z7558,Z722⟩,⟨(R u93 Z1583 93),Z5150,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2339 45),Z5998,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3261,(R Z6782 u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z7087,(R u65 Z118 65)⟩,⟨(R u88 Z1133 88),Z4448,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1861 108),(R (R Z5292 u15 15) u79 79),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2557 113),Z6278,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3762,Z7321,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1359,Z4907,Z1359,Z1359⟩,⟨(R u39 Z2035 39),Z5464,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2807 39),Z6426,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z562,Z4098,(R Z7462 u80 80),Z562⟩,⟨(R u29 Z1483 29),(R (R (R Z5057 u15 15) u79 79) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 Z2277 108),Z5718,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u124 Z3082 124),Z6656,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z894,(R (R Z4231 u15 15) u79 79),Z7620,Z894⟩,⟨(R u88 Z1647 88),(R (R (R Z5197 u15 15) u79 79) u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6046,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3320,(R Z6805 u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,Z6859,(R u65 Z26 65)⟩,⟨Z962,(R Z4275 u84 84),Z7725,Z962⟩,⟨Z1757,(R (R Z5223 u15 15) u79 79),Z1757,Z1757⟩,⟨Z2475,Z6132,Z2475,Z2475⟩⟩,⟨⟨(R u72 Z185 72),Z3635,(R Z7196 u80 80),(R u72 Z185 72)⟩,⟨(R u88 Z1184 88),Z4548,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1939,(R Z5340 u84 84),Z1939,Z1939⟩,⟨(R u113 Z2615 113),(R Z6326 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z476,Z3845,Z7384,Z476⟩,⟨Z1406,(R Z4937 u84 84),Z1406,Z1406⟩,⟨Z2144,Z5531,Z2144,Z2144⟩,⟨(R u113 Z2928 113),Z6518,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u108 Z601 108),Z4150,Z7495,(R u108 Z601 108)⟩,⟨(R u29 Z1503 29),Z5096,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),Z5842,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6704,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3472,(R Z6938 u80 80),(R u1 Z43 1)⟩,⟨Z1004,Z4326,Z7770,Z1004⟩,⟨(R Z1817 u103 103),(R (R Z5245 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2512 113),Z6192,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3679,Z7240,(R Z270 u8 8)⟩,⟨Z1307,Z4599,Z1307,Z1307⟩,⟨Z1960,(R Z5377 u84 84),Z1960,Z1960⟩,⟨Z2734,Z6358,Z2734,Z2734⟩⟩,⟨⟨Z499,Z3878,(R Z7414 u80 80),Z499⟩,⟨Z1427,Z4969,Z1427,Z1427⟩,⟨(R u108 Z2176 108),Z5591,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z2988 124),Z6560,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z686,(R (R (R Z4192 u15 15) u79 79) u84 84),Z7536,Z686⟩,⟨(R u93 Z1535 93),Z5127,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),Z5974,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,Z6761,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3534,(R Z7068 u80 80),(R u1 Z90 1)⟩,⟨Z1112,Z4423,Z7835,Z1112⟩,⟨Z1848,(R (R Z5267 u15 15) u79 79),Z1848,Z1848⟩,⟨(R u49 Z2529 49),(R Z6234 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z298,Z3722,Z7285,Z298⟩,⟨Z1344,Z4671,Z1344,Z1344⟩,⟨(R u39 Z1986 39),Z5429,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R Z2782 u120 120),Z6388,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z533 u15 15),Z4064,(R Z7447 u80 80),(R Z533 u15 15)⟩,⟨(R Z1460 u84 84),Z5006,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u108 Z2223 108),Z5642,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3032 124),(R Z6598 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z796,(R (R Z4211 u15 15) u79 79),Z7580,Z796⟩,⟨Z1606,Z5160,Z1606,Z1606⟩,⟨(R u109 Z2359 109),Z6010,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3294,(R Z6787 u80 80),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,Z7093,(R u65 Z128 65)⟩,⟨(R u88 Z1137 88),Z4466,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1867,(R (R Z5298 u15 15) u79 79),Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R Z6291 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3767,Z7347,(R (R u72 Z401 72) u80 80)⟩,⟨Z1369,Z4912,Z1369,Z1369⟩,⟨(R u56 Z2042 56),Z5475,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2835 u120 120),Z6436,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z566,Z4116,(R (R Z7467 u64 64) u80 80),Z566⟩,⟨(R u93 Z1487 93),(R (R Z5061 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5732,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6664,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z907,(R (R Z4236 u15 15) u79 79),Z7625,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5202 u15 15) u79 79) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2411 109),Z6068,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3333,Z6814,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z6835,(R u1 Z11 1)⟩,⟨(R Z930 u84 84),(R (R Z4251 u15 15) u79 79),Z7693,(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5209 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6082,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z161,Z3596,(R Z7173 u80 80),Z161⟩,⟨Z1160,Z4510,Z1160,Z1160⟩,⟨(R u109 Z1906 109),(R (R Z5312 u15 15) u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),(R Z6300 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,Z7353,(R u65 Z434 65)⟩,⟨Z1382,(R (R Z4923 u15 15) u79 79),Z1382,Z1382⟩,⟨(R u72 Z2074 72),Z5502,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u56 Z2841 56),Z6494,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z573,(R (R Z4123 u15 15) u79 79),(R Z7479 u80 80),Z573⟩,⟨(R u93 Z1492 93),(R (R Z5067 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5742,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6676,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3430,Z6874,(R u65 Z31 65)⟩,⟨(R Z984 u84 84),(R Z4288 u84 84),Z7737,(R Z984 u84 84)⟩,⟨Z1763,(R (R Z5229 u15 15) u79 79),Z1763,Z1763⟩,⟨(R u49 Z2494 49),Z6148,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3644,(R (R Z7201 u64 64) u80 80),(R u1 Z206 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4564,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1945,(R Z5353 u84 84),Z1945,Z1945⟩,⟨(R u56 Z2647 56),(R Z6336 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z482,Z3855,(R Z7401 u80 80),Z482⟩,⟨Z1411,(R Z4947 u84 84),Z1411,Z1411⟩,⟨Z2156,Z5554,Z2156,Z2156⟩,⟨Z2952,Z6533,Z2952,Z2952⟩⟩,⟨⟨(R Z612 u80 80),Z4162,Z7516,(R Z612 u80 80)⟩,⟨(R u29 Z1508 29),Z5108,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z5922,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3179 u64 64),Z6727,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z6950,(R u65 Z64 65)⟩,⟨(R u29 Z1051 29),Z4342,Z7789,(R u29 Z1051 29)⟩,⟨Z1824,(R (R Z5251 u15 15) u79 79),Z1824,Z1824⟩,⟨(R u113 Z2517 113),Z6202,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z281,Z3688,Z7248,Z281⟩,⟨Z1321,Z4615,Z1321,Z1321⟩,⟨Z1969,(R Z5385 u84 84),Z1969,Z1969⟩,⟨(R u56 Z2748 56),Z6368,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z506,Z3883,(R (R Z7422 u64 64) u80 80),Z506⟩,⟨(R Z1439 u60 60),Z4978,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2189,Z5599,Z2189,Z2189⟩,⟨Z3012,Z6572,Z3012,Z3012⟩⟩,⟨⟨Z695,(R (R Z4198 u15 15) u79 79),Z7543,Z695⟩,⟨(R u29 Z1555 29),Z5138,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z5988,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),Z6771,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3543,(R Z7076 u80 80),(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),Z4432,Z7846,(R Z1119 u24 24)⟩,⟨(R u108 Z1853 108),(R (R Z5275 u15 15) u79 79),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2550 113),Z6252,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3739,(R Z7301 u80 80),(R u72 Z332 72)⟩,⟨Z1351,Z4688,Z1351,Z1351⟩,⟨(R u39 Z1998 39),Z5437,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2787,Z6406,Z2787,Z2787⟩⟩,⟨⟨Z546,Z4082,(R Z7453 u80 80),Z546⟩,⟨(R u29 Z1472 29),Z5020,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2269 108),Z5657,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3042,Z6612,Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4218 u15 15) u79 79),(R Z7587 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1629 u64 64),Z5182,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u109 Z2364 109),Z6024,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3303 124),(R (R Z6792 u64 64) u80 80),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z6844,(R u65 Z19 65)⟩,⟨Z934,(R Z4256 u84 84),Z7707,Z934⟩,⟨Z1729,(R (R Z5213 u15 15) u79 79),Z1729,Z1729⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6100 u64 64),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z165,Z3616,(R Z7187 u64 64),Z165⟩,⟨(R Z1171 u24 24),Z4526,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1928,(R Z5325 u84 84),Z1928,Z1928⟩,⟨(R u113 Z2602 113),(R Z6310 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3827,Z7362,Z459⟩,⟨Z1391,(R (R Z4927 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u109 Z2110 109),Z5516,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6500,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z582,Z4136,(R Z7484 u80 80),Z582⟩,⟨(R u93 Z1496 93),(R Z5075 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),Z5759,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3096 124),Z6682,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R Z6880 u64 64),(R u1 Z36 1)⟩,⟨Z991,(R Z4308 u84 84),Z7743,Z991⟩,⟨(R u39 Z1783 39),(R (R Z5235 u15 15) u79 79),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2505 49),Z6156,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3653,Z7207,Z244⟩,⟨(R u29 Z1255 29),Z4583,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1949,(R Z5358 u84 84),Z1949,Z1949⟩,⟨(R u49 Z2682 49),(R Z6342 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z488,Z3866,(R Z7406 u80 80),Z488⟩,⟨Z1415,Z4953,Z1415,Z1415⟩,⟨(R Z2160 u44 44),Z5571,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2970 u60 60),Z6538,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4170,Z7522,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1528 93),Z5114,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z5956,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,Z6753,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,Z7010,(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z4362,(R Z7807 u64 64),(R u93 Z1076 93)⟩,⟨Z1831,(R (R Z5257 u15 15) u79 79),Z1831,Z1831⟩,⟨Z2522,Z6214,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z285 72),Z3712,Z7257,(R u72 Z285 72)⟩,⟨Z1328,Z4651,Z1328,Z1328⟩,⟨Z1974,(R Z5401 u84 84),Z1974,Z1974⟩,⟨Z2768,Z6378,Z2768,Z2768⟩⟩,⟨⟨Z510,Z4050,(R Z7438 u80 80),Z510⟩,⟨Z1445,Z4982,Z1445,Z1445⟩,⟨Z2209,Z5606,Z2209,Z2209⟩,⟨(R Z3021 u60 60),Z6582,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4203 u15 15) u79 79),Z7553,(R Z719 u80 80)⟩,⟨(R u29 Z1568 29),Z5143,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2336 45),Z5993,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3258,(R Z6778 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3568,Z7084,(R u65 Z115 65)⟩,⟨(R u88 Z1125 88),Z4442,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1858 108),(R (R Z5280 u15 15) u79 79),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2554 113),Z6270,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3759,Z7309,(R u72 Z383 72)⟩,⟨Z1356,Z4732,Z1356,Z1356⟩,⟨(R u39 Z2031 39),Z5459,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 Z2796 56),Z6416,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z559 u79 79),Z4088,(R Z7458 u80 80),(R Z559 u79 79)⟩,⟨(R u29 Z1476 29),Z5028,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2273 108),Z5710,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 Z3079 124),(R Z6625 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4227 u15 15) u79 79),Z7608,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1637 88),(R (R (R Z5194 u15 15) u79 79) u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2383 45),Z6036,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3317,Z6800,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R Z6855 u64 64),(R u65 Z23 65)⟩,⟨Z955,(R Z4262 u84 84),Z7719,Z955⟩,⟨Z1749,(R (R Z5220 u15 15) u79 79),Z1749,Z1749⟩,⟨Z2469,Z6114,Z2469,Z2469⟩⟩,⟨⟨(R u72 Z174 72),Z3620,(R Z7192 u80 80),(R u72 Z174 72)⟩,⟨(R u88 Z1179 88),Z4532,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1935,(R Z5335 u84 84),Z1935,Z1935⟩,⟨(R u113 Z2612 113),(R Z6316 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z471,Z3832,Z7371,Z471⟩,⟨Z1396,(R (R Z4932 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z5526,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6512,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z594,Z4146,Z7490,Z594⟩,⟨Z1500,(R Z5083 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2302 45),Z5800,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3105,Z6692,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R Z6935 u80 80),(R u1 Z40 1)⟩,⟨Z998,Z4320,(R Z7758 u64 64),Z998⟩,⟨(R Z1813 u103 103),(R (R Z5240 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2509 113),(R Z6176 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3674,Z7216,Z267⟩,⟨(R u93 Z1292 93),Z4595,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1954,(R Z5368 u84 84),Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z496,Z3875,(R (R Z7410 u64 64) u80 80),Z496⟩,⟨Z1421,Z4959,Z1421,Z1421⟩,⟨(R u108 Z2166 108),Z5586,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z2984 124),Z6550,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z671,Z4188,Z7533,Z671⟩,⟨(R u93 Z1532 93),Z5122,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),Z5968,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,Z6758,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z87,Z3530,Z7039,Z87⟩,⟨Z1091,Z4418,(R Z7811 u64 64),Z1091⟩,⟨Z1845,(R (R Z5262 u15 15) u79 79),Z1845,Z1845⟩,⟨(R u49 Z2526 49),Z6228,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3718,Z7266,(R u72 Z289 72)⟩,⟨Z1335,Z4666,Z1335,Z1335⟩,⟨(R u39 Z1982 39),(R Z5417 u84 84),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2779,Z6385,Z2779,Z2779⟩⟩,⟨⟨Z521,(R (R Z4056 u15 15) u79 79),(R (R Z7443 u64 64) u80 80),Z521⟩,⟨(R u124 Z1452 124),Z5002,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2217 108),Z5618,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3029 124),Z6592,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z789,(R (R Z4208 u15 15) u79 79),Z7559,Z789⟩,⟨(R u93 Z1590 93),Z5155,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2356 109),Z6000,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,(R Z6783 u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z7089,(R u65 Z125 65)⟩,⟨(R u88 Z1134 88),Z4450,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1862 108),(R (R Z5293 u15 15) u79 79),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2558 113),Z6280,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3763,Z7327,(R u72 Z392 72)⟩,⟨Z1360,Z4908,Z1360,Z1360⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5467,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2828,Z6428,Z2828,Z2828⟩⟩,⟨⟨(R Z563 u79 79),Z4104,(R Z7463 u80 80),(R Z563 u79 79)⟩,⟨(R u93 Z1484 93),(R (R Z5058 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5719,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z3083 124),Z6658,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z904,(R (R Z4232 u15 15) u79 79),(R Z7622 u64 64),Z904⟩,⟨(R u88 Z1650 88),(R (R (R Z5198 u15 15) u79 79) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2394 45),Z6052,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3325,Z6807,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3422,(R Z6862 u64 64),(R u65 Z27 65)⟩,⟨Z979,(R Z4276 u84 84),(R Z7726 u64 64),Z979⟩,⟨Z1759,(R (R Z5224 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u108 Z2478 108),Z6134,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z191 u84 84),Z3637,(R Z7197 u80 80),(R Z191 u84 84)⟩,⟨Z1193,Z4552,Z1193,Z1193⟩,⟨Z1940,(R Z5342 u84 84),Z1940,Z1940⟩,⟨(R u113 Z2616 113),(R Z6328 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z477,Z3847,Z7390,Z477⟩,⟨Z1407,(R Z4939 u84 84),Z1407,Z1407⟩,⟨Z2145,Z5535,Z2145,Z2145⟩,⟨(R u113 Z2933 113),Z6520,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,Z4151,Z7496,Z605⟩,⟨(R u29 Z1504 29),Z5097,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2308 45),Z5846,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6706 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R Z6940 u80 80),(R u1 Z44 1)⟩,⟨Z1005,Z4328,Z7771,Z1005⟩,⟨Z1818,(R (R Z5246 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u113 Z2513 113),Z6194,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3680,Z7242,(R Z273 u8 8)⟩,⟨Z1309,Z4602,Z1309,Z1309⟩,⟨Z1961,(R Z5380 u84 84),Z1961,Z1961⟩,⟨(R u56 Z2736 56),Z6360,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z501,Z3879,(R Z7415 u80 80),Z501⟩,⟨Z1430,Z4970,Z1430,Z1430⟩,⟨(R u108 Z2177 108),Z5593,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2991,Z6564,Z2991,Z2991⟩⟩,⟨⟨Z688,(R (R Z4193 u15 15) u79 79),(R Z7538 u64 64),Z688⟩,⟨(R u93 Z1536 93),Z5129,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2328 109),Z5976,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R Z6763 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R Z7069 u80 80),(R u1 Z91 1)⟩,⟨Z1114,Z4424,(R Z7836 u64 64),Z1114⟩,⟨(R u108 Z1849 108),(R (R Z5268 u15 15) u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2530 49),(R Z6236 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3733,(R Z7286 u64 64),Z300⟩,⟨Z1347,Z4672,Z1347,Z1347⟩,⟨(R u39 Z1987 39),Z5430,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2783 u120 120),Z6392,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z534 u15 15),Z4070,(R Z7448 u80 80),(R Z534 u15 15)⟩,⟨(R u29 Z1468 29),Z5007,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2224 108),Z5645,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3034 124),(R Z6600 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z798 u8 8) u15 15),(R (R Z4212 u15 15) u79 79),Z7582,(R (R Z798 u8 8) u15 15)⟩,⟨Z1612,Z5163,Z1612,Z1612⟩,⟨(R u109 Z2360 109),Z6012,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3296 124),(R Z6788 u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,(R Z7094 u64 64),(R u65 Z129 65)⟩,⟨Z1138,Z4472,Z1138,Z1138⟩,⟨Z1871,(R (R Z5301 u15 15) u79 79),Z1871,Z1871⟩,⟨(R u49 Z2577 49),(R Z6292 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z406,Z3773,Z7348,Z406⟩,⟨Z1370,Z4914,Z1370,Z1370⟩,⟨(R u56 Z2044 56),Z5476,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6440,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z567,Z4118,(R Z7474 u80 80),Z567⟩,⟨(R u93 Z1488 93),(R (R Z5062 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2283 108),Z5733,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 Z3087 124),Z6668,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z908,(R (R Z4246 u15 15) u79 79),(R Z7626 u64 64),Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5203 u15 15) u79 79) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2420 109),Z6070,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,(R Z6817 u64 64),Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38176 ok38176)
