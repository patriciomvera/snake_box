import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s39527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 8781695115361749106744) (lf 57349)) (node (lf 7046897705) (lf 105562780467216) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745221) (lf 1144001175227039774) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992018976014504) (lf 1062939682415673380) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 756683911430455428) (lf 3375481) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583686673) (lf 9298122862643030704144) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610181) (lf 9298167914032467279916) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488510992464) (lf 138004279394384) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 12885450816) (lf 9731956877) (lf 9731956877)) (node (lf 135802505339063) (lf 116559910174766) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608356753915930) (lf 9371909876321398472788) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7852597337) (lf 74772159709192) (lf 7852597337) (lf 7852597337))) (node (node (lf 10551960982613777399830) (lf 1135001675037114412) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 819741997224149020) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 738675560569667598) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 140747421122580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3457357) (lf 1108004263508508752) (lf 1089541)) (node (lf 15772000427) (lf 1134986279256293392) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 6641611585233067819048) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091627) (lf 118757658394662) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957888517) (lf 3441023) (lf 24740957888517) (lf 24740957888517)) (node (lf 3691421747) (lf 15033171996) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 9371846805035894243374) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 1130534362850115672) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 105565330604086) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1130504670667014152) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8781695088973470040072) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 98961147322420) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 963864884028997660) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 1130534357884059662) (lf 7852597349) (lf 7852597349)) (node (lf 3244303) (lf 1044925280483065892) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 1153056759033544792) (lf 11074117765)) (node (lf 1062952877763674276) (lf 774698305845559312) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827885064449117683724) (lf 9371765736944066543656) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438291503) (lf 101165472284728) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81604190059559036492267526) (lf 864780748316999696) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384919) (lf 1135006070465986612) (lf 14564384919) (lf 14564384919)) (node (lf 139104664330421) (lf 1108015261108060268) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30238650327047) (lf 131948912074780) (lf 30238650327047) (lf 30238650327047)) (node (lf 417835) (lf 139650862661696) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 1130538755527983112) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902398014) (lf 1062926485121794060) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517145063557) (lf 1080969474624847936) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559289) (lf 1135012667535654940) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 1071941933398343700) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 1098968476817162276) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971407) (lf 7379517363785671557136) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750363153) (lf 7379481350381815316524) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 1062957274601717828) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222795) (lf 11275624488) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 98967589650476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438565960) (lf 9371900858127027437632) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310323415) (lf 630578719991365640) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419851410) (lf 92369916100648) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056347) (lf 131955623329876) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 972862741059141644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224686305) (lf 972855590743834638) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1384489) (lf 1080980466318344259) (lf 1384489) (lf 1384489)) (node (lf 116561655931012) (lf 9371702681051725103134) (lf 116561655931012) (lf 116561655931012)) (node (lf 2023655) (lf 1071941933532561430) (lf 2023655) (lf 2023655)) (node (lf 3359023) (lf 1071975465952673830) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 1153056756886061112) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 117657408552976) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 9372080983420424912926) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 1098968479434702884) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812294115631236) (lf 3187075) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4362444817) (lf 9372080975723843518480) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726248130400632900) (lf 810743595539005486) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 138004682096720) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 1335372) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 138550143057966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 85221547401228) (lf 2056413) (lf 2056413)) (node (lf 1693418338862825560) (lf 140746615472136) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12819095695) (lf 864786796906020910) (lf 12819095695) (lf 12819095695)) (node (lf 1564735) (lf 1144001175226662940) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 828747553117241358) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 9003056024455457079316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 1099005860212703312) (lf 4630585349)) (node (lf 1417261) (lf 6346436645261274316816) (lf 1417261) (lf 1417261)) (node (lf 7181279307) (lf 783718699239850024) (lf 7181279307) (lf 7181279307)) (node (lf 132507057823917) (lf 129752774836262) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743115) (lf 9663963152) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 92369580261406) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 1135002771931103278) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 140754334449752) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 17046683683) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974313) (lf 117659958689846) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321693) (lf 137997836746760) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 8707529812508821061644) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 417827) (lf 1144013272338382900) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 810743593928343580) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 1130538755930636302) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 7231952429390097743908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 9076870068527682142312) (lf 13221798021)) (node (lf 1062952877763625100) (lf 9371720687753653223440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1958091) (lf 8855337967672552390696) (lf 1958091) (lf 1958091)) (node (lf 140203907735787) (lf 1062950677531951160) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961448981879765196806) (lf 79169938022416) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 101716973740197) (lf 98967321215016) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577716439) (lf 9298167918430513791028) (lf 16577716439) (lf 16577716439)) (node (lf 1135041812513849524) (lf 1130537662861443182) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10256777031044682629126) (lf 819744752982736926) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548459) (lf 123158724870216) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 698139315498287116) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953151) (lf 9076861010750892507148) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 125905692565637) (lf 1080973869248479299) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 116553870311452) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 738675561106538518) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8707908128071660404772) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176664260750) (lf 7379562399781945344016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 9371729710346070769708) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 1098986071620747332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6420178585566483398790) (lf 11543273516) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 11543347244) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 1135017065582264392) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280365782) (lf 1152998479547695112) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1269787) (lf 810742501865848876) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 131955757547606) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315920) (lf 1062934733606715404) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1157564759124345056) (lf 140747018469390) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 3825541159) (lf 1135039055815114819) (lf 3825541159) (lf 3825541159)) (node (lf 1761481) (lf 9371720695450234617886) (lf 1761481) (lf 1761481)) (node (lf 108807456308923179341512744) (lf 140754333909014) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309875) (lf 140753461166118) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 8707836088069808390212) (lf 1335429)) (node (lf 127554691563656) (lf 139647641436176) (lf 127554691563656) (lf 127554691563656)) (node (lf 14564270277) (lf 7084324435803647606824) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023324234301610) (lf 140748495478820) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 7583834153) (lf 11677319196) (lf 7583834153) (lf 7583834153)) (node (lf 134704470319301) (lf 7896026214343152943150) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753663541480) (lf 138005219033168) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3422740499) (lf 14362001443) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 109963242962996) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 1130481580922486792) (lf 2056415) (lf 2056415)) (node (lf 1693417238545760312) (lf 1153022668803866632) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 15101075615) (lf 95662612439086) (lf 15101075615) (lf 15101075615)) (node (lf 8523358271) (lf 963862685005709340) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 85221681266702) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 972859988790345750) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 1108015258624950352) (lf 2483200005)) (node (lf 59926403915789) (lf 756683907336044560) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 9297942731852075089960) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368016167084) (lf 134150821412902) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 774698310208405636) (lf 711647910458277904) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929043885775664726162) (lf 100066161770526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 9371909855430677545006) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1130534363923857512) (lf 8389566517) (lf 8389566517))) (node (node (lf 98966046916740) (lf 86865915133980) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717040857256) (lf 139650191573046) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369933) (lf 1130531058946473992) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 1153011673955860492) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 1080963977066709046) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 1080959575597105180) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 85222083575828) (lf 6778560549) (lf 6778560549)) (node (lf 3277079) (lf 9002839860469435924516) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1153056760375722092) (lf 1543577607)) (node (lf 7449468971) (lf 7379481334988652527632) (lf 7449468971) (lf 7449468971)) (node (lf 130856783528078) (lf 1134999473396219944) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194343) (lf 140754334187576) (lf 16175194343) (lf 16175194343))) (node (node (lf 87420906365063) (lf 1134996725959720976) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447589) (lf 11274911784) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 963870381587398710) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 140754334629998) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171532435) (lf 1008893184392585246) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 14227767372) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 1130493675819008012) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099197104318) (lf 6789140487533087719438) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412526040113556504708) (lf 117658683621452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 1008922871206674460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986864231) (lf 1130511268676403222) (lf 7986864231) (lf 7986864231)) (node (lf 3326245) (lf 1044936275599491110) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083120300038) (lf 3309933) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4362461229) (lf 9371846788543219826704) (lf 4362461229) (lf 4362461229)) (node (lf 16309199059) (lf 9297978762848117375020) (lf 16309199059) (lf 16309199059)) (node (lf 7584211053) (lf 140750642249755) (lf 7584211053) (lf 7584211053))) (node (node (lf 44531361898509) (lf 12080021539) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508503) (lf 131952938975276) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866671304) (lf 9372081006510169096264) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050110474928310) (lf 9002677715489687502856) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1269907) (lf 900814494413422636) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 138553498501216) (lf 4094074909) (lf 4094074909)) (node (lf 15101305049) (lf 1098963530625744908) (lf 15101305049) (lf 15101305049)) (node (lf 1157563658807279808) (lf 1153040261392826382) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 57728185999399) (lf 1144052852273938499) (lf 57728185999399) (lf 57728185999399)) (node (lf 1892567) (lf 9371729702649489375262) (lf 1892567) (lf 1892567)) (node (lf 132506789388489) (lf 882795697320525860) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408183) (lf 972878680488017976) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1044953867785797712) (lf 1204363)) (node (lf 1400875) (lf 900799095143366672) (lf 1400875) (lf 1400875)) (node (lf 14564270217) (lf 7895981175048344272936) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930605) (lf 107762541953062) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143932939) (lf 3539325) (lf 42333143932939) (lf 42333143932939)) (node (lf 11216124835161132335120) (lf 13422362652) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 134704738771141) (lf 9371810776238875213870) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896979) (lf 1130531064315183192) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 123157382692916) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 1130493675550572552) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 140746615816200) (lf 2072827) (lf 2072827))) (node (node (lf 15033958558) (lf 1135002774548742190) (lf 15033958558) (lf 15033958558)) (node (lf 4228243487) (lf 810742494416699420) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 1044920335231418382) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 1153056754604359702) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 140753998102608) (lf 10000343173)) (node (lf 130303739125901) (lf 6420241635954756255760) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 7822230227550390878248) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135039063399366828) (lf 17181138982) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1171471) (lf 783715955024183312) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 116558836432926) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 7896026217641687826484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 1071986464089030764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 116560313360516) (lf 109955995164700) (lf 116560313360516) (lf 116560313360516)) (node (lf 499739) (lf 117660629778496) (lf 499739) (lf 499739)) (node (lf 16980386013) (lf 1130534357481406472) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 7969876222341210996748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414891845003001860) (lf 1144014371850010678) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575609) (lf 900819985864507420) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 85222083919892) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 972867685371740196) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 9297942718657935556624) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 9371909852132142661672) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 972885282054144068) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671497359) (lf 1335324) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025301) (lf 131952670539816) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 7822320312737077985344) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975031351) (lf 140753998405750) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782210711) (lf 1144003926154002462) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466523) (lf 16912449612) (lf 1466523) (lf 1466523)) (node (lf 2089183) (lf 882790748511567884) (lf 2089183) (lf 2089183)) (node (lf 141304359002305) (lf 140747018125326) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88859811120685952419553314) (lf 138546787221571) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377215173) (lf 6420223629252828135454) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 1044920335768289302) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 127550328799270) (lf 3260711) (lf 3260711)))) (node (node (node (lf 92918464454789) (lf 3342703) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154452497) (lf 1143993478645645328) (lf 3154452497) (lf 3154452497)) (node (lf 16309182611) (lf 8855337969871575646252) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 118757658394704) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140957193) (lf 12215148598) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 100067235512366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778323) (lf 1135023662652096588) (lf 778323) (lf 778323)) (node (lf 7986913337) (lf 7969732104954111623176) (lf 7986913337) (lf 7986913337))) (node (node (lf 10478164998020038606860) (lf 963864889196724268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 139654889193596) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 140747891376140) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 738671708118220820) (lf 3227907) (lf 3227907))) (node (node (lf 7046766629) (lf 94567664025616) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 9371765731446508404766) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461608) (lf 972867689868099620) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506491) (lf 1107986671322398776) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 9076861034940148318264) (lf 90117)) (node (lf 7046766601) (lf 109960827043856) (lf 7046766601) (lf 7046766601)) (node (lf 48933166948361) (lf 9371909846634584522782) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 1130533259848810532) (lf 7449976939) (lf 7449976939))) (node (node (lf 900799099506311300) (lf 3424633) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362444841) (lf 9298167898639304491024) (lf 4362444841) (lf 4362444841)) (node (lf 48933972254741) (lf 9372026947921477763116) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 129752774836304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956873) (lf 13423108168) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 117659421818926) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 9372026971011221946454) (lf 1827037) (lf 1827037)) (node (lf 7852597305) (lf 972852292208607240) (lf 7852597305) (lf 7852597305))) (node (node (lf 10551960982613777399822) (lf 1135001672419401772) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 900806791724777500) (lf 16980091061) (lf 16980091061)) (node (lf 876579) (lf 1130493675953225742) (lf 876579) (lf 876579)) (node (lf 3416479) (lf 9002983966861419020308) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3490125) (lf 140751984590928) (lf 872488965)) (node (lf 11745452171) (lf 1143993478645252112) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 6715398561528040243240) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 138003205521446) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42333143932933) (lf 3506559) (lf 42333143932933) (lf 42333143932933)) (node (lf 92487031301390908245950482) (lf 16107044892) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 954858784151928878) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 1130537661385048152) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465171) (lf 16912449571) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825639465) (lf 109963377180726) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 882790748243132424) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347548) (lf 9076861008551869251592) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 303139) (lf 954862087988478004) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 1080958476085461020) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 1098963530759962638) (lf 7047258181) (lf 7047258181)) (node (lf 3293455) (lf 1071946878649942052) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 8781713156148537688168) (lf 13221601413)) (node (lf 1062944631225090188) (lf 7822194185559232315408) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 7379562412976084877352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521126143666995246) (lf 138001057972280) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9961376916589078724614) (lf 864770297789153296) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93091568025198314593337380) (lf 139648580960286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 8855401024664405458996) (lf 135804250415255) (lf 135804250415255)) (node (lf 134705544077493) (lf 1130538762238869612) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830836371463) (lf 138549404860444) (lf 47830836371463) (lf 47830836371463)) (node (lf 94905178124558540946620442) (lf 13422395464) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 140747891343368) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544365527102) (lf 140746884251660) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229469349) (lf 1080969471201927232) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 1144019866924613660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 1130534358286712852) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 1107975676206120996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1171591) (lf 3178857) (lf 1171591) (lf 1171591)) (node (lf 104465350082702) (lf 819734302119346192) (lf 104465350082702) (lf 104465350082702)) (node (lf 62128917192721) (lf 783720898263105580) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452463) (lf 1130533261996294212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938911367) (lf 11274838056) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 100067101294636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509781) (lf 9372081002112122585152) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310323383) (lf 7969624018563054534664) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870385950048390) (lf 1134999476013858856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150015983770) (lf 138552693194836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 1130522263121756172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224686273) (lf 1044913185855504398) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 2751782949) (lf 1080981565829988419) (lf 2751782949) (lf 2751782949)) (node (lf 125357748953220) (lf 6715389548831227346974) (lf 125357748953220) (lf 125357748953220)) (node (lf 1908841) (lf 1130534358420930582) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 140751984590886) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 972885277557784644) (lf 1106053)) (node (lf 128105521160329) (lf 123154966773776) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 6420241649148895789096) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 1130537657895387172) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 7583834157) (lf 10603446300) (lf 7583834157) (lf 7583834157)) (node (lf 102762974726248130400632852) (lf 7896017207143898185774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 134150821412944) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1543675923) (lf 622659) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675685277846) (lf 139649654702126) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810587) (lf 698134917183275016) (lf 1810587) (lf 1810587)) (node (lf 1693418338862825528) (lf 828737103596027912) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 8191210140077751713934) (lf 900815593925050414) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 774711497837576220) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1130504671069667342) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 9076861015148939018260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 1108013059601662032) (lf 1409392645)) (node (lf 3020201997) (lf 6715371526736136437776) (lf 3020201997) (lf 3020201997)) (node (lf 1925323) (lf 7822203205952626606120) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 138004547862566) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95117487743109) (lf 10939924496) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 8265096203806836424750) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566579) (lf 1062977065811017832) (lf 8389566579) (lf 8389566579))) (node (node (lf 10182981059645083369476) (lf 17046986878) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115288719529) (lf 123157516910646) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820749) (lf 972862740790706184) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719085) (lf 6789140486433576091660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351843) (lf 864791188510081078) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 819750793317302300) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 140747891392526) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 828752496758816804) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 1153052362060709992) (lf 7231862348606289805445)) (node (lf 1433647) (lf 6641611572038928285712) (lf 1433647) (lf 1433647)) (node (lf 1663119) (lf 9298059825442386935848) (lf 1663119) (lf 1663119)) (node (lf 16175194347) (lf 1130534360702631992) (lf 16175194347) (lf 16175194347))) (node (node (lf 87420906365067) (lf 963859940119330832) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025331) (lf 100066832859176) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577650839) (lf 9298239976024551850036) (lf 16577650839) (lf 16577650839)) (node (lf 1103514964915290292) (lf 1108016360619688046) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10256777044238822162438) (lf 900806791725080606) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548443) (lf 131954818023496) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 1130484879725854732) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106334) (lf 1153052355886694412) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229436549) (lf 1135017065582231619) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 117653516156956) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 85222217793558) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 9076861023945032040484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061023700435124228) (lf 3342697) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130854635823246) (lf 900799095412162576) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839167571) (lf 810742496027377708) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1130537660042870852) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 11677319203) (lf 1187857) (lf 1187857)) (node (lf 65424767508531) (lf 116559775957036) (lf 65424767508531) (lf 65424767508531)) (node (lf 123159866687700) (lf 1144024264971223112) (lf 123159866687700) (lf 123159866687700)) (node (lf 1144050111280365750) (lf 639585919246123016) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 237595) (lf 810742495423397932) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 138552827412566) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323098192) (lf 1130533258238197772) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1157564759124345024) (lf 8560262105793049591822) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 2751782921) (lf 1144046257687216240) (lf 2751782921) (lf 2751782921)) (node (lf 1892553) (lf 6641611579735509680158) (lf 1892553) (lf 1892553)) (node (lf 132506789404873) (lf 90170355662884) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391797) (lf 882806687403638840) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1153049061109858372) (lf 1138823)) (node (lf 1044936279962452104) (lf 756683904920027152) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638012101) (lf 7379472340983537303592) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 140754334023716) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 7583637521) (lf 12080021532) (lf 7583637521) (lf 7583637521)) (node (lf 117112149942421) (lf 8264961095818015064110) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753663525096) (lf 17181139024) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5570224147) (lf 14362632278) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558581) (lf 12080218164) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 698139315229851656) (lf 1826971) (lf 1826971)) (node (lf 1024123) (lf 7969876220142187741192) (lf 1024123) (lf 1024123))) (node (node (lf 15101075601) (lf 954858789453594670) (lf 15101075601) (lf 15101075601)) (node (lf 4228309039) (lf 1134999473395925020) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 137998239399950) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 140747555340310) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 140753326932048) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 7822176171160722800656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551710733) (lf 9371729708147047514152) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218402152620) (lf 138005084799014) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 94567664820362) (lf 756694357259911184) (lf 94567664820362) (lf 94567664820362)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 8855446057362144362542) (lf 65426915254355) (lf 65426915254355)) (node (lf 7852433461) (lf 1130537662458789992) (lf 7852433461) (lf 7852433461))) (node (node (lf 116558232961156) (lf 92369915805724) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897448) (lf 109964048269376) (lf 105565532897448) (lf 105565532897448)) (node (lf 6241755165) (lf 1062934733338279944) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131196) (lf 7969822179145682452492) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29140078370853) (lf 1080963973643788342) (lf 29140078370853) (lf 29140078370853)) (node (lf 9371810785588483047582) (lf 1135002771930857500) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906709733) (lf 137998641709076) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 9076626836764408348708) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 3154436111) (lf 783705505100316688) (lf 3154436111) (lf 3154436111)) (node (lf 53331750395977) (lf 1144006672785178664) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 107762542051396) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96216999387271) (lf 1134986279256612880) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859493557) (lf 116559507521576) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401685) (lf 8855401025763917086774) (lf 5973401685) (lf 5973401685)) (node (lf 8523800631) (lf 1130538762775740532) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782145171) (lf 1080950779504255006) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564827) (lf 14362001484) (lf 1564827) (lf 1564827)) (node (lf 1827031) (lf 85221546704908) (lf 1827031) (lf 1827031)) (node (lf 9408965512754617893054) (lf 738668409583337486) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239724216359) (lf 117653516156995) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 1080981565829988380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 85222218137622) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 1107986671322202150) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083120300036) (lf 3162479) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3154485265) (lf 954842291477512208) (lf 3154485265) (lf 3154485265)) (node (lf 14295916691) (lf 9371765739143089799212) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 140750642962500) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140973577) (lf 12080930868) (lf 1140973577) (lf 1140973577)) (node (lf 30239992635415) (lf 138550008840236) (lf 30239992635415) (lf 30239992635415)) (node (lf 778333) (lf 963886874261880908) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 738665108229881864) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269899) (lf 900814488306475052) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 139653010145376) (lf 8389107765) (lf 8389107765)) (node (lf 17248821465) (lf 1130537656284774412) (lf 17248821465) (lf 17248821465)) (node (lf 3162371) (lf 9076861011850404134926) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241161) (lf 9663905808) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761415) (lf 9371756724247253647390) (lf 1761415) (lf 1761415)) (node (lf 132506789388457) (lf 1130511269615927332) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 1044936275599687736) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 1062968266563715152) (lf 1335435)) (node (lf 3154485291) (lf 954842291477118992) (lf 3154485291) (lf 3154485291)) (node (lf 15638012041) (lf 8855211866882985787432) (lf 15638012041) (lf 15638012041)) (node (lf 62129722466349) (lf 138001863180326) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124835161132302352) (lf 622620) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 119311307415701) (lf 900815588086579246) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 1062968269717995608) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 131953475846196) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 85221278269448) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 8560262102494514708488) (lf 2089211) (lf 2089211))) (node (node (lf 123158188507280) (lf 1144009973803499566) (lf 123158188507280) (lf 123158188507280)) (node (lf 8523341871) (lf 819749693805658140) (lf 8523341871) (lf 8523341871)) (node (lf 1089999768121016482) (lf 1130531059349127182) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3178765) (lf 828752495148056612) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 8781695132953935151192) (lf 11074084997)) (node (lf 130304812884133) (lf 6715389541134645952528) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 7379517376979811090472) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 17181925414) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 810737552788455440) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638464533) (lf 117658348077086) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384979) (lf 900818886621462580) (lf 14564384979) (lf 14564384979)) (node (lf 134706483601589) (lf 1130534364192292972) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 10939367452) (lf 1237015) (lf 1237015)) (node (lf 1007677) (lf 123158187999296) (lf 1007677) (lf 1007677)) (node (lf 16980353237) (lf 1098963530357309448) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 8707745985290935238668) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 900825483422752832) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559295) (lf 100060658843676) (lf 17248559295) (lf 17248559295)) (node (lf 16443613413) (lf 1044920335634071572) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 1044925280483409956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 9371729694952907980816) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 9372080988917983051816) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 1130522266879852612) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745239183) (lf 548892) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 138549740404776) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288981) (lf 9371846814931498893376) (lf 6510288981) (lf 6510288981)) (node (lf 140204310421719) (lf 140754334695542) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782145159) (lf 774711505823563816) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056371) (lf 17046683724) (lf 2056371) (lf 2056371)) (node (lf 1826975) (lf 1130511268005314572) (lf 1826975) (lf 1826975)) (node (lf 141304358904033) (lf 7969822180245194080270) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88859811084653856798556166) (lf 139648916504652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 6715371534432717832222) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908967) (lf 1130531059885998102) (lf 1908967) (lf 1908967)) (node (lf 3309863) (lf 130849266335782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110510650499205) (lf 3457393) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583686697) (lf 7896161305839299887120) (lf 7583686697) (lf 7583686697)) (node (lf 1089988771796639890) (lf 963864884029259820) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7584194665) (lf 138003205521488) (lf 7584194665) (lf 7584194665))) (node (node (lf 5435957261) (lf 12214362166) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 105564793733166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 1144031961552699468) (lf 778315) (lf 778315)) (node (lf 7986815065) (lf 9002749773083725561864) (lf 7986815065) (lf 7986815065))) (node (node (lf 1302559) (lf 963864884029186092) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 756691601501437980) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 140754333827084) (lf 827459) (lf 827459)) (node (lf 3260675) (lf 972858889278373908) (lf 3260675) (lf 3260675))) (node (node (lf 57728185999397) (lf 95667175669776) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852101) (lf 9298059819944828796958) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855486620552901755048) (lf 1130522264732368932) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522875) (lf 140749837041720) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 1153051259327840312) (lf 90119)) (node (lf 101716168319113) (lf 9664299024) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 8855446048566051340318) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261412394) (lf 1071946881670430756) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 900812293645844612) (lf 3449251) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3020234769) (lf 9298239956233342550032) (lf 3020234769) (lf 3020234769)) (node (lf 64327403610133) (lf 9372080991117006307372) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363565) (lf 138004547862608) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731940489) (lf 13422362691) (lf 9731940489) (lf 9731940489)) (node (lf 855785096552530070) (lf 123156980039726) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1810643) (lf 9372026976508780085344) (lf 1810643) (lf 1810643)) (node (lf 7852466233) (lf 1044909887320277000) (lf 7852466233) (lf 7852466233))) (node (node (lf 10671546511) (lf 1144008874291871788) (lf 10671546511) (lf 10671546511)) (node (lf 16980091053) (lf 1008893184392282140) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 85221680922638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 9076770943156391444500) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3539277) (lf 1062977062656868432) (lf 1409359877)) (node (lf 15772016811) (lf 711647911062257680) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296242312) (lf 7084333443002902364200) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127639725) (lf 127553751547942) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 16912449564) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 963865983540887598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16309182643) (lf 1130538760896692312) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004465157) (lf 16912769148) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543145) (lf 12214435894) (lf 4362543145) (lf 4362543145)) (node (lf 6510321741) (lf 1130511267736879112) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675216444) (lf 639588118269378572) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 319523) (lf 963869287243235380) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 1135001672419213340) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 1130537656418992142) (lf 7047258149) (lf 7047258149)) (node (lf 3326223) (lf 1098968476816818212) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 9076861061328427384936) (lf 11074183301)) (node (lf 1062952877763674252) (lf 8855211853688846254096) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 9371810772940340330536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584177088541540398) (lf 1130522266074546232) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 9961448974183116652550) (lf 900799095143686160) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 94569274638376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650899) (lf 9371909858729212428340) (lf 16577650899) (lf 16577650899)) (node (lf 1135041812513980628) (lf 140754334613612) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 47832447049751) (lf 138546787147804) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 116561655005256) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 140754333794312) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 8707836057283482812428) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413499013) (lf 1135012667535679552) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 954873077803057180) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1130537656821645332) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 140748494864420) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1237127) (lf 3211625) (lf 1237127) (lf 1237127)) (node (lf 130854635823274) (lf 8855256889685120040976) (lf 130854635823274) (lf 130854635823274)) (node (lf 12396716465226405969936) (lf 8855220876281263800364) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040911023) (lf 1071964473856475204) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671480967) (lf 11543085091) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 105564659515436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441764553) (lf 954873077803089992) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310192311) (lf 8559919828922833928200) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419851398) (lf 1144006675268616232) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548349) (lf 139652204838996) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 1044920335097200652) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224555201) (lf 1062927584633421838) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 22542605918217) (lf 1135024764781297750) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276696404100) (lf 7379472335485979164702) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7584161865) (lf 1130537656955863062) (lf 7584161865) (lf 7584161865)) (node (lf 3211569) (lf 1108015258624950310) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1044942872669454404) (lf 1138821)) (node (lf 101166412497032) (lf 131951059927056) (lf 101166412497032) (lf 101166412497032)) (node (lf 57730333745161) (lf 6641602578033813061672) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 1107975678689460260) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 7583670289) (lf 11274616860) (lf 7583670289) (lf 7583670289)) (node (lf 134704738771155) (lf 7379517380278345973806) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507124990184) (lf 138005084799056) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3422724115) (lf 14228414548) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974287310998) (lf 100067638165556) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1827027) (lf 1130480481410842632) (lf 1827027) (lf 1827027)) (node (lf 1693418338862694456) (lf 7969822176946659196936) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12953313425) (lf 900815587818102830) (lf 12953313425) (lf 12953313425)) (node (lf 4362592303) (lf 783718697226534940) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 882790748645785614) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 1153055654958497812) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 140753058463824) (lf 2483134469)) (node (lf 7315234853) (lf 7084306408210998558736) (lf 7315234853) (lf 7315234853)) (node (lf 1663115) (lf 7895990182247599030312) (lf 1663115) (lf 1663115)) (node (lf 139104127590573) (lf 130852286480422) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774698310208405636) (lf 9664225296) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308953267) (lf 95668115193886) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 8855392014166615818286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679253) (lf 1130533264412213352) (lf 7852679253) (lf 7852679253))) (node (node (lf 117110136283283) (lf 17046683715) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703145) (lf 131953610063926) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369941) (lf 1130522262853320712) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719037) (lf 738667310071709708) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1400995) (lf 100060658950198) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 963865983540641820) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 738675560972320788) (lf 7852564549) (lf 7852564549)) (node (lf 3162391) (lf 7969822192339821985828) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3318163) (lf 9076870070726705397868) (lf 1105927)) (node (lf 3154468903) (lf 6715398548333900709904) (lf 3154468903) (lf 3154468903)) (node (lf 1826959) (lf 954855485617045544) (lf 1826959) (lf 1826959)) (node (lf 132507192090799) (lf 1130537659237564472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96216999387275) (lf 1080953530431176720) (lf 96216999387275) (lf 96216999387275)) (node (lf 99517816152213) (lf 105564391079976) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 9372080995515052818484) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041811574325428) (lf 1130538762373087342) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84023517546408279781031942) (lf 89620801486878) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2056381) (lf 138551887888456) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 698140415009931276) (lf 1843423) (lf 1843423)) (node (lf 9445881521099734106302) (lf 7969660050658608447502) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412490009117514285188) (lf 1144024264971190339) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 138546787221532) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 1130504671606538262) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 1153055656032239652) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3391851) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071961176664260750) (lf 7822320286348798918672) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 8855247897879028072492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 1107993270875504708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 11678277678) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 117659287601196) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374647496) (lf 9298113886230101524552) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050111280234678) (lf 7969633025762309292040) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 253979) (lf 819749701120606252) (lf 253979) (lf 253979)) (node (lf 8389140541) (lf 139652339056726) (lf 8389140541) (lf 8389140541)) (node (lf 17248821471) (lf 1071941932861472780) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124213952) (lf 8781623034677966864398) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 7046766631) (lf 1144046255204073539) (lf 7046766631) (lf 7046766631)) (node (lf 1646727) (lf 6715398556030482104350) (lf 1646727) (lf 1646727)) (node (lf 132506789404841) (lf 137999715450916) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424565) (lf 7969876246530466807864) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 9076861041537218084932) (lf 1204359)) (node (lf 127555698237576) (lf 774698303697944592) (lf 127555698237576) (lf 127555698237576)) (node (lf 13490495625) (lf 774711499985092648) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478765) (lf 101165472088102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583834129) (lf 12214255644) (lf 7583834129) (lf 7583834129)) (node (lf 134705007239381) (lf 9297978763947629002798) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986913395) (lf 17180876880) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 116560312827956) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 698140414741495816) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 972852292208951304) (lf 1040507) (lf 1040507))) (node (node (lf 12886196368) (lf 954858784151855150) (lf 12886196368) (lf 12886196368)) (node (lf 4228309023) (lf 1144006672784883740) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 972862741193359374) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 1153040261929697302) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 1099009158747635792) (lf 4630814725)) (node (lf 95119232770189) (lf 8855193839290336739344) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 6715425583125804515368) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399415980) (lf 135250333057062) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 94567463469188) (lf 774708755769425936) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638579221) (lf 109961766567966) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254295) (lf 9298167915131978907694) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 1130538761970434152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116560313360530) (lf 94568939094044) (lf 116560313360530) (lf 116560313360530)) (node (lf 105565532881064) (lf 12885524544) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389369885) (lf 1130533257969762312) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 8707691942095406694412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88253503491431971867082756) (lf 1135007172595253302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 1144009971319816220) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1130504671472320532) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 1153022670682914852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543626759) (lf 3473761) (lf 1543626759) (lf 1543626759)) (node (lf 7449468967) (lf 7822203192758487072784) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 8855401018067335692328) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 107760394567748) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731956871) (lf 1144003925214478352) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 117659019165736) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 9371909859828724056118) (lf 6510288983) (lf 6510288983)) (node (lf 7986667575) (lf 140753864188020) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488007) (lf 1134996726899245086) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056383) (lf 15033172044) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 137998104838156) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002353) (lf 78070694592526) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 30239724199943) (lf 123156241842252) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115941660810297348) (lf 1144052852273938460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 137998776270870) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 972885277557686310) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92918464454791) (lf 3244399) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583686701) (lf 1080943082922934288) (lf 7583686701) (lf 7583686701)) (node (lf 16309215443) (lf 900814488574951468) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 140750642700356) (lf 7584211049) (lf 7584211049))) (node (node (lf 44531361898505) (lf 12080144436) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258007) (lf 139649520484396) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 1008922871206674508) (lf 761939) (lf 761939)) (node (lf 7986913385) (lf 6789140484234552836104) (lf 7986913385) (lf 7986913385))) (node (node (lf 10478164980977407000588) (lf 94568939356204) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 138554572243056) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942040) (lf 1107970729880502284) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195139) (lf 1153052356020912142) (lf 3195139) (lf 3195139))) (node (node (lf 3825541157) (lf 86871082516496) (lf 3825541157) (lf 3825541157)) (node (lf 1892487) (lf 7379517371482252951582) (lf 1892487) (lf 1892487)) (node (lf 132506789159081) (lf 90170356006948) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359035) (lf 1062950674377605176) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335443) (lf 3391821) (lf 1071975465952673872) (lf 1335443)) (node (lf 11745468587) (lf 1008885487810871312) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 9297933724652820332584) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792233005) (lf 10402529318) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124835160998084624) (lf 14227767324) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 134704738771093) (lf 7822320302841473335342) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662547) (lf 1130533263338471512) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 16107044899) (lf 14161436819) (lf 14161436819)) (node (lf 3825655849) (lf 138550545711156) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 137997836402696) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 8707836055084459556872) (lf 2056435) (lf 2056435))) (node (node (lf 123158188507280) (lf 819754092724666420) (lf 123158188507280) (lf 123158188507280)) (node (lf 8523341855) (lf 900814488306286620) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 1062934733740933134) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 90165322498084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 9076861052532334362712) (lf 13221568645)) (node (lf 130303739076749) (lf 7084324422609508073488) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 7896026211044618059816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 882806692436803640) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603750411) (lf 810727102260609040) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864357) (lf 123155906297886) (lf 64325255864357) (lf 64325255864357)) (node (lf 14967054551) (lf 1008905279020564532) (lf 14967054551) (lf 14967054551)) (node (lf 139104664461525) (lf 1099008061853302892) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 30238650327059) (lf 5100822556) (lf 30238650327059) (lf 30238650327059)) (node (lf 516123) (lf 131954281152576) (lf 516123) (lf 516123)) (node (lf 138553499295956) (lf 1130537656016338952) (lf 138553499295956) (lf 138553499295956)) (node (lf 14093884496544902529118) (lf 972854491232206860) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 95119098552453) (lf 954868679756505152) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559225) (lf 1135007169977434140) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 1130531059751780372) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 1062939679261327396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 6715398563727063498796) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485231) (lf 1044942876092203076) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911371) (lf 10940039198) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 139649252048936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385289) (lf 1135012667535753280) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421687) (lf 5239505895649074839560) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 819742003734659206) (lf 783718705078321192) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1400987) (lf 117661971955796) (lf 1400987) (lf 1400987)) (node (lf 17114587295) (lf 85221547048972) (lf 17114587295) (lf 17114587295)) (node (lf 141304358904001) (lf 9076626824669780443150) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88859811120682653817520134) (lf 139646433067075) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 8855193846986918133790) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577847527) (lf 1062934734277804054) (lf 16577847527) (lf 16577847527)) (node (lf 3326247) (lf 17180524582) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261111941) (lf 3482023) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362461201) (lf 9298113855443775946768) (lf 4362461201) (lf 4362461201)) (node (lf 1744981) (lf 1080958476085723180) (lf 1744981) (lf 1744981)) (node (lf 7584194641) (lf 127553751547984) (lf 7584194641) (lf 7584194641))) (node (node (lf 5435957257) (lf 12885426211) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669491) (lf 109962840309806) (lf 135802102669491) (lf 135802102669491)) (node (lf 778267) (lf 1135030259721961548) (lf 778267) (lf 778267)) (node (lf 7986815033) (lf 1153011673687425032) (lf 7986815033) (lf 7986815033))) (node (node (lf 10551816850382935736334) (lf 1008900885470511148) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 783713199668314140) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 698140415144149006) (lf 827427) (lf 827427)) (node (lf 3293443) (lf 9002839851673342902292) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 98965710602256) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 9371846796239801221150) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 1044925283906158628) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3350935) (lf 8560262128882793775160) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155659) (lf 3522881) (lf 1153055657374416952) (lf 155659)) (node (lf 128105521160357) (lf 116557896908816) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333810761) (lf 9372026940224896368670) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 1130534359360454692) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812294115631238) (lf 3539321) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583670313) (lf 9372026932528314974224) (lf 7583670313) (lf 7583670313)) (node (lf 64327135043605) (lf 7084360467899201519662) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 130852286480464) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 79724123619464) (lf 622627) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974287311026) (lf 131953073193006) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1810635) (lf 9372081028500401651824) (lf 1810635) (lf 1810635)) (node (lf 7047159865) (lf 1098953083654029320) (lf 7047159865) (lf 7047159865))) (node (node (lf 14966579351) (lf 819750800632234030) (lf 14966579351) (lf 14966579351)) (node (lf 1135012671898681516) (lf 1134993975837704220) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 137998239055886) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 1153040261795479572) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 1071984262045827152) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 9297870661063897497616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 7379481348182792060968) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 138004279394342) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000834017446539126980612) (lf 1335363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 17046683676) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 1080959575597350958) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 140751984877656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509573) (lf 16912449603) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115288719541) (lf 116560447045686) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 85221278613512) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 1152999579327774732) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 352291) (lf 1080962874132160564) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 1144008871808172060) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1107970730014720014) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 140748494520356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 9003083092232709718120) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 9297933711458680799248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 900812289551695912) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584176538450182190) (lf 1130531062167699512) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9961448981879765196810) (lf 79169937760272) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93091568025198314593222676) (lf 95668786282536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134423) (lf 8855446060660679245876) (lf 14430134423) (lf 14430134423)) (node (lf 1135041812513980596) (lf 1099009161364930670) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10256632915856606773254) (lf 139648916504604) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548467) (lf 117661166649416) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 698136016963354636) (lf 6376054815) (lf 6376054815)) (node (lf 141304358953199) (lf 1153040261258608652) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229502117) (lf 109962102145096) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 1135017065582231580) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 140754333892628) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 8560262117887677497380) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 130853629149326) (lf 9297978747454954586128) (lf 130853629149326) (lf 130853629149326)) (node (lf 12396716473473078722576) (lf 9297942734051098345516) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718383) (lf 1130534361507938372) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745353871) (lf 11544059948) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 109962706092076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 1080973869248512072) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 9076428662987640897544) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 123159664394326) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 1130531059214909452) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303419248833) (lf 1071934784022380558) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 57727112241189) (lf 1144031964036055126) (lf 57727112241189) (lf 57727112241189)) (node (lf 125358554259588) (lf 9297933719155262193694) (lf 125358554259588) (lf 125358554259588)) (node (lf 7584161833) (lf 1130538756467507222) (lf 7584161833) (lf 7584161833)) (node (lf 3244337) (lf 1099009158747635750) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 140750642348100) (lf 1204357)) (node (lf 127555698237604) (lf 138548129792016) (lf 127555698237604) (lf 127555698237604)) (node (lf 12101532535098593321028) (lf 6715389554328785485864) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040943787) (lf 1130538757407031332) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 4362412049) (lf 11543085084) (lf 4362412049) (lf 4362412049)) (node (lf 119311307530389) (lf 819750794793762862) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753663541484) (lf 135250333057104) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570207763) (lf 14227767363) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220161174) (lf 105565196386356) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827019) (lf 698136016694919176) (lf 1827019) (lf 1827019)) (node (lf 1693418338057388088) (lf 8560117987306438590472) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 15100797073) (lf 95668450983982) (lf 15100797073) (lf 15100797073)) (node (lf 4362592287) (lf 92364077334556) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1130511268139532302) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 738672807629848598) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 1071986461069115472) (lf 4630618117)) (node (lf 7315234829) (lf 7379454313390888255504) (lf 7315234829) (lf 7315234829)) (node (lf 15772246155) (lf 8264925063722461151272) (lf 15772246155) (lf 15772246155)) (node (lf 1135039063399416036) (lf 138004682096678) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79174300680324) (lf 79169333723152) (lf 79174300680324) (lf 79174300680324)) (node (lf 16308920467) (lf 98966650126366) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834291348) (lf 8855401021365870575662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8389566549) (lf 1071984265065775208) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283269) (lf 89620801110044) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532897460) (lf 138550679928886) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820701) (lf 1044920334828765192) (lf 6241820701) (lf 6241820701)) (node (lf 141304224653533) (lf 8707601870102859120652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1466531) (lf 963870386754863158) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 1008901980485435420) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 1130493676355878932) (lf 7852564517) (lf 7852564517)) (node (lf 3211543) (lf 8560118002699601379364) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 9076897092324469669996) (lf 1006706695)) (node (lf 3154468879) (lf 7084333429808762830864) (lf 3154468879) (lf 3154468879)) (node (lf 1958031) (lf 1080956277062467624) (lf 1958031) (lf 1958031)) (node (lf 140203907735783) (lf 1130538758749208632) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731956875) (lf 1080943082922860560) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573461) (lf 109962437656616) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 7379562420672666271798) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 140753461534830) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 86866519416862) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 139651399532616) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 738675560435449868) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099733975230) (lf 738668406764765198) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526037914533249156) (lf 116553870311491) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 139646433067036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 882790749182656534) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 101160438923302) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152082650513412) (lf 3244397) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154485289) (lf 8855337954478412857360) (lf 3154485289) (lf 3154485289)) (node (lf 14430150867) (lf 9297969755648862617644) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 1130538759554515012) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1140973581) (lf 11677491246) (lf 1140973581) (lf 1140973581)) (node (lf 65424767508519) (lf 123156845821996) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687688) (lf 9372026963314640552008) (lf 123159866687688) (lf 123159866687688)) (node (lf 1112522164304265398) (lf 1152999579059339272) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302683) (lf 864785697394393132) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 131956428636256) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 1130534357749841932) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564758318907584) (lf 9076770939857856561166) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 31338833174537) (lf 1144052854756982908) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430052487) (lf 9297942726354516951070) (lf 14430052487) (lf 14430052487)) (node (lf 128108608430249) (lf 1130504672546062372) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359031) (lf 1153029269094957112) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1153052359644790852) (lf 1335431)) (node (lf 1044936279962452104) (lf 819734300642738192) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638143177) (lf 7822194198753371848744) (lf 15638143177) (lf 15638143177)) (node (lf 68727060930637) (lf 138001057775654) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 11216124825265393434640) (lf 12885426204) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510599237781) (lf 7379562416274619760686) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679251) (lf 17181925456) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 117659824472116) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 738675560167014408) (lf 2056403) (lf 2056403)) (node (lf 1007723) (lf 1044909887320621064) (lf 1007723) (lf 1007723))) (node (node (lf 15033680016) (lf 1080959579020197934) (lf 15033680016) (lf 15033680016)) (node (lf 8523341879) (lf 783720896249823260) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1130522263255973902) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 9076861016248450646038) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 140753461166160) (lf 9463472261)) (node (lf 130303739125925) (lf 9371702673355143708688) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 7379508369780556333096) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 138005219033126) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 94567664820356) (lf 774698305241579536) (lf 94567664820356) (lf 94567664820356)) (node (lf 64325255864371) (lf 10603823134) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856315822162) (lf 9371954891426951331886) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139104664576213) (lf 140754334580840) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087049461892) (lf 95668450738204) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516157) (lf 116561118134336) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 1071941932593037320) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513899808129212) (lf 1153022669072302092) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274378863047984037892) (lf 1135007169977540662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 900818886352863260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 882790749048438804) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 882795692287361060) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 7449468943) (lf 8855220860888101011472) (lf 7449468943) (lf 7449468943)) (node (lf 44535388905489) (lf 9298122875837170237480) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 138001863278660) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938927759) (lf 1143993478645571600) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 123156577386536) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401673) (lf 9371954895824997842998) (lf 5973401673) (lf 5973401673)) (node (lf 69826975260759) (lf 140754334679156) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171532423) (lf 1134993975838007326) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 16107044940) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 828747552983023628) (lf 14967038111) (lf 14967038111)) (node (lf 141304359002337) (lf 972855590743490574) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88858040197222780681601030) (lf 131948912148547) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 6346436652957855711262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1130522263792844822) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 118753162035238) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110510650499207) (lf 3285391) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362461225) (lf 1134986279256686608) (lf 4362461225) (lf 4362461225)) (node (lf 14430134419) (lf 7822320301741961707564) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 140754334285892) (lf 7584211025) (lf 7584211025))) (node (node (lf 5435957263) (lf 12214255651) (lf 5435957263) (lf 5435957263)) (node (lf 65424633159703) (lf 98967723868206) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 1080980466318344268) (lf 761931) (lf 761931)) (node (lf 7986913369) (lf 738665111048454152) (lf 7986913369) (lf 7986913369))) (node (node (lf 10478164998020038606868) (lf 94563100811308) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 139654083887216) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1130538755796418572) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 6789140490831622602772) (lf 3219847) (lf 3219847))) (node (node (lf 2751766537) (lf 92368640737296) (lf 2751766537) (lf 2751766537)) (node (lf 126458200129670) (lf 819741998700740638) (lf 126458200129670) (lf 126458200129670)) (node (lf 1080992019110461640) (lf 137999715794980) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391803) (lf 1098979471933440056) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 729663413244969092) (lf 3440973) (lf 1098997064119550032) (lf 729663413244969092)) (node (lf 11611234443) (lf 1080943082922541072) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 9371720700947792756776) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016382146554406048989228) (lf 16844980262) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217707533) (lf 3408255) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 14362001436) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 8855337970971087274030) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 1071975468972752984) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 139650057355316) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 828747552714588168) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 1153040260990173192) (lf 2056427) (lf 2056427))) (node (node (lf 15033958544) (lf 864790088998453300) (lf 15033958544) (lf 15033958544)) (node (lf 12953575607) (lf 94563100622876) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 1071941932995690510) (lf 7315726437) (lf 7315726437)) (node (lf 3162383) (lf 972867685371396132) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 1153051261475323992) (lf 10000375941)) (node (lf 846771849111306380) (lf 7379472327789397770256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 8264961092519480180776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324271) (lf 1130511270958104632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 25840603750407) (lf 819744752043212816) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864341) (lf 131951999451166) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577667287) (lf 1080962874132234292) (lf 16577667287) (lf 16577667287)) (node (lf 139104664461493) (lf 1130537662727225452) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47830836371475) (lf 116553870237724) (lf 47830836371475) (lf 47830836371475)) (node (lf 1007679) (lf 138551351017536) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 1107970729612066824) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902529086) (lf 1044912086343876620) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125905692598437) (lf 963875879145463872) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559293) (lf 1144014369366392860) (lf 17248559293) (lf 17248559293)) (node (lf 15906676901) (lf 1062934734143586324) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 1071946878650286116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122439) (lf 3309923) (lf 1122439) (lf 1122439)) (node (lf 91277957943849737030778894) (lf 9297969740255699828752) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 7084333445201925619756) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 1130531062973005892) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480971) (lf 10603749406) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 95669054717996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 1144019866924712000) (lf 6510288969) (lf 6510288969)) (node (lf 135805995245751) (lf 6789032397843495747592) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963857191810515078) (lf 819747502097350696) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056363) (lf 123159530176596) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 137998105182220) (lf 1843297) (lf 1843297)) (node (lf 141304358772929) (lf 1153022669206519822) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88859811120685952352403462) (lf 963886874261880899) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125358554284229) (lf 9297915704756752678942) (lf 125358554284229) (lf 125358554284229)) (node (lf 1958119) (lf 1130533258909286422) (lf 1958119) (lf 1958119)) (node (lf 3457325) (lf 1044953867785797670) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583834159) (lf 8855401004873196158992) (lf 7583834159) (lf 7583834159)) (node (lf 64327135158293) (lf 1135001672419475500) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584161873) (lf 127551604064336) (lf 7584161873) (lf 7584161873))) (node (node (lf 79724190736521) (lf 12886237248) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015777091735) (lf 11677564974) (lf 105015777091735) (lf 105015777091735)) (node (lf 680011) (lf 8855401042256591503444) (lf 680011) (lf 680011)) (node (lf 7986683961) (lf 828737101985267720) (lf 7986683961) (lf 7986683961))) (node (node (lf 10551960965571011592206) (lf 1080958479508570156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980123837) (lf 810734797835190300) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 1130485979371716622) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 972858889278717972) (lf 3318163) (lf 3318163))) (node (node (lf 3825541129) (lf 100065222246416) (lf 3825541129) (lf 3825541129)) (node (lf 44535120437257) (lf 1134993975838081054) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110232232) (lf 1130531060825522212) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3375425) (lf 8707836081472738623544) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p39527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3edc24d85b7083b10741f2513d834a0bb489e8070a38b1a1c7e251c384a6076a8e0c03f2221051e0858146a37f15cc277421384262b3a8dec00b002a126c09951b9a37213ba8ddc10b1ef146e62b98fc4a36f1654334458390f2190a2bfc5830afe46d612a81daa367165436251b1878a16b424083d4a35f1d1c7e2512b882a44aa8d6c46f099946ae2278fbea353120c1ea456f8ade469e27883e909d544b62e0849922594696014806ea34700fc8a651a185ee463a8cfc02700463cb28cec84d0f2d466e02e8084861b178402f83f686170c2c1a7830ca33300dc07f915aa32f16d42fe519580aa022c00451178346445a8c9c05f0bbe12f41fb51918d8a0aa431a518f834a45e28c6c03b2317017c042518982c6058400780d90105461e3eb918590fe1e828c1c4c107ed4606007800b02b945fe005815ea2fb076c8bdcee700dd45e62e7805903b945de0d2810b05da07740a591758fb245ce43b87b0a2e3082c173c423010d0b8e173834705c543062ac86550e951b361d790c082cb142428183ab0e9d05860b2801502c11b2618f8325161d18e608a81308c6b1b342c586c88b1318e42c486348fbf21f43ef516f8b8a0742249c4930a3d45b634d86c6a2d71a6c8b4c5c10d8d046e0a7811b05ca0cba180c30105fa0d8a8b3cab3155e0c4c5585163874e0c128b0c599003d3fde7fb916322c240628b2c5870b1219a28b1cff71fe545863829028a2bf11e428f42318ffa21aa0dbc1a3005a08c40db4ff79fee407c3818ff09fef1c1c3808ff69ecb045409b4f639eca19ec7b1515d811a03a28adc08d01614566046801ea2af1c6c38c876c8de31a6c36546ed8dda164437851558742431a8a9c8a50ff70d0c40487fa8fe722143f951518daa1b44598514f8482092410f80aea29b0234057514b82e602ba8a4c4710d4d451e0d6821f003d451617781dca287005c2cd5141854a0d8a89fc34b06ba08fa89ec1dd1dcf201c3c74a5f81f603f47734a5da27a297c3578a5ca27b1ac43598a7ca27701b43e5c7cb2273222c3c847e790fe1f9a89bc5e903b644d64038862a26722243f15131843a098a6e2ce4d05763712897c489112620c64428830a25b107c895c03d07c944a62cd871d0d42147a893c41d0bed223e2eb85f88e4714d43918783911e1e0c42885648e4714d4391512586d60eda441c8930e1a1e163c28882a247149c3915121878a0f4a61dc2ef1875447e0d181b6a23b1794501511b80ba020a391c7130e451a7638e869ca2330f142d183fd07a51a7634e851ea22f0aec2d280310371445610e809301d1444e3608734a223045409940b78aba0ec43a840b38166003405b510f8e361554372874ea21b1af435b859aa2171c54368873ca2130ddc30e8726a20f215c42c88048e6f1c6c1d2854f0ebe1d3c2ee837f0a721cdc27bc6070269111e2a791068883110427b8446a20f1c6c3af9105874a1d42881c4b9215a1f0a09cc42b0e3e156432d875106a2184209ac7190e6a1cdc34d85bb0b35022609a800f0271021e044800b010d440602383e08eef00243bb8774a1ff159c3a190fd9136213a87dc3af0ea543e62db83dea1ef16940db47ab87561d323bfc77f0f5543d625f83f68923124424f851ea1e70ab41b150f1854a0c1a877c18521de03a27fcd0f11fe23fcc37d8ff8a1e343c480c86ff205543c638386fd204143be00c815ea1db15cc0ce50eb822a058a3a9c71b0ea543a60d58049003d439e2de83e6a1cb087411f47a791161e9a439c88910e5131e263851e9b3f36846cf851ea1c7171402483e2a1c3213440850df830a057400c80e8a1bb222c3e547d18d361bba08bc11706c51e063c087d0812b05cc04a50dba1460f52857c09d013e2e8a41fc877107d1efe85787bea1b3177c13250d7837a007a866d0cd0f7d435631d82688f1b1efc3c6884f0acd434e2df8632a1a3199c867c0e704d1433644e884ea1970d8c35186eea193039c863c21d04d143160c88a8aa18742c42b350c18e3615643338750a17f203c85ec87f0f391ea643b87a890df21fc43750bb8d361b1285cc7190e6d42de445880ca16b213c41bc89d106d42ce3da8850a163418442850af913a223241ec859107942b63c2883aa157204442687cea1530df484650a78fda22143db50a5843a42123a6c71b0e99428e406888b10c9428635883730e49427e3f688851125427610e82648c03161c37545ff8bfe161c300509b847e0d8c0d8829f058542663c48896a12f025c309908c90f7177437547878f0e21ea83dc37520f5425644d888ca1170dc484550938d622c42848c30f06ae09b2847c1ad035e0d8a846c21d048941b6389906ca1171c4c29a86b10e49422683983b6a10f20043dac8910f6942160dd8381047d1fae44887eaa107134c235848aa10311ac25c507f859241da83ec1210d5212a283dc5350c321c9a83cc2a520ef08741c08362a0eb05ac29a8176a0e7418440050718daa41be15082faa0db14d4392506b8b6a17da834c5c107c9419e3e4880791121f4a3c5c78b100d1f8644e87e0a0cb045400f506388de12a2830c891111d417e3ff905d913a1efa82dc8a30f8b21643e2489b913a226a82cc0970489415e1c082408f77226c44e87fe8f131e243dd505582d614a41b581768ad705b42a1838f030115a62b584f30ad1414e308835d0a3d) (ReplayFast.packedGroup 6 0x1be47e190f51f72100c7db820d23dd48f603883f91f76176c2da923b841a17f287fc54121fd47ee8fd8f2ca4731be47e1521f8df23f028f1c6870d12487a3cfc8890f3d21d643f8874a2ef08bc2d4843b1ec9204603883f91f7617fc33585fd0b3a16cc7de822f087645dc408884d10e2187c30191e2a46f44cc14b5217834a485a91ac039010948ce24c84eca463190c917c7dd0ffa21e220ec5b7083945de2db8fb70b3a45dc01983d6a45b06140af480d84a6076c3eb887f0f424724062808b101948ae01b8f2ca453040c91052278206020a90dcf79244203ac90d51c981de20328e2c66b00e20fe47dd91c9052e3ef4117880da3ea3cb23fac03d0105107624d841c8de322743fa834287a70fe404240719f760f4c91380631ea6017c77b80651f1e3e7402680711f7207ac079922500e60bdc3c887971f86222c426880d0fb6470c2bb85d30de23efc7db91c523d101c620b81a50bb607ac079825300e21e5c42687db2386075c2ea85d305d23f0c7df84bf0dda1bbc32a858b0bed489e0318f5300be3bdc032804d1f3a3eac0f78f8f05da48928f4c5db23d148960d280f304a601cc77381d6a43f3efc3018fbca38706940f591c2a40315342ba517b8d361ba28bbc5b70b6a48047db479d8b66181c341863287a73eec1e98ef70f3a03ac20d91770416021a8bbc5db08360fdc7d5917b1f56176c20d83f7096203ac7c792251f72487c0f08f9d010624148eb8059007a00e47db8f790f5a15dc8bb521f8bfa16d490f52259f56176c20d83f7096243d47e192211ef2021c911c1e11f3a01642ea9176a44300e4041521f9f5648763828fc08f3b0f4c77b879d1f75486e0d2810502063cb47a9808b04a6015c0ef918701891e762ed841b07ee1e748c184cb1f723f0c90d8fab0416465c37b8fc0a437176c20d83f70f3a45ee2658fc3230645ea3cec5db0836486c105919723de17fc2fe8fc11f6e19ac2ce85b3078a3ef40428021007200dc7bc8f2d090e10ec1ea8811101e213443f88710f3a08bc30f80a70c06022c8f3521b8bb6106c6fb8fab24363ee448187050dfe3f047e18fc50b6a1a6c2fb859b0d121a1c2158f9d1f7e184412a822515f9486e20d90f51f1e3eac7e182f106162c8a2c1c7dd1f7e1ff42e982550b0512be01c8080895712ac28284aea43310ec1178ae8a42f076c14d9133a2661f4a8fac037020a020a8f1d1c51f7d1eb6019848302160f540a5880b0aff22243d643d39f7615fc2ed83d30b3a478c0f091f4a3c7482c2be85771f3a014c8f1806ea42b0bb40ee51f3893612748f98fb6a4270b6424e86caa4230c0c1995145834a45128ebc2ef05da475c7e14f658c06187a1e9cf6507a5483e16c8088a3ff12c437651ab8216052a1e9c3d322fb014c7ce517b8dfe3ee21e9c3d31f8603ac7ce917d1e5a467c0768f53241e3e3c8bd85d5034a076c8d581dca2fb47fc90583d31f863e742ea81a501d648447c7818522ba092c8be51838bb6460a908d20b241f17540d282f722f60772906c571092e13c2905c02100523edc904c5b7240d460e20b9182a3ff03cc7a951ab85d2092c86f43d387a603cc07c8f531e5a481487a8fb91f3a47fc0d2805323b647e47db86f1102221343ed81db0ba646aa8fcc5b323f1481e20983e2a40b03e49028f2ca3d316dc8f443d381f23cb41e99205804a47f21e9d0f51f723e740298fbd23fe0f4c03751ff9f3a014c033820d23de01bc8ff8fb6a407154c28f5201890e3f028ffc7911116203401483c501f23cb41ea848323fb47dc7bc51fb8b6e47e620991eaa1eb176420b90f4a3ef00fc07580f3229a3d4a8f5c04307c515fe2bf8f6523d547d62fc85fd08263edc2d491c91f7947ce2d68fc0a3d715f42bb91eaa3e31a7c1b151eb9f3a014c8f5457f9eca15fa8f7c5db082616dc2fe51ed800603127b2c1eb1f3915fe7dd8f650afe3f0c7ce81a500a617548f5c07123c71e5c42687db23c5479e7df844f1ea545162ea9144a3c31bfc7e1407380e20004039457fa3c23ee42ed85b31f3a014c03887910f321e5c44587fd109a203443c87db23ce3eac3788fb7082617dc33586831f7e174c2bf82550c8547a620985f6a3cf176c2d987051f8a3f0434491cd0bee11f42098fb723cb0f1401483d4a3c3176c20b85b3239217da8efd1b30c5d473634d872b0d8947263448fc49ecb3eec7de91c91f723e7402991cd1f5601c41e9c797109a1f6c3c8888b101a477c8f084131f6e0f1401483d507a646c424186f108fa10ec7e08f791f863cb416c82f7007e3d947c751e180a606942ed91e11f8617548f1c1db23b7476c12a8fbea3c3014c0d286f11f6e16dc2fb8fc50d0e3efc2e991b48de30f1437851df80a606943cb884d0fb647760ee81d70ba6476c7df46f180520f548d884830de23f0416c8f78a3b7113c8ecc2531ea547368e48fb900a601c43c8888b101a1e5c42687db00a61bfc3828fc51f863f0434d85b523aa0ba417691cd23af132c7c751d5834a176c0ee85d31f7e1a1c3a385f723a70fa437451d18f6a1f028e7c22506c547362ed83f70dde104c34d8fb723963f0289cd1391019472e01491b08de300a41ea91b108fa3f042da86f0a393176c20b83f7098212fc7c78fc300a201c43cb884d0fb63e740d285d505ee077220ec047083946be8d78fbea38f008401480251ef2)) (q (ReplayFast.packedGroup 6 0x1e5c03891d91f86173c17b805f083207b48c787d30faa222c3ba921b0f2e106402f81a5021647d48ca8f2c8fa71e5c03883c51f6e44b487d464580e21e5c8ec8fc30832017c2e784b107ee177c7df867504aa1b4432241f18f2e3e3c7ce805900e21f4c1fc81f11f7210047db803d232512d625a8796a32701c43cb805f0bc6083c04241f19f1e1e5c8ec830b1f3a3eac176807103e2178c1078aca8fa7464c3e98fb8896b12c425a830d1f85476e04580c4894300cc25051cd8262006405651938f2e01c46fb8df5239a47647e185cd0dea3f147e0856f1f7e3e7489bc1ed226d15be20c805f0bbe464c1fb84bb0892147c24a856ea3b3106425f830ca3af16f48f551958056465283cc3a720f147363cb80710b42168c7e0912d1f6d47263a386ec8f4308043d0517d83e245f277bc5dd1ded44de0d282550cea44da89ad1350bd146f601e841f233546a62ee86070b3520be448882ea30717048e6872b08fa45ac159812a89430f142d191a88927128424943d5878a0f520eec1a503b945f60d285cf24293bde3a386e881db03b403648118b7647323e9d18300e11e5e77b879722fa01c420682031f3a46f43e98889102146f603885cf034a080c0ed9205239146d6012806ea3071c1c7d550db834a46d23cbcfb91dee01c43cb83f9080a3edc86d84bf23063f0a86dcfb90f2e0fe48dc47979f723bdc038820321b63de4012917d237a12fc2608fc31f1e01bc3cb884d0fb646847ce51bd9dee436c7bc80251f72478477b807104062b3c8be806f23ae1e647e187fd10d646f28ebc071040601bc2f091f31f3920ee25b85011076221442250db9f7247848fe8fab21b612fc7e180710dea3f047e282d907820cd286dcfb923fa3eac77b80710406436c7c78065022a058c17483031f3a3f0c0d285cf00a607743ee87fd10d646f48ed84eca37b01c410191d6a1b701c40288f9d21b616442c385e1242643ec7e150db80e2080c8de91f300da03cc7a9806323f6436c8ec84111f6d47ce03885cf04061e643cb87fd109a21ac3ed91fb23e546f60148fb7237a104486d52058b9e470a8fecfb900e247f425f86fd1f8547f67dc80710e063f047e2849d0ae613aa8fdc06300e20fdc208844f1f6e3efc8fbc5a30b9619d42f451f3a3863d4a8f3c0f900d9478603885e3042147660148071040621a4426879723b201b28edc49d21f5436e03882031bee37d490683f70aa612fc25d8fc30a3e17342248fbf0cea3f142b984f10936436c2028fb6a1b701c423e849b23e63edc2f483c50052436a8ecc0f923ee3cb28ebc07108223edc2d183f90b9a17a437a866b0cf619d47e28fc11f7a3efc2dd91af8c0e1cac3175183a30601c437a8fc10b820f7a8c1c071093243ee37a8fc0846308c43cc4fbb8cce43ea408c78f00de481403947a18cf617a22c1c49b220101c603883f90b061e8477b805f1f76082c91a8f7923de3edc1e285db102248ac04247a19f3a07ac7ce8053034a3eec2ed807107f21e847c7806523c6482c8c18fc31f7217542018fb723b647648ee81da8f433eec03887a11f3a0bdc7e191d71f72100c7db85b700a606941fc920b235e3de408591db23b201ac3c88797111621343ba87db03b616042e98fbf089e3d4c8ca91faa3b33eec2db807107f247628edd1db1f39475e3d082e91f3a014c0d28fbb0bb601c41fc90f5097e018c37786ed1ea6162c2fb865523ae3efc12985d303b521863ee85850ffa21828ddc06523051e867dd87a10b6e3edc0148f9d00a606948dd80631ea603cc12981d723bb1f4c44491c78f1e01aa247c48f0a3d46ee0388fbb0f4216dc7db84031f723e7402981a521ea46ea3d0cf9d00a606947dd807107f21e847e185d503ba1f4c444878f238e3ee42018fb7241601ac8ecc0f923d63cb28eac44d0a3d471e7ce81a500a61e847e185d503ba1f4c444878f1f76471c8ea8f9d034a014c3d091bb9f8617540ee8fbb23063e3c2ed807107f20fdc25891c70fb221dc3d887d311121e3c7ce805300d6052c07c810b23fa3cb23d0c07107f23eec2ed8f9d00a606948f18f8f23b23ee42018fb72376018c7a9825303ae1f4c3eb87d9111221fc43b878f0f421ec48f051bb80e20fe47dd85db23c63e3c7ce81a523761ec443b87d923b947667ce8053034a3eec87a91d700c647640eb51e380ca132c1fb51e180e2100c7db8f9d00a646ec0318f5301e6094c8f6806aa3773eec2ed807107f20fdc258814b235e46ea8ebc7d311121e3c7ce80531f7643d48e391d580c63d4c8e2c0f300d5160e8e28fb91f56160c90e51c984aa479a323c059034a094c0eb87d70fb221fc43b87a10f62052c8e48007800e03122c1d1c51f723eac8f08fbb0b6a1a6c7e28f9d1f76176c03883f90c8e017c1fb84cb1f1e01642fe85f70cd607847d591d723aa1a1c8f18582a38b3eec323805f21ea3f0c7d5921f1f3a3eec323805f23063e3c02c90f51f86176c03883f907ee12c47d585b5232e17dc0f09223228a3de43e99221111203ac3f191c502064762917c2e3057e2c328d7c04707c5191e7d58ef71f7648f40328063247616d47e0923900e23eec2db8fb708063ee42d98fbd0b163eac7c78f9d05da3d4c0f780530bb612fc374873b235e06942e9825d0c0607749178646a4773eec2ed807107f248ea91ecfab1dee3eec038923d1f82) (q (ReplayFast.packedGroup 6 0x4914925822b1f96492610282092492400a925c08315ce00ec12152498e0e4112923c5b1223e42ac1ea524587f640c2920d241248a105420d9015208a40c421b8a3103da3f92920d241248b03ec818524183c20fe47cb8fe52482400c102820b1f964114016822b0b4a173c42690dd10ca17a433f9030a4830c44176830b13fd478e92080ef23c5490e2e281cea3c7105480a91e320614906077809700be020c01d8fcb048608ac4fc523f84e227e291ec5c5039948ee20a921aa473107480a522b80760202914c0350b4a17a443290dd223e08a48cc5225a06219cc90fc44f209948762e7921f243a488e07f8080a43f00dc90ecf490cfe125a90dd031202a07b47b9910b8b9e442a90ac3f90822405481886731f6d3efe2e781f303b50f4601983d0892f3efc7c7448f892e123a909c2b301113f0621b8fc11f1d483611c91b98c1646e20a6c08b086e0532905c39f078548162b287f710a147f62bc91e0a3f70a9416e51f3855a1f62286c2250b350326286851508a1031e0648005018d478e21b8a04a3c3095c32151d389460f9a8e6c55b0315470e30791b9811e089a8d5cf8f086e203a8cac4d516d1464e2d4808b005e08bc85fc0a7217e44828c4c5cf03da22728c3c17b22fb157c0cc4137894a04da8bcc5d70b661a0c2fc5177886a4462407c80f08c90f4624183d0a2eb0eac1b1516f8abe065a8a4c05d010144f602c917ca26f0b642525127901a1eca88bc55f22270f040cf510f89aa2822885c5a30cfe17a443188071f71442600c80ae829b03140a683d0a20b04b408f4f8f805e3e3a87dc69b1ded43de33584648b5b16b41ea50ef900e077224dc49b07c943b62ad83a90315439e12981da8ef31de406250df807a16dc1f150c5854a0b7a44ec253113943062ec85fc8123024405750a18d0e17da7d7c5d922f522464488faf03da3e6a672c48719c91de68c28778901f209c40750918cfe312283dc08b0eed41a62519068a0a7017c4454fc98aba062a7e2c3a721211df63be87da9f8710dc8904fc1901e209c33f84649f7f428c7db4fbd9f6e168c0198865216e0f527ddc4d5168d3ee602b82530b9e076a7dbc5a30bd13eae2ef83f69f43015c12981db230e03227cec5b30bed3e3e21b91189ef316f41f14f538cfe19f47e44f2d874e0c1a6fbc42d003d37d634185f6913b03148c381da912308040f48fa08f531ea4004488b8bb60fda444c0bd0eed046e08a811a893f105424f488583d6489243fc061231121f60f7913c90f300fc8e648778b9e44da3d0c59f0f4121b603090de90d70184877485f8e3e414a42ec04f24092166338917690af014c8e146c9876a1b22426c1a321ed212e38991088e6f1c6488944478e6e111a424c5452215211e2db9126908b431454b417782d605da0bec16d02f9060e0b681828e531c4c39441b5834606d20dcc1a3037105e60b5817882eb05ac0ba43cf878a0f3a1e8c3c507a10f5e1e283d6830305b40c0417f82da05fa0efc1a503bd075e0d281d683b706940ed41d9834a076239fc7150e7d1d1638a87448e831c543a0473d8e2a1cf2421c71320f5202638990a08e4b1c4c39247278e261c9a3a1c7150e85128620084a08f8f20243e347bd90121ef23fcc8590ff1208e42c88568ffb216441147a58ffa1e923ccc7fd0f311df6426877c8f4721343d1482190fa208240cc87d1031205e44288168fdb22143f64605912218123fbc8910fed1dee448877a903b224440e480d913a20323f7c89d0fdd209e43f88268fd322243f4477391121dca302c86d0c09161642f8584908321742c2450190961402415c8450a0120a64238500901b210428047f9909214023fbc8430a0111b6415846c8fd320a423643438ff20d0a3bdc7f706850a8e3f482a280131dec00447798ef200223b9c77300111df63be80088fbb06ac8b747d98e3a45220dbc5ab036d1f4e38d90c083f707ec88b47d18e36441208fc171023d1a9e38e86a6844f06b4113474b8e361d2a3a7c71b0e9d1d4638d875083a306ac0e841cf8356073a0e6c1ab0399184638f86108e6b1c6439a47338e321cca398c7190e610ac60d782b0831705bc0c547398e321ce23d8c37920d91eb62ac8fba8eeb17848f146478756443a05bc71b016d13261ab8351060d05363cf880a80e3053426480711f7213048dc46458af2190a264c79708323ee4038c14d00e21c1c37d87011f563f0c7e084cb0bc2092618187d08487090c1a48248898b141c228449f807a17041f141f18cb21a320a6cf8f1f3a07c40a68fb900b201c42e78797093e0fe420a8fb70b4644dc7df85df0df61c047e18fc11f8a1a6c3a391d2896b01640d291ab22ea45e224fc14d1f721e5c02c80710b9e06946fa8df7096a0bdc7e1830d099213140f686451ea6112c227851f1f7e19d412a81db0fba1ff443588790c8615e430185e91f7a10043808fb71f8200f424f90e68c8b01c40f6879700b2017c2e781a5101912d602c814d1f7212d43cb805f00e219140f0918f0fb221dc3d891ab02963de408480390106191c7a9844f019e036c7df801f04aa23b2322c4b50f2e017c0389235010a3de401e8fb7078a168c20087ac829b1e5c02c805f00e210648ec8fc305ee07b48c787dd0fb21ff443b88790f6219147e287751ea605349148f78829b1e5c085814d02f6040c1e090ec8eeb) (ReplayFast.packedGroup 6 0x13c3c8878f0f2642dc86e88070fce03cc12990e724d2075c2bb904f05d206e42da82b3053640f48cd90508537000c2eb84170bee19ac14d83b5065d41460d18f23004a000c91d90150826428482840079ee63f9412981a31e4603cc0f582070b720094027806b0f221e3c403879f21ce16042b7903d000e49c2939d23b202949c63d381a31e4600947f281a51ee6013c3bb808b1e9201040e782b305ae04ac242904ea4d307dc2d782c124d149be02291bca4db0d8c935c69f056149a60dc87cf233a01aa933c0450b860b6c0e752658a7e11ac41d449b8822126a931c1a300e63c8a923c5a524a949162e2804907cd48568d38424a3fb20041db504d8c1e089a173c5a50b9619d4901925481db008c02780ec8007000c3c78807209a0b9c0d18f231fca12f602990da800712f40018f4905ce068c7918ec381f201ca339c04907c912f692290450346031479144bb897a12ec28f4003a48a41140d18f230006031620590308007000c17381a31e4603147b9804f00de03147b9904d248a41142e582e70f1e467443988690cea47f42f440c58202000c8269245208a40c433985cb05ce068c79180fd0d1a29bc1f48a7f018a40f490a8869233a491c03640c581fa19cc0398793104e1354233400383463c8c7618ec1000200840018027005200947e590151f1640c493192651ee6413417381a31e46095c06291850f2601ca932c5c50896113424983e6a4c7068c07e8f22a4c30b54098524583463c8c92280fd2061497e2d8923aa0d3011c834525d888649664108828a48b068c7919245248f014c7f25245a09a0b9c0d18f23248e3e2c012924500d5491e81881a31e4648e4923802700523f2c80a841321c548e60d18f2308120ffc91c903ca48f413417381a31e4601b4922c78f100e436c7f2522f848202d28eac44b23a9436e2e990daa43b04048ad51e3807e02d28f0c465104e1e4a8dec2070b720b540e7519b881240c28c5c5b11f85446e1528308a0cb01b47e0cee703b515be2ed83d3882e17f2173c1a31e4607ac7f241a387a6068c02f841923e9068e0d181e105ce400c7f2856f1f2e016410590450b9e08147e58f49005a08ac42687c9100e439c90e41a3834640c220fc4190109068e1e981a3007a107c8c541a39e9203ec2b78f97202a0f14017843723c221e47b9808b00aa017c2b78f971e9248d40428f8b0076042c7e581a304561e6e3b9879b014d21e608180868adf3d241e9856f237a405443c83f9084640c482280fb1f8121e67a483d30ade46f480a919b00763f2c1219065045640c421b8c148adf0b9c80181e1040a082c7e590451fca169411592550f921f3440387e71f723dcc818867f01f6478c14b42e787a64964173856f23763e5a2b7c13b206215bc7a480fb248a496418882091f96090c7f2830b04560bb451d456fa48a0f4c92c8423062200dc7f282e70412446c7cb830b05da15bc80a912d083a413c9178f8a8adf496417382091f9600d42d892451fca49742b7924d0faa437488f9253037208a47c582b310f10b9e17392459fca491c075925d0ade015c44e808b248949760f48fe485cf0f4c1739259a08a4964818525b8afe1f22851d121214617a292cc3d308323f9410083d30e06413c89690150ade0ff433f84971e9200dc8858f7300b61fd607f80828adf0f4c7618ec10fea411438185cb209e41442b7904c8feb17241e9842320621fd40f081f50bfa16e47e547f587a61fd47f285d3209a46ec2278f971ee60164176925784a6075a3fac7d7230a3f941e984230ba6413402f91bb089e3e5c7b9805904a603dc06291f50fe94956016822b223d494e01982bb0371493602c82ed03b948760ed91e31ee5486e2e181cea3c310641e94579883248d21e9cfe50af21054926904507a6478490e921a8af3017c8f085791f96494601d8084a49f0e04846524da3c2017c2bc8fcb0076106c04243d3a3c2017c2bc8fcb00760f4a8f0c5791f960824822903d040a4782925c5b90399491e0818f72a407437443285e8a17f11bc90145798af2041485f81b1207a3d24121822b248e105485f5247a0622b9c20390df208942fe80a80350b6215e4075903d020604147b990311e920fec1158437011642fa922c1051e91490601a85b124760aec4098781037148ee24183d4a0cb078c7f24579a07a15e4010803d007600e401b90151f963e2c7a4848304564194920822b248a491a832c3f90836491c0fc90448af315e481e923b1ee641940f09148a0cb01747f2911b07f2105420d9015208a40c42d185cf0cfe17a424b88651e9242dc046922909423f2c7c581ab20c948ee2bc80b92236106c822923b1fc9492602b82530b9e485a3fac08b1e9115e63fa8f49006e017c2bc9045244b106c04145798af2173c7f251e18e0e400a2bccf97244a3dcc02a92491fca12c402f8f73207a094c0f6923b03b63eac3eb904d10ea19d48f0857909ae21da91dc3f9247549269128f73249240c407b83e91411492602f87f5243e3d22920c1e1010d48963fa8f49006e016c9128080a43b0fe402d841508364054822903103da4872912c7f51e9240f49208fe507f249247e581e1082a106c80a9045244a173c91452418fea3d2402d921f806e020a850c5d72141478e12a921e8feb40f48f18f732482016c92587f52029492e043805b012e)))) (q (q (ReplayFast.packedGroup 6 0x8b49865315a62208bc1a5835d048a4c44992895b0b1a4c7498a931aa64b4c94993532982e205cc990532783c2354c0f181ed1a9e492c6b2532582e205cc117931d263610e48748e1d03c601c2991cee700d94c860d5801ea63f0e3c1db531d82e205cc4ba801ea6374c6c21c84351ab14c6e6ae843b1ca54c6698c81e303ee346a98ccdeb03d6345a98bd31703f207b46f553179bfa078c712531186960d74122817102e635a4714801f03561634700822b03c6256c9888e61262b0f8c989c41508260842988c34b06ba09140d58e011ad208ac4ba930f886e3a0a901c1f924062132986c17102e6259c00f530b845a353a39bc53b07061cda984c0a502f1295652a84d914a14c1e2de85bb09494c1629390890e4d4c0e0d68262a60305440ab801ea5ff150438a816b0a521fda97ec6270c42166a97dc6b90d7e166a97cc541202a43f42b252f78b22161c3655015872e405297ac52925d24bce8598564a5e314a497490b30acd4bbe28a850f09994bb60c192eba19a1592974c375013605e2951c71325454b9e1a48345251d09ae333826784d60d4413352e581b61964134527580c60fda425c52524ea212a971c75b25bf195c96f52a3a5461c9a970c4c904c94b7e1d7875099db1ac43598ceca59b14e496652dd8a4e202296dc477023d4b661bf90b8a5af18f496ac39d0a921d0a969c5e70e210b1e1b781b306460b1a968c42d01294b3e2df81cca4f3048493c52cd8eca42e28dbc591236d4b2e2988726a5930b6436351538e2a1b4c15091530e814b1e05c90d4a58b15643e84cf18e2a1c4c67852c38c7a1cfa80ac54120294b06298884aa57f196406d8450a57b11ac26984b8a57710b40678094a5731b7437192b78c52188c2cd528b8a8a4a2a95ac3910e814ace44c90528d6b0dcc35a8724a56314e41c2854f0eae0eac85c874f0ea2189494b5277870a49da954c0ab25514abe10e80db0cce0ebc13452ad83760b72955c63d0e854aa6054801ea54f06ec10652a5884e2032951c7f9112d4a86367813b06154a7e2a490308ffb1ff421e529d8bce1c3a94dc7f30f8549de29c9276a533195c1d78264a09f1b4c3a0904f0e154a5e2ee8134a52b226c3a1529385564a46239811ea51f034c131528d8f7a20d2443c78b110d49de3b09276a5171b443a05289847e4a1e2df81cea50b0de429a86130e4d4a0e0dd927f25031cac120527f83760b7a93ec4db0d661c3293dc3f10b3549e635482e0a4ef18ac85c5275912e208c2b05251840a4942939c4d50ad149c61ce874124c7416c0c152598d3a1b2a92bd1d102ed494e2d9862f0b1e17da91cc89f2427418440451eb86ae09028e2c351048146f629686af0e49466e27d8442a0a71abc3d85051a12a1c92827c785114111a623487f6a08b20c4244448d891a147a81ec6d90e8140c61cb90158da61d02801d25908793f9621f88210f7120f641e88a28ffb1ff444b4fcb912a20842214f97847e08843174f73894a3d260238f789e4716ec36385950c5d222609d86cf06111f2e2d892548b5b106c829457f809e471214dd2530f9601ca0f7c0fd00e5001e01380f92276491a001c007089e000a0d1c5cf0b4a031633f85e88187121c2d6400783463c8c7f28007018607940f780451f95030e2bf81a31e463dcc02780c5202a00a4444806d0f1e201c7f290e7018615fc0d18f231ee6013c062901500522224036879121ba42dc0038fe50aee173c1ea904508fa49bc14d8fca818715fc0d18f231ee6013c062901500522224036878f100e3f9406182e924ad030e2bf81a31e463dcc02780c5202a00a4444806d0f1e1e7c3c890b7000e3e5c818817b200615dc1ea847d23823d2404580c2a00715fc0d18f231ee6013c062901500522224036878f100e439c7f24f97a00615fc0d18f231ee6013c7f28f9705da2212818c007022a3e2e032815c91133e2c7b9457f818a40540d18f2307fe40c20fdc13d0eed03160038fe503463c8c7b9804f008e07bc0fd903d083a41142bf8fcb004e22240628f8b834603cc79148898f1e201c42e457f800e011c0f781fb207a171424d41ef800e3f940d18f2303ca07bc0f98fcb200646f482241fb800e3dcc0d18f230afe411481880f5247207ea2bfc1a31e463dcc20680f303f7498c7f281a31e463dcc3c7880703f6217482240c5818a01b214dd213037107ee2db8007008e481a003cfe503463c8c7b9804f1f160094003900303de07ec075806b0f22051c85b8f97053615dc2e79045237640f41f290150b6e104c8f5810687cb0094201923a85373dcc0d18f23009e3f947c58025000e400c0f7829a83f73e2c0d18f23000e400c7f281ef004a3dcc027903101ea01ac3c7880721ce3dcc0d18f23009e3f947c58025000e400c0f7903101ea01ac0a38f970f2242dc2bb85cf208a46ec81e840903f649ca0a3c78f0afe201c3c881a5249a0bb4085858103ae22240a341fb83f641140d18f231ee640c407a8413140507ee0d18f231f1600947f28007200607bc7b9804f206203d4035879121ba07ec7e585c500921c0c383904f207a126420883e4853740c407a806b0f1e201c87340079f16001c14d90448ce71714339429b9fca068c79181f3004a3dcc02780f323ba3ee2003cfe503463c8c0038fcb03ca00947b9804f238a3f940d18f23000e3f2c0f280251ee6) (q (ReplayFast.packedGroup 6 0x8fc68b81f905ce34dc30381ef0d0a350a0f7c5bd0c65029e002835d02e20d2c0b981ef014e342c69185bd21d208fc68b81f905ce34dc30387011a76350c39586850c61029e10184cf000a0d740b8834b02e61c1c38086fb094243a411f8249014e35c4704800700a638c2124c2031aea383400382e7009e3b2c2278da6814f05cc0b890e90406029c4088d791c22001c0299310814f05cc0b890e9040609246bc80a71c210926251869b02e605c487485bd04060d2c1ac872b0d8e0b742c4866b0d0a36ac85e85cb0f2246743d388690bd216946a78dad0046460c08585e11b92132c1244dab840635b40538e048943142c28c8e3d1cd239cc2508e6c83df133c00283cb0e0e1c0437d8dab040607ba6d5c50b0a32347c69d8d431a7e12862dd88110d361cac96484a683df00143838dab094242dc43291f703de3b0a6d5c0290df61c042d18791233a42dc43483d523ee11f47678dab0b9e46bc3428ed926223b528d7c0290b460f5423e91cb235e3e3c6b84daba33a21a48fb80290b461e4485b83d508fa3b3c7db866b0cfe36aa767cecb1d9e20447634dab8bbe181c8ce886923ee1e3c4038791216e168c8e5885d00a6076c125844f0cd236ac3a38da69d87357474380ed2661128610180290b4612841ea91b108fa3b0c6ab8f8f1c813b0e7618d49241e35c285ec0731d8642f28e5c02923960f5423e8e8b235f16ec9888ecb235e3b62988c8111c7144de0b8850b0a3204cc89b8130a61705c40b784c102bd45860b8817322c144ce2b983c103313ae62c78636989b120c626479990261e647614c358b6637d20dbc2ef1869001600293111d7234cc01d834b06ba09140db8e611ad24c2c741843715d13ae60029311036e39846b480212676380402291331d56080c2029335089e3ae433a85cb092e3a0a99ac005262206dc73080211ad24cec700804522663aac20282031b3a03b43c890b71f1e3a0a899ce61261e4ce4899530f83d638a2899ce612676380489987910f1e42dc40393370b72176c987841721ea17f400182071c524514724530f9b7e398474d930f07a144ce07c913326364cd474d533b83ee1f2c3e7919d1d864ce61ff8e82836f35a40108049007a4c2c7008d3303ee03e40db806b266f014c7145335a376377298dc05100d544ce76184091d0506de0fb87910f1e4374403911f0aee38a402990e721b636742278eb8800b4c441a5835d048a001498d834b06ba09149888005036e08bc1a5835d048a44cc693532f89320b9298dc1b7007a08bc99741b79a1600f401d930b265d00160029311004205c40b98d5d0cfa03f40db90e91ab24c6c2d483ff101e44820dbc0051aba03f433e8067036e4c44010816f2616353c2d581f7266a1f343f3829d076a113c0838194a66b4c2c88f8d4ea17b03f46ae4005800a06dc9888021217a10e498d8e7d0092080c999c071248e1f3c8ce844f0afe364285ec0f9045e019c0db834b06ba091452083d7889e041a053d2470f9e46747614005836e4c441eb81f70b5649543e7919d0f9a42f407c822f004201ac002804f014e10e4998c44f1b210f5e0db822f06960d74122817102e60f5c874932fa6362ba21ebc22f06960d7412283d700e219f463e86871c21464e21d9192836f0d741a98265036d4cb643890e122414cae86e87e4a46303f407c8d5c897b39941ff8e8687af10e403841b787ae06dc25e834b06ba0914918531d8a864bb2918d30b00e244ce21c8ae898c708c403641b798c60f5c98c85ab097a318c1a5835d048a4c441eb91330ce2180c98581b70f9a21bc30f84391a4e12f41a5835d048a4c441eb91330c064c2c33885ab036e1f34437861f08721f9c07c9219a6560a5a25ecc6306960d74122931107ae44cc98580211a9e342c2d581f7223e1f2440384bd1aa5318e1a5835d048a4c441eb91332616318c6a7921903c6354a90cc5ab007a19c430180212462447a631d311007a0d2c1ae824507ae44cc33886032616486463185ab036e48c63e6886f2636187a631c03d02e605bc6f8843b18c6305412b807901d2360290cc03d243237c421d8c6304aa37aa90cc03d03c62ba421d8e18a2674c2c6b68e052266486469b803d1cca10ec60a81e31c5948666b6802103ee06dc3e687cf217a46746b680f9243235b2899cd6d004207840db87cd0f9e42f48ce9133007a34dc07c92199d0e10e4053800500d544ce6b68e6508762ba21ebc34b06ba09140b8817321d20f5c73292191ad90f5e0b9817121d24c4401d802106960d7412286030ce20f5c8998d0b1aa607ac9185133845e44cc21d85a910b2318c438825521c2448468d83ff1c3944ce1178d231c3209540f58c0a87af19c4022803b02e605c4874802103c2070498e822f07ae348c07c8e1904aa174c02982972266076a992c40b1ca50f5e117843b0b5221646318b9f18d621c412a90e107ae04a46d8531d83c219c4301803b1a16354c918c2550ba6014c91881daa6234ca4988834b06ba09141a9826526164c34992931d1d720954714531da61a4c7421c8e872657095470e5325a61a35b412a8d52a6174c949858d68a64b08ac1178e00a62b4c5412b82531c594c5628e85130a1614646c28d9f84aa367a988d32906a60d2c1ae8245089e098c988817102e64c9498a801ea64f38641298d8ca64b354c6a38d4f04a6) (ReplayFast.packedGroup 6 0x349c685835306b2348c1fd84371a5643d48dd8d3f061e345417b8c8e87a312f41fc80070bb60f4225ec1b500d6349c68580070bb600142d981710a1614640b984bd0c0e1a0c3bb81ab21d2007c691804507a218cc21b8d13082e06f469584a718991dde0028007097a1a0c30385b306ba0d2c11f8632897b06d40358d1b1a4e342c003835d02e20d2c1a9817304ca34dc12a8677097a43a4209823f1a2e08ac63044bd9a4e342c69184371852326c2fa8ca6836b01ac68d8d271a16001c00285b306ba05c41a9850b0a3205cc0f081e92632347c874926f0ade348c68984a71a5610dc241917904ca34dc12a8ca280d7001400385b302e2142c28c817300d607840f581ff2632354c70e8e1521d249bc2b78e19094e36c4710843709062d42035d231000e00142d9835d02e20d2c0b9806b1aa6014c0da84bd0af601b43c7880721b61ddc6b644bd836a01ac6a98053246205c40b990e9146a09246b6806d1dce436a0dac06b1aa63574918817102e60ffc6ac90e9146a09242fd8d6c80d748c400385db000a16cc0b88173004606d41fc84bd21d201ac70e8deb0812388420e91bb1b62372c02892691c6212641ef406ba46206d400385db097a28d40118053101e3a1c2048e9f21ea46ec0358ecb1bc21e3c2ea82f721dd28d6003857d0009203e01192310bf512f61fc802324620f4425e85fb0f3338741ff8e188bf7014c8ee90da87a300142d9835d02e20d2c0b986070d0618cc2fd823f037a4c820dad231000e00142d9835d02e20d2c0b981b507a21dde30386830c6608fc0d5801f037a45e21e8c0230bb605c40b987770356007c022879900a601b43c8878f0f2642dc403882721b63a1c7328dc1086e030c1e88ec71d3e105c87b906a8f3338747168e190cee10dc8f080728eef008c3bb8e1d1c3237ac3e590ab23151dde011805300da1e443c790dd100e436c70287cb1cc906d691880070bb600141ae8171069605cc8748413047e15f40da80530eed06d60b9817121d216cc0da87779c3a38b46f58677045631e43448e38836b008c0368793104e1e3c403879121ba05cc0b890e9034a436c702822b036a25cc4b88b9d003e011c6e085f7024619ac3bb809908ca3a1a2bec68323d1001e003835d02e20d2c0b98d651a5e39f471280f903d615f475787991cba43a411f8dfd042208ac1eb8a288f3315f4757805303d603e4011843707fe01b43c8878f216e201c890857703df215c0f7457d80a607ac07c802302e205cc33b825521b61f5c3ed87e7233a0a5c036822b07fe37f48748e5c8af7008c0148d5888630f0c0cc429da0ce076a124c0270046353a0f7c44f1b31029e2eb85f6800f00140538607000e0fe41ae817106960d6428c817302d216f4874823f03de342c68b8d270456101c07d8d2b0bbe113c7d58107097e22d42cd83df0c6e1adc35341ef82e605c4003816921d2029c101840b1aba467c99940a7800e05c40b980a721d205a60b48405264905a669383fd1a45029e003816f014e342c69b8d171a4e19d411581f9248e101c07d87cd1a561f9c14e83b5033215cc6a140a78406102c9188d5d1d0e01c433a822b248e1f343f39218800f15ec0f78203014e05a491880071a1235846ae867f101e353c2d2802718c61e443c9919d216e209c43485e90b9617346b68249097e3eac208844f1ab2119c232810707aa148c218926514fd001e0b98171000e43a400285bf035607bc01192310af6080c053801f0afa181c319862f037a1e646ba8791216e372451a867f1ca63a4c061872b1d1528d61eb8a348f33178c73c8425212115f605381ef2462001c2be867f02e605c40d5801f0af6080c56c8b57154606f40528af08afb05cc0b890e91cf23a1c72986751d85001e0f780a70afa35e4003457d83de15ec10180a71bf201c433f857d1c0a172c24b8df108222d2a2bec0710cfe029c6fc81ef246215ec1018d750f2242dc7c78df108220f5c537457b83de029c6b8820302e205cc2bd8e79000e37e48748e590f323e3a003c203000e0b9c0278e9f089e36522bdc005014e07bc6b8866b0406178c0b78d791d1e1a442bd8e0500e2172c24b8df1082215cc0cc83c1042515ee2f1800503de029c6b88e8f0d2219ac9188d790046080c0b88173035643a400f80451d8639946db85cb1b5617a42bd857d0b4239a4395930b217a373c028931b02161e447678776a17b16fc0e081bd0d8e165431b4ecf95a202645464dab8046219443490b7233a4c6c9858daa9d87008c1018ec310ca21a485b919d1f1e4c6c9858dd29d8747dc8d58e869d1f19ac9188d790046080c0b881730c0e1a142ef8d750f22467485b88691c2206ac2df90e91b92166c7398f8f1f6e030c2e68e8b0d363a3a6e4c17102e606ac874801f008a36e47c78db69b5705c40b98dc91ba643a47c78dce9aeb008c076806d00a24c2c6ba4d798406001c173804f00a24c2c6f08d75889e35f26b8d2310cd6080c6b08d5d101e353c0138c63233a21a40d18d5298c701b40288c62901f080c0b88173035643a400f8d590042203c98d8c63a6163532407d19d10d23edc2e78d528f4f318c7db41ef901e34dc33a81ef1a46342c3d38d26901f00146a1868503de348c6858d270cfe10dc07d83d714e91e9e7c7843701f6203a250c1f9248d07be685800506ba05c41a5817321d2))) (q (ReplayFast.packedGroup 6 0x26541e985d903c216cc6998bd9000e002c0e7851306a645e486084bd1a761d4419383ef0dd90f4e2ed8d3303c22f64003800b249616cc0e781ab06b214641e9843105ae1a9c2cd86230bf126560f5899488630d4c28981e10b660d2c285816f0bf21a242ba843087a707842d983d297b301045ec4d33910a4c6225ec5b309792f662df823d039922164428b8f801600dc003488580be0784040887d820a001a002c0051d051f7612980c18182471a14dc02301da022c060878e828f07ac12982ed0afe3b9c0eb40f586ba0d2c0b980af01660104120400582e600146b4814700860d7407a834b245d051e07a8e011cc216c401a850b028e36740028d69069605cc3ee80eb110a34cc1ff804f10fa01b42b78791045242dc86e80b507aa06e401f847d056636fc14d83e50186392474d8ebd0c6a42e40b79132910b0d741a58173006e48ba43ec0f503ee38023eec0f5000a35a41ae834b048202ca2b7c5b1006a44ec88f414781ea00146b4835d0696090408080b281eb00146b4817102e606ac020801f009a051c71480051ad201040b9805f00c601946998d9d1bba03d42b78e61005202d4114825303d6442c0368eab0f1e1e4c2dc85db100e1f9c0eb829705da19ac72482070bf115be0328ddd00c6367402f8d33009a051c714835d06a605bc2b7826304a607ac5ec8c2707de30b40a288848adf367407a8ddd028e38a40028d69008207842b78eab0b9e21f4724825310ba19fc3eb87db0fce467414b806d045200943ee82d51b7d15be6ee8d9d1c520d741a983590826081c1318e49060a094c1768c8c828f38a45c7804d1af234cc20583ff081235c47558e611d363774031841d1b3a36fc07a80250ade0784103931b028e39222b7c5b90add35e602f8b8f800a35a42c0c041265100162c08d9d012e018c00241e583ca01b2509cb8f142516062c08d33012e017c00245819c5207ac04b858108160ffc7558e610b6e481c00580048b03022c078804f1c5216046ee802301da35d63c78253018116067148023009e4c3c6b880ed0f221e3c85b8d75100e077417485809aeb15dc2e785d51d563b043ba84131f8639826b8c40b08123aac8dd8e9a8b0305c40b78f8a818306943cf880703b6075c0608581027a1dca6b6c25314a52e3e60a809b171d35862a481829ab3167c0f985e88f4f05a43d38e529a9f3a1c86d8e1c9a9314d41bc87269a87417c1db419b82de066a69dc0071a8634ec02f81069a87001c06a8d3b82de065268fc1eb04063892685c51d0a261142684c87313ed326e99582969817094c605499583fe38524c7c255246e436a44ec007113a018c687489d9a1621cc003804d0116346c44e91891a5d2276003806506a602e41ae82631a36094c44e8d1f034a3454685808b009a002c1a58d09131e16cc64d823f132a073a68fcd151a360d4c1ac8d1f060a07a41768c22932b0acc28585190ade49bc16b8d2b1a2612a469d8485021600ac4ca87a98f5204aa64dd24b1935342644e80071a36094c1a980b906ba098c685800b06960914699924b045e326e98c8c0a913b346c129835301720d741318d0b10e60d2c44e82451a6608bc0838a38913b227405c851d0a26326c34184509937001c1f6889d0b66176c2fb489d83c2001c68d8d0b011621cc0268d2f0b9e22724c7c229131d31360b78196931f08ac9678d1690e721cc4c792311a1509260b88025049249846a4498f90e603ec07c8d2690e7001c02d88731a8e03ec6c8487381de03dc6ae457d806a16c42be87ca8c8b022c02b889c8afb42ac89044bd8d1217e2003c4bd101e12f40818006897b0d2c1ae8873047e12f400380050afa263c98a879d262e29fc1158c6309421f3c87086451f1e4c9a322c0fb0b7a00f462688b50c8a01fc1f14c639b32094c7124a7f9bd6094c6c0498f8afa0d4c1ae8263069621cc11f8a7f12ce24dc052898e94ff12f42be80fb06a60d74131834b10e608fc003800502e205cc6268a7f003e318c98b8c9b045637c41fe8dfc993728e403c8c0a98c714742898b9c989b05c40b9803d003d29fe25e857d01f60d4c1ae8263069621cc11f8007000a14740b8851302e6007c53f9317173b1e742284a7f94fe2e7403c8c268afb0d741a58873047e12f400380050a3a05c428981731aa6351c6a781e308a215f400f803d1ab231343ce910b1ac915f600285130a3a001c25e835306ba098c4398d4f1aa6078c6a380f704a611441a5823f0b1a257445c807f1f56262c626912b18c615f46b24c6381ee05bc203867f249235841da84e3033131366ac879d07fa35925ceca6b1432029451f4a7f80fa01ec509ca13146202945144a358cb20992439c00702e205cc43944bd800e05c40b984bd10e706ac01d801e897b12f470e8d5d000e0d741a58353047e01c411581e30206098c6c88253181601e498644bd9aba203c6c880ef0979203e1ae835302e605bc0748777889e0992322c17102e6256c00f44bd9c3a3574003835d02e20d2c1a9817304c6364412988b9003e00ec11f8071045628e21e8c2bd1819029e2d98683014d06d60da8e5907fe39e20dac4030812394a035c23f0b1100b62a49270800f0d740b8835302e6001c0358d0b1a4e346c07d81b5097a0f441328d3704aa174c33b877721d2345c016822b052e1f943f190dd10e6191488f47779a36) (q (ReplayFast.packedGroup 6 0x134053889d02020134002802101da34ba010c04d113a00148eb81690041029e010804d113a00148eb80a702d234ba053c89d2296002c053851d0a26203c2284021809a227400280211a5e051c0764021809a001444e8d2723ae348c1e9867f0042074468d81012216343a010c5a30016008443291f70bd234dc2e68fab097e34fa0e8c04d22962272010d0dd216e168c010803f00820f546898d1703a206e21f2d1f5000d0f2e01a85b1223d03060b8817312ba007a026c0c1000a1474289804d000e018c0fdc1fb08a1068e031880e809b01340a3c06307c9013602683f9000a0304076c5db0b6637d4685404d81da01341f2814700a6013c6c2414786a6068c1ae82630aee05cc0b8804d003e06ac8b080ed018200148fc83d3028e1a0c1e58d8d1c3237c41298027131601b41f4878f1ce6201c77b90e70baa39b21e5c3d30346030400281ab079600a4036878f100e176c2d98173016a08a42fb856f07d229fc0ed81d70baa0ba43778e0c879705cc1e58dea809b03b4060800523f2068c1e98173009a018c0fd87dd028d07ee2ed85b30d060fb42fb41478aee07ec0a38e531a9e00a499141fb82e638141e58e64828f05cc33b8995131e37ac2b78e1881db0014060851d0a26001c03180ed227e2e72076c3d30346001c43980ed009a001406085b300ce0d741a9806500c6481c13181070af601b43c887a703f6354c6a68d47028e355a0fdc35906a60c140b785fb1c32372c6c283c5086e022c4638a2503f6298a2fdc7990bf6373c3cb8d7c8f4f001410391791a151e6671e8d890f2f10dc6b645fb86a60d6418882ed028e0c146c6843714c503b60268d5d00ca018c0118e1d1ba603b46c881471c8115de07e87ce8537176c1ae8353053606d622782628347002c00380c1000a147428985db034606d420b8c3508a20f96080880e836b014c2ed8041007e010c0108011000a16cc1e981b50bf60f946d68db901fa01b42b7878f0452201c86d879d1b810f9602181b500a6010401083d3000a46d43c8878f216e201c86d879701fa15dc1f28df91d3e15bc114879c8aef01041e980050aee16c40ed8e0504960a6a3cbc07124be39e214dc0110b660d2c28586070d06166c334829b0c5d17ee0da805307a600146db8df11ca603f48da85fb24d21e3c7328e69100e181c2cd869b1cda175442b844f1b1909264fe812913e5068e0d180c10bb6002c0038041007e010c01083d3000a14742898e191b6237ac2d88e1d01fa01cc3c890b721ba48ec1ea81b91c4204a420b8c35143207be08084508347002c00380430f31030603380050182068c1fc91d702d2068c060800507f2475c72e83ff1cf9068e0d18e2500a60304002817303de002c3cb87dd1bf907be0d180c102e205cc0f78dfd0356010400f41ef8182068c71283d300a607bc72e8029049201b43c890dd216e019c0d885b10f2e08441ea81b9007e36ec0948a8c8f2f07bc72e83d302e609241e5c9950add092607e8e7c83df0f4c0028173008602d48a58229047a37f4712802701d6014c03687910f1e4374403911f21b615dc0f78eae83470304033800502e6068c1248021004e1e5a124c1a318c6068c1e5885d07a605c40b9824921d201c47438e1d0b4a2212124ce190f4e014c6c680f300da4c54124485d87a621721e5c1a307a60f2c42ec04d00c6217470e43cb83460f2c631ce1d00a60f4c227885d9b2203cc991885c8797168c1e581a307a61e9c98a8c63009e0924684c0f300d909263c7919d100e21a47df824898c73614743888580a621da3d3c067101e3a1c07585cb0cea387402987a68f9f03cc6c841d182522a620d1c0fd07a601cc06087cf008200fc021801103a20f4c8ce8869110a068c8ce88690f2242dc1e980051c3209246d8867f0c0e177c0618fb71c6217342dd8e350d36166a0d1c3d3233a21a40d148859be237ac2d1867f0b9e17a23e7c1d101820f4c0b980b5229608a40758885109a1f3c8ce806d00a6013c0808d84910b452c075800502e602d411e822907a637ac33f8053131e01b4702878f100e217444241d18182019c0028173004200a4013802503a216f48eb83e7016a104411e8df91b5a128c3808e08910b113c44241d19be236dc2df8bd9047a074416a82148f2f02d411e8796932b08a405a488582e636043eec23d01690a6e3ee829b02691f76289835306b21464353872b0e9d0fbe2d191208537181c3a386850cd10306003806707a6018c0608211020e3422124ce251c5a47dc70c40c180ce001c1f7821500c601940268873049203046cc840b1b2103061e980c10816374c6ae8e1d0046022c3ee40c19aca37647128c630046022c060424980c6019402683d3049235946ec8d991c4a318c14d424987a6002c026806500c603b428e851304921142076cd911ba6357470e80ed0046022c6ba4249802e001430385bf0bbe166c0318065009a0f4c33f82491b0a35f46a385cf004601b43c7919d100e21a48d085e91b4e168434d8da28493013400583d301da1e443c790b7100e3ee46a98f8f1c320fb487140ed80da03b41244431a1861c9a1f7c00700c621cc03383d307de318c218806307da041c5174431881638741298d9087df0d4c003806306ba098c56343d3800a0f4c68f83d3110a078444e8d2f17b207e468b43d3910a07846998bd9113a) (ReplayFast.packedGroup 6 0x48416e51dd8bb21baa8e9c37920ea1ef495951cb801a03a223dc47b0a3d471e2a3839d1a3605147e451b58732440a8d7c39b251546ae02e8162a35339b459d51a3806e08fa8cfc0e704c5462e0309114a0b70874131909d017218ec82d8d60a313071c407518380ba016c0c5514b80ba452489fc00f02c544ee00980aea26f1c742cd51038c7a388482dd05b25a939b61da91031cd944d62a28d74a26703ac0ce512b843a4302885c3ad20ed36363148d8ca20703ac87b821d033a43061d690c0a1ff42141ab82dca1ef09f458250cf8aa60eac37290cea1eb14c421c8726a1df03ac0cf50eda0ea1ec471ec1211c792d26875816280d301a45a450eb854e045416e50e986ae0b92873c36d0e49437e3728752a19f19543a944fd89fa1d02861c2d70481430632c90ce8e7f1b4c961425b84b61cfa6cec3811b3a0b7285ec1bb048508961128e58a15710ac32d8610a123025c0bc50818e560b8a760c6551d8141fe1b5857a853b016414e50678086129a82fcdcb1149110622b83cd0881413e1a78e82a07b348c7e4d05b03012226691888903013f0e0d78e529f7f195c05b4ec787223b1a7ddd2d5258e35827dcc43b1fd53e2e04b87989cbb199c72e4ee7869e0b72767c71f04420d8a710c5491c413b2e31d868c9d8f223444c8d151b953b0e1ab82e09d8315643a84ebd8d5235b2739c0e51ce50d0629a872684b70d0412d82f89d5f0e640c14eaba0c21c9a74fc171054e41da071c53506f23a3c0bb40dd81c6037274dc0bb07323722747d0990f6136ee2878dba987f0c9461f449389260b82745c6c505c13a1e18d8b2a987f0c6c61f4e8386ae0992166c38106ae0b3411f4e7381be007a736c29516dd14361ab834906ba1432734c35706920b7a06ec0dd003d399615486a69cc30b7c1708045039939761d790c89cb310ac3084e53854e007a724c38120ee423c154859a8f2f0ddc29a87971b5538f635482e49bb31b8c6ec4e3981c6099a71ac5e10ddd38c602184248a1b423c28683629c5b19542ac83ab25721d4a714c1bb0421389615483629c4302ec0c14cf587b21b0c2e34bd197a215ec67a4e1d85520b9270ccd9d05c938561b1908f0442166a6fac3811be938360e382429c13010c1f34e058032058a350c6a10b35380602d83e49bfb08741c0800520fe08fa6fcc1c5048537d61208df185920d8a6f0c55d07621d4a6eec6630b35376636e859a9ba711c42524dcf871642226e5c78b076d37262a381829b830ea41b14dbf8376215c16e4dbb844218426dcc1450a8e06026dbc3810376215c1724db18c2e4b2a6d6c1c3042d36ae29a92e89b4f354c0e6803b0849368e421853521324ba26cec357048d366632586510b3536560dd82169b23154c2284d8d8702071c329c21d0481193632686530b3536261cb904e9b0b1c5487f4d598b9e35626c0c36d260935f60f69248892f0ff424b4d7987fa442a6bac39b2555231e29f88c681db16bc0764d7181de464a6b6c38124fd0b9e0fc82e69ad300fc0484d6580c248b26aec4df1f751fa602b90e68e2f0f243f4446d879211b2151c1a90545181638b86049a6f0dd469b4d238a92348a68dc3971a351f3e1bc87ce8d6b14b435a40c38066030a24dc0470935355e0f68fb89a27156c68941d18b8207426a9c0492479353e1bf92cc9a9b108486f4d47874a1f448d4874e9a7f0e7482e889b0a92348c0c086cf0276133269dc52508b2159a69bc533261134ce29983b7210e4c22697d0e323ae08fa695c549111a417444d81831a4f095c96a4d23873a1d0268fc3790a6a1ed4830817724f21ec268dc5452079345e2a783ab0e9d34562a4905d1136060417887408af714cc2bd4d13875a039c0c54d0f8a821592685c75d0fa1318e2ac83b101b21d4c3ba83e498731dc43664c358a7e14a42b24b9d82b243b25c7d103030129fe22885070ae91ea6045802b0f5128962a187150ace43fc427863b20ba455405c8182932b15944c9d0fd0e81231e2689080913b0e9c131487d8aba0ec43a7485d8caa02da42bc357068e06ec120480f870247ac16f47dd86da46f23e7c53502f11e9e35882c28f3305e43cbc7bd11321c9a2fdc78d030515ee04e81788aef184c3474487875e195c3a643e587623f221e9c10123450a6e19d8339105107ee0298fbe83a3011c8e9416980ba43aa0b3c4bf0dd9051e2dd91de81db0b040dc40c1890e01361608c38804344d40ed4005800a14741ae81710a260d4c0b9804d004203b444e8d2b028e343c693816723f2348c1fd8d1b04c6094c0b480c1131607ec00f40c1828e059c002817102e605a406081ab03a10306026802101da059c44e800523f20d4c0a3835d04c6343c68d825302d20a6c1e983ed06a60d7413180c1226e083214dcd231a5605c4285851902e6344c2538483132607461f6801e82d31474289829b08a1059e010804d01da349c697867f028e343c07b889d07a605cc0b38d1b04a63ee43eb87e7016a08a414b41679a56349c6978407113a010c691910b1a35051e031880f009a03b4080889c81db03b402f887c81db017c0038b8f2295029e02f80828043008402f841907c9008602683d30042104469184171a5e168c693867f07f2346c2e7910b1f6e343c4318807089e018c68d85cf07f205c40b78d3710ee095402c81d907d2345417481668043))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c99f5305a60a2bba9e0c5f50d254cfe1cb816d0a9200b48a980b90432098a982c0eb032e4c149b0933ea77f15ec5aa50df8756437a9dec39f06560f0a9ddc89f1a450b1635982c4a773176c2cd53b78eaa21729dac12916bd4ece3ac837f07854ec634d92f70dd54d3e44e826706ae4d3a970c3a706564ec43e288a31a464b54367863b25c14ec6195839d0a9235840c080b902764e269c4889ca75f05fc09d830b22c61d1c741538986ae458a130c3792711024e1308092a75b132418581851139467e3788219233d4eae18b8b2aa7531d7442e4fbf8eba3efa663d0c1198d4e9e12081cf808216e40e753a58eba1b329d1d05d113622241ab8fbaa743087484b889f0f823eea9cfc5b904854e763df8808a7371ef444c908aa7330dc4297812902ed4e5e400939587160eda84bc3790a6a1ed483090969f770e747dd5393a4c242646d84db9872a36e29c8c6b11d1d4e3e4468808a12f1f3c84b8726a47314d491c929ea71b08749c5c3ad233d490e0249242a7131ed4830907525370afc3d842fb828a151c17d929b03014e1e2da86c6a70b0e841e150a7a14e0b1291ec53506f248f43e75383848a0904020921aa703006c00880aea6df010401f82dca62f1d547df513fa62e1ffa868c3ad21a1377632e8ddc81634dbc89f80b0a6ff226c95a537d8c1211429bdc00b02654de61c193230e714dde8889346a6eb0e0c97d937385c2011416f5371807208329b7c013001602c29b6c7590d9934561cb8d150f654dae2a4839d03014da61c186c10a761ce26b0c39d1ac14d9e9a3803b05b93a1e7438b3aa6cb38942cd50d58432435261fcc3f16754d8e2dc85b505c54d86073935aa6bf18ec9aec0b904cd4d6e32c8266a6b316542c786eea6af18743cb535582aa458a9a9c5bb0c614d460e582e2a0bf417c3a1534f8e8e0c1a968c22325a14d360d68264898b140c262534b885642fa931d2d5073a1524931534995de0a1456b534785ba4cac0e646d98db21d128e7c71f239d4d1632f86650b354d0e08a82e0a497226c9258715072a05b482e889b1ac20bd405c86f1043209a2966c155029e007a034c069267e4b3217ac3970a92348c17a818080d301a432c806901d6065c9a0c0e704cd4cfe1468b6e9c4b1c74712504d807e010417140938126413299ec3b10aba1d4c99dc4cb07c94ce62fa86908c031a6c30086c4a66f20f425b533585c24cac999c69d0d894cc60d581af05bd49ee228842b24f527564ea801e911315241ce905d11362222995c2dd0b860b82994c3a9060d4c9e2158450a64b01940b14dc1854a3702991c2df0b7e3982990c6d3017600b298dc3c30746065a98bc89b1a454c560968e7284b70e4c44d87ef04b61bc2988c12d05c14c3e2ab818aa61b19543ba8de0a61741cc3d853098eb24b2a034c069260b2c141398aeea59f178437552cd80d22bba965c3a51d814b263c488a29d1f3a3c6d552c7874a1d741e1523d8f7a48f293cc3a524f14a5e28b8509094d49e63ae8ec0a433175c90c523ba10e0eda91bc03f229d2e3e36a846b0a8e2e3a8e2c65b24f144ee91b803722753e2e0aa814f228d01a603490ee9cdb21f494b80b680d339b41c08069065a06ec7c583a1043a0f0c84282410e560b8c861c3d304c53e2e736838100d20cb40dd8cb316de0a045824cb38ec618ac8e283c280d332cc0344efd8e320e046fa82410a160b5c39c4cb381d6065c602c3a11f1501a60348ad68e7f0e4c39f406980d232ca164c381059248ea034cc051cda0e0407587630c5649c439990c30d720b5c0d682210486453c01b859b0ca21d8c93485eb00d23bf2955c3e7248a010c11f50c38702430c3994c05980a2b5a682c2fb0276344a602ce6d07024aac1d083c30eb21d8c10e826301ce301482d82931a094b0e1c081c523454ae6002887301eb184c07a52aba5562b5a959c01502654aae7368381244a0e8c1e18763196549fe2ac87510e9e196c6ec52798cc24bea938c3810d7e18b4399526f8a920e741528307240e40f6367813b207949a63b1862b0d15499604e8174996709e41498cb2a4c30de42bd525f83fe080c0f58fd0a49718ec96a50098da640228d4c37920e939b68d48e6d07464892924d2b71cb339642cd4fc9873a15247e492d49cdb39b48d450ed8e3a1c7c2cd4c0585263012736d0ed24960c9c736909d0cce4922925c3811cda0f0c84e86670cb21da2924d24916e5416e1ce905aa4932cac55e839520b5481e1528304a1db39b47c5c21d233d39b67368f8b1675380602e8e009e130de48764efd9e12078c77e4f8ba40e3e2a923d11506c5481e19692068f330de429a8798a47b2264394523b846e0d8a91bc03701013e2e7368f8b167548be73991cca44b03ac0cb51599a42080469850ff8d8a0b7a7c5cb7101d6481c0cb8f8b21fe2eba7c5c1bb07020de47c58d6d05ba1aa409087b1213241d27c5c53506f20d5c42b90850c263e2a87fd2070376083487f820f07020f0c0b7922522b235b416e8ecf0b6a48bc00a801700b604cc1f286bb0ed248c62f6859aa45f03ac04185f5245b0a045b75159835e0d5c1538857210a1a243b483e500b64562912c1bb041a43fc10780eb00ba489290cc5d90ea5483e88a915d0489481e58291f984f22b5a8f0c6d3005943fe0dd8381007200dc87f474d8bf2223c2ec874ca3bf) (ReplayFast.packedGroup 6 0x3cc07b8f14945b293c51e8a2d1821293e62f8c25050a293a7f0c25704a63f82a17d36f209a46442dd85b50d1950b62c885870d8943fe0d581af21fd50ae26d8ab8a85309dc56d54279c4a4ada87fc5990b1a43faa12c7dd06da4222a11c271155950862fa8211248a1092a0fc543071e17eaa0ec3992639336626f84db19b1506e22d8c46945b09bc1398a2ca833136c52154179826137460b4cf98a4e14942918cf897f7137c5fd541589b62cdaa09c4d515d950462a1838f25d94cae7ad80f31e193a2e170869b1d154a460c28e73054e4a42745d32b1d155036a0689fb281f09dc4fb540d84fa0a3c563540b904615a2514d3f5145227ea71ace251c694fd613e828915bd4f86230845b16854f26209868ca13f14fc25b4e0580263812514c27104ee28a251ec27904de28f284acae515f609cc5004fbb9136417410e83a71f7541d6228851f08e24d1209cc53b0ab204e439890b9221a0d14330875084b341d412c8b6f175e427c1d0909484b3096456b509f84f62c1284ac0db226141d65b7825915ae0a1c5774cb58a76443439a4b858cca099a12cc2590d9a2e141d2831107860df465a8b6e970b2e1458c434186f21ed483087cf0682025c9fa4b85975e063412c8559074a1d3c3e886610cb61b345c2907506fe2a8459582a1123204d429d900516bd41d65b88b6f20ea0df465a507596de2c1455e8aa10d9e2cac83a82a105f624645b386db2736427c2cd93e1043206fc9e4507584ea2bba5c2c3a516de0cac9de837f06fa2dc448c8aef170a49fa802c6b319552e163588619200e16ec802425984b22c621a3cd75212a36c212ccb73068e2ebc5b7818d170a41d49ea8259160a0e8499f8aa084b31524150839706222a841b886d30e7e454c01688a104b21fcc17c53d5831a2af283ac32b165532de1b8939b20e90d1e1a38baf196e2c645b9837f07860e841c4818d16de2e1438a8abd0a922c146ba889f1142228c3f987c51ac22cac1508aa10da60c5c1b882f904b21dea65bcb6f1632063465b834506920df465a8b7316e22af4663888d1542210c5774cb787860e845b98b71157a152465b8d75160932de1b9889f20c236c45aa4cb595de09d45824baf858a282a1a3c2c5277a0e7c1a3834906fe0df4505818d175e320606d8262975f2dbc6408abd15de09d465b8baf11124f52640ccb504ea3202a04c2a10435501e3588b18a80b170c363540386560cb415851cb80b6472c04154018b66083a34fc69f0d954ffe00c801501d11a86350851ea7fb06bc00e801702be0c3a9fdc6a305614fde15082fb872a0bea5c2c16b02da2e129eac88d10854cfe1b8933e858b2dbc14982c48db30e5c36c4e21873638829e3c55723594e8e1d393a2a33f0eb48cf53058aa634fa430c1591a2513f60d2886103b1096e44d871509fa096a918c36d0e4d48b621a8ce6a25317848944cd7872a0e7466b421b84360dbc3bd50ef8b7e083a81ec3a7073a15248b1903d060d429e34f8ddca1370e141b14e6d837e083a6a3c5f3246132f62df862e99570dc48539398992718943168dd897a30ec438d816f211e39b485c42c5a1de489498282c51cba32f2162c0eb032e426c65e930515ae2a840348b190eb20df41d283c306224ef49ea853b00d203ac1b88bd1276a1edc3f68d47245a324c65582a10589351e1b8875906fa0e941e18311277a4f5429d887d0c56351c399821f0d521a6c9e386cb036217cc12193d104214f561be83a50e3605bc847875925b239b63128e6ca1372b5c65e930527aa2a8484d9224a7eb184c12153c785860a845954d478aba342c324875d10fa193c1be83a50e3605bc847836327f618a46a3509b80d2426c58c53ab824212b284dd3f721362dc26a3c55d10fa1a8c6a3509b960a1c6c1be83a502de4eac84d8219213f1c4c1b8816b16560e4c15087fb27e9426e1b886b1278e427c84d53f7812e4fdc9f053fba11e0d8c12086a3037e166a9fcc5590b3637643308752a7270de49c953f78f7a4fd644c93c68d4b1a9423b82b0997b32f45b953f386264e529d0c3a106fa4e829f8c6d3227d4fbe1d3905aa7db0a8416153eb874e427282fc39120bd4fa623c86a6a7cf42641a053e5914a1d0a9f1d3cd01f603f477453df9ed203cc78c53cd9e8603e478c53bf8d6248f265eccbd21dd332638e82af06c532f665e9224998f417444d8fba997b2a840348b1906e24efc98293cd197a0df40b783a1043a1c641b193df053e1ecc1b8816b07421c545958397233d32f610e806927c6332465e837924c21ef444c8db1198d4f8e0b583a10e2a0dc49f187b327be2cac1cb82a1233d4f8e1b893bea7c31f3c5b853df843a4f76073889ca7b70d9c9e24bd186e24e645e846d98a8a1b629e6d3cd24494f661b98db08d6b4e6484c86b4914b0de444f88a51b9709846e553d78356083a9e6d3cd21dd4f4e1d1833107854f3656b806916322a8498293d5279a4eac5b98b0527a60f041be93d70c564b64399853b0d520dc45958b5516be0a842bd90a78252429a9ebc37116de2cac5aa873f259215ea9e9cb0507460df49e983c2a7ab4c149e68b0506fa4ef49e9c76324594f360348b19279a2a829e8c037015d4f3e2c38668a79b2dc41b8908b112e1e249df53cb8b9e07729e4c097047d4f1e8458b70a78b0e4419083b6a7871ffc44d928aa67f)) (q (ReplayFast.packedGroup 6 0x29245318a78949329c497c8a609477292497c8a3aa8eb109462183db0e3e182ca184dc182de3702699c3751a6551b63159368a2b304cc1714a6da2b207fc1018e4694ab0f4c16e41a3a2de068ca1b876307820eec1da8a550e92037c0c283810cd6506ca368d95240e29b4a38cedf288551b63448243038e42f492fc5db0bf929b62af84f114da407478a8f3d1f223f5c0f580f900b2095492f541ba85e02baa0cc5410acd505e04b915b86d605e266dc1ad0481333e66792f919b5328664692f919412eee2df863694f329e42298a7094e7184c0024a4397764b045de901517a9286e521941909b6225c50d8a730f1234da880c27318624d5c6144ffd80e23ff4a0b822d04563d02772d3631dc93ff60fa81f71e1528c6518941b145d3c3687183df220217041714a7b94f607fc1008f1a94f73c341018ffc8347445c2af8c4d033e065c1bd876314f643fc07280df0a7a085434485ed0be608340e08e731f86068a53dd1170abe067c1bd8763032e061407383bb14aa1d2453d50f9a8da3c5407c8f3c94f7456c87c9443266a29ea87cc55f09e2284c3448eb923664c8c90382a914da1bac7fc4a138abe13c434690f928e20a945368ff11e2a402c79e901b03fe284a536ccf90abe13c4a368a6d1422298e22992f914c551ce3ba8306a36716ec8d98636a2b750bc8ad5471a8de17f473085910d8951be2da85b905bd51b607e80fb1dc529b65308a6d14d629c429592f890971504425544183d6080c7ef533584f20a1456f525f8ba6485a8c8c04705c53c3e8588724979314a429285231791012602494409e0b4be45c04c958d9e3c144cac541132a15941cd839710a2325468f8baa9e0b2a9c5bc91d316c9288e619941d17c1285e51192f9142d2eee5e792f9177530660088c0f87064bec39c4bd7981e307c60c91c717ad284e21d8a12945728dc97c8a2a88f711ec99a4eff8a822652772c1cd23213b7e92f8edf03da080477f4edfa4be3c140f48f0e94bf297c07d8ee50dfa3b7a23dc2a708f5513631383e694ab0fa4226844b0abe067c0cb8c4d06f61d8c1e083bb030a469c52a868d084a16f41f39439801e011c024853d08f60b7252ad0ff01be0fa41f58063089a112c34485f114aa3f0c917853d034743fc226844b266a04640d1913790be44da52ac00f0a7a11ec99a804514a911ee1ad82a908f53be6a1c8f0303c63be2a1cc1f703d63e7a8c8d34723220b8a860d0c114514c4e3a4855f0ed938d60fb856e98234c745a4c39d072a2cc23a4c55f0caa1d743a48b49182250e471a807f289938d632a875d289a19542ac8451085a10ac28e85070a2a1d542fa8e350d1a10949898c42a65f04bc0e0932f28c151ae1cc9444a8d30dd41bc8af2a8cf05e43e7837515e5519626f8a98a62706ec989546383560832a30c12f0382012aa2fd36f0169517635d859a969319542ac943918221144216842b0a3a141c28a87490eba157c5a48e350caa513663181989f73176c8f785fd232e1634256812f025a13bc1f9801e9c6b1d543ae841708321a3408381991bc23ee41c082391c693ee6a1a812f01692d263ae87550e9250e4608855f033219542ac8451085a10ac28e85070a2a1c6c1d88de118c60f942f083ed07d24844a26868d1ca64c1c31b83811f722d22a26c5f123de16b42538107025a51340b15105854e4412a2dd45b0c6e007c361812d09592e4e29385291725513638d82a507561d4c36e8dd91c2a5132a2dc58d0b2e18da75cc5871d71419e05a812f20cd51662ed91ef0bfa163436184ab025e325a975c54325d605faa2bc2430482453c1ab936ea623438c98854558d860b7aa29c01d0b35512e24682e2a87b149c294852517994c4625382db0949325e096801e988710941ec863694d3003400580e8891b12542464a51988629441478279192d2946534827714a1310e5178c2704fa310a8e0c12f26293fd61c082e09f730e04a254e8b8d764c4270ac3811c2938c6417848894ab4ccc16f48119f723fd23a4c7490caa50e46318a548e931954a1c8c110abe1d2403f85f5020e1a3466c92148e93157c32a943918221d743a48de103311d2632a875d0eaa1564228851d085610b41f583ed07d2469c718841b0d1a01ec38d87491022394c0cc83e5242244441714e31820e06641d88de107ca48448e08e310dde1a6c11a82e29c630a9436e8e8b287a0e042f88e310169514606c8198a89f1ed469b4e53835616fc7298636846b166402080b5003e0e0411a8cc8a89b004405a4e53870208dc0e28e52a8971c6c1d5908f1c5938262de83de99b316f47044c11a872036452ac55f0eba0662519ccd91822295426d8277146551261b5836906da2e9271ad1750e9212fc71a5447a19a0602a22c54325d606026f8c4d509b62d72168c2d11be145d638d82a522e928c623084531461510e26f8acea8830e0402180471c3136761998d9ca87f172c2f442e785ce01c20d1c1a323a943a68a78243048200fc874543d8b361b140d582e2a877018490354398eba50de2af819ea86b104420b84ad0d1a1b0c31b4a2d8a4e439a514ca2914593376293852519b938d671a8752a86711846745431a11e394e729836298bf208c2b34c5789aa315a608c27d051e136c6154a4f949e0fa453dc4db09be29b2527c4d509b629ea521c4db14e6290c9608a7c947b) (q (ReplayFast.packedGroup 6 0x124e26f8b4e88f736441fb4413885a36421f0c35705523962025c04b08261a14272855b02de1d242af83e128da1db41e0838114c211244ca81c71b321c7415486bb091e0b821f0c55f234e012e209868708f6012c2728d951dbe0f84a2189f7147a310c07e8eec88f70f8420984e507021a14530864b0ca21964343863b00961d242af83c10eda51b460792fb0a0a148452f81c7037636647328775239a0e241d48a3314a2285c28a8c5f1b090f8620984e507021a1453086870ab605bc2af84250892444c1f083d91b321c7415486bb09250f8620986870abe1d2402584e50d0a194432584250892444c1f483810ab605bc1f0876307464734a1c91110a7a11ea1f0c38114c21db497d880e809301241f0488b8b3608849244515945628da209c04b09ca1d242af84130a2a286c3b6946d234d1456209804b09ca0e043a4855f111651b43b683a3078214524cac38128ad222e02589950ec60e8c1e084e5082647344458d9528e23b7c4fb8a31188728f47b0488b80ca0e0487f855b0d12222c2288151085a007ca0d8df8950318ac1c085db08a22984283842b181d28ae619827d1889285ea208f1b03da3c0a509d2cd23992656272855b0abe1d243b6804b08a210ac315850718ba18ac1c0868d14c2176c97d44138096156c272838102de1d242af83eb08a2141c28d842b085a0fb4509876307460f048478413234e105c3468e53256e0aa435d82de8827157c3a4804b09ca156c1f584510a0e146c215842d14260e8c1e0838102de423c8e691550ec60fb41f4899508261a24729842521d60f6c00f4995a87a0e04a10941b1be243e44fb8edf0d12090c12281c506ae3e2c50b8a110a8226542b288511a3e1b445404a1387021db43158a61181d13960258a1309ca157ca1b8a1b8746473426084ee9427012c2ad8a1309ca310c3a4855f0eda0e8c1e08a1b0d0e47343ba82151dbe43c45c99443145602cc87c4a1b8abe1d24025855b14261394621876d07460f041bd85148a1b0d7c28645158ab647340b784510a2a141c28d842d00ca4c4484790eb003e04bc2538a1b05ba0f7435d82a524f64c92621d3690d8214ec34284510a2a3dcc50d44e59426012c2af84e49437145428384a889cb156c0cf837b0ec60e8c1e08c4309ca328434391cd0ab605bc2248cdb14361aec24e848d1b320d6c0d582dc99b747342c58dad1dee068c87893249943114428a8507085610b420b83ed082250d4346812f28b5310e2ad83a3239a0f043b1837b19421144209842b0d12310a650c687084a0f641f48a1b0d7643ec6cc90f1003a4c9250dc2150346398415293248827156c0b7868d07d611442f884130a2a141c28d842b094a423ca2e4a138abe469c88b855f0096284c65086850ab611442158689286e0dec3b183a3236618dc2df8dad14363a0c16f4ca18d0a156c228842b0d120fac90a85bd0c6e1cac1c1944d248a00440238e1d25f9317e2308a4898bb0e0c39c4c5198be228a4c9c9930acd2ff694a884e97eb150495a4bdb869e0d1416f4a13a22e284c5ed8be38d0e08525edd1171426518c2ad816f00961d242af84510d1a141c215842d0bb617cc2cd8c0f0eda0dec1d18e2504ce089a514c54116f1284e88b804b0abe284c3438a2906f61d8c1d191cd234e157c5ed87751dbe510c4fb932b147a3dac37e8f6e943702cc53d8a1b266a510a53dd0f914f627da5edc55b02de10946a9844907d20fb4875943902c60a949bb4a299452284e88b855b00961d24228868d0a0e10ac2ed8bdb06f61d8c1d180b317c617f450985b914364f847fe4be381661a348e691bb23de0fe41f48df121f227dc5f181ff1e3a3c4c7718d711dd92f8e7ad8fed1e66464c7ff4bdb8bb61d242af876d07061ce497d81ad2181046608c8132978f078c0fb8f00901f49144074a618356336a52fc38121d128a632c8a288097113c0254a3b87223612459cbdb25f22f82153c2a7194250745fa92f917f90a9e2938529178d012e2af804b032d068e00782a7025a4d1a025c189030a445c07381a314761d242ad8c5d240e3b7c34686131166133c06f816f14be28c42b48851103a4184a1b837b0ec650f45158a610096025c057936f209a0d6c354848d2246109c2218c50809731a45f1812f038a012c24c82e294bf06240c2911701ce068c51d855f0e9231749038edf0d1a22cc267816f09ca1bb41f5819f06f61d8ca1e8a2b14be44049c08239284d44066348be307b6012a634c1ab035a08fa025c12f038a012a52fc0b314be29862b4884f10a2226c3da906114c1297e07e8a5e916728ec88b81a311663176a318c5d042d22ce51d81850312039c88b81a30e923b7c90388b31462510c7f8901d1f223f5c176896184aa2be2459c189030a481c21283e907b61bb45f189611166116c7fc4a3ba22e068c51d9101082e31a492f51018b1a47049b14a3b8abe1d240d1868926d21db41bd80df222e28ec8808243035607145f15101815e07148f5936e9477068c88b8a3b18d3518c1068c5d83822f8e98a92909477068c0c2818901ca037c073911728b2481c3449369287a1d241f48a3b221e504c1428273158d28ee05990f9147628ac13789fa94e32fa497c8be294c7137c501447388e64412530d43d14c2298c60a8c1d24c22e2a531d43d2202290a530c28504f2317497c8c689493) (ReplayFast.packedGroup 6 0x12c0bf8101009605fc06a823501b600641c0868914c2145406780b9031a1d241218245077607141ab943d0bb6007c44585fd08f20f841f482db02c244146f843e1a1e2481c34d934285b711e41c082db05c23994090812d19290b6e23c82db023e04ec9758ac325f22ac211ac04b02fe50f40808234854f133c2129442846b012c00c868d0c52033c06a80db01720e0463482350096006476f83bb0d1a18a46ca818d07021d247e1801f07c20a9c21283eb07ce3a2c95b42a7a8860a9c51143e18abe133c8d38a23025a0a9c87882e107d20fac8bd4235809600646ca818d07021d242af81c5047e0d5c73482dd025e011c8d390bb084a3b7c2649443082505fe00c92a7009600645198107077602ac054817f0d1a176c1c08a610a2a222c904943d22aa0324262818d0e92157c1f083f50bfa0fb41f492a922c208d46f890eb240e3be420988b31fc2317a28ac5b523110fd625286c30d76222a1f0d1a7082e3ee20bfc3810c26188c3148239000a0fd200cc3e10ec6012c2af945107c21d8c0bf864b0ca2196434386850c76012c3a4855f020e470c72982151dbe4da45e48edd001a006400d813325f60b8c6a9842528861454397c72f09c926561c68d2a87c305fc5f1855f0e920f843b6472f87220e6c6124515988a307c1388c3289cb15045fe8564889b13044ca43e182fe113c1f083bb009606341bd817f0cb21a1c342863b0e92041c8e183ed07d23b7c5c9844d084a010c6a980b50032006c0b98e251b3233d42e09158889b300c2af84cf234e15940d1884f02be417444d9207188222ca1f0c3bb009606340bf86870c761d2476f82a728862e4c167cbe11dc22b72153d0f10eea481a0bfc17f0096157c15381990ab6036408384511e2610ac008904d25f61cac2ed868c854f4c4c0bfc17f0d12012c16780cf01aa036c05c818d0ec60dec39787490776184c0028eb9287a0a9c21294750a290a9e1fb82a721e2132c90342a7842a3b7ca218a2282ff012c34685db059e02e40c6876306f61d240bf85f50be20fa42728e610d523ebc1bd83bb060e0a9c1f0844b89aa2aea1f0c4d5165247845b642a7a87a300c6088bbd0aca29c45ed885082ff012c34685db059e03541fb844d0896033c06d80b9031a1d8c1bd872f0e92157c08080071486518c2f983e117aa0704871801f08ee05fc29e913723a905fe23b812d220a12ac09d81530d520a9c249854102fe2feca328d1f0f62227c44b8789155634dc8188bf682ff1504a1e817f1a7e1f04a3287b31a3e519c57980a509be33a2153d43d054e4bac5388bd717b62144600856497b71ed468f8bfe97af3c145c44bd585be0b748348bd50a7a4cca5ead461192d290ea1e85db06f617f4a2c93630b7251bc09082a5082650ac24994651ac251a492b44139df23c6a167c4130d12012c1dd8107031a1d8c1bd872f0e920b3c1f484250a2a0854a1e8eaf0c26025c0d18a4302be3b7c9038bd7151a0dd40bc93e718ad0b3e7578eb91466032426291d707ee0b3c6c8942f17b5104e02583bb020e28cc06484c50ec60dec397868d0bb63b942fa85f309ca3abca2f841307ed2ed67f08f5704aa3db25d5cbab17692ef62b2885120c2213c44d8c0f1dda2ef497c8bd49ddb0ddc3924c0f981e2e9a772c68d23de0b3ca1780b51dca396600c8132859f12942539067059e05cc72c472f9dda1cbc51ec68904291cbe7768613000a28f43a4855f1e3a112c3b69157234e0e0c395872f23aa42fc998847109de0fac97e4f1d9dda1a240258a3d01b6036405c84cf0e920dec3b18edf07763c6c15290f1264612fc2f0917a9e372e4c511cbe1144622cc1ce92ec9ddb1d242af8e5300961a3451e80cf01aa157c1bd8eed0bda518c2fa85f309e213bc23784e52376441400f936f265d3bb61bd804b0d1a28f406780d50abe105c8d3925f034616349b1812f003d2ffe69b8bfe947b012c3a4855f019228cc0838a3d0d12105c8df91bb234e394c6c8910506f60eec28e842d211e517c1548eec9e2706642ad845117b710b405a4a3d842a012c2af91a70d1a041c262874917b23c4c3b683830e56068c9bc933117b641341528199147a4c949174f138096157c8d3868d020e133c3a4837b0ec606341dd8a439466184c002908f0346025ca1e82671dbe46e45f083631c4a1594152884f10a2226c3da90611dda2f5c5218f0386ea05e2776c553147a49ec361904c9dc70e241b14be18a82150c5f04ee19166159487e92d49dbb0e0ca2f80b5069e0e0c00880431832010497d850b0b8e4d92620d2d5188236e462c4b95972a49bc5bd4eab86da3aaa1fad4311c4a0fd48a14eaf8026002c05a4c018ad215042298c009d0748ec0bc4a2b945618ac3464e59811e0d8a601c5410a8614fc6014e538eda4da48d3404b809645ba70ec5c107cd37e684c92c09bef1ed43e78097070209141ab8d1e9b77347c3e7835720b136b61c7912499b7095c6b04ca181763aba62fcc2d1866471c6114baba5f22eaa607d03117352a066429261174d297ea3185fc94a303cc07780f71dc128f66c883f31bed28de3a4855f0eda510ca3683e91be128ae1c0868914c228ac3b64a338a22146c2284a2b8d0e13142ed8689150236ec6074a1b81fa03ec76e4a178aa649ea4cac06507ed203ea2385668a2b16f492283e723664642272c1af07c1)))) (q (q (ReplayFast.packedGroup 6 0xd8428883550a1206ac22782651d62174c12a81d903aa0bbc8948eb483ab3ac472f8e990a12145c2df85c31d5a3acc25284810ce21a34656411580b20bb486d81d701873094758400189fa201c10281e11822219485b8001022a173c6ab80c303aa016492690db1b16113c72541d59b9a35fc6eb81d51bce1c7c28d83610a2214240d585e1225231042df85c31ba2377c6f28c1f1ba9030e6ab85cf018637346bf91d91bce075617781d904aa113c6f140c38b9e49348d091d91c9d00060f082051822219485b80010b92173c061400183c213f4403871d0e36000408a8d5703b6077412582e903aa1784379c4cb0de50756174820503aa1ddc6c541d583c213f440391450eee36a209bc07f166504561028e1703c2304443290b703aa3142061c35b06aa08140ea830700761c7c38e85090a2e06ac620859b1c36170c0e18e33018636cc0b48115098204da0eac71f0a360d842888509035617848ec91291882388c2df85c31c36387c7158c1f1c6500060f0820509fa304443290b7100e1c7c28d871d06c21444284871b035600040ea85e123b2132c3ba912918821bcc03f85c305d221ac7118e1b236238ca435cd5703b2092c4358d971b1e46c46d241d586b60d54102830706be075462dc44f04ca1dde081886c83ab1ddc10284fd100e0d7c1aa826303aa316c6ab8da905de362a62dcd871c3e03dc57e807f13f507560ea8c568eef081427e88070eee315c6ab8da90dfa362a62bce1718a31bf471b477786b60d54102830706be315c3bb8c511919315e62b8e3704aa113c7664c5786b60d54102830710fe3112628c07f10d9311637e86fb1c8921fe20c84c110fd13f6431880b040a078460884fc98831c7c38e81ab0b8a166a60fc5a7090210d41e744fd8412081438f851b06c2144428481ab1832397c27e8eb5225247642ce85bf0b863a647568eb309020f3c21a8e8089fb08241028c191cbe0f147138e4703c21c7c38e835506b606ac36785d505de0c1c4b0859b0b3a16fc2e18ead1d661a5427e8eb1183e3096129844f1b35307e71382ef06be0d54227826315f113f612a860309f9258671382ef06be0d542ef826512c23ac260cce271c8e1c7c1af851b0e3a0d8428883550a120d6c0d585c5082a44a42cd8eb5060e177c17782651d6209546464c118e3e146c1b085110a1206ac3d085c52252304438187070dfa3a948968ed29823393c60c86f51c8a44b472647a18f42385c71f85cf18223eda3d0c71f0a361c741b085110a1206ac3d091290b36177c60f86fd1cdd307e8fb86fd1d991e862df85c30f42173c3818e328f431e843818ebe98331bec7274c118cfe390a607ce231aae365a5cac5a30b4239aa542c37f1729008602b81ed04a6008253bc4590c2e012a53aca77150a187453a4a778c36186453b4c018bae0842010c5cf004128ae1c8852714552ffe31e8d8497fb0ddc30c804a97f70c6c9ca4bf785760af47c64023804607ac8f341e5804e07925f1c05303d601b242cc43b005e4cb442c4be186322b625edc54118a24ad25ebc12109552f562a1856721fa348a537cbd514de114c53a4bd588c2116c6734bc396ae2bc40528aa2977b2d845b784d91695264e2a089929757117c2318a6a802b00549bd4ba786fe1cca5cac7650e6929c629b84e320c5290e1c081bb1c3128de8d491d1030128ae1b68d0f1dfe214442d90610f16289687386f9076d288e44190e685530aa49a2904e9427137c2b448b3a816201239ec52913e51cbe1ce928a8ca31d64323464b8a7e13542b2447986e205da218c39b1dfd104e19593ac87eb14cc932435d875a432217fc1ed1af103b601880ec81c3038496842db855e4fa2112c65f04490b3e1ae80050c260d2c12242a7873a28920a6c0f1029908d61b692a281ab0e5c8a9408f87024a0a025c5270861006602587490abe08d4047838101aa02ac05480190eda18ac530810103320ea450940198096157c11a80d50202023c11a8019054e1a1c7148332854f157c3a48235011e28ac3b641f185fe4bba047c04b054e03642ad855f046a03543a4876d22ae0e0c0f88dc1011e4d8411391c3264d07c62af82350e921db402582a701b2156c06a8019066607c434386890bda11442628f13085630620f8c23500320ccc2af804b054e036406a81f10d0a3c4c020821083e308d400c83330abe455c3a4876d00960a9c06c816f01aa025c18881f126d21a3431d91c31ca60844a108bc921c60b441c482cf282a0f84a3242cf9792139416783e1199e337c16d84531ec10f861b58e8285b7333c64c8cdf19c2094c1e68fd4859f2eac5d3827117850a9e2af8199046b0f0400c417f83f2078c7ec40cf82e2332200cc17f0ec6006406786871b2a3b7c51b8019019e1a1c32c8d951dbe05fca368763179218ec3a4872f15b905fe3a4855f0eda006402580cf0d0e36541c0868514c2192c328863b0e9206341eb943d02fe0eec76f823507da510a11acbe1059e2e542b290f1109e2144367889b1bee1cf462d417f815202ac0c68d9507023b7c0bf82a728860fa49548fc31be20f64745859a82ff18ec6ca8edf287a02a4055838107764aa47e182cf21e2481c1f081530dd1033e0258019019e157c3a487631456040406a40cf8e92157c067876c81ab514408340cf809600640bf82350d12033c08090bc819f) (q (ReplayFast.packedGroup 6 0x386a301c61306be0d341228d5b087208bc63e41cd835607342bcc61f10d1073601d8001039a08a428881ab0a121c7c28d83612252167c02f82d5086a180c43890e11f1e45dc6bb80330df619cc2bc8d4a99130b5433786131cbe10d472f863b034a142428b868d19ce106474c8c890b863acc252848119ed32260d28ce70c7600041aa8da71c4e427412a8ca698d3095468e4be3a2722f8a62fc1eb01f2014c83242d590fe3a0460c887f1d021c7c28d83610a2214240d585c322520b54628ce910dfa390a5ddc71f0e322eea60cce8d18231bd43808e910b0a39ea5cac71f0e321a0c317487b9b3607b46c347918e3e1c6465e473f8736149c77f46f380021c7c38e871903562f642df8d670b3617ac31746058b861812356c1ed0402385a339c6f50c0a3a8a336c6f51dad1816000871d0e32499c94b86c48b8b095461341a587f20694339800123190696302887f034a397c43f8e270002354c0f58c10834b1814205840d034a31042e286fd0dea1bcc16a8e8c8b8b14440d585090e3e146c1b085c522523a420d2c71d0e36396c30f81a51cdd187e37e86f51c7e0b5473546038c0619b430f46738356181469285c50a22142438f851b06c244a46a0887f1a6234a41fc8673080e34b424c86f51a79168669c8d1d06be0d5413281ed0b41191633a81ed00ae263a302c60507fa10141fc8001231a34a2302c00110fe306469883f92319168612a8c22822b19ec7424109805245da000c109022a00041f7c3ef1c460b5471985850dea38da2c2c71d0e3606921f7c71f0a360d84288850903561bec71b91290b861c0471941d98e3a1c6c96740c58e36059a011cd29080e34b2000c0010046045406281d59a7a1c04696871d0e361bd46a081a58bc212fc37440c585aa0422011c1a5100e218c3ed919d022a173c08481e10e3a1c6401181d518be171438f851b06c2144428481ab018a168475191290df63b4a0eac2d500a60764036ce6b0e02396a011c1a5100e218c3ed919d022a173c08481e103560b5403685c5018a014c2cf85a103aa3afc20580230822475c6b940c587de102c06243ef8e3e146c1b085110a123a3489486f51d2101b608482d5034a201c43187db233a1f5485b811503c22e54036840b080a395a036c5cf0bd201b433f8e5680db173c2f4805300520fbc036845d10ee03cc21441a580a604540f081a50816126e6ab90db08533a242278d9285ab1c7438c8c5e834b042438e871918be0784084811505aa0694322805303c2045416a90db1aae399c2278d8e834b2e540f0805321b6173c0ee82e918a217a433f8e8d0dea126c01483c503f60a0413f824d03c2014c86d85cf03ba06945f18791233a42dc1f7842923c9126e38e871b1cde21ec73344298e321c6c35986af0d5a16142148605113e1cfc671832d19990b5602981150b9e04240f090db09363a2433f80fd18d20b5c16a8ec91b86168401282318bd208c45f14c6980a6436c2e2871f0a360d842888509035631a48948ecc98d3014c86d871d0e321bd4a028ec898bf0b5ca024c518cf63562233c3c122ad04566288109040e00046988e2700a6078474080fd18be045438c871b0ba6095486d8677242e1f5c1da882708ce157c3b68eb698bf04241038e271d021c7c1af871d06aa1c640d582631b3628cc12985df1882166c72f85bf0b86070c7568eb3086a32a43588c8898a3042410380011a62314462dcc191cbd31461fc90e2984b19c44c74c1987fe3a02608c2291882014c2ef8eb11822359c11e8ead1d0219c407e898e982331042ef8eb10452014c07c898f0cee3a0243fc1ab10fd2586591831b166521fe2dc886b8e3e1c749dc48698e3e146c1b085110a1244a4737477d8bb60852379c7190dea31147268499285919160298869233a076227ec4990d89126e2ef8c4083b310148d24109800208542ed81ab000208542dc90ec81871c6438d85730ed100be38e871b23b9000600080c3005e47642f08c4103b5016624e86c4805f076400083f90076144428b805f005e13347d59227146500be0ec80c3000208140f0805f07f200ec1af851b06b6145c0d591f5010603ac0818095003e042408f849b005e39bc70d8d5b1b1e1734322402f878a0ff46ea8e1f1c86357c6c98059227a0694017808b0ef9126e2e2849a8413394437e8eda83b300041fc820506aa0d6c02e8775060e0764260887f1f5628ca0edc1db1cb60ff473d41db8802101c72b41d9840a00041fc87750186076472286fd1d49076600083f9040a1dd40618209080e3fe20ebc6fb0e0e393a0eac5a11d19030e1048e27000208140ea80c300be0fe401d92271c4e391c6ed82ed06b60d54182835f04c628cc38f871d0356177c620859b1d02397c2df8ead086a323a0eac05f0412389c00083f9007607543eb918503ae07646cd8057010603ac08291db1acd0766102800107f21dd41ad8355060e0d7c62d41d78412389c061c255018507561048e27040a391c00083f90eea3ad417785d503c21fa40ec8d9b04aa04562278eb08003081410481e106aa0d6c27e88070002391c71381151bb607548ec84191d6a0c1c4b0844c83ab000410481e109fa201c1028e471c4e04546ed871d0e3607546cd825300ae1fa40eb91450b920ba43798eb483ab082410280011832078427e88071c8e389c38f835f0a36) (ReplayFast.packedGroup 6 0x129476b8dc705ca2a14026406f8b0a3aa477080011c26075c0378d451c76079c18684b10b4a1dd46f485851d521c6438081d91dae0ba48c784b50faa371c85b906905b239dc31a847d046101be3ba8de90b0a3aa40008e13004e07f4028840d00de1e3c40381d91c760ba49e541d79dce39440eb802f1db61be437f8ed700b23aa20ebce5100021c741a687190e360d6c75b81d70e0608247548ed70dd618042c38ee49dcf0d541ad83070eea0c1202cc0010e3a0d3438c835b0b6a01649c34ee5a2da127416e4ee1880e3a5a61dc35506b61b3c1838c3a9dbb0004766ce1303c638ea764c46f09c61292046c2450482023486b4eaf843a22741d3836322c6001403086131cc20902752c3a7043a0a9483c8e9f02e60b3c9b7801f2876098a745c35706920b72741c7190e361daa737cacd06422b22730c581000d396e007917e9ca7394c72d8f3d086a3ce272dc4390876402a729d01b1e8a10dc8084e4b86d62fea722c6d125693866418881e9a1f14a468791071bc937e606b83ad218d37dea08825709c9379e2a7874a9bcb0dac2d74de383ee34e26efc55d1b4d362e1cf8d8a9bb70c9c8784dd78a8235d26eac46317ff0e6c5ff4dd1874a4eca6e6c3a12139370e26d92f897b315045ec4db3977640526d3c7590fa1362e193911a9aff1abc7764d798da22f526bbc3c1042d224644881f503f2078c7e84d718a824bd2240c0011bf637cc2408e0a8f071e0c3934d59800208b40384ce386be338a5e3cbc700e1354e000823e9a973e6c0f58ef49a83035c5ce405980b20b7262fc37b18bd34ae1168f3099ef0e5c6c24cf58172498a674c101000d33961888d9499c700041204ce1873a139266fc121199f025c0ba4ccd86ea08bc0bc4a8589022a12664c00106be0d341204bab81ae067a537ca6f08b22eaa65ec3b5033132b688383b699531d247604ca7a89e2142413c327104d326e77383c299330e143158732992f178c388448ba7324a342454c958a76323e3b1862b25b13236315865299131d8c39b4c69a0e64c7a627c391189d317e193920a984b0dec6124c538caa1a3a627c36727864f1217dc2a1062e1b5417d4c459f4a07ac77d4c41862e36220efc5d503bd215e42b8d6c9853421c0bb4c25854a0c9c1704c1f854a0c9c607c39f06092f8e1cd84e497b3116c2b34bbba1fa1582542c4831f19221629c854f0eae15d243fc45d1e8121ee0fc81e31fbd21de1d0913090e3152c2ba486987564d3a433d40b112d218e2aa851e904f0dec963480f8a860e54407480b854a0e0495647a19bf234da3c8c66f24c11bce0d381a90ef519ce29a87fd1a9119be04e8fe48c0b11fc40646038ae6403a2d7c391076d16861bc87b520c243d43e7458f8d520484071457d8c0e182c13445798b0e163c31944678b4a17a2232c3770c32149c393441f886e15f21f7c68d048631e21eac5af0456326c92a42ef8c0e4f3c31742d5a17214e40cc4231806a0f520f9c5391509077637f87071d22176474041d79ca21c1c75b41d5988a075c75241cd86f242246a441a59a820bbc2d041098ae6119a036c05301fa01b2062c05300db07ac6124001800231041f590e30003000443f806d05aa069406286790b3e042470d802100a6363c43b844f1ccd042616a8001034a01b443f80c50cf2042485b88651ab2080c1f787a0818b397c71380290b5210d407e8be32241000643f806d05aa06940008e631d5a00a42d180679c56000e0f985cf01fa19fc1184001800621fc03682d5034a000438e81ab17b21e445dd92b70bbe019c21b8d671ade35542d1888480cf06ac2df887f0af2397a001c00106be0d54001841f0c7607341328e1b04aa30a2001c1d510fe01b40d2871d035600a40018ead0f222eec95b86f30b92177c7138eb104aa317a001c06d0052019c43f82d503aa10940d280010e36168c88c880b216e201c43281cd18a6000c3c886030cd650fa001c1cd00da38ac2e7805303ba0ba436980c5000507560d28001188e073643f806d040607ac713406d90fe0b54000806d039a075469a8d2517b21e443018d0d0cd6172c2328d1c8c070b54000871f0e3a06ac5ec85bf0f22166c33585c90bbe35bc717846583da125a20fc71f0e3a06ac7318e670b7e0d862ef859a83ab075438e81ab0c0a0d8438086fb1d7e3b4c3c88bbb0bc24ada1b0c71f0a360d84288850903563a7475185bf0dea44a475241d580be00ec000841e839b01b416a80010e3e0d7c38e835503563ab472f8bd90b7e359c2cd84371c4e177c758826504aa2bfa036c1a5000207340ea803b00be01b472f80810206366c0828d711acd01b602f803b00021194733841f03561c7438f85df0b36170c036446585aa10d433c8613034a000438f871d0356180c2ef859b0b861194719866f0e02388a337ce3300be142428b8419246a36cc2568ce488cb07b42e784350cf2167c62385e9083221944318867216e201c413844f181e307c23280f71b49180e717868d03da313a0eac1cd0e3e1c740d58d311a72177c2cd85c303a9073616a81cd1a4a10d4337863b0c260d7c1aa8c690d1a099465341cd85aa19bc31d8613034a000401d805f1912167c3468603086a216467384190ce6488c0e68d630b861c046b94673989e18ec1af835504d2329c12b887a8c07167c02f866f0c06488c30fcd8f0042))) (q (ReplayFast.packedGroup 6 0x1aa001c033006200041af834d0e3203fc00180290d0a01ac0f3c05f06be0d541048263036b00dc3fa402987fa00040148e0703f2079c01b8105010638bc02d82ff1b4100a60008029036a07960f68dec836b172c1fe867f000206d470581090e0237ea0dac0010e3a1c642dd86c50d8e11f416c8fbd1b5d00a62e583fd0cfe1c7c38c81f9083e119c43290dd079608a431b85bb005248a451940298b4600d40f24003806200cc07f83fd0b4619fc000871f06be0d3438c8003047e18dc2c485bb0d0a06d4014820303ce172c8fb849710ca35440f2c1e51ae5079e0008e07083e35ba0dac1b51a71000e018806d0066000c07f41b5800234640fc80350b461c7c38c91f710ca42dc86e8231079606e411486370b761acc69e400387fa19fc000851b0a2208440018ded1a3a07e407e8c49145e1a140f7400387fa168c33f800106be0d540f68c490d0a099461382551c0e34e401a800281ff19fc0008df30b4a06d41158d5b1c3603fc692840b004e000a07fc0371c36017c04180eb01fe363c6be83b51d061a1451941b5800237cc2d281b51a4a102c01380031c3506d61af834d0002079c11f8037036a399c70d805f010603ac07f86451b1d06d634281b504131c7c38d85df0cd106d61af83550369079e33f820906be0d5463c86851cce386c132825518c100ce036803100020d7c1a682410066395c6f98e5f1cc619fc2d5822d03f20f3c63a8c130872356c0f38210879f397c104c10903b5079e8cc861e806701b400081e70066171c1e783d518320f5433d80010e3e1c7421a83fd19ce08244e3868d1c16166c2ee86f51c1d0f56000835f069a090438f871d1bfe3a0411684350cfa31f44ba83610d190f3e000835f069a090438f871d0b92166c1e78dff1d0208b421a8974879f17342e783d51c3e10d44e3403380da079c000835f069a09041e780330b9a173c1ea8e1f086a31d41168dec87ab0ff40ed85851d210f3e018800106be0d34120806d1bfe3a04116843518ea0c361fd81091d3100ce2d4800106be0d34120867b00660ff420280711ab234a401a81f9109a1f243e6880710de0f3c21d8d5f23320c346c943cf9ab23d94214830d8fd2387a019c67b0b5200041048071086a31d41178d510066080c1428d19020a29aa019c0010e3217a48518865006642dc6d783cf05b211f431a42098cf616a401a822d2405079e00087191d0a380c756867f006a16c40fc83fd03ce08247db8865216e437411881b908fa0acc31a41e79d5a3afc0f382098b9e38aa0f3c0011c0616c401a8fb710ca079685b90dd04621acc0dc41d7845e3542036c0310e3e0d7c1aa871b00da176c227868704c619a2036c5db021201b425e919706be0d5413285db0bfa1674000834d048217fc33585090a3647bc28b84a500de017c23d80b92332075c0f380710852079470f41e78002079c7038e2f1d76030473381e3086a30520f3c5170a12129400081e704aa07942408e031be610d465141e79c56386c6aa83fb10b107960f18255184e137461541d780023a8473d8dfb1c463a8c6b181e304aa03ec1ea406f86be0d541328001069a09040f3806f03ae079473d83ff1a59079620183fb1a51075e0f28209045a075c2e28e2a8413145c28484a5000237b424082551939079628b8509094a304c63b81d7090101be000835f069a09047038de31a723a8474480c10812304a036c10900020d7c1a683550e321c6c105806f04ca09040368d391d423a2475d80c1081219f44b881fd18f101b6000820903ca37ec7118d2d00da3a72104c00100e2387c742822d04aa19c410441e5800219dc0f28d1d1a3234d412a822d041331944b381fc83cb0784000840901fa08247158e0304aa174c0298fc103c9082633b820910d616dc2f9922d03cd08260008971131608b412a8dec83fb17cc43541e78002395c70d8e631a4a37cc733806d845a01b20ebc1e303ee3472060c0011c0e08b475d406f8d120f043b5404d84aa3192018cedd009a3b6c38f871d06aa0d6c0378ea9018200c475b85db237616dc6f4859b1c760c3c17b88f881db017c8fa40318002384c2d280c100de3aa40268edb03ae37a407680310b06371a076c7c9100e468471d40318002384c018871d0e3206e407682b322d23b5a0ebc06f1d5203040268edb098248cc33640c183ae351406080011c2639dc0378ea91d2e03f40f38eb7237637a4028856f045a3b142ed871f0e3216cc2fb8b950c6e19ac71d8ed10452263a0f3c1d71a8a3a5c06080011c2639dc2d88035000638ea0ebc0c11cee017c74b80011c26107c8fa8d7a818339dc0608eb707fa3a5a060ce77018235141ff8e968183176c73b81d70002384c1a6850906b6145c02f820b246a465c6e382e51dae12b4060406f80de39dc0f383fb1d2d079e0268edb0df63adc2ed871f0e3a08242da86f71dad01be026806f0bb607f2037c04d1db601bc0f341fd9db6079e37d8eb680df075c38f871d0b6e166c48191ef0416079a026c06f1d6e00bc0268edd03f90826481859a83fb075c38e8719159e0ca49c38ed721262d32026c06f1d6e38ec2c28ea90bc2000470981fd03c601320fec71f0e3a017c8a18d450b6e100c73b404d8b0a3aa402681e79a8a102474b404d83ae01bc75b85851d5217840008e13069a14241ad8517041647bc8cb92351cee) (q (ReplayFast.packedGroup 6 0x1c6438d835b186630c403580c105be3084358811480d7000c01486ad0e3230c438d8c330d9e01bc01084cf006201ac3818115821215cc61741098a4e150477f8565066e3c3a035ce3f07fa390a011c35f06aa098c00085e3041e1ab426787190e360d6c183806b0046315c2b98109185e30cc6188c230a4e4be2084c2531b1e0ff46c9406f8052178c0018001041e000c037802881db149c2a08782818700fc90e406d820606148e5406b80d61c0c37e8ed280d7393437a8e4e804300a4035802100d9030683482dd22d501be3568ace80db000c01486ad0bc60004109806b8006000401485e3041e1ab4035805d010a00f40ed8ace80d7000c014835506b60c140ec81d480cf1c7428487190a2e1b1c31a85c1094d00be017806718d6185c63640678c3a186465f402f998231bc30d8cca805300a4001803100021c7c1af871d069a1c6401780c1270e01b40618689048203b4037806700d6016420e810900e2390c15e8e8c8213042408a83ff1c7e0af473541158e32312c60986b1045a3afa084c0011be6380c1ff8435188d01ae000835f069a090461b8c0d00d60ffc084822d23de37ca084d1ef1cc503b6a318d4680cf01bc0008d211a32019c1e88d3c80df00040378d2103ea3462037c00103ee07fc6f7406d8e321c74018800301824e1c000835f069a142438d851700da16dc2d984a5048201bc2f9876b0ed2064c04480b300b203fc570406f8e321c74060938700da16dc2d985ff0d0e01ba060c34d06b651bc036c86b0b26297a02cc00100b237bc70582bf1b5d01666e282bd058236d2017c0290062000c017835506b651cc1af851b0a220d5438c871b00b21da434382650eee114202cc71f0e3a1c6438d8059002246040c78191010e07f43b5405980ba02140418193031e1dac0ae85ed0be6514a017c0310006146c2848517005e15cc061805909e21a1c6a684ad0bb6017c910810308f500be001835506b601b4182802e80db145c28884cd0b5901360fa81e31c2d00d634486308053000c000820f005200046ff8e4700be013401a82bb246a36f2026c05f00020d341ad923505b900d60008dff1c8e07d438e83550e360d6c0268e271c8e0d541ad8eb5060e06da014c0011bfe391c0fa834d06b634c410b806d05be3acc15e8c3718b600046ff8029181a08b4115803480db000410b8d311bfe391c0fa8e810182389c0368c3b1d69030620483ff1d32008c72f406d8e3a0d5438d835b009b1dd42f083050dd500d66b391d71d59009e00081f903c9008e38e87190b8213f2010c0230816103473d40038006009c01e8f790006009c0108035007a00a4041810501fe2b9a01ac05f004d0086013805f006201b40018027007a0214010802906be0d540f080351d023ab4713822d0cfa0304227868d1d62099402640c19d023ab433e85ab045a389c6cd825300ae03dc14b87e50fc643743cf91ed223d00d601a8e1f080e042471140358042078401e80290e3e0d7c1aa871b006a098c51985df0cd219ac06080ed04a6364c2038d970b0a44b46d486f51b4903b638f871d12ce166c2e080ed1b2636942038d970b0a1bd46d440ed9aae1f5c3f3829701ee3062060c06b045a101c0848e9c80a7146c28885090a2e094c6cf403586be0d54227868d04ca1fd401a867f022900d607f8c7d18ca095475d8e89087235ba010c029000201c46ff8021080e37ec2c2912d1c1e1bd47054021800237fc701859f00e23d4c1af83551bda00846c1844f006a1a34060826504aa327a01ac05b0002380c03881b51aa210e463a4027800601b4000803500a6019c0138dff045a3ab2033c0011a3208b469a402780da000c01a805300d6000420580ed1c061694013806681db01ac20582030cfe00042cf822d042237b462480210d1a113c6c1406b9ab23a12029c00100d603b40388d2903f2009c029884c81db01ac0008029006a03b468c81f90cfe075c227868d0422306a0ebc06b000200a40768d1903f23444000835f06aa08441318c0b1a3906e62b984cc81db000420582030422304a035c06b006a00046ff8e811d5a34c433e85ab01fa07dc013911f0f9a1f9c14b8043005203b490e8d9a81db094c713406b806a00a407f806b1d023ab46988d670cfa10e407e8c7d14820f5c346406b806a03fc014800100d606e40fc80ed1a6a343421c8211182903b633f840b01fa03b20dcc0011c0634646a88439081631d207fc00101fe075c70140ff845a08ac6b540ed87de0f5c51f406b800201c46948d5f03f21284029c7c9100e387c029849a806b00a438f87190b7a18da014c00106be0d3411f91d719c5000e0368001000637fc7408e5f005208a401a8d3107fe03f40fb856f00a6389a01ac35f069a0004076823e805301b40018e5f1d0200c4186806d000600a400080339bfe078c713402980da000c72f803300621c7c38c81090c6e01b474c80011bfe16c401a85090e32145c2dd93071d6646c4409878119da06e2001c0330062000c000807103f200a4744806b0e3e1c646088e8d0b7618da035c675000201c40fc8e57006a0d7c1a68229047e21343e690dd0fce21948fb84051a5200dc02f80831c3e03ac12a82968053395c38c8685005234a403582290b1101ae342800100e200d438c871b109a1f241778807049607ec70f402983ce00041af834d0e32) (ReplayFast.packedGroup 6 0x9e040834d0e32009c1af83bd064e07521dec963035e06ac16f82dd0d520484071893286bf0cb49eb41d58e3625941a687190b2616640d781ab0dd6257c36980331d6a0b7c16e90ff093a0752019c95f0b321c6c2c986eb12ca1b4c1e08eda804f06ac0138032810300440d68017035e006c040837f06c602d4003408181020d7c0d68017035e0ef4202408186be102c040837b130216342cc86c707ae0dec4b4893503560efc07190071f9a04845fb408186be0204205c1ad002e06bc202c363015a001a040c3bf06be020405681ab045e34aa056c01100360414056435f86be0ef41bd946308ce23821afc35f010216340d68599035e06ac1b183c32632238419686c70356384476a822d07ad0d7e0d681af077e0d8c1e081ab2632518c470414d8d621abc4d14081800a423c040814c83ef07dc622431581ae098a0f6cf9f03da3f1a0a6c37b0022005c0d5835f03c20ef41df889111e6120418a8103020a02141fc842308420c8c00e80110262102c0d580711ea23ddc7cd8f2b1f523eb412980570056120c0a6431583c200440d588b5229206cc20288bf062a3ed2240c37b06be119e47983bd0356102c6a581e903fe3bca1afc35f11c20dec2c68599077e1b1c46c89250902119c48c4481832622aa233c1ab090222d4233923d04563f32240c07f031a240c1ea88dd09be150c391435f835612044704081800a423c1af88e1010206ac240c3bd041902060758011002e020424083bd27ad12061bd81ab090203ec038822b11cd120610581e10022006c07580ad0b2e163400b801d0356020c09883f90bea108c21086311e763cbc79a8f4524823ca223dc1ad035e0df45308a7306c5119e46886b1117510d61d1837f211d07de0fb81e31e0d10a6479812911b1107e00b801d035e057c9948162883b0a2414a897e881b06bc796440b8366239a204c341272d101e1c5838d130d10160d78c0e87ff0e3c1c8895887fb151495a8341113d0fee29b887087df23cc18988fe87cf164c2cc81af060a0c2c1d586e887af25a4358898087ab23cc358892487a3153c96f43cf8dca1eb21afc285035a0a3c13c829312de259c4bf83a114690d6e18993f686b318841ac87510a06143c85c83490c210d661a283512172141c308430d9bb21eaa0f7c6e103dd0b360de820c8553294450d8eeb01f23c920eeca751482291430b8a4682e705c40b9801f19d24c0a061c3a106f608740ee80c306b20b3c1ad82dc81870e84166821d0186098c073810122dd030e16681dd07420dec1e182a9018608f484040c387420dec16680c3043a423c74f905700820d8418692a885530e84061907706f6423c10e835f20ae071c1544361a29a098a1afc1dd059a08f417185bb0d52184c1af80970742030c83c837b07860ed4317857d017204041b0806903221d7c1e7923d108a2a548f08aa6879f2b0459791e116f10d861b081910ebe27cc91e8a8914ce47845134361950648f450e435f874208741bd8e250186423c6c6864d04c90b361bd821d047e0e84061924f0b7e389484793451b99077610e80c306f60e840ee82cd059e0d8a1adc581061b018c13141dd8742087486140c386f60d6c00082dd07420d7c06182df19c616ec09086a907861c7438c871b04ca0f443b48191022a0774071895520b627ba0eec92f20b6251a061c36106f60d6c00082dd02420b7c354871f06be1c7438c871b07420f0c1ea81910ae61d9c9a9830d0d8a128c06180ff079e2e8c49a8a15173e166c22e8e5303ba390a1e7c0e3190a291c5f38c7f198e1ecc1fa430d8e3e0d6c1bd800105be1c641d083c307aa1d9c9a982dd02421aa4361830d01fe0f3a1eac36101660dec38c871b07420f0c3b4837b06b6000416e812105be1c7438c83d5007204bc362946f0b7629b410b83e687ab0dec1ad800105ba048416f871d0e320f5409686c528de16ec07f820f11220f5a1eac3a106f60f0c1b0835f07de065c06e868501fe0f5206ec269269a03721f7c37b06b6000416e82df0d8604ca1f3c0ff07af307460b91d317150f56000871d0c9a1a1c107889112b5030e061826287a30d7c671868504c90d861d0837b0786064c1b043cf951e038c57943618a36144438c871b257e1da2186d45f26de3962009c013001602ba183c145062e1b541ca906e85ff134c5c742ef9a86060216cc533013a0f82160c7130a5a1fda14bd3c51a7e1ffa11dc1a50e9d08c629f80c084271b8436d859a8413025c8424203a5161eec6f241fd8a8632820fdc54f0ebe0e943a741f986d630a46f241ef8aaa1d2a0f3c7b520c246a483e872483cb1d5c1c1873483b7153c29c874f034a1d420ecc6b10642288a0ebc52f0252122a0dbc6610cb6166a0dac23704760d8a0d2c5dd09ee42e20b3c04f1a11045630383608183148c2b2406f913e228c3da87c500d7060c029d1a90f521f3a018c543288e158a014c6ef22ea1ba2011c04319b20f9c2e0873880430dec64d400386b61c6c1aa80030042008c3ba830502cd008e011806f000600a42f18001041e00c443c844f00a6102c62840538002178c107835b06aa0c1c0d28d208063387c20588791a39008e03780210052178c001803100020d7c38e8355041e098c011806b00a6361c12b80c11c5d014e38e8053018312fc77b406b8d9e000c01486ad0042133c0188001069a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50940568801121a1aa410143e791b20c44492818f11560a24473838107fa08ac49543d58d52120a1e8c6c7026229c40a642038f6a122a0d0c381080d01ae49288d9040601ac1f7806b123e063c14a88aa80d7007400b815f06d60684453891311ba0e3c2a383d507a24c7ca1282ef05661ffc400813f028641743da806a87ab0c4418d83e711f10f4629a836b07a222641ea872487a30dac3c5931f11b905360a683d101c5108619490f0883f239c14188e0880f06bc0d582df07ff163c16e43fd87220dac0d781ab0a6a02b471e81f8840723641fe85990b261ba41018311083e0c2a101c92b07220ffc10189e487ff24ac1c885990b261ba41b581af035614d41ff80ad03f21aa43588121134a0b941a2838127fa25e4144818f11950ffe1c8820287fb23641b581af03560ff44f789e713720ffc1c58e4b015a1ffc40086a90d6241743da89a91b7246a44ac812105ca0e044c28dab031e23521fec36b035e06ac1c883fd1bca1ffc400889b0f6a418494589e5015a46a43e7908b0d5204844d282e507022744052897887fb0c440d5831b064a26d44d7895f0da20ff41a643ff863626e21f7c75b10b90f5e2a792e2870f1ffc0f8d05d113607c21afc36d1b9e1c9217fc36d064231a440442d5a162192a169c4d5288902b698583b6809b0134354834d0622009c2c68599015a1b1c19488ff124a23e446c944926164e52115c16f07dd02b61eb834d05a60ca40568387004e066448988f3189e24ac1d587571d8208aa169c0ad07ae0e1c026834d004e127419786c111ba23e4489890d02bb051417f40ad87ae0e1c38c804d069a0c440138199015a101c19482d305aa184c002908f004e05741d7835e82bb127421040ad804e0e1c1a6804d0332152c1eb87190622164c00b801d0b321cb43ab857307fe02b4194815d0dd6133428c908f08430ecc46c836b076e1ffc82e889b125623740f8cd6126be4b52056c387004e0d3402681990ae61d84396854b0a721c642c68011035a005c00e859903561b2c197813108de129c8f48211015a001c84781f10a3d10763d98d36880f16342cc83fb0d950e1e01388ff084212041afc35f11cd0136202849b009a22ac0c78918809b013438c849b02de0e1c1c1908f071206bc0d582e502420fbc1a6832907ae0c4420e8369076e20043da905511b10e1e1a68027065e0f5c233855f09360d341888027033e12041c384a3080e03645ce44a38a5224d41388936880f192c489438790b61e2c1db838d11d901362af849b02de0d340138407065e0e1c1d483ef211e1db402688e6880f126c013855f033e12041eb834d06220ca42039449076e200483084a3126a250c960893a8947239c1db88010f6a128c0e68924894714a466640c189b6030224ec38f0716252224dc3d7069a0c4447388dd071e2364699890887f7138c1fd44978a4e15920f8c30103e1122e8d48483824229c2240c1ad075a0c52233c36706d225a2214c5410e85108620288aa883b25b449a898507160dac36983b703f21ffc279937e88171d84900440587ae0a2447343ef8e360ec484743d7804e23fa1e8c42912190d361a6946327ae009c481807f0bea086a1dec3ef076d0d36a318011002e0fe404181030b264f5c2c685f70bc6009c47f88e706d216b41de891909be0f5c1a686cf07a223e418d8bfb07df221c38743d7a8c6004400b83f90106040c1e884df07f2005c00e88f902ba0c6c46c8d0f261a24aa1e8c1ad07a10ef6a318011002e020c081859327ae16342fb81ad003a063c46c88dd077a0f440ae43bda7ae06b41a683bd063623e41e8c89d06bd0ef636783bd0dca24ac89f8de4877b164c2cc86eb0eb60f441afc27111d90d3618588f9063609c447682670cae1a1c804892a8457247c47f828b11cd086e10d841d116a0a2c466421b91822704146896e83ab0fbc47c40598a860ddc53b4027804e0e94495802700b20e840ea832d11c223b413788e683c706ac4ae86d3063a3f4c0f18fb283ab06ac013834500b206bc16f86a903aa0e8c1c4821b11ba15243698741113e418449288e711b20ddc836421b80b206ac0138345035e0b7416f8011003a1b0409941d5804e0e7c47c40ff91361bc4128874280b3009c1d188dd00b2009c1d2892a80b3009c07f8027073e075447c838911e61c540b6805883ab15240138389113e1f040c180b907121d0c1dd808081ff0e84476408184ae09547ac40598542086c473403589be4be2019c4e92401009e0408027006600d4026c0110356006c709822b016a35ea01ac01d002204c42c685990e321b1c1e0805911e500ce013858d0b32020438c86c70b2e0f5c76b80330ece18c44bf8ebf0cfa3a32019c1ab004e16342cc80810e321b1c1eb8e0b1c66078c4ad89810e36261476b800312d225f43b485270a8217d440493d7111a0cac44d903112d9009e0138081069a1c642cb858d035e06ac019832d28c60f0c16f82dd006a1aa409080ad01fe260407189348067009c040834d0e32165c2c681af0356006c01983c305be0b7487f803509460ef48f1804d01fe35444ba8e03087637ca019c02701020c9c019808103aa1c6c49541d58b321c6c2c986eb0b1a17e40d58ecd0e32165c2c681ad03561a1c01a826503aa381c6f68e0f04aa1b4c4c341d583c638dc71586d3045a25b2019c3270065) (ReplayFast.packedGroup 6 0x24043a5c36d071e28920f2c16d099e139c2748915121e151c0ae88fb03ca249c296874a83cb151c0b683c90eee12dc41c81e50a5e236a3bbc6cf0da224b43ab8d168eeb1abc29684888e970f141e483c70e261abc822882a83cb0f1c1e482c1124e14e441783c509ea122438a86a90d6624b40f288f48e930dec8a04723837e17cc10b41ed90f607b237fc6bb0b191bee2e691cc8deb11cc2d846eba86633f2364c6c91cdd101e82e889b080d1b1e33686c5a16610d2356c53117b113d61e383c90fed13ce27a84f30da212da025c37900951a8618d8317161d04ce29c8738807f00fc88481328d0f0e441b68a2b0a4e0edc37f870520a22fd2336c52517b119361e080c28c8b16cc2fe42f79fc60bdc7ca4639854a3fd2318c3af2139187e06b82668c23118c97844ad96222a640948b44802f005c256415f802e057a0d0c017034106ae00b81aa861b005c18641b7802e06da109c0170425045600b8114834b005c0d2401b802e006a300c0171d49023600b808c85a3005c16845e9802e1a822eac0171969174e00b90748273005c09c45cf802e324a2e6c01725990b2600b82c88b93005c9a245c7802e37722e2c017238916f600b8a168b6f005c6cc45b1802e48ba0d6c017035916b600b8e728b57005c6ec45a9802e38b22d2c017256d168e00b864c8b3f005c980459d802e4bf22cdc01725f5166600b92a88b2f005c9584593802e4432223c017088d04d600b81348b1b005c2cd401f802e007a2c2d1f10e69160e5908ae304e22be2026c6131d95009e06c819e802f005c2c18026802f23fc0268283002d0136470804d0b0708a400b45818e9221722b7c3530a261d4228dc617039914661da94368a2b14dc27485748a13226c82e85490a120602288c38122e9143e828872e8a1b40543dd8e4a8a134a84691450788de138c26644fd875a075227bc1bf0ca5022e02a808b0ef1051e3958146897b0aac96d44b58a4e1ac44418808801f153c29b85fd0bf213a43ad85748017003c005816285e3042c178814a895b05c495482ce894b0e442a093e489470e9c898449d864201aa0dac12903f1000600081b482bb0e540ae449b8a823912245c16f221500ce29b803286b31d541ac448186fa4e1220fc39f1bb5103629b8ec8881300fc31c43d186a214321b2c0011c2506be0d790a68163381405840499c120122168cd9911150b261d593f8857b16cc877401180224dd215dc001059108ee2d985148437000416841db870a2f420d6c3ab24fd06ae2aa82130e9d06862aa815f86fe0e940af418988c2118c624415f8eb208ec6d340e9a4e643f4397406b995a159200dc75703b5005e47385970b2606b40d781ab002e006c1be8a61047e184c002815f00d6062431581d50cd20ee41cf83bb0342078c08080e883c702047ba82531fd106861be8a610c2600140af81ad035608fc2c98599133622e44c3810528c61bac0f1415f835a06bc38d83a506c501ae49281ad03560df411f809714c2184c3cc88d88037005c47381ad0356057c530824320ae0d941c288ff11e6025c46c806b034209f41c6821b003624940b5809703561c4c3e787b30f7a22643d882b7057a1bc4126824f02023d3a10dc8d911a214d419083e0834323644cc85350f9e1ef444c880882bf005c47388ff02be06820eac71921350686476827f123d057e476862b124a0e3446c836b02d6184c0d587131a920734446889706221e240d091a911e60ad415d86f1049a09447d386851f45053612a82571ea9005e00b88e711fe37342278876802f239c00b81ab029a0e14646821a829b005c1da806b033d04c67558800802f23640d5836b002e04c41c78387263e20041a08925035a06bc0d58719070a298411f8613012e00141158363075e276a098c481035a06bc0d581310e320e14530823f129a184c04b8533000a3b8c1f0413186d606ac0d6848112aa10244a4801d874e320200bc481002e238420f88dc802f0c4424083b50b1a004400b801d035e4f5ca31807f00060f440ea81311d5e10348b18385029a45b40af84c31a9a12aa1e8c311035e0e0475783d088f70ebc1b14467820208fa00dc011002e007400d83e1045614a44ea441fa55e107c14881ab08ce27ac4a3931f033620041a089ee88cf06ac18c81e903ea0c7c4dc8ded1bd641e44d4441f852206ac20f8387068a0e9c188831903d207d4530889113621a247d34387870e4c7a20fc1ad04ca098c31d8cf4880f349c6b0425b8da6096a202c09704550f9e2ea8fa0845714cc1f0419b870a32320c4c40701d61c6420283850312423c23d819a831308ac202838503560e240c483e707720e84659841e8313119c1d6848b0312270413e8996891710141c2862b14c108ae20283850456101c9124189852a0a044c440e9802e006c0c480e8890700640344467880e44ca21ac3710af5107e48f892b11da440c46e4407880e49dc202440781d6086e9c0821a87fb17941de421b835a06ac1fe821b070a08fa1fec1ad03560dfc11f802687cf05bc38c8434869b0dac2998176829b053446c4203889e3782035c20300d60d321e8c31b11f10d361a6841e80d7249403588d90b1a004400e859907a2249410181a111b1080e03588d90b1a004400e859904061b1c0988a71029b0534492420391b201ac188836b07ce249446e838f263e)) (q (ReplayFast.packedGroup 6 0x19bc96588ce8cdf115c96589c88977111c25d92cb13d2233c4a08551878a0f1c3c8454fa35214d489344d38eca1f9449342c18272079446488af0582204c3d488d289771e044a2853313b1107683087b523520f543d8440d89ba243a14bcbfb05160edc188832104fe249c47d88e911ea23bc1c28600827304e448542358a6a213209cc23512420a5c3ad8139081a0fec44281e5121e12ec3c1440d852e04e40f2840b8eb6153c32a87d314fe178493a4297827208d420e853709a60a5c20589ec852f134c20e8139046a07941c885510cde27244a987f50f3e278c237840d26d2269c2a58367052d1036395840d1e9229c23fac66f09a6107411a83fb0e6e278c62789a68cdf134c20e85370272102a2a8c4d3083a14dc09c85510aea1d8433747e7814a49723cfc4d70fe9134e269892d124e1e7c2a488de8f3f14c446f871507920f1c0b687f91146225c40287778e96348a337c1e5046a27240c789410cde233a20ec4d3083a243c0f284bb89ba241220ec90f0f3e24b411a88df083a249a222c457115d04e625d892d11b61ff43bb92770ae61f9c0f284ed11d214cc1e283c7014a34dc3dc8821088a184c09c47778ae61f9c26781e50792241448a892711b619bc389853102d622b40c788df0a8e1ddc27a8d171072201e36784b68eef0e3c3bb466f88ae19ba3bbc8fb0a8e05143bb47fd846a24823f3c2351242138c487854b0976133c3cf892d124e1d6c96f927711de09c447447838f3e249a269c18f0f0512ee25d84d30f0722b43c1866f11b51e0e0f28457120912ee25d87830a6614ac49f4783897615240b6871507920f1c40684f50ffe20b444f8d23099e0f141e4890f11b6122437c8de48977133c3fe423589761f9c29588070f0605ec11a4807899e243c3fec4e3100d1f9e25d8715078e0f243c1854902da203440d84f5113e1f9c96a47d5887a386424446b3878a0f1c35944bb83ca241422a892d11b61e0c0bd82350faa151c38d87a9124e245429c87fd0eae12fc25d84491bcd1f563c1817b046a15cc46d88590f0614cc0bd8235099e05b40f283c507920f1c74a87f710522054410828b087a09fc33d840f0fa91e0e3c188da9027115422e88c48f07237c42c87828f530f141e387a88f07063c4564235846a242c46d866b03ca249c44288130f061c544e684550bca0f1472a91e91cfd204e2a4892c8ffb0d4c1a5801a8f0714cc0b683c9078e1fe440688a310361f9c96a892c8ef30ebc00d423583ca1de43c0836d03ca0f141e38235127224f46d8861708aa1ff211ac38f02da079411a861710261e0c4ee481384fe0a2c0f282350c2e25dc4c892af052a232211ac28b02da0f241e382350a920a5413f87d5102623244ee885d93224abc4bb4813878a0f1c22a86728fab263446289cd255e25ca3bcc3c5078e252c4a7893108aa1ea2269c18f11bd07960f288df031e134a359c36d0a621f52269c6b309a607943bc88b112ae14e4900881303ca1d8414a89528ef322b42a886b310ba14e42ba87610ef12176269892690b3117433746b389a6204c26784e709d2236c359880787221fd448a46b383ca0f24493892d121e237c1d8801b070623d40ebc6b303ad1fd61e485450da24cdc94544d389a613a4267886510251de63bc88128fab185c3fe8db089a7236c45687f509a60fec42c87d48feb204c456885903ca237c496816f0e36243c3ee86af0d6a226474788f511d21e2c13e8e4b0fe9134e40388db1026217426988658f3e243a42ec8ad0aa2216429b85750fab24b4485875b0faa248242cc81307d2236c48a8535072205ac38983c9078e15143fb889f251521361c8836d03f20f54056482b8a6a0f141e486af0911204e4808191100f079446f47d5878a0f1c22e87a88f8f05ac3e342c19186111c46b41e58582079444287d48cdf0f141e3907f0a6619ba3eac92d0faa242a3fac8ef20f223ea20ec5490e2a05b41e483c711b624842999277101a107447447d587d215241ce871502da0f241e388db0a661fdc44f87d48fcf0f141e386710cee10f23ead28b12291f1e1e483c70a66027492e478f9a6e25ea3bbc16d07920f1c28087c7030114b61b6931e85831ddc49382c1076a14b448787d50a8e24543c780328fab249c3bb82c10f021f52296c71302da0f241e3852d0fce203444687dc8fcf0e3c2a48547125a2454a12831b11f60f3c86788ef04fe2482160c7e71202064c45688db0582151c3d542c186f214b4389816d07920f1c160880d0f821ecc4468ca123524ba43e788ef090a23a404b87290c2642a23f3c7e7121d1fa63af892c8fcf00cc48087e58ece064c46d89210faf22b49c9890a89a72454269890e8fab0db4389816d07920f1c40687ff111a4c7c38290e681e305b41e483c70a021f1c3de818301e205e23c1c5490f051f3630b8d488eef1ddc3d5c3e912291ea630b86728f3f0f141e486af0a5a44bc3ee478f9202152c0f2846f0f3e24b43ad89210f1e0a2c474827f255e23ba3cfc92712020db439d8d3f0ed61ffc98f8bfb27b60c4419288fb11ea238c15285f5207a23bc13e8271115a23a403f8d948f1f0a5445647838e260f241e387f9046a228c33887428eef249c3bb87818a6a236a3bcc295124113ce279883d0e5d1dde0b685470e260f241e387f70ff2200441c8897096e1b3c368892d03f6) (q (ReplayFast.packedGroup 6 0xdac4d689a106360e2c6548d81077a19e44eb43398272249a14bc13911b613cc294816b07920f1c28092048273111420893b7124213d42228139052a14bc4644139867604e446d84f30a520f141e384590ad221443da881d1a6e10f4309890f09ea0a5c46d84f30a5214ec9b48739070a1e3c4b5853f06420ce219dc4bb0f0504e627a84f311b604e448584590ad2216c3c58e4b0aa10a5e46d84f30a520f242698565078e05ac902833b10b61e2c19f8721088a1c6c20893b709120a5c4904489888a10449db86a911b613cc29483c9078a134c2b28851105e12244278837053626f44e186bd0d6e12ec0db89bb1bc20fa4367909f137d134e2228411053613cc29f84d3137e4edc4e184bb07d226ea269c4d309e614fc2e285518aa224522e2c8db06d61aa4222841109e62fec18d8803100a1e14411870d0ad21b3c43e8de10eaa111427986610cb6164c4e7845913c1154647d8411053603c4013c0271739134e46d84f30d521044222855d0a520f141e4847d1036122441a882f0f16214472584d311ea23ec2e290de8a9f1ecc427888d0f9e43d42b344f585362402269c4f311b619bc61a8914897713cc1e285e508be12ec20744118822237a21fc8db09e614a422d855085370a6c49384110f56236c35988df031a1f5a14dc44509a6104427988db053615a448588df031a2144456881d087d0a6e20884f50536253a27ac4f309ea116c22c93b7105513d6279818d2752232423189d689a71eac49687750822057c2ae88de8823236c2798529082213d428084d289eb13d43ba45018e26249a27ac4f50e26153a27ac8db02d60f1c1e484f30a52150c3fc88970a0213d435487b10a9f1044493450189e6150c20881210a9e249a27ac8db082220b446d816b078e0f2427985290a861fe444b84111072184c6a489d911b605ac1e383c909e614a42a187f9112e184c6a484f510a214043de878b1066104469b8d3b130627a42d49279136e392c4e2483991b613cc2948543078e0f240b584cf095613d442885670ff2225c4198411107235244ec84531a76272c4f48655279120e646d84f30a52150c1e383c902d614043de817909ea21442b38439121520ce20884f30a861eac46d852902d60f241e389f10e260de428087f909ea1ef444b885102f2159c87a89dc8823213441984110a7611140d08900888b1eac4964411882205ec3d580f110711046279854311b614a4078877509a61114753841109e121360bd80f119791dd63ba84f2907715640af483391b613cc29488330cde134c0bd87ab01e213ac753883983321d64496483382f61eac46d84f30a5203c43c084d3033220cc49647818f0213ca419c53b078a1d6440b8e7509323a9a3d4c4cf0f5120b61bc89268f57236c279852907920f1c38a816b0a82481426f890525fe214432587aa90570634467482986fe1752412c627174d1cc629d85930e611e3e46d878f13a5207e23793048a9f236c0b583c9078e153a40dc8db0792075a40bc37f0eb21cd240ad3730b990bbe1b581450a8e0bba409c3ab0dba1d4a3fec533014a0e3c1f047f588ea39923f4c2a1062e40121acc64906b11f9e215862510bd1f9601383e48fab1bdc392452b8ab214aa3e3c5570b3e062a101c20307c91ea69778d908f3f1d1c0d2479189be1e0e1f489048f03135448a477589b6243a359c92d24f22482337c4d509b6277a2a5c6a9184914be13f828b10b914ae3a787530caa1dc2279c0f11235135e22c86b289a70f241e3816d0a86481225dc569102e214a19ec36d17f50346265887c81970344065801e827314fc1e283c90a46030409c833910a21be4718433987920f1c2b2833d109e0cec19c880c85ab149c16a8808888b0f141e483c71cea39c4902433d87920f1c035833d067e48120afc53b02bd10362ac815e853703c44a8845924f2254a09cc3c9213e42d411840f1827203c448041e58eae1b32078c29b125a064446f8447124e03c448a871302da07ec36781e50792151c48288db0a6a13d441c84d7096d0a6e46d829b097607940c8844511be05ac279840c897703c448a444589ae2412206c71507920f1c2a286d1107503c607888ad03260a6a078c90b01e2138c206890e887f0f141e3809d0a6610fa206c4bb01e2133c269852b0a5e20cc206882b0889103620689448a5f12ec1e283c7104210fc04e88da89a714ac14d80f1099e0f141e483c71a9e07cc30986a90fa912ee0f2890508ae242a222c52f053603c426783c50792122435481f3124d10361e283c90ee90b061f9808281e303c414dc139120103c6485854b01e2064c16084d30976236c26981930a660a6c2a888ac853714cc0b5819303220f241e3829b11ae234c46788b10e2a353c93b85490c261f9c45b429b8a6606441e283c9078e027421f882510421ef42bd829b0cde255c2a489f08583064c0c880f11216079446d816b0a661ea4160840d1396252c2238d4f139a184c38a85490f8d0b061e283c9078e234c16088b11a9e1c542a486132005103629983c507920f1c04e843f103e209441088170f7a15ec21a829b0322237c2a483c50bca103c20687e9124e1cdc47a40f18326242c2a581e51026111429988ad08ae27243b392790aea064429c84571296272c4e68cf10a920e741bc80f0888b111449c466f8a7215d225dc1e50976) (ReplayFast.packedGroup 6 0x1cd42b190b8917f16e42fb48bd897e080a27ec21d09f922ee2f9868c917311d416847e7870a14ec23785530db61b843a388350fce164c39c42498492281a176cfd705da3fc223dc71b043a11ea45bcf0b03d63f3a046c357011901161228243008a451a45ac1c5217a3672458c55f234d22be53790228bf7150c2fd46a188c6116c5ab468b915a1a8445741ef8caa1f4c0f786db0b4a0b442f9868a915f0c8458648ad8d422c82455c2811679229e18989fc91170a9418748878a4e148c53e488581ee03bc7a1488382ae167c8a3809490f72cc41898b1e90f3118422d8cea90d30a545bb485987e2164a2d6c27d052a2c1a23bc5ad08ee4752420c3e927c120b62db882b8bda1a42353c4750d4d1bbe1f48a6e8d3f0d9c9f945638c5a1b2a280c62b211913d626d8b64896b33e45b18dc3165d0c068b786950cde0c04647853b0a16152c64c862b06fe1c641d183c3096a08740cd8efd06c6170c34f44b59412152c33783010d2a21a41bf84b5277a13d462f8ad504f232c464586c7194913d65d68279172112d618088690abe1a543378c8f0a76152c42f84eb06fe0e8c1e18c990c5620e45048a9f096a13d43518efd05ae2db410f82430a024f4477c44f588b621642b185411a0233543f48cc4896b13d467d4301a2de12d410e93dd0cde152c18086950abe0dfc50486ed10821cdc35184eb10be20b482044b594120c0425a46a3865a4c6a180c66f074605bc2a5869506fe1c6443e80b70bba1a8c10e830109011a8e351854b0cde282434a837f277a20aa351c55f0d2a152c0ed853b10be13ac504866f10f221f405b85dd074605bc1bf87190dde1a6c3518ba706c608e498d887b19a633fc3f48cc3065a20aa43dc281194a02747a3487997a60a045d6454b8cde1a543b28b67141219bc34a87590ec6152c54f8aed10f2118c68191951ae121e697888758a822db225aca9f096a21d22a5c66f0782152c06186950eb21d945048b67153e2db458b86c716a5210654f8b6d1082213c42c889b202a334243ac52910ea2db22a5ca090cde1a543b1854a90eb2c0c5ff8b6890b3213c428889b0f6a10d442c8cc490e33a2c94082e290df06ec84282430e5639a2435c5ab090d21a693c866e844b08942c948659e7a03bc7b0485f9be22d9a3cdc5b70bd61a42337cb390d2a1e6c0cf92770cdd21761908b1690b3405465c466f8cde2822426c5230a4a33ca420c66d16a5052e0a58009a2e600223cdca090f362ce241cc5290a4a2f2a41ac62d0c4a1632419d13f1c9520b64198293105920ce68186d319a520b661e86d318b120ae4158c2d052632ba415c28104f2315240dc36d04c24c7a3c7c5a70f1d1ab693090b30d59200e1b881788aa30e442a845c5871a17123c7c78f1ec91fe63ae92de8fcb0ebc65447d78a4e159c85892c08f5f1ed46dd43238bce0c8c388478d86ee10f204dc09b013e02745d0409b98f6026c5e541fd8a861e340fe46958d2a2daa3d5c32d037600823c0c6591b991a56504852f0f021a545a9479b852a2da23c1caed05162da234ac78315760a24576827d16060a545b483d716da15249f7829b1651190e34a86428f070a24576827d16062a7c9c9912b16d1190e32188750f051c7638e90f28f2306ec82b478f90de1e0a068c5ab10f9022e068808a80df0344037405381a2014a004c0d100111dce06887728f07034442047818f022ce42978b530f060f5c54f8b6d03222aec9d087a115d91e0e5a98a0916d24e4c54f4781967214bc3c18a0916062a7c5a9878124c21ecc82e92791c422db23c1ca090a97152c581478183222aea180c30121951dd61c08db7037604bc8a740fb81f63c9a359c3ab0cf31d6c760452f8a5e065c5048b39052a2da413e8b03225619be1448aec8b8b0e2c6484551871a32c2297cb67032e28245b585510a5e2a7c7df8b691b46397457645518aa214ba014ce25005115465048b0324f2152e1408b688a5f2db45b58a09153e1504293852f0d5a2d4a297c84f10a2226c3da9061206246a440487b1165204842a58b168a034be461e44f5a5f23342279c37314ed135e1528d1e867f0c9c19f44d390d202e49d744bba4f22db225ac46316d1125e2ec869089132004725444583760d0221fc3350615013629380ed009a139221ed1bd21620302208d1070d0d0f263da906107790f1e3ff884f111a0edc24b870514590f163af86cc877b03441bc8535235205e46d8810b00561e6a17ac39d0e2a05b482e889b05ea1bc219fc37b054a347c078433b849e1dea19cc2a5065240f214dc36d20621eec5fd4297994e34ea0ecc533073a08ac68a915a8273034435880552116038c44b810b024a1e240a587cf20f61eba078c7c1113e348c9b586cf0276362a068c0d10f0203443c884f281a3104422283b1053613cc07881390a561b3c14b853f03b227144df86e513560344654899f062e12d2068c4f3052e14fc14d81d9137e04e4222841101e21dc406887e483b313cc14b853f122a236c279852901e2111409c829b08220ec429586cf06720764372833b0ad2216c3c58e4b135a267426b8ca913650cee46d84f30a5203c42228139053610441d8852b0d9e0ce40ec833b087e0cfc654933b01b222f219fc4f30676114c19c84d707d2272219dc0f1088a04e414d8411076214ac37288db09e614a4367833903b2)))) (q (q (ReplayFast.packedGroup 6 0x10c1058690808705c40a488bd267205c40f08883030a05ec11484b127c2010a173c6910d1e16cc1f483f10bf90a7610185f683d71b7c37382fc829305c4a1b837d07460f0c441818501be05249e88171117a07ac4314205a06e3d0c173902c83d7078410582050d4240dc7c98f43205a3f7403884a10b96095414e4149910606140bd8171045212c435080519e32010c0f58fdc80874f347c98f19229a0f4c020804300a201c4807814924b60f2a341c6070bae1a0c33448bd889e220a45cc5bb05c901861cf91790be233242db80610dbe22c6156830e82933e047c9810b02912216664837d1bea0f0a0d5c3a50355220e441817111da03da07ec39f0e3903de9ef80fd01ee3bba441c17101f7221407d890c90c70fa4043477da1721ccc29d92f68b172c6c5518b2d0fd22d820b8c55f032e0fa40b88d1302a22184a1b83c101860e8410e855f189a1df4895876903aa0ac42c5926b06ba29bc85089051fed1df60b8821d0abe43440cb47498e321d2217ec2fd11a91d2629d90be8dd72a345688ad927262b6a241c71b10c50eee5468adb20a62b4a176d1cd02a21f1c2168882840716cc9cf41cf895e48ac17141898aaa437a0b8c3e902e101860c2806082e350dc0e7876314de05c2030ca6906fa21b48c580610e92483c8ae928882e350dc0e7818902e2021c3b183c103d2510c2b4884f113607de56c8ac71bae2b720e7d3e1286e05c40438189078207a40fb4189a86e05c4043875902e250dc3ae85ff039e22c40c441cf82e2073ca1b83c1040607a446f4203878206140f49443117a080c7c882ed1595073e0b88087039d07de56d8add151a1ab456841cf8abe0eec24194370ec605c4154877d08b6118451888b10bb6073c2fe86eb197616d435881f691630f0476f477da86e0f040f4943707761d8c0b888b0877705c42ff9437078222e40b885ff286e0f041dd855f032e473476f877c91733b7c0c448b191be50dc1dd91cd0efb510c2608c42855f06f48d141718efa05c4157805b222e0fa4041c083037a00dc121868912011df6157911702e20fa4391c05b010600dc1f8877c855f157c0cb83e9055d16c65538b7921162c7a157c171030a50dc88b84770e460eec157891506120fc447342af82e250dc88b855f055e11dc166914d0ec650f43ae93e1000606143918c4d07760df407284830b62125436782150d1217b408f8121116215042b3884f10a2226c3da8741066e0e5c0bb8a9491632a9c5bc8cb7163d1256626846f11de47541f8849505b60b4223bc3e90b790abe1f4800302e2445ca1b855f189a13c445882af032e1c8c1be890311721d8c23b48b9837a35dc48c85ed1171240e0308185147a483a157d43711621d8c2af84f1189a000c0b883bb222e0df443682cd055e11de29e847691af06ec28bce8b21090abe39193ff09060abc46b85170bda240c88a42af8aa613341f993fb248d029e237891b014d05c62af9437222e05c415788d991b22482033c06724d9236603e88d892430eec05381bd006e065c121868911d1247e7bc90690e71246e01e8039094d0abe0b89437222e0aba489c037037a090ca0088f4855f23b41dd805f07e20fa448982ae9233154c266891587e21b7c168417187d205c225acbef25ba2faa204d2dd17e505c6a1b855f02e2445c45882cd0e460f8c25a855f0811243e54887cf161110261548483081216e42624409881211bc26084a69163445c2de48718aaa085490c88be801b003426c91808a3b2ecc4048ba889b30b343e34419837621c220bc4170832085225ac8b10abe23fc25a42bf857e3fc225ac4d9286e14743b1875d222e12d4476c03711b123061f48082896b025c25a85f5042912d667c93e1188613d42a084b50ace21443da87cf1181239e15682d089b30fa4a1b82a90a3a1d8c67c83bb222e4f8443284d903fa50ac474868911cd12f60a984bc823f090c12281bb037e0d5c8a388d7023d1df60de89011f3a090a2dec77d117d14761f488ec855f0fcc1f888e70aa61144216851d057a17dc2de820f12020004157801e91cf0fcc47348ed87e6243c90f8a6f11da2192489c62f243e239a317c2bd0c0e18bc3ac866891cf239c121490f87d2243a45fc215117e0832487ca6f11da310a2dcc215041a16e485048b7a74e09120f4c8b703fe07a2486c8851ed1242e01e8e1c92132d845ba8b1b0d6a2a8a482c4c11a25240e02d8214920306f410748ff973a065a46fcb9311bd23ee47d90250cea40ba47dc6710cf6409a0b8c19707764c3a08bc171022d23e60cb83bb0f8d23d67cb824291e706ec734908491df065c0c293c691db157c26c8281177923a62ab818b02ae085410788e7837a020a07cc39b01023612077c0ef1dde03e479340f39e3e03cc7b840ef81e603bc77448e39e3e07ac7f144d99602136457e41e983d23c022c8c5910b7923865568bff157d237e56381fd1551237612285bf047d236e7ee81eb1e311a962a08ac28a2f145c352836291b30fa416048d788ea1a9446acecf0b19234e2f98e6c91a30dcc1b88bc0919f02dc43e86db036d233622c8bfe91970b849b9911091930e040dd8329217a48dc462c3811b7d01261ef85c10091019603291ac89f30e441c58bf8818313e406048c389b62d42460c4df09b62f12433d05309b6219a101c6e50405158e1c2850508ea) (q (ReplayFast.packedGroup 6 0x2a4457c852908371b4c4c9406180c200dc2f580f5247d082e1388af080c303642f580610416128425385290845082e06c8b9d00c217ac1058aa715362a54369852517b5082e1c2838d0a52106c315842316b62cc418d820b07c214eca3680970e720cbc083849f1021108e0a68a3a8837157c3b784230636082c39b832f1ff5082e72587ff100a226c411901509ea15a2030c06100cf50dc03385ea82a32b7c1458b0680cf03645ce8a9115f2392c40288230ad2137c1f48afc80c350dc2f5806101b20f940a88b9d276e05bc20d853b0e92082c21682270b3e019c253c271151d019e29d846f07624edc0b7836b0dce12b40908805104615a426784a709520f7436088cf0e5a019a20dcbc908360dac25688010f6a456c13f8bc2895b0e3413883b706362b8a030c4ad02de14ec3a481db0fce0182256c0d9173a0e349db841b06d61b9c09085cb0d160edc40288230ad2137c1f484ac88372a5454e841b09b622ca373d0550f6a09fc400841b165917ae2f58afa8dcb03d450045eb8bd650dc06c8b9d166a2d0429282c187360b022f5c5eb15f5172e1f383b101b20bb40e285ca8bd74edc59e85eb0d0709d457245eba76e2cf41d8943707ce03641f28b9d05da17ac197800d0bfb09ec566400d80f200322f5c3e7076203641768385038a08fc12182210c5a233c109872b1bc21fd40db45cb870a08fc12183570c5a0b9439588ce8b4b15043eb4445888a21422c8cadf0ac72a443d08b088aaf2a4458487cd160d13669fa89fa89832b7c69b8a90894309c457a449584fe2dda23bc27f16ad108e13f8b2c8837392c17e43e7876202ac05481010f8d0f4e1c186bf0e650f2e43e80b907ca130c1298fe285fb09fc55142cd8a8236ca160c99304731b4c59040f5847200dc07a42afa02a2b8a11cc03727e9042618d8af881f3283c50889f91096281207acae504e62bea062c5530e924962030c4491bc101468b2811480871b941854037806e157c9c681968073001407a82ce806f0fa40219437006e00e402892cb18be157c0c2873d14c62924030844f07e21a3c34886290bf90186508823901f2264c3698a4c80a30fa4a1b803700724b2c02180610e7a0df464a8109277a284453185410aca214483080c50736139431d8050821350dc01b80392596010c39e8a1114c6020a072c2551fb9020e97c89fe8073020ca1b803700320fa404381bb065a00e416040dfa0c20bf2041c08322dd031652c92dd1495020e1f49437006e018404183c102b2010c64a875d14221cf4531830b0d9e10c40848a590d62292a041c3e9286e020c01b833100861d7439e8a63010e29240f489f68107445c1578043286e00dc3ae8a1104721cf42728eff0d9e0fa4a1b80370086018439e875d0abe292406280030746234c1e580e501be020c24a82cd003d0f2e2ab84c1031503161d1822911de23a446c86891e2a406c0628fd6855f010c0f5c3e914c50186021943707a6157c0308185149e27dc1f481ea84730e5c15741eb89e2021c47140618abe065c2af83d3286e00dc021837d0112092411c862b19321df403081eb277a23fc8cb844f24d107ae021855f286e00dc1be83d30112293c12483cb047218ac64c806109e2158c2ab817b27a64ec40f08f85099a21b47bd83e71e9901861be83a3078631349e0833102b223fc0f580610d250f4e20d886307a6006401b41cfa306073a1e9d437006e1d8c0218a5d0c6a106c1e5855f078227dc1e98249011211dc2788f7d084607fc7784477949e221c50886350492022452e8f7d1f121bf4084c4310212296220dc0370abe469c20d403980723a2c961441b808650dc3b183d30032106c34488ed21790f4e52783d28837293c1e0820f03760f4e31a8249011229747c143cba86e49e401b42bb85760b5c3994037808600dc4fd827b141905fe0bf807085fb4a143d742b18a4a233201bc043006e27da157c39b1499055e31e8be2806f50dc1be803705620fa40ab853b21721cd4312885882af010c1579437006e1cf40ab837d277a298c17e8a49089e40dc33886752066494c81642b1855e157ca1b803700861cf40c2837d277a022412483e905610bf653292f9150d0ac6527855f09e229247bf42afa86e00dc2a98157074a113c3a842398c6a29747c6415787d2055a105c71f269506161be86a282af157c01b943706fa4c6c2af8157032d05c6278902282af010c5319437006e0ee42ab818b098222ba02dd0e31a5e090201bc55f032e00dc88b815702e2016c4604171a22e11da0abc2cd00fa1c8a01bd4370abe00dc2ab8b9d078205c447c83a3031605440b7837d02ae1d640ea82ed085a36443a491b7007e1064158417186fa0abc16641578746155c0c583c1173a0df43b4815705da23b41f4887082af0abc0064037a86e0e8c2ab818b02ae05441e0837d228e05c43ac81bd1202083401b8243040606f4480820d0d0601f42c885f682e3155c0c5815102ae451c10f891309b1052632481aa8087157c021819680a31a4434785b324bd010e0a48171117a0144021841b0d21010e0218883286e05c445e92b90292061402881eb07460df495c86910d1e17ac2d28e2504724f8a0f5c37d07460f0c9e986910d1e16cc2f581eb11621692028c1710086021c441818502f608a425893e100a1010e0a48171286e0df41d183c3117a) (ReplayFast.packedGroup 6 0x12f41ab809487e30aa413a83f115c1120e006802f0abe00243b48555000613c42368661090513c6072848d8476113c7b082531fad120e196837b08920fcc2268473117e041403c8007003e123c2468ec3257511b61d28555097e1d4a1f8ca8f21162bca15fca8f0f9a2bca154caf125822dd2100c6170c362bca017c009001a00bc2ff855f09e215a4428906120320f047f8820115b219ec2f287032246312a11dd01d04aa3f5a017c02f001a157c27880090a7a1da41d280e51cf20f047f882a90e8e1124810848308ea06dc11d86350df2407a11dc23b1ff10aa62aa87530ea21b8408188be805f00342af84f100121da42c482a90c6a02242c4901b203e3dfc1e082bf005d0aa6278832d1e1a0e941968e53020a21c2072c009010315a442890610aad0146292839b01ca1392004c00d00121d8c1f4837f01021bf429d90b90c420142053c4df15f90206006800907d21c8c29280a708a6116c57e8081006e219c51f85410aca21443da8d37143102065a7818d0ec614942a0839b0aca1394428863b0f6a1a3c315808101724c745f28d371705029e006800907d2157c3b190231d2613c43a4842b00a30fc4414400987d21c8c38c8525001a002426786fd0a7611bc3e3805105e205bc01b8a63014e475405982a885e30634028c4930dfa133c2a08567109e207c470400980a20fa40048a6f0ad221443da80370e46284443c84c080a30fa40048a6f0e32014429d846f05e215042b488510f6a00dc29280b3110622c4439839b215e139412b91d51e490bc61f4800914de15a442887b5006e14945ff84c080a30fa40048a6f0ad221443da855f006e1c8c2788051016622c48578f3c80130fa43e386710a4a0024006818d08da0bc4583446d8a4a06341bf8bff155a14945ff85410aca213c82e871501d612c40b68ce117aa4dac6b083f100aa02e434c842708da044c90246998c763642236c53b08fa14942b28851103a109c21592050b261a6439c846d0c261e948ed84428ce30fa40048709160e14942a0856510aa206457e867116011c26004800d031a14945ff82f18a8215944278407157d00263918b0b16ee1c8c1f488c1117a00340c6837f09620022018cbbf1a6e31ca004c8c10ad2214c3c288550f0e21443da853b0a4a2d3c5618aa7125217941cc931d006202fc05e88cd0c261ce49b486a9163e1c24388880308f2028c1788123001123362f282570d012306229845919dd22f63918b770ad2215440c83e90e462d3c5b286718bca0f342074051a04619c480d8051203a19d480c85b307e217da028c051203519c633d8671203240748b290a091772fa469b8b889163287c69b8a44915f11645bb48878b363992441ca5717624bd4632487984e60a04641484b87362ab23a8d01d04ae3d82391c00d0abe15543ac815f07d213c493c86fd0f8e408a37ec4df09b62d12179c2f30685122622c845b141912164208a04801b1bf400684890ea250f45ac8aff15360e343918b5b10962adc6fb872d132a133c3da872502ee1aa4242812116a212ac1f490e304e20d04574484b801a1224a1b872316b6150437e8b5901b22e7414d8b248e47212c2af8723033121b613f8afe808f011c48f486790f229e2177c39505dd01468db805082931d740a448638c5222ea118c4d104611b261da86c890b30d9c46844f9871e13e2280c3850a010c0601b8300904b1d8c4124421874e1082300c0eb2571096e1c9825a815b0dac056417386a605ca06ec3ad01b911861c08600801b157c0cc884b07d2122437e800d276e2d0c5ad846109be281406c8b9d15362c9418d8d0e90970034244880587d2117e5a1845f16ad1fd623b8afe8f8f11642298b4a891345f4006845b08a61bf43e387f50e4612242a0880501b20fa45ce8b4d05362c8a402c03713f209c44fd448996f2284406c8b9d154e2cc42d084888feb1f1c006845b08a61bf49db83e914062d3c06c8b9d1532143459147e78f7640523e3c00d0f5f11643d4c45309591df6188905e812b025400f475186da0dac5e6406b8a520dac03547338b422002396c543113e1f044288d2325aa4dac6b085650d9e18ec09d80b90f511c8e0e494368dfb1bf459a471f8706166c39a46fd801a114c373c3e916651b965538d3715e917ae30b92308b97101c42745a58a52149454d43cb8c7602e41e5459f89be0fa45a143e78216022a1e5c25709e905461c0834107ce037a006c00d22f903d63a392710425019e51c8a530b4a296a006c067001a03d2033c00d006e019c030c27d247d00360338061079600340a88b0887cf06ec199415181b22e745858af90a820a6a006c1c902a2036458481c907ca0ec45ce83e705da2a4457f8af9160e0e2c30b81cd06220c640068ac68a5709fc10544c384e22bca1e5c3cb00c2157c26144f59ece094c7ed44c381b21db41ee43cb80ce018406c83e50762157c29584c303921dc41e5827f09be12b61f48b4a894f09fc5ba406780ce2bea24fc7d72582187427d8fca87bb3da4160c2531fb9019e372806119ba03645ce806705822d02033c06100cd0f2e1e58f7080cf157c0e48b35167e2a5c0338867166d072632a83e918c5019e06c8b3f152e1e8457283b107ce0bb41bc83e50a56130c3b88b3d119e36c40e483dd112e090c3c485bb17ae46a2030c06100cd03d607a89fa8847))) (q (ReplayFast.packedGroup 6 0x34017800d0012000c032818d155a2c24292872d0b422a42032c0650f5e000a032c00300120034229806507d22d32032c065031a029c93c808c814f49e456192790a4a150c2b288510b422a9a032c065031a01e422980a707d22a62053c5250b421cb2032c54108a614942b288510b42063429285410aca2144830884f1136405496e8065170205fc5bf406588621b3ca35813b07d22ee46c58bb68007002403280a70006027c0408b0881cb18ec22184271b210206292849e8007029c03280030012020452c40a780ca000c01b8ade80cb00240018065014e09cc053803715e62a3c9c98af0814f01b404aca0f01031e844f9406d806e27e2033c82123350196032800d005e0194001803700121cec2a0806700da1f5c584406d972e1ab4633406780ce2962032c003006e0024006927900ca01b40f58081011b0fa424940818a4a0e6c3368993109e2144367889b010209cc157406d80ca003493c8003001201b2032c0030a4a01940f581fd00f30fa40724065801a49e400180370a4a01940fe8273155501b62b488510f6a00dc036807904e62a0203cc56910a2149421886cf010209cc03c408182b2362c1398081174a1b1c6374081a0c21ed493092dd173101e629280790d5a4be46384079859a2e6a036c03701f101960018037001203e2028c6a50acd013608f814880070fa4001402fa4f22c2a001c00d005e02040068525000600bc2a18567109e49e4036402f805e00340018009012a01340c68aad00a20dec2b488510f6a2c240538b0b0aaa1f449638149065a13040e381e90682041446d8b8c80a30194028808c80cb15543e88149023e0192028c0a71615013604a856910a241843da802f001a000c004807900a201340c68ac30aaa1f440a4815b03d22aac9608d37170d07a63148e0c82b704041ee404d80f201442b4885120c201342aa87d10292047c0c6815395824b04555411f86fa18a496383310be61a4a026c56910a24184292818d009901e62928078812b15a442890610f6a00bc00680030cd603ac0048525076a12c462f811f011a14740b685431a6e2c246a491a90f9e1ec43898433012a1fda08fc18d18be191c2b4885120c214940a98ac1009a047c1cd84e501da18ec2bb41538c8e317c2b4885120c216c42e58568805f000c292800d0eba00bc24985410ace213c0368081831a0392036c4930dfa133c40f402f80da0034001875d001202040178153031a2fc20a9c525031a0b345f6408d8ad22144830818d096901360268c08805f0034004800300da00bc040808d031a0dec2b488510f6a1d745c48c0911760f0406f408d8ad22144830875d0b6101364048bf2805f0204292839b09ca18ec026802f00310136026818d15810136292839b09ca18ec21886cf0ad2214483092c1031a0efc1e08309023e2aac35480ed009a0fcc309815310c617b416882db0d4e023400341538476001c08181e881031d740408b0b0102029e1ce8422810315a442890610eba02041df83c10b622de455390612582037c57a40818a4a0e642fd83cb09c901b600680030eba14940c6806d014e124c2a08567109e0204072c4df156902061cd83c10a1101b6040856910a21ed4006818d00061d74004806d01ca054c1bd83270531054e2b4885120c206343ae852515824b045558409031a047c1be843107361b3c1e0804d0d12132445b411f86f2047a072c0810ad22144830800d00061d74004852528d604ec60f85b10ad20e641e08509109d01b6040856910a24184006818d00061d740048525065603941608ac125822aac1be840908620e6c27286cf0616056c0a9859909920914344814d00da0852160c32b0f6a06343ae837b053305fc45d8b8901be30220bfc52508621b3c20f40e5801a002400180810a4a51ac09d80e50ad22144830875d0b62003404083990ad2213c195850881cb0cac1cf9206810300340c680030eba00341e08080812b0a6423f8697021e1c5c3f140818ad221448308009001a2c2c04a85690102213a04acb7d096a2fbc1bd84d681030e7428440658ad221443da84c080070034001852500ca029c17885550fa2113c1ee4065801a01942aa8003074a1d3c25f902280cb00340048003031a0194292808100f30e6416085fa80cb15a442890610a4a23845c48c090f9a301a001c00d000601942ff844d28850196006818d00061bf423780a7099e157c00487690aaa149400680950e8e133409d806509be2ad44078b2280cb157c3b48555099e1bf400680a7012a1d1c032846f099a054c19583a510e2132403c801f020a4aea04ac769074a0f04438802f8206001e0a684f4800700340c680e5012a17fc017856910a241840048525001a0f0400180070475000e040855f0ed21d1c2ff85550006001e0bf83f103d1000e2b4885120c2000c292848328d604ec1f98449089e46b4239848d020a021491a80070076512a246c56910a241840838599158a4b0456d448397be2dec3e68bdc84772b244048ada81cb03942af80090ed200341d285550ea612fc11d446d8d8604bc9a8444d8782224476f83f180760fcc04243098f621c9408fc37316fd025600683c10abe00243b4800d0ad2214483084830aae000c017848d08da1984226844f07e611243a383a50aaa0efc2de810500f2001c24780950c5e047c1f840958612) (q (ReplayFast.packedGroup 6 0x3c0c98e94450142044c0454139920e0ba408b833f1625045e845888d20ba4dac09c8d6081cb045c01b800302e201440e4854101c907260288b5a822f000c0b88051031a2d6c55b8a9b073a14a42fd935f1b0903ee31d826681cb2ba45028081a5e22a6a033c285151901460e4830b00a2000c08b80fb03920204175809f0a4a03945bb8aa70c364bc40338d3681cb03ec00180510392218404082eb013e039c29285410cda4bc44288aa3152a207430d80e519ed0bae5068a110a820a5c4f940fb80a2000c43081c9006e14945718af5072e106a040c00300a2072417583bf013e020407380370abe02cc0cf80fb0ec628a417943bf8a4a28442a0856710a21ed41b4cd3713e50bae430803713f22bd4336884f11360aba0e4c3cf08a61164256800300a2035c5ce83ad079e114c204818d0a4a072497283e9077e0f2c10c8b3315322c8c1b48d37014a1c541c8816b0f660f8444d86f105d62fd2204c0d707fb0eb489843cf80a2000c1d680d7261e06345ce830922620f3c26587ac879f14941e783fd0812159c2a0828b16ed102642887b508120ef21feca8f15c62bd40b5836b071633dc38a854117b618ec2b3826910a2216c10c878b0ef60bac6f243cf96822a5c5728b3d0a820a5a092ca8f1c962b8a08bc66701ce4cf203cc7a10516341a033c0670f7101460928051156601e401b89f505122aaa03cc1170822049455f80511566000c9578aab06d201e41e787ad07d22ac43678ab507160c6c1fe44118846045e092800300a2045c55f845915662b0c2a085250ace213c44d80db05162aac25190151561045e226841115861504559852517b6159c367884f10b6226c3c5901527b62ac4557811708422aac1418aa888232b0c5608525089a2acc2a084110acd01462af8197024a000c0288555089e2b043338da6889f0494001805102e22afc2278aab08b2119444b882300f215a2227c003255e01460928ac30a82014401b89f51556116c9788a8a80a304945618003089e01440928aab024a2afc2a08297151501465618051109e226c80a823b1561113e0928ac30a821494001844d089e1d8c0cd8aab0ace329c545444f800604942268ac30a822b0429285670fae2144555837d212e2a2a226c45307d22ad2092c12522dd06ae1468a0e824b049422681ab0f5e000c22785250a86159c42d878b10a21ed4427905d077a0fc414b8ae50ad636b4725941f02760c4457180b927110fc61f88a8e889f113c09242a9967a2cb47258aa28357000c3d783af0aaa150c292844f0ace0aa4428885510a61d643288da702be37443da87870f0a1d3c31d865d06220ef436781ab08e60cb41e986130d02179c5468297158911ce22f8297153a49f4549445f951e2b8c57087e915d50aa6292856710a24184154444fa55e000a226c42302490cf6579833d15c5108e001817122f9102669b83f185162a5a1decaf11a6e2a8a092c12522f90e565ba9231167904961de916f0a8604945bb8d3b10a21ed43728003024a2ddc22c852504762cc41ca85fb017221da1eec553099a0fcc22491a7002e1d22092c3dd109e000c42887b50742331c10e889b20ba35849b580eb1a46149412581251a6e2a8c3698287057f2a549708a8c824b348c367813b11ca0abc5478d8b15c2200c23c81250246022a154c2a905e60afa1eec5430a4a159c69d87a88797114c1f48b4e877f0fa457343bd861245ba185c45308b60fa4501430982b6000a179c5250ace1f5c428944f15490bc6196938485cf196499c42cd874e4502160c5b30c6d0a66257936680a3149414c80510a82116460342999a762afa08bc719074e08741c28501094602ac05480d3003e045c25e41eb8cb20b9a0cdc37f270a0e8410e8c99033618ac0f59383040e1a4a12fce9f1dfa184c6fe928f0b3108ee06d84a283d718ac77e41a18ec6317a0bfc3790a4a153a0b8c5550ff1056e06d935a82b30c9c0614149998e4e3a08fc3a1043a4b92053c45908b6295a046c0a7011903e62aa83a50e9e1b8436d87d10292167441280f58b6a1a4a053c555074a1d3c37086db0342142c3e880f5106a0884442408d8aaa0e943a786e10db6191c0af837f106a0f0c5d383310d96170c2da8243020a0842036c2f304bd013693886b90b6e1a3a01ac555009a342a017c7b3273100261cd87152811000e0018aff000600d4004400d8a521484a1e81a1179d00260048037000600342a98a0515d200bc5ab8dd516b62a6c032c46325d2368c3da8b5910a2057c4618568805f000c0048037140a003493c8b5b15d22a6c2a0884125e100260018aff000600bc0048521001a0194206943c80cb14a45e74009801a06340018ab70006167c006802f00062d6c2a980090abe01945ac875902be0fa422f817080cb150c2b2885120c21ed4a0e80bf017a51ac001800916ae241c0758465077a2a6a017c00900062d5c6eb83e911462d0c22f8823142500260018aff001a49e40018b5b00120034001802f006b14a454d402f96b20dfc3b1859f0736139497c863b164a4ef41734009801a000c293818d156e1cb43da906115364b74589852723521ec409086a9184a0fa459280351685000e001802f0dde00bc001800d001249e41f48866801300bc032800308b6002450783770c3a07ac07640658006116c036802f800611640328b0700ca) (ReplayFast.packedGroup 6 0xa2c579849f09e3063c560449f84fe4fbc58443f187e213c424f8b3489e30a5414589f904fe27ec9f784a301ce27d21f8c3f116762cd454b87cd0f42223457284d309bf063c55944d391363eec96b8afa87e30fc45aa828b15d2134c26bc18f156d134e13f93ef15fd0fc61b683910c2e36c4145888d112e226413f87890f160edc18884d709a62a2c1f893ef1521134e298879902ee028c26944d789ae063c06b84a315dd135e0c78b0489a7417407584cb274608ec55544cb955a23ac25ed36b07ce3582249c07916ae2cf45ba8b6f15460e443d08af10926283483f827d05b21ecc58383112746128c0738abe8927124c25ac18f157d124e5ba8aa30f422bc459e836d072215242498b69096a2c6c152838127de2c1c368928b005a227c12b877d1a3d12d69f78b07096a101c3ff44b58722229496a881b0f82336a249cb7515461e845788b3d27de2c1c4ca876b07f61f745b0431384ee2b6203cc07906262d545ab8b35031e123e14a8a04862701e41898b7316822ddc14a818f14210c4e2478313096a127c30b8391052a0a2c4f989ff13f209fc1488799039a27ec4fb8097214a229a189cb3d141a2dd45518b2d072209f4144809d05b22c1c578879917c20c4c10e86130f222c6a247c079091e063c5b8448f891e01e4249818f1541124e249818f1655124e25e87cd11321e2c24986170f32025c3d08de504fe063c5778c3f214a2c12249c493097b063c59d44938d3e063c58c448f80f2063c5b74079891e12f403c8493168221a4508449389262dd425acb3f095b0a54507449389262cb44ff93931529124e24984ad093f28049c98a9689272cf45068aa3013a076203cc4bd01d612d403c84930ed6127a25ac4bd099612d4266cb6b097f13345bc44b58a6212fc5968b31152a2c8430b84b50bd512fe25f8b6d154e2ddc6dc87bf0f99132e25e849309962dac266d1c7165d132e29884bf16522cb447b8a951642185c2f58799111a2654051905d26d6358409f808a897f471c59c84ad16d112f655f8ab315862a2c560861707221e843cc81cd155609fc148809722ce2ab48528aa880f301e45968b31152a2c8459786170f9a12d63d08799132a2b8c148809715f24294565407980f22dd45bc8b3f154a076413f8097014a2c24579821d210a0a4456d4079896a2d045538b7700f2185c57a879904fe0a4404b8b0b214a2b7225ac0eb0a9212d430b84ad11fa2a5c3e683790f3222341a380a320ba4dac6b0813d011512d62a485310e2605b459e8b6f15460db43d081d91d8e1c945788097072a184c21990bd17c237940fc82350ffe18145b0449f893e2a545978b2b161a1ad41fd8b26893f127c59f8aa516e22c74299831307f607e40948b62893f12d424f83fb095a2cdc58786b5152d12d65b78b3b095b14c41b68ec70bd5127e59e8aa316362424189823489272d045538b7716f213e443d851a891f2d6459a8b5b164a2adc2a4829a891b149c918430d8eaa0d6438f85870619121e35b86bd05910f4e36e85ab0b3a0f4a242c71b070637043ac8ddf064e21f430786e30b56166c1e985bf1cd10c36327830c85c70a940e2838105c5120e9b486c10c160b7c00090d2866314ec360937881eb02dc327864910fa18ac64c83090e621a6c07a86ca826b37441bf83590ff2195c2438503066220ac09a444d86fe1fe4281844c88ff0dfc29d92d90e6a189c31086b70f36164a239c7c511461b62227c329240d11361ac875510d6189c85c44238cae187a049c385012510861d8826288370ca420c43158762087418a4093854a3b3c10440298052024c1138e0507c910462758f4687c33b3c2d543cf86fa071419391fa87970df40e2832721890cde19b857a878f1d6462f43bf874a134c9c2433f81b609aa185c6a90a76205a0e3c1c5038d0c263aa8c9906b221f405b85dd0b350bce10e929885d7326464783590b36140c3278d0a84130a941d5832904110b8e83087b51e11071e38d83811b82087c1d582a502de3b3c0e382e50d761b0c70a85ab0c9e37820e3c12f025a173406583e4838b1c6c1c08dc1043e0eac152816f1d9e071c0e285ab0b9a222a104cd6d0b361b8c87841c98c5a1cac31285cf23e60b220b8c381043a354c24541138c262322072c20902f101960dd88f319be0b8a028c6d10861000e028800d166a0394184805116ae003459a808100064abc028800d166a0194072408185162ba2032c05116b601440068b3515360dac0328081164901960018d4100c9039601b8a0505122ba2050c36d072215045158687078e200444d90610faa2fd2040c7e717f501968be800d80a2039401b8ae9140a02045ad855501422d5c54d800d00c9039605080e500a2044c5748081001a2a6c001818d156e150c5ad855501422d5c1d0856717fa214c5ac87850ca2057c3ac8dd1164a2d443a783110fd2136c3678b130e1e0cb42f38ad0822701440408003255e2d6a040c05101422d5c2a08113006e281457484630101044e0288a9b00a2000c0c68ab7073a03ac2a080a1120e092c29480e5054e159c2fd8ae9109e21441ba905d0f6a05dc0bc936b00560f9a072c05110090286072805101422adc0c6848481430144072848500a22a6c028800302e22d6c075839d120e0e84125852901b6154c32c92bf07d21cb4863842716861ed457492ff09be))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4c50580e516e64f549c9807881cb01c45508071058a010c5b88b6f16aa1f3444b87892352185c9c98a0b11261fb43cc8097111a0de40b58713031a0f0455e8481093e2c141cc8137160a04845aa8b7116de185c002837d0e26039458c8f230d620af459580fd043208dc37882b9056a3ec207ec3a50e360df446e836301fa0a7c0db86f104a209347f342bd862e0a8415e82c3036223d224fc07116e22d545b79393255e282a240c37d16de42a41228243160a08641cc86f1026e088485e81bf16320a8459585ab0991118613a86cd16090b160388b5516e20b141f3caef06331e8455042c580e20b145058043031a2af45b88b5516de2a8418c8b7300f34e8403c431980e22dc45508b6f16aa1f3444b87892352048430b8799012e010c3668b0504b2039409bc27b15ad01c60218071026e0c645ab8ae90c32064c502879715350c66021813700e20c6403881370b12064c30b80b3013e1e6443f89f2878b2394075824b031e12f455541fb95ea1e84553409f83f6027c04e8a8e83f727cc05289f8826f01c40c9813703f60e560c88ab683f728145ab81fb0ebe2d6c8da8aff27422a6a0fdca0516ae2a6c0fd8b5b274246d457f41fb940a2d5c366828115fd04de0c9813700e2283455192610f661ef482e889903f6064455f41fb941a07ec5bb93a11c422c1a0fdca0d0ebe1b345838e9b16d2414c1fd8b60835706444fa413780e2064c0d5813700e2064c0fd436996160a0450841fb83f60da454891b513e50da69c9807883f707ec1a3ca91050227ca0fdc37d27261f3450889fb1126225c1d281fb0ebe1e143c486cf23520f0c188834713fa09243588033223a1c2a1a3c32d04f627da09bc071032604dc0d5c3b5032221149c989f4826f08741d08071026e4e84663888d27b206ac3268a92835701c41d0821d026e331c44693d92742064c24089f315260cb414986ea826f064c03881ab0ebe04da0d5c6cd026f28449c98aa680f3152430b83790f9a1e641a3888d112e028c475905d0f124dac6b083e7235101c65ba807115e6064c0d5407180f204dc5bc8b75032601c45ac8a0f236a2c241d0821d198e1ecc1e08aa5018610d458e40798326283c5ac807916ea08042c4845d206501e60c98a0f16ea01e45ac8b750326283c09b8b7903222b045528533013a087424083a1198e1ecc4018b1d065a0a4c56d413796ea064c50783c500f30a04584407183222b02021c07900862dd459f807105162bca038cb75167e01c413f8b0881cb0e040dd9085217a23d41ab88b880e32cfc95784ac808701e4038804316de09fc61c8b04808701c403c871b026e010c5ab80e509ae020454d853505fe2c4c1b4886c8717042c02943698702425c2308801062214b2072c4d701022a6c29a8b2506da2fec17f83691001010e03c8071026e0394021838b0729124e1908af6872b063c55587a115150e2e957838b160e2afc551838d072a2c6c202c6b1064202b21cac38d054a0b8c4008404871709fc19e4043826e010c19f810f04162c1a087c28b04fe2b7a021c38f02da14c41b6871300860e2c48e8aa3160e0bfc58d82a5080a1ffc400905d0f6a41840bb8179072a46f42198b61083a2da42a3880d0302060c087814300a510161c0836d076e09dc1888ad91ada06ec1ff438b871e14c41b68db1112e226413f82910f121e2c5488ac702ee0edc17f81210622202c57b4043871e14c438d804315460bfc58d907908c20b3c188840480870e3c1b6871b0c2e36c4002888d113241e482e878b076e0c4425180b902fa060c09d854700862172072c07900e204dc07284b515462cb41c582a906362004177942516d210745b0431995e21e8455140e58a620db46d8889711321e243c5827f01ca0c6419ec18f15590c660c78ab1272a0a2c18c916715562aa41c081bb21ca424454540e591321e2c13f88970f120db414582910a5a0c440728af915be2b1c34f8a91121e2bdc0bb80970376048428b40e591321e2c19e836d11321e2c29688970f12087418d868b152a03945654137826e123c5ab436982a22c4a09bc71b026e28341448af106d22cb41d5849f157e124c0b7907915462c6c9cd907e893f0a24578853105fe2c6c152860120ee16b2249c27d160d0da61c5831b03130b64551413786da36c444b878904fe062409b89fb20fe2a420c4c36d1b62225c3c4818906d227e20c4c36d1b62225c3c4907f05122a3a09bc137052a39744fa4141852a27e209bc36d1b6222643c5827f0e360a2c296829513f20c444fd813713fe118419089fc826f22643c58bfa80e301e459d8b35167a2a5c9c98a0109be2cd43e688950f0e223482e86170f32025c9c98a010f422b949578afb073201c409b8455166609ec566807f020e02e40c1854707d22ce209bc39904f62b340a08b390a8e04dc0c14141831218ec34085e50dcd01c659a939314021f3444687a115ca4abc57d905d164236e459c807108aa1b9a038c7cd111a4174590939314020e6444a878711261fb430b8799012e1e84572837911fa09ec5668071028204de05c88cd026e041a0a0c7990132028c0c1817d09f604f40a086730ee61f243e54071964201c40dd8b0f115a0a843d343f1851a280203cc07907e22d045ad8aa716ee2de43d0939315ea284413f823b16150fc603c849307e22cfc5b88295141e) (ReplayFast.packedGroup 6 0x6ec36584490d39018e081810500fe42348bc8266808f087402183850e32011c038807301c2005c11b80630cfe19f433b9043207640043958705208d03861c292ab00462372031c3d900c501ce20a80eb043a0fe4021838503c20214955847d002e018c9f5867f0cfa19dc821903b1e421cac03990470f2a1bdc41f904923fe138200bc21d06a64a3c00b40c58a6607e2038c21d070a1c64212805f0206041403f807b02e6423411f9287046e098c3958267069e177c17082050892046428f40478086011c20a8071043a0e1438c80e10cea0312070c21d070a1c6473e8f17046e3fdc7f9872b0b8207fc7379369255503162f38a8d15ba2b34554836b0a92417c38386c9063639e403ac2cd159501c620a821d07f2010c1c28085255611f404281e101d601c473e90191e2e01cc3ca883f09c212c403188fb27d61cac376807480c71c64031407180e223ec3958675206a1c0480e40718e3219ec002806381b611242e94047843a0e1438c842500be041403f807b02e6423411b872b1fed00f65a0827d1421004e00981b70ae6004c038845500c6161c01e80ab020a0f8c2f285db201a40642018f16807b161c22a818f0ae60e1429c80c500b6438c02383e307be0d5c1a88243007a1cac5388e5b23d217845e38211061e2b545548add238e2b2a062c5db08aa179480c900d1e7e10ec81285e10e5601d681586f72051018e0c780710ae614e40318101020a01d41c285f720d618b4099407580ea0884906866911f501d603c8075047a084203ac079070a1ce412088fb1ec606ec334860d00ea0fcc0da82530bca3f6203ac5c31cc203141fb4063853a0b3c38c807504320d5c110866911f61cac41a8063020e017c1fb86a70dbe001c1614075859e0e1438c8245047e1cac41a8063020e017c9288ff680c7018c8ea847507ed004e03a8573002502161c280e08027087429c856d032a0eb486c83ad00720e1410e805b0e32021400983f706ba344c22484c6810b08740ea81d1070a1c6484688dd0c4a20d42fb8e49055a1a2c1978feb1fe23fcc20080fc80eb15cc0c78539044a153406d8b8501b6128c1c28075012e041410780850bfe17dc070c62d09ed021610e8455012e021407083331dbe098c5668389057208aa070c385042208f40df81bb0e7223ec345832f0d961124720869c810b2a742f284dd203101d606d8385043a1c64846823f059e23740838625028e20d401d822904c60d3c03a8237250e021495982e080eb036c083803b01c20b3c03a801f05b611242f44237866a0b3419942298206099a112c385043a016c29c80db170a085e1c28205044a1ce2107cb3315322d3c55a81d9164508163958dd31069074622a845d140503f65998295140501c6599827f15f900be02180e5005d013e1928adc80932bec1928ac6805f00bc0db938d032900be1c285390e6a063c024807101fa013c102831103a200ba102c3850a721cd403c8205070a14e485c86250e6a17544859245042e211c9004205a5ee074624c9200809f012403880fd031e0e1429c87350d5242e40278311005e0fec0da827f15662d042698b3911021b44386854d099e15d20dacafb16162bdc6278b02805f06d413f8ab3152e2c3c5a084d3005e2cda0dacafb15222c2c57b8b010a6606d2027c18f009e069413f8ab3152e2c3c5a084d302da0e7429983710e2a15246ba87b3113e228c0bb87c5056a0cec0c141a589262bea07ec3850a7242e431287350b3603f4194807881fb01e4066c1bb254e083c08285d90992421203cc0fd158e0a4457d4071870a14e485c8613000a1cd42dd8719043a0e9c83c84a30b0a075406680d302021b2c15583fb047e007c6b28265037a069421f4049831e0e1429c87350452012403c807104320b0a024c3850a7242e431287350b761cdc2cd823700924aac0e8890b248a008c1fc8e8b066617bc60082050cee19fc8254237870a14e439a90b90c4a166c39b818f04520ecc3098005046e0b2c0ea821904a20b0c13f8b2115662cdc5a091c7079a1b9c59c42c395f62ab45488b0b15f20dac72582f50ffd0af65568b0b15f22bf42a485e51b1108de1c285390e6a42e4312859b0e6e063c1148251009e042413f8b2115662cdc5a091c7079a2ce41f489608213042457d407195f613e40384229870a14e485c87350b76087411b82291a5e00cc9554229865e1a2c1c285392172013e7f780eb045209340808105047a013a11bc21d070a14e485c86250e6a16ec39b859b255608dc10e80eb045209441618101020a08f402792a70579013e7fd8f5f1e223ed422a804f1c690b0e842824d057b0ae4590831d15990ae6148831b1595094680786770cfe405c2eb9012849b3fbc79b84371ff508de10e833305ae421408081051802099a072c0e5008506de0db8afb0b5a27ea0dbc27f0502280209bc3850a721d5c85c862500360d4439a859b210a06ec0828c011bce176471440e58a721d5c0ed8195070a1cd400d838906a21de42cb807100f2039407ec27f0bf901e603c827f16422acc54b87e905f62cdc1fd8b3881cb0e1429c87572172189400d83510e6a166c84281bb0202041460081e280f309fc58740718d522bec5488af906d6392c18d880104561fac04b823f03624fb457b908505222b1a021c07116aa2dc41f3804300e22dc45aa8b6f1542)) (q (ReplayFast.packedGroup 6 0x19659d8c4f004e2d9a031c75501e9011e59d836d16562fec40081511541010e299838d0642313c9ed822b03f21ffc051809920ba226c020403f967609c4582401b9b7218f423940138026006c5d74021886a2a8200dc01b031a004c021801b16aa2af4550853306fe2dbc38c806315de00fc5b980210742036c86384a30cbe1994595933f1632030c2cd83c10e6a49c42858e4880432dcc1ce8b6f0a9205b41bf8b0525ae18f4203827b113e228c7e487b315ae1f1409d8d61049e0194595807316320cb40dd8047078600841a88121199e4212039c37101a901961bf839f277a0cac0398b19054a0334032808f0442166a039cb730e2a0dc43bd829f0609018e1ba82751a6e0a1c58287b315ae0e840318b7325c2492c59540638eb21182023c86f19be106201fc40d0eb214ec12c8c5f011a2d7c595815d16cd006e0098b6f1676006c14a8a0a8037004c5b7801b03322cec06c827f07fa2c1200dc01316762dbc1458aee8027010c009801b008e00fc5ab8aa3160e111c5bb8d4f0c261d9429c819103262afc50685491c4202743e087c30f6a2074856843516361cdc5b084411696480427384cf16d21b4423584b6807f064c00d8047088e00fc57f8b5b140a46d41ca403f8326006c023844706d2006c0238193032200fc031829304f627ea01fc0390322011c0f986a91a9e16ec3b2844706fe14e438c93bd007e0ee41968073240200cc27386cb00ea161422e920d1e86027454891b5151500fe1bf8765277a011c0f986a9088e14e401f8073082e480203ac9f513fa27fc17d8a08807f0dfc1e183510376421439b803f004101ce039807505022ab203ad1b515ee2be418b82bc80e727d44fe8a0313fe15242f28c4080c727dc56391b51551011e0f98d4f0b761d941bf85390e32064c1d0821d007216142e48dcc8037011c578801b160e09cc0c98a0c8037111c0238b7716ae353c0f985bb0c66182c1d083bd0f6641740c88abf00363582023c063008e2ba413a8afe808f018c22387651a9e07cc2dd86330c0e064c0598047161609d457a4047813e3d2c31e804713f5018e0c98063140a0a3457440638eca064c059809f00c6011c4fc40638e3214e41bf87651a9e07cc2dd86330c12064c309854d074216541468287000a0f0c4fb91cf0a3e0474a01401b8172098a009c0430026006c59e807315e20794031407380362cf45bb839115e22d5c55182711a660a24583828306420c6c5068ad916362cb40c78339157d018e1388b068037006c031868315f501c60c78a8a80c7043c00dc01b15ca0fc400d818f15662cd45728a971a6e1ecc82e889b03ca036c5a0839d0a924dac3a18741027618ec3678fc50471011e22e8f4280370794040801b008d017e299915a8037063c00d828b05222a3c57a8ac500be04949ed833915c1017e1b587ff100241743da85331a6e0d340bc802b0789011e145814080370a2c55540178e6a42e42dd86330c0e4df2009c0170026006c59e8ad904ee2c1a020d36b1ac2348c08580bf0da6052a017c18f1585006e009801700f1004e00b804300262d5c59e8b07154614cc00d8b7704fa283401784b506d60e3402083b727b6101c1888b1b0f66505c43740418a9a15241c687ff20ba226c6b0936b0e864ad48d780b9027618ec3678b69019206e2017cb3d160e09f450684b5070a14e485c8625167a2a8c00d8b7704fa28341b5838d080e1ffc15483b727b60c4458d80cd0e3d006e5518533167a14e43ab81db032a0e1429c87570e6a1aa42cb8b2d0636076c55f801b06a22a8c01787c11b722da41fd81370b1500be1b587b50fd6456c04b9085047e2c6c0d893ec8027005c009886d1669004e00b804301ca00bc0208b4100262a5c29980471566063c0db404795f60e148da92d71402227c451807f0f6a1f146b080b907d2041c59c8097238e05d44018b210242106c5874041836e063c009804100fe011c13f8aac808f03ac02f831104fe011a02fc17b072209fc548853303f2379411587ff014641742654047a54e0692020c27f1615007619286c9063601d200bc01d008600e400b8b57167a28341c2877916ee0e4410e871903120c8418d8b1b059a2cb200bc01d002e123c59a40239a461b4c592401d8086063c1c287790046010c0c7821d070a1de400b8b3516b62a6c55b801d164a1b4c419402396ee2afc9f78b2d27e20aa200bc04301ca00bc00985390ada15cc00b802300c6065410e83ad070a01c410e8653211a01041b04023843a06540b78385008e017c011862d00e3039c1d6807104d9008e1c2873900e6008c922824680e71c641ed93690922486c048824280bf087407083db010a0eb40b7838521b201cc10e80e1070a1c6439c908d0b26124421780ae808f06541d6816f043a0e1438c842500be011c2578237227648ac123872b039e12ac7fb845d140228444f982490d920312023c3ad043a0e14042807d21b2011c039c071106a033c06e4071875a05bc08a8d1307d2033c38e9324808f08741b0908c802f00bc2b9856d008603940098539031e011c8f4806307d6005c2fc4063870a18b42da8738802f0e14031801707d601c49f580730e5620d406d83ed07d2041c2cc86ed05b501ce846810104cd01c6042838500c60fac10e8719042e01c408a80db07da1124083915f0b3101c61c287390482) (q (ReplayFast.packedGroup 6 0x48485e88f1162a01a45388b1680cb152414d82ff06da2a445498a95132a0ca41528ebd0e49010e5848923154a010c58e838103760184188831b165e0a9416e812100ea0d32030c533072208ac05180991bca07e43ff905d113601068d78040805f0194017806500c201bc03e8097031e2ab4545838d0f3208ac309831b0d1e1a4c55886490be616ac68b407d80ca0184037807d071a0cf203ec071080a01f4046868f0d2642f412186490406021487182070499023629886130c52188c91881cd112e0c443c4834d0242235c042caaf01a21a2a03ec07f0bea4f040c78613155e33940e6407986360732032c06106da14c41c78079154e0bfc032407980fa0e3c037865500f21a3c0808105047a0834188822b03c62a4203ec06f012e01e632a867926720d141a883ab210a016c345832f04990186037927716f213c493b8aa500c2025c02f87b320ba19e40f783ab16d636e4597406fa4ee1d6c5858b79154e0e34202836d00cb2c7c1c081bb0682200472583b716620c4415283ff1ad9018693b86790fa607bc1a883ab0d9e2dac8428b2f06b62c72010c0130042056c9b08194809b2cfc3d08a96804f0e0c39a86bf0d72168c13340218042009a023c27d1409009e84a806109b100860238013001200840c78027009a14c40328ae511ca2bd4555899505fe1f748738aeb151e01a45768235083a1be49dd4069932a1f740b6854906da0e3438986d1251600b444f80bf04ae093c3bd806f02223f22032c27115662d0496084071119009e0c78047004e013656f87a11521009e3ad8721004e2b9454b861d014a48f43578b3707f6195433c87d30d1e1a441d593590581009e3ad838d04e22aac54786b30b060c6ca1282ef15d60fec01340218012063c00480130042011e59a8ae904e22bfa010c02100ca01a429c8761008e013403c8afb15be2c2c2608a91071e1ecc05281d91a66160c188850880f30e0c85c87350d72167435f807915ca09bc4168acc80f30e0c85c87350d72167435f82710b6e1a442f68277158901960108047056601940d2832100f101960328afb15be1ff4548406580ca01e65728a97168234dc03ac4070f65019613884a111ca010c547402180420194034cb3f15e609c4584406586b214e43ad804d0e3e193c24b8de6809b2c3c570827115ed00863ad86b30042011e559942315550086010858305660bec3f4802707f6117c5808271166d009e59c8aed04e22c0a010ca97151e09c4548400980260024010912b0026009c0048021006a2dc45aa8531023e282c0348b19043a0e8455e93a502922dca01ac763033500860138b55008e2dc401a818d141601a40108b18806b2c145aa804716e2009c0098009006a2af458c804d1656245c93c8b73253e1b4c44f88a3005a1ed483087c5017e4dac09e8aa120a6014a026c37d064e209c5508b7301be03c201acb05157a0dcc1598531009a2cac150831705f62d9c01a8b7304b64e3a01ac75d0069013635883730a62245c174927916e6143c08b8aa0808f2c14013801300120df43b18c95154232645af86a9008e0e8c0c683c314160c440348b1919560a8459593bd23f1011e55e81970ec632643158047009a2c62023c76319321aa464a8b5f191e14842828aa10c560acc9cc81290f661edc82e883124f22dcc347869326d64bdc2da813b21060b445b3869b07b900260138b5500262bbc00480651632011c0348a0b06f61d8c644818d18be4e145af8abd16560cb40ae81eb16cd01965aa806515de2dc430e8aa100e702949df406595de0dbc009802700122d541bf876300ca3efc0c68b7314162a8438a816b1a6e1ecc9a493bd16560a841cb919e80cb2af4004802700262bbc5aa816d0ec60dbc15983a11542029469b87b30f721edc3c4905d11361f7c3f68065165604d466b82a116e61c542a48d610da60d0c05c90d50e8901963b1837f06de11349de8b7315ae35840d980b9113a08641198613174e4b64354853b276a0b1a004caef160a002455e8027031a09cc505400995de2d540238b050732009c5aa80130ec6002458c8c8916be317c595815d16ce03e45b986d30a922a8469b803f8f66417444d8d6104ae1d12004cb05073205b401f8b2b062e0a849848b730da61524004889f0f821fc43a28d6104ba0be201fc76306fe4ef41378ad6804f2d540098027141601a458c803f16e200862988809112e1e24010403f807e2cec0098b55004e282c0348b190642019498b8b730722313c9ed8b670ffe1fbc4308b2b05421b4c682406580262d54013819c807f2cec0098b55004e43dc5054027804e00fc8958198807f2bbc01f804786322dc201fcb3b15de009c0cc931701ae2dcc1c8803f1d0e34cc550403f973a2a845b38d3725924a2a013cb3b160a0e340cc803f15de01945b88531008e01cc5b9876d16762a842028b1907020ea406c8027239a2d9c94586d1113e037c2d083032071011e59d8b2b1d0e011ca03835e80e72cec1b68aa1080a2c641718381054a071c0e2880116be0edc8e9831123bd019601f8aef03322cec582838d070a18ac550853306d6018c5b9806516563a1c5fd822b03f21ffc04b81211136096c12291af05420d445b38b1901b222d41764065833200fc577806316e62c140328b1928da2d7c1d480d9004e47345b3813b0da215148d7883d2579) (ReplayFast.packedGroup 6 0x34dc3d9905d1ac202e42a6865908a21a44347842b058101161d08aa506ee4b04446828524960afa021c76706fe14e40f98191270a1aa41888043151634dc3db87850089010e0218d370f6641746b080b926b5010e3b3837f270a14e44f980338cb24804348917127c500760078009002600fc0c9809f07ae1d9c5088aa706ea15ec3db8785008e2de4021861d247a0dec32c86af270a1a3c3488b65065a00cc00e40478ece0dfc29c81f3270a1aa418880458cb2480434884cf192d010e5bc8af5154e2c7c30e8072807f00fc5748aff032609cc502403f8326010c01f804503222aaa022c03f008a09cc0d5404583222ab201fc045007e2b7c571932113f100fe0238045073a152404f8d4f0c2600fc2608a9115f227ec3d987b90a661b4c82e889b104235846dc874501721534581863b08a20fa42138afd08ae110a01fc273073a15244f989ff1a6e1b4c01f40458a921d9c0228adf151e27e465087c10f6a10d462f8ae0808b0114023c09504e6158a022c76706fe4ef402289fb050a2b1a022c27304de27da021c19324f22bd45858273142100f63688aec80731b44581402f8da22a7a010c6d116d5007675c8644801f00240098021001e007459a802f22562aca017d277167e0f5c5a0802f14024fbc590929f0086227a017d277167e0f5c5a0818f15662a5c9f78b21253e48e444f8151161d007600e83d716b649dc5ac802f22562ada017c54905364fbc592401d82b600e40ad865922560f5c00e8ac3005e4fac558402f872227d418d82d9151500760ad8659043a0f5c93b803d0a620114017836d008e0d141aa801d070d011e66382690ffe223405c874b005900be1b693ef005e1a2c1c3402fa7de152410e8791210a184c04b8799005d011693b83d70cb200f42988a1105fe2c7c022828f15b901161b6821d27d61e44598861302622fea01ecb79007a4fbc597403d8da64d74016402f85362a52007c009002600840078b3515fe011c54d8b35071a49dc5ac802f16b6135c1c684050a6a0db4483899500ea010403490e702ee2d441ea8b52805f1d6c32a86790d1e0eac30980791649003e0048013004200bc007803d156605bc5009277167e14c457d83ef16820e6c422809d24c21e643d987bd0c26226c44c8cc92516202482987b10cde2c3c59b86a9070214dc271846f217e12a46b4812d07e60112021c7b524c22a5a01ec05f001f137c57d9277167e2a5c0078b410a920e6c0b585310e2623f401e854d00822cdc29b805b0f6a01243e784e9086611a4021405b913e1f049458d2326d62ce4367813b0a0d01261bc85310f6a41842d083410f9e05dc39290e30876048435486030955010e1bc81e680830de48e991bd024e223482e889b1ac202f4020403d86f214c43938799111a225c051809920ba226c3c4804102ed003e26f8afb007a1d6c32a86790fa61a3c34883ab0c52188c2ec800f1642084c59b815d167100f61cc875b152e49dc59f86550cf21f4c0f7886326721a441a2835107562ce49ac840b0bda016c590854705f615c4276858d028a2c3c23886bb275628da017c00900260084017940d007a0e4493b804300922c244fd8a91013a101416c879915ee044c0844049809209f41b6839113ea27cc20289fd070206ec1a0889f10024a2c5fd8de50cde27fc1888b9d054a295403740438a92010c584853105fe0a6c57b8af9070206ec152832905ba0b7c09086a901c62a42021c0430a620db413e899510121f74393872513fa281c30986a90ee900f601e8065007a0182032cac7051e27ea030c27d281d00f693b803d161227ec298836d1522027483f87990f6a1ef4309880111322fec4048af911922bda01ec19507de00f202fc17b0329012693b804384fa283a017c0090026008493b802f00860124278807100be0c940c78aa880bf0e446f281cd04562004309809708720d04042833524862042024c05f0a620e4417f806500c2012457b822b012e0212030c54905360db4298899500ea1c941a686a90242018418883250d9218e4565406180ea1f3c04b853105fe0e44030808511e1017e5848923154a2b6c1928060808749dc02184f100e20cf493b838d080a01f4046809700be08ac3de8325009e0c6c44c8aa91596071c1dd408d871a101403e81e9010a0c94027831b15521d6c565887d016e19242d54085870210140b5836d0e2650940e680ad04560edc30986ab0146200412287b502a208641a682e90109010e93b8043071e019404680970f3208ac309804f0eb6314a046c53105fe023c0248af70a5a02340a88800811f14c417f836d00fa02340a8880117f609dc565408d83d20e0416782e9054a0234027875b1a2e0eac1f0408d8a620bfc1b68713071e05b4a1281cd015a08ac29686130d56028c40082450f6a08641a680858ef60434151877f025501f613b8ac880cb2a4413b8a8c808750a4584402f805e49dc02184f106da14c41c88071080a01f404b805f0f3208ac3de86130622226439286a910ae019203ed277008613c41c88071080a019485e806f0c260c440e6406f83764214479858f1d1501960c78aae808749dc021853100ca01bc04b805f0f661ed43de889b100222643bb406f8a920a6c29882ff00de2be457b8329054a0e040dd83ff11e501be29882ff06da265403a87250e4e1f741a686a90c26)))) (q (q (ReplayFast.packedGroup 6 0xb62c08037005a1a8404680958eb201d2046c28116e900b62c083010a7e1c8429386a10ace214442987b520c21e1404692610f9e46a43d88d4916ae2c9404b81210d52184c26a86d514861bac18e929c801b008c2c0800d01462832006c093004600343ac8581005a2bcc1468b74805b157c01680030d4214bc29f84d5012a2ff453b8ae88053070ca2a400d8046024c1bd80b710fa196c0528327001a00a2052c02301260dec1d883c2805317741d8816f0051028e13a89f881330ef45ab409595464bd457840938046001c2c088ab140101de59f8b371afe2b92035c4d500ed008e003802300d6063454b40918a8210f2035c023154e15044f9800315362a7c292845b235e01ac5dd408d85022a8a028ca1f1442119450a402fa0a62c9a011c023000e00bc0018529031a023c59c402f831a2d02011c007000614a4011808d012200bc5048a011912281c2688050805f1504001802f06022d4c576845b25e10246046854100061a540488a05141e05fc44d91ae81231354335839b000614a427284310c7e190436b80210a8214a42b288510f6a4bd49308090811b0e6c0018529011a2d5c5068b6908b61b444c9408d9baa2ffc2448a048047000c294855f14222d6c5a08b6d08b614fc978856715ea21443da926116f202343b18185004502462a085290aca214483084e50e2a05ac1bc80ed0e4a1bcc3c7408d94220a045bb402f8a52023a003c02f15ee001c017808c800f00bc5498091005e14640018b171626135461a80d9276e19544288b1d0b42001a048c02f152600bc2948003162e2c7c047c4d500a1023613f8b1a810f114425992a4805f00bc548816f000601f45818aff186a213c428885310b6226c3da87850f16126c26090551c962c2c1c0812115f20ec415282e3038a3b3c58491fb05ca082418483110d522b1c9698b0680fb1354581404f96021344581402f8a3200bc02782fc80d7135454f402f809e00bc1d8816f010e01ac295809300f901be69b8aec80d7000c037806b0a7e2d4c5948b6908b222cc72540878a56129c03780870a7e30d403582e310a1021e001808584fe2da2037c00304fe4652035c38d00d609fc18d8b2c809f1604017c3b50abe0214017876f0e6e000c6f88495179210c413f86d116d100be0428383005e18aca368003179237c40278087154d013ea3680031be22f243158383071a021c5b6853f00d60c6c027806f1661021e001843125f21b4401d8b28805f0234553808d0006021401780d9010d00be0018df1179200bc218408d8006023c04684a0811f000c1389412811b14a421882710079021e2ad83830e32157c360873726d2188434280c908a210b41138dc10dda39942ce83eb1aba13bc5da4085810a50f40018087092902161da855f0eda0e34042943d0006023454d8aa5154e2a7c945854104ee135444f88a3151a4184411848d0ac2184c22986930bea2a62046c00304ee021c5b68b7915ba1114325408781422dac01084d508610216a1e84c3014207ec5ad407d84fe0c4a03dcaa305162a3a03cc0cb020e46ac0c540778da23bfa03ac55f0e6e13ac6f8902280e701ec03b801e80e31b040dd8385210a0d5c172812f025a032c8a38e01020d00161c2832d07860d448428105254d00061c286c126d20b7c3098005000101be315879106a251b431590bd065202ac4629111089d017e285851300be15ba036c0db0b92099a01dc3a901b201a40aa814f0b32090c12281070076451a013c4c501b6009a034c0d92399019619382a528de17e42ec841e80c31cd485c85bb0359017e3cf874e80b70d643aa830d02ca1b8c1e940498a761ce42438047844242aa022c21d075e0e14251810101a633a446e871d0b8e18c2021c21f257501060d381a90de100fe1ce884a80672a2c0a28a94805b0de41bb8a8e803b0dcc1bc8a9280273eac262400f801e082c59e400f84fe1a0a004c0130012003c00e8781005a49dc57f8191156e49e40c98a0516b638843e288a316b60e645ac929f25162c9409c8a9a805b064c93b87670a9a00cc01683b503222ab442289f515820e6c93087b30f7a226c44c928b20a61a541fd8ab8805b0df493b87670a9200fc01680430a92010493087b320ba226c710903115f101064fd89ff0082471c1fd869480872a444f99321152900b62988767277a317c02183790a62011428a83fb010e1a54368850f005a1ac405c80f713f901160228af70d6a2c02022c549008249848e88ca0808322a40208a0680872a444f98a93273a388201fca0f154a2c2465087c10f6a10d41fa8b1d024209e43d58ada806749e493b8b0b14222a9c5bc853324c21ecc3de878920ba1f8444c9279154e49dc5bc83790e2605ac508837d0ece0644561839901763a6c0be869507f62d9435787290c261a3c31d803316621fa40368b1f04321e440114033a77a008e13c8adc803b003c0048013007e064c1eb801d15d228145ad8a9b00662d646d587b3050a064444d8ad1156e4b840114033807e064c50280b3006500760078009002600fc0c980b307ae1d9c00e8a8f15ea27e4299804315e649843d987bd113622640c8880915562b8494f8c5f15c5010e4fc80338ece0dfc29c8033270900760078009002600fc0c980b3076a00740218095008a21140c89357158101160c9803f0166010c04a8767008a) (q (ReplayFast.packedGroup 6 0xeb40b783e5013e122c8e7836300e2026c19480a102360b940b191ab002a38e4108879d26d102861948071038618cc1338c5d2392198c2e38505110d026e1c184831195014e159800101ce0acc0008027031a015400284b104d6014a02ac4890d422812029c55f065a0634061837b075a344c02a801900a602cc2af84eb1be2026a013c2b30002039c159800104d6009a04fc3570841009e2af876f0782157c3b4876f05660004061802706620d5c9c54027856600040c680268137219479e808d813e2812038c6bf0d72171c133406583824dc4745405b8e361c643b4405380520eb40b787690dda1c64360836305c21f64096816907a2058c02985b91c710156196837b054a104c44e8267044643ec40a40538bde0852013cd13000a0acc00080c3096237c42af84eb06f60eb400d82a500ca4d549bb829926de29ea00dc00b26ee00661ab8262800b00140c6855f0602000c50486950a9602cc04d873710be1042006c37b05e100161598001286e035c002800316a6108c2928b3916da02845b5800d08a62d1c895865915da009c141801900fe2b52006c52501ae03ec51d400585660004a1b80d700062d4c41c8b3916d211641458aed094637e418a8b290c7633dc5b64001801a02dc29f8039000e00141cf82a5064e006c0008c5f0ec60154a1e839900b611f4325884f10a2417444487b5030237244948aa716f2050c09f805280b703344278851111202aa02acac100e22b0a000c55f00021da462f402f89aa0152000c327054a0dec258802f0d824da416f85bf083e000431985790b2a1ba2000c327054a0e7c000402f8962016c1cc853f1be200bc4278231186a2a72017c327054a0e7c82e8837111206045b2813b08d6201c6c5401b801a49e405b800d000a0f1ca1e801b219a192a00dc039016e00340028007078e01d41cc853f030204ec60f4005801a02dc01c8007000a006c0468399097e149c017408d95622b0456183930119006e00d84b10dda05842af8c890ec613ac6f880a5208208c4427889b1fc60bdc12a8849166102960628ab88037016c00d852909aa0e6429f8565288a213c0a2889b165a44d4598405b957e2b0c54584d5014900160069279014e003405b8039000e0014a1e8075073200be017847d00b6051416940758a7e2afc5608ab714ee0de4545405b91ee2cbc54a84d50a4e0252017c4b11be2033467c944510a200cc0a29061005e2cba002c3a5096205841bd855f0eb2016c02f84eb1be23e540198c35109e417403a8db901763744938800505761d340f68aca80eb12c43ac8abf156e116403a40cfa87a192a066c2310a7e12c46f885650a4e2d8a02dc7590e6d008e02d8b3700462d0459a80cb8a4a01aa02dc52302ba01ac590805b1681006e5538aa300362a52064cb25238e2d6a062cb27238e2d9205dc14515c609d459640b78006001c01c800d016e02ec93c8c03018a2aec1cc8b5316d62a7c5b6817f20ba226c0c08d23253e04ec3678d8b165103162af876319120bac62f883910be2db497c8b288177003400180b7017602fc05ecb53017a2bb205fc003153d02f63d08b6a8177157c3b18c89109a217c62f8b2925f212ea05bc039000e003400180b71576150c05d8b5316d22dac025c4590c2e012c54f40bb86f6157c5a98b6905622db41d28dd10eb2017c962832d057649c439b888f15aa217c27581ec816f00e400180af95da09d45b440ada5e634da028c1dd0f6a41840288d371a92291a055d06116f22d948298aa6814f001c8b7409195562b0455c8091158502962948156812b0de42a1931d288a159485980688127118c0fe40558a520e642a19445263a159402a80bd10a2418442183c880fb09c4576406980aa0e2c0bb403980722bda027c073020d00e60038a910a5200e4585803f009d00e60069279000e00e4585803f152214a4027c06b00062c0a01cc007001a2ab42a18b0700062bfc5818d3b109e214482e90611b72155c1e38af8801b45f4003c007001a00e40c68afa8073003457b806900720034027800315fe2c0c4fd8b0b0a4a029c29f84d50ac2213c428889b0f6a4a2c19b8a90809f27ec583846300062bfc581807d0a4a14fc2b0885120c202542ab4039807249e401c800d000e16046434039807206340344039801a01a457b800315fe27ec585845b15221ab45848763161615042af92f115be51b402784eb0072317c376904081230ddc0484069801a001c57d400d80d206340068007161d01a600689fd001a001c0498b0f24f201a2051c52900d5024e0068b1f15260e6c294800300d62c5a046c52700d501c626a86d10e7d01a61408b1a80471d5439b400d8046001c00683b1031a2a5c294858100d22cf409d808d15ca000c59c853f09aa192c4278851106e20748308b3508b21f3459f80930972231c27f8b3726d2184c13d8443159a025c03840938d9e1b546f08b210cb608242fe408d831a1604016c275167900360068023012600b44f9808d090a0f3c1e5858f141d02364f98581141a1cf4180853f006e0dec2ae855f13fe443c2b2885120c20234507815f0eb213ac3518fe303a627da046c7cd140900b60068301012600dc011837b076205bc0168485054a0c9c28883cf07960484354808d025e3e2c37a408d8a7e37c467c856510a220bc0468d1f21062d8a046d0831539) (ReplayFast.packedGroup 6 0x1c54452817f0aca18ec0438bf4807700140018063070a18ac01d809b065e1a2c0508b39153e2db42868b288143000c03183850c5600ec37680d922a23d741298fd2813f2c0c57d8b0b00662be2028c85b0f16214442c8afb15222c2c0288b0881372c0c57d8c4f161502560578b02812312545a0408b8002001c557407f86d605ac03f806101031ecc446929b20a901fe15a82b701c5017e1d7838500be42e439a847b0c5a06bc318407986e221446e5885a80af150c29484591a76015c2fd40778a521354325931d00af214405c87b500ae041a023c6550ab216a440980470d1a17c41644059871a0162030c39b0e2a03fa024c3850a7601840e48385009101d60018aba80e3000c59c405580aa0022037c00316a5017e1a5805e80db05bc27e4069a87a0022000c2b30001010e054804280cb11646bc405da472045a02dc5430a4a02b202cc53f09aa1272029c45b00a5010646685e50876103a008d05d02da1c541ce80410021015e04b880280a71b142b3405184c216ba01ed3990f6a214426d80c103ad00ce68d87bb0d3d009e446889720ba1e240c0905d0e2605b40c1804100d1004e1ce806a80234dac0458d60800b00441598001000a157c00981590331005e0a291c7115e203a009c01300220acc000801b0702087400283a10186005c01982f30006009c376915107823b6410d846704c500ce008801b05660004957801100360acc0008017287a0e04002855f0ed2000c0b086ed004e01d43259151099a21447cc90970065009e0018abb16d62a7c9d08b6c802f030c1d0821d0e32097a008c011056600043f280168047000c225402196b22bcc69b8aa4802f008c26a80170022008464480128047000c0028c03004211f41598027004650f42b2884f10a2226c8308051007a005c3978052804f0014013402180220acc00087e5000637c4159800104960014008866b0042008e0018005180600442d280270aca21443da8025003e0684011838f00d61b945ad4053a87a2de45a08929154e0e3c04a403da87a0c9c15282b300020dec2a18565109e21449d18b791a3e2a9a010ccf90122300c0b6856500a6214438a839d20c2139477f85d1004200f41bb80ed0e4a1bcc30a85a70c85014e5bc8af50f1a2d92011c00515662ce4011839d168100c655b8a8b157e0a5c5554029800603245a94013800a45f2008c0050abe0664014943d000a00c43258851002614fc8308051109e226c397801120ba36e402982b300020dec19383be80a72c9457192c1165d01460a98ab68063000c55d8b5316d22bb402c8b6a805300148be82b300020e841c18003000a00c415283271ba2300c00d85a500a215946f880db26d20cc42be80290c6501460018c03109e21443da8099003e4e8c5ad8aa7052e2bd2018c031000a000c15980010e6e37c436680278b4a000c60180270ac900c600180050eb2300c2d280270aca465469d8b5301922ada013c84f10a2417444d87b5003e00948a880c91b72348c018402580062d4c0378a9e803f2adc5458d371555006e2af8005032d004e3da906101321164009401180222bd200bc003002b02f454f401395d22d644218a9a80232d6c3eb8b78800b00141599361000100365468ad11a6e2b12002c2b30002039c1598001000a344a005c0811669001600a80130e6e0acc00083ad000a12c4008855f001a067c00d80191c0a002c00f84d51d52122c05a85891e8e40fc5e1822f002d007e00284b105660004008801b075a3814005855f09de01fc89880b5020d004e15980010022004c00dc89d02aa0ca40a7822300ca007a009c015000a12c42af84eb1be20acc0008011001a067c1d6800b22223e1c009834925ce09a42af84eb1be23dc407581e102f6092c7d580c707f201fc8c28f1f0f2600940b34013802a00142588df10abe13ac00591111f0e3aa41598001075a00642458e05002200340cf853f179202d42b28f4710a22f0c01590610026162403b903f0516005e1008ae88027157c2758df11ee2061c07581e102f6092c06391850f2615fc78f807f00ba004c00b4011804e0acc000855f17560acc0008d13056600041d680110692098a008c18700a2009c00a82b30002006c1528155029e00442cc81708023009c008801500a2061c00d82a500a60acc00083ad0b122e1402b921104ce098c11185cd025e016c3ec82e5039601b202dc6c30d76172202bc16f075a0a948e7805706c6088c2e6937308da1bfa02bc3651ca23b140fa822d1589014ea1e8027002a001425882b30002157c2758df1019a3aa4428848b0f6a418404c807705220eea00dc00509620acc00083ad0666006400d9131000a12c4702800b056600041d6945f034601e200dc3ad003205bc2af84eb1be2006c754907680a3009ca1b4011804e005400284b1056600041d6817b0496157c38c83830e6e13ac6f8819f1ee203ac68980c70f461f6c00880190916006a008cd131ee20e0c38c83ad02de092c17482a502aa0b340a78b85239e088c00f8011242241047f1805703bd006e199801a804f0acc00080e7002a0acc000818d18be001401380cf10a24e3425880b31a26452c07780511409009e00a82b30002063462f80050962157c39b84eb1be2344c9c6914b016203cc0468f46802b009c2af805b000a12c4159800100a61dc43b78bab0706))) (q (ReplayFast.packedGroup 6 0x2c6c421843d004d006600b854305aa006200bc543002e2d6200fc2d5141d006e00d89fc802b14fc43a400b8006002c2a1800d003e01bc5b5801500962da200fc01f000a2c4c00682d516b1007e00a8005001a002c2a1801f163a2c6c00e8a76803f002c2a1801505aa003400f8013255e005a00fc00b0a860054006805105aa002c1cc8543002a0034034864b109e41740c18181027636e442a8787103221443da8aa516ea0084597803d100611e426a845900862d8c0908041169a00ec03b4015802649e400a40138016004c006800316da000c0028b1716d6244402e8a9e802f2a94579829716e9004e002800d00d2002c00b800d001601a4009800e802f004c58f400f85aa2de2006c005002a003c001800d162e2a7c01e883b16b900360068005002a003c2d2800b0c96213c82e8db9161a2a5401e883b164d0036002800f003e002c2a18003001a01bc5b48b17153e00f414b8b5d00922bb2006c017003e005400785a50c96214c3c288510f6a1d641bf93bd008a374404c800d062213542f387110e1e1aa43678165102d005e00f8015001e169432588510f6a1d641bf93bd002e008c006828704f62b7a011c01f001e00543ac837f277a1694325801710a61e1400284d5004600e413d8ac88047008c13d8a8d009200f4569402395222b1c01e832306162c0200bc8510f6a001458d8aa3013200f40248b60801f003c00f800b0a86000c00b806f16da2da469d81f1109d005e00f800b00462d240148525002e00b2011c00b004608ec007c01f004a000c00740258002007c00580310a4a005c012803f00662cc2018c00b0b4a00c201fc01f0016150c29280250c960e64427885110aa417444d87b510321e1c0c08183235e008c26a801f16ee11640008b1f001604ec1cc8525008601349cc847910062d940908041169e015c01dd29300e500ce29291af1af2228422c87f316360c1c59640258a4a2c2c0328b06803f005493c80150016000c00f803500462db401281f10f65008e2d280230063004c5ad402389aa192c427889b0e5e2a9c02d8af4803f0054001802300de2db4292801f16521d8c2af92f910be11fc6ae401f8046000c005806f1606149400a876306fe0e7c9de83c315aa0c4400f826f15d9008e01180150ec6002c00180290a4a05ec0b08b4922a21bb47cc8145005b01ac5984023802a1d8c1bf800b00060e7c9de83c30b4a0c4400f85a50c96213c428889b0f6a1cbc0068b0b04de2bd200fc7630a8632543158c991be21a4c35485650bc6214c3c28710802b461c005c003000a002c0168ab715762abc29f8033002a2afc69d84f310a22b043da801f15861d64545803127322ae429d805e803f00b455b8003157614fc00a8abf1a7621443da884f113600cc68d8ab10476007a00ac02d000a2abc0018abb002a00b4545800b0066000c55d8035003e1ed44288023186900ce0168aad00062aec29f8ab7000a2abc0058a8b00662afc1588d3b09e62b0c4288ac10f6a4e6441d8ab88067002c93c802d156e14940018abb158600fc035402d831a002a00cc00316d200b4037401585aa2b02007c04f16d9002e2af8199000a005400783ad01ae002c5878b1b051644c4570400b81ae0eb40058b3500e22cf454b853f09e60a5c59f8ae5003201b2005c00308121e0c19f840900f600cc0058b5680671694001864b10a21ed469b803a805b13cc5b5400f802a022c019800f15ca00b457d400f8066000c04a8079006614fc0078aff160e0a5c56f40338b4a001401983b1008e2cd40388afb167a2a5c22c853f0ace13cc4278851167e1fbc3da9399166e03648e6804902761a2c590839320e1011e2d2800300f2011c0428b02808f14fc023805900c611dc03084590d3e1ccc5ba40478c96214442d87b50f164e6434f804715f20124580407985fa2a4202cc05900c7014457f40598ace0e3413f807916e9014658384f3161100ce02c804f00662cd457d82b11679013e0018b0316d20ac4037403380b20e441b3804d0b4a00cc1c2804f072215042b38a3b00a201e431e8b7480b3024458540338a7e010c06c803300b21fd4030c04301b211642298b2d014a2d2a02cc3910e2a0d9c0b580030ace213c428885b11361ed43c5817902ee16bc04b831f056a07dc3fd80610432027c11f83a9037a1bea026ca9b15222a9c1588aa2802b056c00a403b95da313c57a40158b4a000c045803b00c6216400a804d00b201f62c88afe809b2cd40268ae480c700ec9db85a50006026c0318071011e2d02031c5a5000601f4023c36700b100ee001803b00c61954631804700fe020459c8a9f16d61714202408190b2020416a8b3e80ff2c0c16a8b0880c700ec42c800301b2156c03180a1010e2ce454f8b6b00de15445b685a10a8201fa043c55b01b221642d2853f01022cd454b8b41167e16840bf816b0e2a0e6c44f885108521d042b2863b010d02062d28058809f05ac29f855b01b21c54019804f114a01e42528bf50aca18ec2598451084e4bfc406880101020eda027c04301b22d6459784530752013c5a6407f80fe47f2052c3a9009f47340aa814f0b32013a050c5a50006028459c8a9f16d615445b680792831028606c855b00c616940508b41073605346c240a18b4a216402c40638b4a000c57f8b0315f62a445858b0900a214fc1c8816b094a) (q (ReplayFast.packedGroup 5 0xca1b800f000e00d458e40118006006a007c00d0a5200042a08003000e2c6c00d84630c220a545708b0f054e3014557400d80062a4a000c001163e000e005800f001a000c26a8694801f002c007837f000e00342af801100261d8c001819727a60b9c6ae40138026005426a85410602000c00c401389aa02fa008c00f06fe00340038011006a1d8c0018015277a443ca098067050a1b1c5684011802a15040088301002e004a00cca09232a1844a0940178006015450492f115d9004e05f801189aa0032007c00b286d00360058011001a14a40098017001e0c040008a1127222bd2009c529002615042b288510f6a200c507809d16b1004e0008b78801b004c293800d002f15042b2921310a1004e5528011802a150400880130a521594427889b01064bd436382af0602346c59240138b4a004a008c0150a8250dc00b852906e2159442887b5100611e4015812300221b1c2a092f50a5215944278ae9000e0e9c10e8cc7180a007a008c5410aca213c003824b002227d40468c05000d005ea1b837f000e27cc00b80350ec62a3c9de8066802f27cc00a80071546118c2b4884f1136005c54f886122dd005e231800701d22124545863b2681004e97c8a94800f004c01080070031004e00589fb000f004c010839b002e001c001801d153e1694035401d8d8e028c037401380420e6c0008013000600745044021802e001c00ac0210002004c0018aa716b6284400a8052804300042948525179d007e55b86c7155d003e000800e803b032c502401980722bfc3638a90801b2a9c000c00b286e002c00c800126da003493c801d000a2c745708b1b1b462a4a00ec00513fa0036000936d001a00668b78e5d0001003693c800d00061a52006c01f00320b541468af28003002c0538001001a007493c8347154500760008017001a15740af875924f20074001830101290076159808906e214a42af84b11be213ac3258f8710a204a412487b50af62d4200bc00b22dd0006000818d002e00dc000801d0042001c140807e804300040038017006e007c34a401d802e00dc34a8001000e49e400cc2d516e900060008aad007249e42a180628003157c912801d0032000400b802100160c02010c2d515262abc478802e803b49e40058a0c803350f493c8b7516122b04049800b141d005e00b9279003200745838a9115be368c0c689fa803b005c0c68017000e006400e8021151e27e49c98ae88043005c003801904ea007693c8af115464e440c68a0c8033005c93c8b7515e60a340c68a0e802f49e400c801700f900660028aaf15820b5403a4017a87a00142a18399002e007400c8a9315c2) (ReplayFast.packedGroup 1 0x9000a002c00680010a82001c001801115c24bc422d8b12800f000c0068001000e006c3568b12800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39527 : (runProg 6 (evenMask 217) (s39527,get4 s39527 0) p39527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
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
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h83 h88 h99 h102 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s39527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7719,(R u1 Z3 1)⟩,⟨(R u24 Z1007 24),(R (R Z4740 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1832,(R Z5284 u102 102),Z1832,Z1832⟩,⟨(R Z2680 u124 124),Z6382,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z188 u76 76),Z3858,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1211 24),Z4892,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2150,Z5501,Z2150,Z2150⟩,⟨(R Z2861 u64 64),(R Z6608 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4079 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1393,(R (R Z4972 u12 12) u76 76),Z1393,Z1393⟩,⟨(R u45 Z2312 45),Z5842,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3066 60),(R (R Z6810 u83 83) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4362,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5061 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),Z6114,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3328,(R (R Z7271 u64 64) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R Z7801 u104 104),Z35⟩,⟨(R u93 Z1077 93),(R Z4766 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z5327,Z1860,Z1860⟩,⟨Z2762,(R Z6422 u83 83),Z2762,Z2762⟩⟩,⟨⟨Z264,Z3883,Z264,Z264⟩,⟨(R u29 Z1255 29),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,Z5550,Z2180,Z2180⟩,⟨(R u113 Z2933 113),Z6640,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,(R (R Z4107 u12 12) u76 76),Z459,Z459⟩,⟨(R u60 Z1426 60),(R (R Z4991 u12 12) u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,Z5988,Z2329,Z2329⟩,⟨Z3158,Z6870,Z3158,Z3158⟩⟩,⟨⟨Z830,(R Z4435 u102 102),Z830,Z830⟩,⟨(R u93 Z1581 93),(R Z5096 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6156,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3385,(R Z7495 u83 83),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R Z7832 u64 64),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R Z4804 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1947,Z5362,Z1947,Z1947⟩,⟨Z2805,(R Z6502 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z321,Z4006,Z321,Z321⟩,⟨Z1327,(R (R Z4935 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u99 Z2224 99),(R Z5623 u102 102),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2991,Z6682,Z2991,Z2991⟩⟩,⟨⟨Z529,(R Z4175 u78 78),Z529,Z529⟩,⟨(R u29 Z1477 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z6024,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3234 u64 64),(R Z7011 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z923,Z4538,Z923,Z923⟩,⟨(R u80 Z1651 80),(R Z5146 u78 78),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2556 113),Z6218,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,(R Z7543 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1190,Z4839,Z1190,Z1190⟩,⟨Z2048,Z5421,Z2048,Z2048⟩,⟨(R u103 Z2830 103),Z6550,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4058 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,(R (R Z4953 u12 12) u76 76),Z1356,Z1356⟩,⟨(R Z2264 u12 12),Z5737,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3042,(R Z6723 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R Z561 u76 76),(R Z4278 u102 102),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2456 u64 64),Z6074,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3304,(R Z7145 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z989,Z4659,Z989,Z989⟩,⟨(R (R Z1760 u97 97) u102 102),Z5207,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6278,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3536,(R Z7614 u83 83),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7732 u64 64),(R u1 Z18 1)⟩,⟨Z1031,(R (R Z4745 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1836,Z5312,Z1836,Z1836⟩,⟨(R u113 Z2713 113),Z6390,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3866,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1215 24),Z4903,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2157,(R Z5512 u102 102),Z2157,Z2157⟩,⟨Z2877,(R Z6616 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z406,(R (R (R Z4086 u12 12) u76 76) u102 102),Z406,Z406⟩,⟨Z1409,(R (R Z4977 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z5879,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6817 u64 64) u83 83),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4378,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1553,(R Z5072 u78 78),Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6126,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,Z7280,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R Z7805 u104 104),(R u1 Z39 1)⟩,⟨Z1095,Z4784,Z1095,Z1095⟩,⟨(R u45 Z1879 45),(R Z5331 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2773,(R Z6430 u83 83),Z2773,Z2773⟩⟩,⟨⟨Z276,(R (R Z3973 u12 12) u76 76),Z276,Z276⟩,⟨(R u93 Z1287 93),(R (R Z4921 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,(R Z5557 u102 102),Z2185,Z2185⟩,⟨Z2946,(R Z6652 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z478,(R (R Z4117 u12 12) u76 76),Z478,Z478⟩,⟨Z1441,(R (R Z4996 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u45 Z2333 45),(R Z6000 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,Z6912,Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4466,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5102 u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),Z6164,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3417,Z7512,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,Z7838,(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),Z4812,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5378,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2815,Z6514,Z2815,Z2815⟩⟩,⟨⟨(R Z325 u39 39),(R Z4015 u102 102),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1335,(R (R Z4939 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u99 Z2232 99),Z5645,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z2995 u124 124),Z6692,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z534 u12 12),Z4206,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6034,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3244,Z7029,Z3244,Z3244⟩⟩,⟨⟨Z928,Z4575,Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5158 u78 78) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z6238,Z2575,Z2575⟩,⟨Z3488,Z7552,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z160,Z3799,Z160,Z160⟩,⟨(R Z1198 u88 88),Z4849,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z5430,Z2083,Z2083⟩,⟨Z2835,Z6558,Z2835,Z2835⟩⟩,⟨⟨Z347,(R (R Z4063 u12 12) u76 76),Z347,Z347⟩,⟨Z1360,(R (R (R Z4957 u12 12) u76 76) u102 102),Z1360,Z1360⟩,⟨Z2279,(R Z5759 u102 102),Z2279,Z2279⟩,⟨(R Z3046 u124 124),(R Z6730 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z618,Z4318,Z618,Z618⟩,⟨(R u29 Z1502 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6082,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3311 u124 124),(R (R Z7151 u64 64) u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u24 Z994 24),Z4715,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5221,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2651,(R Z6292 u64 64),Z2651,Z2651⟩,⟨Z3560,(R (R Z7629 u64 64) u83 83),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7749,(R u65 Z22 65)⟩,⟨(R (R Z1038 u83 83) u88 88),(R (R Z4750 u12 12) u76 76),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R u99 Z1846 99),Z5316,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2731,(R Z6398 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1219 24),(R (R (R Z4907 u12 12) u76 76) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2170,Z5526,Z2170,Z2170⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6624 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4097 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1413,(R (R Z4981 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z5960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6838 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4387 u102 102),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1557 29),(R Z5082 u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),(R Z6138 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3352,(R Z7370 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R Z7810 u104 104),(R u1 Z43 1)⟩,⟨Z1114,(R Z4790 u102 102),Z1114,Z1114⟩,⟨Z1925,Z5338,Z1925,Z1925⟩,⟨Z2782,(R Z6438 u83 83),Z2782,Z2782⟩⟩,⟨⟨(R Z296 u102 102),Z3983,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1304,(R (R Z4925 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2189,Z5576,Z2189,Z2189⟩,⟨(R u60 Z2959 60),Z6660,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4123 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5001 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2337 45),Z6008,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,(R Z6958 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z883,Z4498,Z883,Z883⟩,⟨(R u93 Z1595 93),(R Z5111 u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),(R Z6182 u83 83),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3427,Z7519,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R Z7848 u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z1152 24),Z4816,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5388 u102 102),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2819 103),(R Z6532 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z331,Z4042,Z331,Z331⟩,⟨Z1344,(R (R (R Z4943 u12 12) u76 76) u102 102),Z1344,Z1344⟩,⟨Z2243,(R Z5674 u102 102),Z2243,Z2243⟩,⟨(R u60 Z3005 60),(R Z6700 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z551,Z4235,Z551,Z551⟩,⟨(R u93 Z1490 93),(R (R (R Z5022 u12 12) u76 76) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6048,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3261,Z7084,Z3261,Z3261⟩⟩,⟨⟨Z934,(R Z4598 u102 102),Z934,Z934⟩,⟨Z1734,(R Z5173 u78 78),Z1734,Z1734⟩,⟨(R u49 Z2586 49),Z6256,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3496,(R Z7582 u83 83),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3816,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1203 24),Z4867,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2115 109),Z5452,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2844 24),(R Z6565 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z357,(R (R Z4069 u12 12) u76 76),Z357,Z357⟩,⟨Z1370,(R (R Z4962 u12 12) u76 76),Z1370,Z1370⟩,⟨(R (R Z2294 u76 76) u124 124),Z5788,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),Z6761,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4330,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2474 80),Z6090,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3316 u124 124),(R Z7157 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z998,Z4731,Z998,Z998⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5234,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2666,Z6362,Z2666,Z2666⟩,⟨Z3574,(R Z7705 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R Z7797 u104 104),(R u65 Z28 65)⟩,⟨Z1042,(R Z4758 u78 78),Z1042,Z1042⟩,⟨(R u99 Z1853 99),Z5321,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2749,(R Z6410 u83 83),Z2749,Z2749⟩⟩,⟨⟨Z256,Z3879,Z256,Z256⟩,⟨(R u24 Z1225 24),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2176,Z5541,Z2176,Z2176⟩,⟨(R u49 Z2907 49),Z6632,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4102 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1418,(R (R Z4986 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u109 Z2324 109),Z5976,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6862 u64 64) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4414,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1567 29),(R Z5089 u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z6146,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,(R Z7397 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R (R Z7817 u64 64) u104 104),(R u65 Z63 65)⟩,⟨Z1131,Z4799,Z1131,Z1131⟩,⟨Z1940,Z5345,Z1940,Z1940⟩,⟨(R Z2786 u102 102),(R (R Z6446 u64 64) u83 83),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z300,Z3994,Z300,Z300⟩,⟨Z1315,(R (R Z4930 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2212,Z5592,Z2212,Z2212⟩,⟨Z2979,Z6674,Z2979,Z2979⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4151 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1471 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2358 109),Z6016,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,Z6994,Z3209,Z3209⟩⟩,⟨⟨Z907,Z4510,Z907,Z907⟩,⟨(R u80 Z1638 80),(R Z5128 u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),(R Z6202 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,(R Z7539 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1160,Z4824,Z1160,Z1160⟩,⟨Z2044,Z5407,Z2044,Z2044⟩,⟨(R u103 Z2823 103),Z6542,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z335 103),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1349,(R (R Z4948 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2253,Z5710,Z2253,Z2253⟩,⟨Z3018,(R Z6710 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z557,Z4250,Z557,Z557⟩,⟨(R u93 Z1494 93),(R (R (R Z5027 u12 12) u76 76) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6062,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3294,(R (R Z7106 u64 64) u83 83),Z3294,Z3294⟩⟩,⟨⟨Z958,(R Z4615 u102 102),Z958,Z958⟩,⟨Z1752,Z5194,Z1752,Z1752⟩,⟨(R u113 Z2603 113),Z6270,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3503,(R (R Z7606 u83 83) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z179,Z3825,Z179,Z179⟩,⟨(R u24 Z1207 24),(R Z4875 u102 102),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2128 109),Z5469,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,(R Z6602 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4074 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1382,(R (R Z4967 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u45 Z2302 45),(R Z5800 u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3056 60),Z6799,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4346,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5056 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2491 49),(R Z6098 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3321,(R Z7207 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z4736 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1818,Z5257,Z1818,Z1818⟩,⟨(R Z2676 u124 124),Z6374,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3595,(R Z7710 u104 104),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7725,(R u1 Z4 1)⟩,⟨(R u24 Z1008 24),(R (R Z4741 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1833,Z5302,Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z6384,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3860,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1212 24),Z4896,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2151,Z5505,Z2151,Z2151⟩,⟨Z2867,(R Z6610 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4082 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1396,(R (R Z4973 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z5859,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3067 60),(R Z6811 u83 83),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4363,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5063 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2501 49),Z6116,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3331,Z7275,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R (R Z7802 u64 64) u104 104),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R Z4767 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z5328,Z1864,Z1864⟩,⟨Z2764,(R Z6424 u83 83),Z2764,Z2764⟩⟩,⟨⟨Z265,Z3885,Z265,Z265⟩,⟨Z1278,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1278,Z1278⟩,⟨Z2182,(R Z5552 u102 102),Z2182,Z2182⟩,⟨(R u113 Z2934 113),Z6644,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z465,(R (R Z4113 u12 12) u76 76),Z465,Z465⟩,⟨(R u60 Z1428 60),(R (R Z4992 u12 12) u76 76),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2330 45),Z5990,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3179 u64 64),Z6876,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4442,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5098 u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z6158,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3388,(R Z7497 u83 83),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7833,(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),Z4806,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1948,Z5363,Z1948,Z1948⟩,⟨(R Z2810 u39 39),(R Z6504 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z322 u39 39),Z4007,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1329,(R (R Z4936 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2225,Z5639,Z2225,Z2225⟩,⟨Z2992,Z6684,Z2992,Z2992⟩⟩,⟨⟨Z530,(R Z4182 u78 78),Z530,Z530⟩,⟨(R u29 Z1483 29),(R (R (R Z5012 u12 12) u76 76) u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),(R Z6026 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3235 u64 64),(R (R Z7015 u64 64) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z924,Z4539,Z924,Z924⟩,⟨(R Z1654 u88 88),(R Z5147 u78 78),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2557 113),Z6220,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,(R Z7544 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3793,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1195 u83 83) u88 88),(R Z4840 u102 102),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2050,(R Z5422 u102 102),Z2050,Z2050⟩,⟨Z2831,Z6552,Z2831,Z2831⟩⟩,⟨⟨Z343,(R (R Z4059 u12 12) u76 76),Z343,Z343⟩,⟨Z1357,(R (R Z4954 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2269,Z5752,Z2269,Z2269⟩,⟨Z3043,Z6724,Z3043,Z3043⟩⟩,⟨⟨(R Z562 u76 76),Z4306,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2457 u16 16),Z6076,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3305,(R Z7146 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u24 Z990 24),Z4679,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1761 u97 97) u102 102),Z5210,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2628,Z6280,Z2628,Z2628⟩,⟨Z3545,(R (R Z7617 u64 64) u83 83),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7741 u104 104),(R u65 Z19 65)⟩,⟨Z1035,(R (R Z4746 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1837,Z5313,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6392,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1216 24),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2159,Z5515,Z2159,Z2159⟩,⟨(R Z2888 u88 88),(R Z6618 u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4087 u12 12) u76 76) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1410 u83 83),(R (R Z4978 u12 12) u76 76),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2317 109),Z5954,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6831 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z776,Z4382,Z776,Z776⟩,⟨(R u29 Z1554 29),(R Z5073 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6128,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,Z7285,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R Z7806 u104 104),(R u1 Z40 1)⟩,⟨(R u24 Z1107 24),Z4787,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5333,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,(R Z6432 u83 83),Z2775,Z2775⟩⟩,⟨⟨Z285,(R (R Z3974 u12 12) u76 76),Z285,Z285⟩,⟨(R u93 Z1292 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2186,Z5567,Z2186,Z2186⟩,⟨(R u60 Z2947 60),Z6654,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4118 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1444,(R (R Z4997 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u45 Z2334 45),Z6002,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3195,Z6948,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4471,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5103 u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R Z6166 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3418,(R Z7514 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z87,Z3741,(R Z7839 u64 64),Z87⟩,⟨Z1148,Z4813,Z1148,Z1148⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5380,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2816 103),Z6520,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z328,Z4026,Z328,Z328⟩,⟨Z1337,(R (R Z4940 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u99 Z2235 99),Z5648,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z2996 u124 124),Z6694,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4215,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z6036,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3258,(R Z7033 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z929,Z4583,Z929,Z929⟩,⟨Z1712,(R (R Z5159 u78 78) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R Z6242 u83 83),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,Z7559,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3800,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z4859 u102 102),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u45 Z2084 45),(R Z5434 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,Z6560,Z2840,Z2840⟩⟩,⟨⟨Z353,(R (R Z4065 u12 12) u76 76),Z353,Z353⟩,⟨Z1364,(R (R Z4959 u12 12) u76 76),Z1364,Z1364⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5760 u102 102),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),(R Z6740 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4319,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6084,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3312 u124 124),Z7152,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u24 Z995 24),Z4718,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5222,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2660,(R Z6350 u83 83),Z2660,Z2660⟩,⟨Z3564,(R Z7689 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7758 u64 64),(R u65 Z24 65)⟩,⟨(R Z1039 u83 83),(R Z4752 u78 78),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u99 Z1847 99),Z5317,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2734,(R Z6400 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1220 24),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2171,Z5527,Z2171,Z2171⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6626 u64 64) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4098 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1414,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z5962,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6841,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z823 80),Z4394,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1564 29),(R Z5086 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R Z6140 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3353,(R (R Z7376 u64 64) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R (R Z7811 u64 64) u104 104),(R u1 Z44 1)⟩,⟨Z1120,Z4792,Z1120,Z1120⟩,⟨Z1934,Z5339,Z1934,Z1934⟩,⟨(R Z2783 u102 102),(R Z6440 u83 83),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3986,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1307,(R (R Z4926 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2192,Z5577,Z2192,Z2192⟩,⟨(R u60 Z2962 60),Z6664,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4126 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5002 u12 12) u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2338 45),Z6010,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3206,Z6985,Z3206,Z3206⟩⟩,⟨⟨Z894,Z4499,Z894,Z894⟩,⟨Z1604,(R Z5113 u78 78),Z1604,Z1604⟩,⟨(R u113 Z2549 113),(R Z6184 u83 83),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,Z7520,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1154 24),(R Z4817 u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2041,(R Z5389 u102 102),Z2041,Z2041⟩,⟨Z2820,(R Z6538 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z332,Z4043,Z332,Z332⟩,⟨Z1346,(R (R Z4945 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u60 Z2245 60),Z5694,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3006 60),Z6704,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z554,Z4239,Z554,Z554⟩,⟨(R u93 Z1491 93),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6050 u83 83),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3263,(R Z7087 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z941,(R Z4599 u102 102),Z941,Z941⟩,⟨Z1735,(R Z5179 u78 78),Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z6262 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,(R Z7586 u83 83),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3818,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1204 24),(R Z4869 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2116 109),Z5453,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,(R Z6566 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4070 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1374,(R (R Z4964 u12 12) u76 76),Z1374,Z1374⟩,⟨(R u45 Z2297 45),(R Z5796 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,(R Z6793 u83 83),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4331,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2480 80),Z6092,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3317,Z7165,Z3317,Z3317⟩⟩,⟨⟨Z999,(R (R (R Z4733 u12 12) u76 76) u78 78),Z999,Z999⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5246,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2667,Z6364,Z2667,Z2667⟩,⟨Z3575,(R Z7706 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,(R Z7798 u104 104),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R Z4761 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1854 99),Z5323,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2750,(R Z6412 u83 83),Z2750,Z2750⟩⟩,⟨⟨Z261,Z3880,Z261,Z261⟩,⟨(R u24 Z1226 24),(R (R (R (R Z4912 u12 12) u76 76) u78 78) u102 102),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2177,(R Z5542 u102 102),Z2177,Z2177⟩,⟨(R u113 Z2921 113),Z6634,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4103 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),(R (R Z4987 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2325 109),(R Z5978 u83 83),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6863,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4418,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u29 Z1568 29),(R Z5090 u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6148,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3372,(R Z7490 u83 83),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,Z7819,(R u65 Z64 65)⟩,⟨Z1139,Z4801,Z1139,Z1139⟩,⟨Z1943,Z5353,Z1943,Z1943⟩,⟨Z2787,(R (R Z6448 u64 64) u83 83),Z2787,Z2787⟩⟩,⟨⟨Z308,Z3998,Z308,Z308⟩,⟨Z1321,(R (R Z4931 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u99 Z2217 99),(R Z5608 u102 102),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2982,Z6676,Z2982,Z2982⟩⟩,⟨⟨Z512,(R (R Z4154 u78 78) u102 102),Z512,Z512⟩,⟨(R u29 Z1472 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2361 109),Z6018,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,Z6996,Z3211,Z3211⟩⟩,⟨⟨Z920,Z4515,Z920,Z920⟩,⟨(R u80 Z1642 80),(R (R Z5129 u78 78) u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2553 113),Z6210,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,(R Z7540 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1161,Z4825,Z1161,Z1161⟩,⟨Z2045,Z5417,Z2045,Z2045⟩,⟨(R u103 Z2827 103),Z6544,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4051 u12 12) u76 76) u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1353,(R (R Z4950 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u60 Z2254 60),Z5716,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3037,(R Z6712 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z558,Z4254,Z558,Z558⟩,⟨(R u93 Z1495 93),(R (R (R Z5028 u12 12) u76 76) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6064,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3298,Z7121,Z3298,Z3298⟩⟩,⟨⟨Z959,(R Z4618 u102 102),Z959,Z959⟩,⟨Z1753,Z5196,Z1753,Z1753⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6272,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3505,(R (R Z7608 u83 83) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z180,Z3829,Z180,Z180⟩,⟨(R u24 Z1208 24),Z4883,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2133 u97 97),(R Z5475 u102 102),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u24 Z2853 24),(R Z6604 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4075 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1383,(R (R Z4968 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u45 Z2303 45),(R Z5806 u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3060 60),Z6803,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z724,Z4347,Z724,Z724⟩,⟨(R u93 Z1527 93),(R Z5057 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),(R Z6100 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3323,(R Z7220 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z1004,(R (R Z4737 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1829,Z5275,Z1829,Z1829⟩,⟨Z2677,Z6376,Z2677,Z2677⟩,⟨Z3596,(R (R Z7711 u64 64) u104 104),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R Z7726 u64 64),(R u1 Z8 1)⟩,⟨Z1029,(R (R (R Z4742 u12 12) u76 76) u102 102),Z1029,Z1029⟩,⟨Z1834,Z5303,Z1834,Z1834⟩,⟨Z2705,Z6386,Z2705,Z2705⟩⟩,⟨⟨(R Z191 u76 76),Z3861,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1213 24),Z4899,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2152,Z5508,Z2152,Z2152⟩,⟨Z2868,(R Z6612 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4083 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1407 u83 83),(R (R Z4974 u12 12) u76 76),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2314 109),Z5865,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3068 60),(R Z6812 u83 83),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4366,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1535 93),(R Z5068 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R Z6118 u83 83),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,Z7276,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3679,(R Z7803 u104 104),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R Z4775 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u104 104),Z5329,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2769,(R Z6426 u83 83),Z2769,Z2769⟩⟩,⟨⟨Z267,Z3886,Z267,Z267⟩,⟨(R u93 Z1281 93),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2183,(R Z5553 u102 102),Z2183,Z2183⟩,⟨(R u113 Z2939 113),Z6648,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z476,(R (R Z4114 u12 12) u76 76),Z476,Z476⟩,⟨(R u60 Z1431 60),(R (R (R Z4993 u12 12) u76 76) u102 102),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2331 45),Z5992,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3181 u64 64),(R Z6893 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4446,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5100 u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z6160,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3390,(R Z7498 u83 83),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,Z7835,(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),Z4809,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1949,Z5372,Z1949,Z1949⟩,⟨(R Z2812 u39 39),Z6508,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z323 u39 39),Z4011,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1330,(R (R Z4937 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u99 Z2229 99),Z5642,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z2993 u124 124),(R Z6688 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z531,(R Z4183 u78 78),Z531,Z531⟩,⟨(R u93 Z1484 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),(R Z6028 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,Z7017,Z3237,Z3237⟩⟩,⟨⟨Z926,Z4547,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5150 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z6224,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,(R (R Z7545 u64 64) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3794,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z1196 u83 83) u88 88),Z4845,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R Z2053 u39 39),Z5427,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2832 103),Z6554,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4061 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1358,(R (R Z4955 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2270,(R Z5754 u102 102),Z2270,Z2270⟩,⟨Z3044,Z6725,Z3044,Z3044⟩⟩,⟨⟨(R Z563 u76 76),Z4310,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1500,(R (R Z5041 u12 12) u76 76),Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u64 64),Z6078,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3306,(R Z7147 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z992,Z4686,Z992,Z992⟩,⟨(R Z1762 u97 97),Z5212,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u60 Z2645 60),Z6284,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3546,(R Z7625 u83 83),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7742 u104 104),(R u65 Z20 65)⟩,⟨(R (R Z1036 u83 83) u88 88),(R (R Z4747 u12 12) u76 76),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1838,Z5314,Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z6394,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1217 24),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2165,Z5522,Z2165,Z2165⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6620 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4094 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1411 u83 83),(R (R Z4979 u12 12) u76 76),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2318 109),Z5956,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6832,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u80 Z811 80),Z4383,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1555 29),(R Z5074 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6130,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3341,(R Z7291 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R (R Z7807 u64 64) u104 104),(R u1 Z41 1)⟩,⟨(R u24 Z1108 24),Z4788,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5334,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2778,(R Z6434 u83 83),Z2778,Z2778⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z3975 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1293 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,Z5568,Z2187,Z2187⟩,⟨(R u60 Z2949 60),Z6656,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z495,(R (R Z4119 u12 12) u76 76),Z495,Z495⟩,⟨Z1450,(R (R Z4998 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u45 Z2335 45),Z6004,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3197,(R Z6951 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4479 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5109 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z6178,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3422,Z7515,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z7844,Z88⟩,⟨(R u24 Z1149 24),Z4814,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z5383 u102 102),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2817,Z6524,Z2817,Z2817⟩⟩,⟨⟨Z329,Z4034,Z329,Z329⟩,⟨Z1341,(R (R Z4941 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2238,Z5652,Z2238,Z2238⟩,⟨(R Z2998 u124 124),Z6696,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z538,(R Z4218 u102 102),Z538,Z538⟩,⟨(R u93 Z1488 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6038,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3259,Z7046,Z3259,Z3259⟩⟩,⟨⟨Z932,Z4587,Z932,Z932⟩,⟨Z1723,(R (R Z5163 u78 78) u102 102),Z1723,Z1723⟩,⟨(R u49 Z2577 49),Z6252,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,(R Z7565 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3803,Z164,Z164⟩,⟨(R Z1200 u83 83),Z4861,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2107,Z5439,Z2107,Z2107⟩,⟨Z2841,Z6562,Z2841,Z2841⟩⟩,⟨⟨Z354,(R (R Z4066 u12 12) u76 76),Z354,Z354⟩,⟨Z1368,(R (R Z4960 u12 12) u76 76),Z1368,Z1368⟩,⟨(R (R Z2292 u76 76) u124 124),Z5772,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),Z6741,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4322,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2471 80),Z6086,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3313 u124 124),Z7154,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u24 Z996 24),Z4719,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5223,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2661,(R Z6352 u83 83),Z2661,Z2661⟩,⟨Z3566,Z7690,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,Z7761,(R u65 Z25 65)⟩,⟨(R (R Z1040 u83 83) u88 88),(R Z4753 u78 78),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R u99 Z1848 99),(R Z5318 u102 102),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2743,(R Z6406 u83 83),Z2743,Z2743⟩⟩,⟨⟨Z244,Z3877,Z244,Z244⟩,⟨(R u24 Z1221 24),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2174,Z5530,Z2174,Z2174⟩,⟨(R u49 Z2895 49),(R (R Z6627 u64 64) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4099 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1415,(R (R Z4984 u12 12) u76 76),Z1415,Z1415⟩,⟨(R u109 Z2322 109),Z5966,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6856 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4395,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u29 Z1565 29),(R Z5087 u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6142,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3355,(R Z7382 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R Z7812 u104 104),(R u1 Z45 1)⟩,⟨Z1127,Z4795,Z1127,Z1127⟩,⟨Z1936,Z5340,Z1936,Z1936⟩,⟨(R Z2784 u102 102),(R Z6442 u83 83),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3990,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1310,(R (R Z4927 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2199,Z5579,Z2199,Z2199⟩,⟨Z2965,Z6668,Z2965,Z2965⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4130 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z5003 u12 12) u76 76) u102 102),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2339 45),Z6012,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3207,Z6987,Z3207,Z3207⟩⟩,⟨⟨Z904,Z4506,Z904,Z904⟩,⟨Z1606,(R Z5114 u78 78),Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6192,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,(R Z7521 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1155 24),Z4819,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2042,Z5404,Z2042,Z2042⟩,⟨(R u103 Z2821 103),(R Z6539 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z333 103),Z4046,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1347,(R (R Z4946 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u60 Z2248 60),Z5697,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3009 60),(R Z6706 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z555,Z4246,Z555,Z555⟩,⟨(R u93 Z1492 93),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),(R Z6052 u83 83),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3292,(R (R Z7099 u83 83) u104 104),Z3292,Z3292⟩⟩,⟨⟨Z953,(R Z4602 u102 102),Z953,Z953⟩,⟨Z1736,(R Z5192 u78 78),Z1736,Z1736⟩,⟨(R u49 Z2590 49),(R Z6264 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3500,(R Z7590 u83 83),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z173,Z3821,Z173,Z173⟩,⟨(R u24 Z1205 24),(R Z4872 u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2121 109),(R Z5464 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2847 24),(R Z6567 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z360,(R (R Z4071 u12 12) u76 76),Z360,Z360⟩,⟨Z1376,(R (R Z4965 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u45 Z2298 45),(R Z5797 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3054 60),Z6795,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4334 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u104 104),Z6094,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3319,(R Z7169 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z4734 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5248,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2673,(R Z6370 u104 104),Z2673,Z2673⟩,⟨Z3589,(R Z7707 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3672,(R Z7799 u104 104),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R Z4763 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z5325,Z1858,Z1858⟩,⟨Z2754,(R (R Z6418 u83 83) u104 104),Z2754,Z2754⟩⟩,⟨⟨Z262,Z3881,Z262,Z262⟩,⟨(R u24 Z1227 24),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2178,Z5544,Z2178,Z2178⟩,⟨(R u113 Z2927 113),Z6636,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4105 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1422 60),(R (R Z4989 u12 12) u76 76),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2326 109),(R Z5980 u83 83),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6864,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4423,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1569 29),(R Z5092 u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,Z6150,Z2522,Z2522⟩,⟨Z3375,(R (R Z7493 u83 83) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,Z7825,(R u65 Z65 65)⟩,⟨Z1140,Z4802,Z1140,Z1140⟩,⟨Z1945,Z5357,Z1945,Z1945⟩,⟨Z2796,Z6494,Z2796,Z2796⟩⟩,⟨⟨Z314,Z3999,Z314,Z314⟩,⟨Z1322,(R (R Z4932 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u99 Z2220 99),(R Z5620 u102 102),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2989,Z6678,Z2989,Z2989⟩⟩,⟨⟨Z524,(R (R Z4155 u78 78) u102 102),Z524,Z524⟩,⟨(R u29 Z1475 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6020,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3232 u64 64),(R Z7009 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z921,Z4527,Z921,Z921⟩,⟨(R u80 Z1644 80),(R Z5136 u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2554 113),Z6212,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3458,(R Z7541 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z4831,Z1167,Z1167⟩,⟨Z2046,Z5419,Z2046,Z2046⟩,⟨Z2828,Z6546,Z2828,Z2828⟩⟩,⟨⟨Z340,(R (R Z4054 u12 12) u76 76),Z340,Z340⟩,⟨Z1354,(R (R Z4951 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u60 Z2256 60),(R Z5723 u102 102),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3038,Z6713,Z3038,Z3038⟩⟩,⟨⟨(R Z559 u76 76),Z4258,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2424 109),(R Z6070 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3299,Z7126,Z3299,Z3299⟩⟩,⟨⟨Z960,(R Z4619 u102 102),Z960,Z960⟩,⟨Z1758,Z5204,Z1758,Z1758⟩,⟨(R u113 Z2612 113),Z6274,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3506,(R (R (R Z7611 u64 64) u83 83) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z183,Z3830,Z183,Z183⟩,⟨(R u24 Z1209 24),Z4887,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2136,(R Z5477 u102 102),Z2136,Z2136⟩,⟨(R u24 Z2856 24),(R Z6606 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4077 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1390,(R (R Z4969 u12 12) u76 76),Z1390,Z1390⟩,⟨(R u45 Z2305 45),(R Z5809 u102 102),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3061 60),(R Z6805 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4350,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5059 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),Z6106,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3325,Z7245,Z3325,Z3325⟩⟩,⟨⟨Z1005,(R (R Z4738 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1830,Z5276,Z1830,Z1830⟩,⟨(R Z2678 u124 124),Z6378,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3613,Z7712,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7731 u64 64),(R u1 Z12 1)⟩,⟨Z1030,(R (R Z4744 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1835,Z5309,Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z6388,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3864,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1214 24),Z4900,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2156,Z5510,Z2156,Z2156⟩,⟨Z2871,(R Z6614 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4085 u12 12) u76 76) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1408 u83 83),(R (R Z4975 u12 12) u76 76),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2315 109),Z5871,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3072 60),(R Z6815 u83 83),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4374,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1552 u78 78),(R Z5071 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2506 113),(R Z6120 u83 83),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,(R Z7277 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R Z7804 u104 104),(R u1 Z38 1)⟩,⟨Z1091,Z4782,Z1091,Z1091⟩,⟨Z1871,Z5330,Z1871,Z1871⟩,⟨Z2771,(R Z6428 u83 83),Z2771,Z2771⟩⟩,⟨⟨Z270,(R (R Z3899 u12 12) u76 76),Z270,Z270⟩,⟨(R u93 Z1286 93),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,(R Z5555 u102 102),Z2184,Z2184⟩,⟨Z2942,(R Z6651 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z477,(R (R Z4115 u12 12) u76 76),Z477,Z477⟩,⟨Z1440,(R (R Z4995 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u45 Z2332 45),(R Z5998 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3182 u64 64),(R Z6900 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4455,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5101 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6162,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3413,(R (R Z7500 u64 64) u83 83),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,Z7837,(R u65 Z70 65)⟩,⟨Z1146,Z4811,Z1146,Z1146⟩,⟨Z1950,(R Z5373 u102 102),Z1950,Z1950⟩,⟨(R Z2813 u39 39),Z6512,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z324 u39 39),(R Z4013 u102 102),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1333,(R (R Z4938 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u99 Z2230 99),Z5643,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z2994 u124 124),Z6690,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4186 u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6030,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3242,(R Z7021 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z927,(R Z4554 u102 102),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5155 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,(R Z6232 u64 64),Z2574,Z2574⟩,⟨Z3467,Z7546,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨(R (R Z1197 u83 83) u88 88),Z4847,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R Z2055 u39 39),Z5429,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2833 103),Z6556,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4062 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1359,(R (R Z4956 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2273,(R Z5757 u102 102),Z2273,Z2273⟩,⟨Z3045,Z6729,Z3045,Z3045⟩⟩,⟨⟨Z564,Z4314,Z564,Z564⟩,⟨(R u29 Z1501 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6080,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3310,(R Z7148 u104 104),Z3310,Z3310⟩⟩,⟨⟨Z993,Z4690,Z993,Z993⟩,⟨(R (R Z1763 u97 97) u102 102),Z5220,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u60 Z2646 60),Z6288,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3547,(R Z7627 u83 83),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R Z7747 u64 64) u104 104),(R u65 Z21 65)⟩,⟨(R (R Z1037 u83 83) u88 88),(R (R Z4749 u12 12) u76 76),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R Z1839 u35 35),Z5315,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2720 113),Z6396,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1218 24),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2166,(R Z5523 u102 102),Z2166,Z2166⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6622 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4095 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1412 u83 83),(R (R Z4980 u12 12) u76 76),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2319 109),Z5958,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6833,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u80 Z812 80),(R Z4386 u102 102),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1556 29),(R (R Z5079 u78 78) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z6132,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,(R Z7312 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R Z7808 u104 104),(R u1 Z42 1)⟩,⟨(R u24 Z1111 24),Z4789,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1917 109),Z5335,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2781 u102 102),(R Z6436 u83 83),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z3979 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u93 Z1299 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2188,Z5573,Z2188,Z2188⟩,⟨(R u60 Z2958 60),Z6658,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z505,(R Z4122 u78 78),Z505,Z505⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5000 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2336 45),Z6006,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3198,Z6954,Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4490,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5110 u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z6180,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3424,Z7516,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,Z7846,(R u1 Z89 1)⟩,⟨(R u24 Z1151 24),Z4815,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z5386 u102 102),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2818,Z6528,Z2818,Z2818⟩⟩,⟨⟨(R u103 Z330 103),Z4035,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1343,(R (R Z4942 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2242,Z5653,Z2242,Z2242⟩,⟨Z2999,(R Z6698 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z550,(R Z4219 u102 102),Z550,Z550⟩,⟨(R u93 Z1489 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6046,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3260,(R Z7082 u83 83),Z3260,Z3260⟩⟩,⟨⟨Z933,(R Z4595 u102 102),Z933,Z933⟩,⟨Z1733,(R (R Z5164 u78 78) u102 102),Z1733,Z1733⟩,⟨(R u49 Z2579 49),Z6254,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R (R Z7580 u83 83) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3813,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1202 24),Z4864,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2110 109),Z5441,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z6564,Z2843,Z2843⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4067 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1369,(R (R Z4961 u12 12) u76 76),Z1369,Z1369⟩,⟨(R (R Z2293 u76 76) u124 124),Z5785,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),(R Z6747 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4326,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,Z6088,Z2473,Z2473⟩,⟨(R Z3315 u124 124),Z7156,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z997,Z4730,Z997,Z997⟩,⟨(R u99 Z1800 99),Z5233,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2664,Z6360,Z2664,Z2664⟩,⟨Z3572,(R Z7696 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R Z7765 u64 64),(R u65 Z26 65)⟩,⟨(R Z1041 u88 88),(R Z4756 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u99 Z1852 99),Z5320,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2748,(R Z6408 u83 83),Z2748,Z2748⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u24 Z1224 24),(R (R (R Z4910 u12 12) u76 76) u78 78),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2175,Z5532,Z2175,Z2175⟩,⟨(R u49 Z2901 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4101 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),(R (R Z4985 u12 12) u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2323 109),Z5974,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6857 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4406,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u29 Z1566 29),(R Z5088 u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6144,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,Z7390,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R (R Z7814 u64 64) u104 104),(R u65 Z62 65)⟩,⟨Z1128,Z4798,Z1128,Z1128⟩,⟨Z1937,Z5342,Z1937,Z1937⟩,⟨(R Z2785 u102 102),(R Z6444 u83 83),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3991,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1311,(R (R (R Z4928 u12 12) u76 76) u102 102),Z1311,Z1311⟩,⟨(R Z2210 u35 35),Z5580,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2978,(R Z6672 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z509 u76 76),(R Z4134 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),Z6014,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3208,(R Z6991 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z906,Z4507,Z906,Z906⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5117 u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6194,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,(R Z7523 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1158 24),Z4822,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2043,Z5406,Z2043,Z2043⟩,⟨Z2822,(R Z6540 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z334,Z4047,Z334,Z334⟩,⟨Z1348,(R (R Z4947 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u60 Z2250 60),Z5701,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3011,(R Z6708 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z556,Z4247,Z556,Z556⟩,⟨(R u93 Z1493 93),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6058,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3293,(R Z7100 u83 83),Z3293,Z3293⟩⟩,⟨⟨Z957,(R Z4607 u102 102),Z957,Z957⟩,⟨Z1737,Z5193,Z1737,Z1737⟩,⟨(R u113 Z2602 113),Z6268,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3501,(R (R Z7605 u83 83) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z174,Z3823,Z174,Z174⟩,⟨(R u24 Z1206 24),(R Z4874 u102 102),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2122 109),Z5466,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2850 24),(R Z6568 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4073 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1380,(R (R Z4966 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u45 Z2299 45),(R Z5798 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3055 60),(R Z6798 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4335 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z6096,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,Z7204,Z3320,Z3320⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z4735 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5249 u102 102),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2675 u124 124),(R Z6372 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3591,(R Z7709 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3674,(R Z7800 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1076 93),(R Z4764 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z5326,Z1859,Z1859⟩,⟨Z2757,(R (R Z6420 u83 83) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z263,Z3882,Z263,Z263⟩,⟨Z1254,(R (R (R Z4915 u12 12) u76 76) u78 78),Z1254,Z1254⟩,⟨Z2179,Z5547,Z2179,Z2179⟩,⟨(R u113 Z2928 113),Z6638,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,(R (R Z4106 u12 12) u76 76),Z455,Z455⟩,⟨Z1424,(R (R Z4990 u12 12) u76 76),Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z5986,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6868 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z4427,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5093 u78 78) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z6154,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3382,(R Z7494 u83 83),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R Z7826 u64 64),(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),Z4803,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1946,Z5358,Z1946,Z1946⟩,⟨Z2802,Z6496,Z2802,Z2802⟩⟩,⟨⟨Z317,Z4002,Z317,Z317⟩,⟨Z1323,(R (R Z4933 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u99 Z2223 99),(R Z5621 u102 102),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2990,Z6680,Z2990,Z2990⟩⟩,⟨⟨Z525,(R Z4163 u78 78),Z525,Z525⟩,⟨(R u29 Z1476 29),(R (R Z5010 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),Z6022,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3233 u64 64),(R Z7010 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z922,Z4531,Z922,Z922⟩,⟨(R u80 Z1648 80),(R Z5137 u78 78),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2555 113),Z6214,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,(R Z7542 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3773,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1174,Z4836,Z1174,Z1174⟩,⟨Z2047,Z5420,Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z6548,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4055 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1355,(R (R Z4952 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u60 Z2259 60),(R Z5724 u102 102),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3041,Z6720,Z3041,Z3041⟩⟩,⟨⟨(R Z560 u76 76),Z4266,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R Z6072 u104 104),Z2435,Z2435⟩,⟨Z3300,(R Z7127 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z962,Z4651,Z962,Z962⟩,⟨(R (R Z1759 u97 97) u102 102),Z5206,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6276,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3531,(R Z7612 u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,⟨(R u24 Z1210 24),Z4890,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2146,(R Z5479 u102 102),Z2146,Z2146⟩,⟨(R u24 Z2859 24),(R Z6607 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z380,(R (R Z4078 u12 12) u76 76),Z380,Z380⟩,⟨Z1392,(R (R (R Z4970 u12 12) u76 76) u102 102),Z1392,Z1392⟩,⟨(R u45 Z2306 45),Z5839,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3062 60),(R Z6807 u83 83),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4354,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5060 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2495 49),Z6108,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3326,(R Z7265 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z4739 u12 12) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1831,(R Z5283 u102 102),Z1831,Z1831⟩,⟨(R Z2679 u124 124),Z6380,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3614,Z7713,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39527 ok39527)
