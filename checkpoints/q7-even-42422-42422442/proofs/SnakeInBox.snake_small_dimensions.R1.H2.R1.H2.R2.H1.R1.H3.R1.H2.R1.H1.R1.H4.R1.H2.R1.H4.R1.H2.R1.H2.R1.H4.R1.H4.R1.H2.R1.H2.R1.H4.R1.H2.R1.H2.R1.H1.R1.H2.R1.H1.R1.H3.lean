import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s23894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966986031156) (lf 57349) (lf 57349)) (node (lf 130304007577765) (lf 900815587818078254) (lf 130304007577765) (lf 130304007577765)) (node (lf 16309215443) (lf 738667308461096972) (lf 16309215443) (lf 16309215443)) (lf 140754200461544)) (node (node (lf 13490004103) (lf 1135024766928781398) (lf 13490004103) (lf 13490004103)) (node (lf 1499191) (lf 9371846809433940754486) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 96768163774502) (lf 1990851) (lf 1990851)) (lf 3490065)) (node (node (lf 1237015) (lf 1135006070465789968) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1130494775062216712) (lf 8389107757) (lf 8389107757)) (node (lf 1049465172316979368) (lf 17181491270) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424597)) (node (node (lf 56628540203047) (lf 1134999473396383784) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 16845930564) (lf 57729796874309) (lf 57729796874309)) (lf 112434676557187077582258228) (lf 116553869975568))) (node (node (node (lf 1204363) (lf 100066497790006) (lf 1204363) (lf 1204363)) (node (lf 11142328842320922066958) (lf 9371909855430677545006) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12618104422856248672326) (lf 11812323342) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 139104664527069)) (node (node (lf 3020038157) (lf 136352529055856) (lf 3020038157) (lf 3020038157)) (node (lf 135801968320663) (lf 1117002666804314176) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443613413) (lf 17181229094) (lf 16443613413) (lf 16443613413)) (lf 3326245)) (node (node (lf 14429642899) (lf 109957605818384) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 16845471756) (lf 1564847) (lf 1564847)) (lf 139104127639725) (lf 3309923)) (node (node (lf 31338833174565) (lf 810742497369554988) (lf 31338833174565) (lf 31338833174565)) (node (lf 936859236700815496) (lf 16846274670) (lf 936859236700815496) (lf 936859236700815496)) (lf 134705544077493) (lf 139646432993296))) (node (node (node (lf 11074084997) (lf 6442975267) (lf 11074084997) (lf 11074084997)) (node (lf 11879694508) (lf 963869282075672628) (lf 11879694508) (lf 11879694508)) (node (lf 1558312547588390986) (lf 17181081620) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 9445881521099734106302)) (node (node (lf 1171595) (lf 92365419511824) (lf 1171595) (lf 1171595)) (node (lf 66524816023593) (lf 139646433230912) (lf 66524816023593) (lf 66524816023593)) (node (lf 6912794663) (lf 15570698344) (lf 6912794663) (lf 6912794663)) (lf 3424565)) (node (node (lf 1564815) (lf 139646433361936) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 1130537656955863062) (lf 1728707) (lf 1728707)) (lf 17114718439) (lf 3424633)) (node (node (lf 128104984289447) (lf 1116987273641459756) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027415751) (lf 7305586267904576503816) (lf 14027415751) (lf 14027415751)) (lf 140204444672215) (lf 810742501865848876))) (node (node (node (lf 4765048839) (lf 1144024264971190339) (lf 4765048839) (lf 4765048839)) (node (lf 31339638464533) (lf 1135006070466150452) (lf 31339638464533) (lf 31339638464533)) (node (lf 193520556818512) (lf 1044931881579905060) (lf 193520556818512) (lf 193520556818512)) (lf 3326211)) (node (node (lf 14161191059) (lf 819750793317302288) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 1144030862041153620) (lf 1564851) (lf 1564851)) (node (lf 66528037642281) (lf 15972810808) (lf 66528037642281) (lf 66528037642281)) (lf 3522881)) (node (node (lf 99517413531813) (lf 819747497601056808) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 138001864065092) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16443662515) (lf 3473791)) (node (node (lf 11745468587) (lf 9372062976718496792620) (lf 11745468587) (lf 11745468587)) (node (lf 5436416017) (lf 1098975075229401096) (lf 5436416017) (lf 5436416017)) (lf 2039929) (lf 954858784151855150)))) (node (node (node (node (lf 155655) (lf 1135006070465912884) (lf 155655) (lf 155655)) (node (lf 8707709976289488486564) (lf 95665028333614) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327135043605) (lf 936845488912203788) (lf 64327135043605) (lf 64327135043605)) (lf 1007723)) (node (node (lf 13490266249) (lf 7516979267) (lf 13490266249) (lf 13490266249)) (node (lf 65424767508503) (lf 963870383332311094) (lf 65424767508503) (lf 65424767508503)) (node (lf 7315726437) (lf 1062946280223637542) (lf 7315726437) (lf 7315726437)) (lf 3162391)) (node (node (lf 10256777044238822162438) (lf 954863182198259728) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091053) (lf 16845438984) (lf 16980091053) (lf 16980091053)) (node (lf 109412288176133265261412394) (lf 135253889826896) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391835)) (node (node (lf 96218610196615) (lf 6641611587432091074604) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101532530700077023300) (lf 1130537660042870852) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 136905641320629) (lf 117660831105040))) (node (node (node (lf 1597587) (lf 1135007172595253302) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 1144009971320225838) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038389123694614) (lf 738671706507608084) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445872513899808129212)) (node (node (lf 9463480452) (lf 139646433361987) (lf 9463480452) (lf 9463480452)) (node (lf 1107986125593821334) (lf 116554675683392) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16443547813) (lf 127555160834104) (lf 16443547813) (lf 16443547813)) (lf 3309863)) (node (node (lf 1237141) (lf 116555749425168) (lf 1237141) (lf 1237141)) (node (lf 1441187619047702584) (lf 1130538755796418572) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 130307833233580) (lf 3309929)) (node (node (lf 57728185999399) (lf 819749694476828716) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 1130533264412213352) (lf 1663051) (lf 1663051)) (lf 9298262528114529304756) (lf 810740302842593320))) (node (node (node (lf 13221601413) (lf 10939662400) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 1135006070465888308) (lf 3691421747) (lf 3691421747)) (node (lf 1728715) (lf 11812388886) (lf 1728715) (lf 1728715)) (lf 141304359002361)) (node (node (lf 1433743) (lf 783720896249823248) (lf 1433743) (lf 1433743)) (node (lf 499763) (lf 1135043453861691456) (lf 499763) (lf 499763)) (node (lf 15638257831) (lf 16510222454) (lf 15638257831) (lf 15638257831)) (lf 3178809)) (node (node (lf 319523) (lf 6715389554328785485864) (lf 319523) (lf 319523)) (node (lf 6778691653) (lf 138000521805862) (lf 6778691653) (lf 6778691653)) (lf 1144045712696983726) (lf 3219847)) (node (node (lf 128104984289417) (lf 900814490990870572) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040730767) (lf 8560027915313891016712) (lf 16040730767) (lf 16040730767)) (lf 136905775308983) (lf 954857689941966892))) (node (node (node (lf 13355786375) (lf 963886881576763476) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337380) (lf 900819985864589366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1892581) (lf 11006312484) (lf 1892581) (lf 1892581)) (lf 3482023)) (node (node (lf 1220629) (lf 963865983540641808) (lf 1220629) (lf 1220629)) (node (lf 2056371) (lf 1135024762163822678) (lf 2056371) (lf 2056371)) (node (lf 108807751488355205487820840) (lf 140753326932024) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162439)) (node (node (lf 125906229469349) (lf 92365419708456) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430052551) (lf 138004548419692) (lf 14430052551) (lf 14430052551)) (lf 9224480056519836713138) (lf 13087146019)) (node (node (lf 15772016811) (lf 810743596881182766) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192777) (lf 140746615619592) (lf 62128917192777) (lf 62128917192777)) (lf 66528306077753) (lf 107214061436974)))) (node (node (node (node (lf 1106053) (lf 900819991971561526) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 900815589428756526) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269653364932) (lf 1062926485121597452) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056427)) (node (node (lf 909820592747806859) (lf 136352529055840) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93696104730989123407855654) (lf 1116992771199860790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315693637) (lf 140749300875302) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 14429642899) (lf 1144014369366392848) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 1130538755527983112) (lf 4362592303) (lf 4362592303)) (node (lf 9224444023324234301610) (lf 17181884534) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408225)) (node (node (lf 100617059360903) (lf 783720899605282860) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 1130534361642156102) (lf 128107132035271) (lf 128107132035271)) (lf 139104933028053) (lf 7516741648))) (node (node (node (lf 1409359877) (lf 1144021519950659638) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 9298276001523035996206) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211594469526) (lf 1062946279015677972) (lf 118211594469526) (lf 118211594469526)) (lf 14093884496544902398014)) (node (node (lf 11543879812) (lf 1144052854756982908) (lf 11543879812) (lf 11543879812)) (node (lf 31339772813353) (lf 117654187327552) (lf 31339772813353) (lf 31339772813353)) (node (lf 7449944167) (lf 135251742343224) (lf 7449944167) (lf 7449944167)) (lf 3391789)) (node (node (lf 10067542152) (lf 117655261069328) (lf 10067542152) (lf 10067542152)) (node (lf 175926223011896) (lf 16845537300) (lf 175926223011896) (lf 175926223011896)) (lf 1957999) (lf 3285391)) (node (node (lf 57727112224777) (lf 9150404810258172526636) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315529797) (lf 1130537662727225452) (lf 7315529797) (lf 7315529797)) (lf 69827109511223) (lf 954870334661230632))) (node (node (node (lf 7231862348606289805445) (lf 138546787147840) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 9150485879449511854132) (lf 12282388627) (lf 12282388627)) (node (lf 16980353237) (lf 108861718052886) (lf 16980353237) (lf 16980353237)) (lf 17249059064)) (node (node (lf 44531361882121) (lf 954857684640038928) (lf 44531361882121) (lf 44531361882121)) (node (lf 516139) (lf 963880278936961096) (lf 516139) (lf 516139)) (node (lf 16577781959) (lf 140753059053672) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 1400995) (lf 774711502401011752) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 16845684774) (lf 117111478853765) (lf 117111478853765)) (lf 1657386792662171752) (lf 3441021)) (node (node (lf 1044931881915957384) (lf 9371900847131911159852) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130855844004038) (lf 7305658325498614562824) (lf 130855844004038) (lf 130855844004038)) (lf 140204310323383) (lf 1135001675037114412))) (node (node (node (lf 13355901063) (lf 1117009266760155220) (lf 13355901063) (lf 13355901063)) (node (lf 134702322573461) (lf 100063074844726) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876131) (lf 140748494667812) (lf 1876131) (lf 1876131)) (lf 3260681)) (node (node (lf 5704687637) (lf 1135002771930857488) (lf 5704687637) (lf 5704687637)) (node (lf 4362575925) (lf 9372081014206750490710) (lf 4362575925) (lf 4362575925)) (node (lf 136904835915945) (lf 1153030369411907652) (lf 136904835915945) (lf 136904835915945)) (lf 3342663)) (node (node (lf 8412526040113757855906) (lf 7822320299542938452008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 138001997414456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727329415253) (lf 107214061027344)) (node (node (lf 59926403915789) (lf 819750793988456494) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712328) (lf 114358336749576) (lf 1712328) (lf 1712328)) (lf 1693419988264484920) (lf 1144009973803499566)))) (node (node (node (node (lf 1597573) (lf 963870381587324982) (lf 1597573) (lf 1597573)) (node (lf 61026049810447) (lf 9150539919346505515054) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002017000365523092) (lf 17181016076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436586065690684)) (node (node (lf 106507) (lf 139651063988320) (lf 106507) (lf 106507)) (node (lf 93696104730988573316399126) (lf 9372080996614564446262) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15906709733) (lf 140748628885542) (lf 15906709733) (lf 15906709733)) (lf 3522845)) (node (node (lf 12282159239) (lf 7516717072) (lf 12282159239) (lf 12282159239)) (node (lf 8523341871) (lf 137998104985612) (lf 8523341871) (lf 8523341871)) (lf 8389533805) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 9371729710346070769708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455598217) (lf 16846028880) (lf 114912455598217) (lf 114912455598217)) (lf 136905641074869) (lf 138549404860432))) (node (node (node (lf 4630683653) (lf 116561319460928) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651726) (lf 819754094670823476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 778323) (lf 108861583835156) (lf 778323) (lf 778323)) (lf 141304358953151)) (node (node (lf 1215997189231337482) (lf 783718697226534928) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 66524279136297) (lf 1144031961552699456) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449927751) (lf 140750643134532) (lf 7449927751) (lf 7449927751)) (lf 3359023)) (node (node (lf 19059408908) (lf 138546787385360) (lf 19059408908) (lf 19059408908)) (node (lf 680003) (lf 1130511268676403222) (lf 680003) (lf 680003)) (lf 13503521126143666995246) (lf 3482023)) (node (node (lf 97318121824421) (lf 954857684640202796) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495254455284219972) (lf 792710509358055432) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 140204444672243) (lf 92369916395560))) (node (node (node (lf 4764803079) (lf 954873085252239432) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 963869282746941492) (lf 1482805) (lf 1482805)) (node (lf 8523604055) (lf 747687701855387684) (lf 8523604055) (lf 8523604055)) (lf 3219847)) (node (node (lf 1225023080250834952) (lf 1116987273641295888) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1564861) (lf 1144024264971518024) (lf 1564861) (lf 1564861)) (node (lf 1908841) (lf 140753998577782) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 29140078338053) (lf 783718698434543656) (lf 29140078338053) (lf 29140078338053)) (node (lf 954873085387358340) (lf 1130538757541249062) (lf 954873085387358340) (lf 954873085387358340)) (lf 7986913395) (lf 3359103)) (node (node (lf 3020251147) (lf 1116987273641721900) (lf 3020251147) (lf 3020251147)) (node (lf 130855441318030) (lf 936845488643768328) (lf 130855441318030) (lf 130855441318030)) (lf 9372063017957968232630) (lf 819750794189783086))) (node (node (node (lf 9740061023700435124228) (lf 117655261069379) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1098981675319574676) (lf 900819987475267638) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1892515) (lf 114360215797796) (lf 1892515) (lf 1892515)) (lf 3211535)) (node (node (lf 12147925125) (lf 954862082686615568) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 1144050653250650208) (lf 4094074925) (lf 4094074925)) (node (lf 128108474212521) (lf 17181474884) (lf 128108474212521) (lf 128108474212521)) (lf 3457357)) (node (node (lf 1368103) (lf 954855487496159272) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 138005219033144) (lf 40136939708425) (lf 40136939708425)) (lf 66528306044981) (lf 100060054863888)) (node (node (lf 11068532865973856010252) (lf 819750797209681966) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839151123) (lf 792711609138135052) (lf 5839151123) (lf 5839151123)) (lf 141303956283625) (lf 900827139937992756))))) (node (node (node (node (node (lf 155653) (lf 107214464090164) (lf 155653) (lf 155653)) (node (lf 103915728511117) (lf 954858784151830574) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 8707601870102859120652) (lf 14430134419) (lf 14430134419)) (lf 1024123)) (node (node (lf 11342520453) (lf 1144031961552699459) (lf 11342520453) (lf 11342520453)) (node (lf 31339772796951) (lf 954863183003811894) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990819) (lf 936845490657034278) (lf 1990819) (lf 1990819)) (lf 3522833)) (node (node (lf 1252030384766599174) (lf 1144013269854748688) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1024061) (lf 138000521560072) (lf 1024061) (lf 1024061)) (node (lf 9150634525732254580904) (lf 127557308317776) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539285)) (node (node (lf 88859811084653856798556166) (lf 1144006672785342504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 1130531062973005892) (lf 44535120437257) (lf 44535120437257)) (lf 112434676557187076642734132) (lf 116559171977232))) (node (node (node (lf 1335435) (lf 100063074869302) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 95665028595758) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12617996332616565440534) (lf 140749300678670) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9445872513900345131228)) (node (node (lf 3020005381) (lf 138549404860528) (lf 3020005381) (lf 3020005381)) (node (lf 855784546461073558) (lf 1135017065582231616) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15906676933) (lf 1153049059096592422) (lf 15906676933) (lf 15906676933)) (lf 3162407)) (node (node (lf 12282159239) (lf 109958679560208) (lf 12282159239) (lf 12282159239)) (node (lf 17114325167) (lf 1130531059214909452) (lf 17114325167) (lf 17114325167)) (lf 139104127590573) (lf 3342691)) (node (node (lf 22542605918217) (lf 810742498443296812) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 16846323828) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9298276040563618513108) (lf 139651063988240))) (node (node (node (lf 13221568645) (lf 10939531328) (lf 13221568645) (lf 13221568645)) (node (lf 11879694504) (lf 98962489475124) (lf 11879694504) (lf 11879694504)) (node (lf 1810643) (lf 792724803948953622) (lf 1810643) (lf 1810643)) (lf 1153061709118619838)) (node (node (lf 11745222795) (lf 92366493253648) (lf 11745222795) (lf 11745222795)) (node (lf 11511308765289750364200) (lf 136347495825472) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16040927463) (lf 15839133804) (lf 16040927463) (lf 16040927463)) (lf 3359031)) (node (node (lf 12751913102) (lf 1135043453861691408) (lf 12751913102) (lf 12751913102)) (node (lf 1613893) (lf 1130538756467507222) (lf 1613893) (lf 1613893)) (lf 140203773452463) (lf 3449251)) (node (node (lf 128104447402121) (lf 1135001672419377196) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027415695) (lf 6125057697579801018376) (lf 14027415695) (lf 14027415695)) (lf 140204444672183) (lf 810742495423397932))) (node (node (node (lf 9597689991) (lf 1144024269602144328) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 1144013269855109172) (lf 64325255864357) (lf 64325255864357)) (node (lf 23623114832) (lf 1062946280089419812) (lf 23623114832) (lf 23623114832)) (lf 3350935)) (node (node (lf 12013723795) (lf 95661806960656) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 1135023662652325972) (lf 1564843) (lf 1564843)) (node (lf 62129453998121) (lf 16509747256) (lf 62129453998121) (lf 62129453998121)) (lf 3547567)) (node (node (lf 95119098552453) (lf 819747498674798632) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736542807803314182) (lf 138001998282822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16577880275) (lf 3506559)) (node (node (lf 11611234443) (lf 9372080991117006307372) (lf 11611234443) (lf 11611234443)) (node (lf 7584096337) (lf 1107982274484158472) (lf 7584096337) (lf 7584096337)) (lf 66528440393833) (lf 963865983540813870)))) (node (node (node (node (lf 548871) (lf 1144013272338382900) (lf 548871) (lf 548871)) (node (lf 8707655931444491223180) (lf 1116988373153087534) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531287650685304900) (lf 11812306956) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 2072827)) (node (node (lf 900812293645844612) (lf 13087146080) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 65424633258023) (lf 9298122883533751631926) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852597349) (lf 1071953479478394918) (lf 7852597349) (lf 7852597349)) (lf 3277079)) (node (node (lf 1252047979033059334) (lf 100062001020944) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 138551150149804) (lf 1130531058946473992) (lf 138551150149804) (lf 138551150149804)) (node (lf 16040960235) (lf 17181573200) (lf 16040960235) (lf 16040960235)) (lf 3539291)) (node (node (lf 127005338443943) (lf 6715398563727063498796) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532530700077023240) (lf 1130538759554515012) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 139104664576213) (lf 10939531280))) (node (node (node (lf 7158066364012550996100) (lf 1135007169977540662) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221927) (lf 1116988373153480750) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804116164759) (lf 8707601874500905631764) (lf 135804116164759) (lf 135804116164759)) (lf 9335178535360133824700)) (node (node (lf 94567463469188) (lf 139651063988336) (lf 94567463469188) (lf 94567463469188)) (node (lf 1107989974220062870) (lf 116555749425216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15369543845) (lf 129754184122424) (lf 15369543845) (lf 15369543845)) (lf 3326247)) (node (node (lf 10134659209) (lf 1117009263874179088) (lf 10134659209) (lf 10134659209)) (node (lf 1441187619047702584) (lf 16845488142) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 138554371817644) (lf 3342697)) (node (node (lf 57727112241161) (lf 7822239236948668891180) (lf 57727112241161) (lf 57727112241161)) (node (lf 876619) (lf 1130534363923857512) (lf 876619) (lf 876619)) (lf 2023543) (lf 819747502097350696))) (node (node (node (lf 11074183301) (lf 7516741696) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 1144013269854847028) (lf 12282405043) (lf 12282405043)) (node (lf 2056403) (lf 1107982275423682582) (lf 2056403) (lf 2056403)) (lf 141304291885304)) (node (node (lf 9346855575561) (lf 810742494416699408) (lf 9346855575561) (lf 9346855575561)) (node (lf 499755) (lf 1144050653250650176) (lf 499755) (lf 499755)) (node (lf 16577847527) (lf 2097328) (lf 16577847527) (lf 16577847527)) (lf 3211577)) (node (node (lf 352291) (lf 774711499179786280) (lf 352291) (lf 352291)) (node (lf 5704818693) (lf 137999849816102) (lf 5704818693) (lf 5704818693)) (lf 62129856946281) (lf 3375485)) (node (node (lf 792726454291169416) (lf 954857685445673004) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13624729743) (lf 1153011673687425032) (lf 13624729743) (lf 13624729743)) (lf 140204310421719) (lf 963864884029186092))) (node (node (node (lf 10134610055) (lf 116559172075604) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 954863182198341686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1925349) (lf 1044925280483213348) (lf 1925349) (lf 1925349)) (lf 3514795)) (node (node (lf 3556941843) (lf 95663954444304) (lf 3556941843) (lf 3556941843)) (node (lf 2056363) (lf 1144031961552781398) (lf 2056363) (lf 2056363)) (node (lf 108807456308923179341512744) (lf 140753863868472) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211591)) (node (node (lf 99517413499013) (lf 92366493450280) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 138005219508342) (lf 15503794375) (lf 15503794375)) (lf 2007157) (lf 92369915805712)) (node (node (lf 15771984011) (lf 810743597954924590) (lf 15771984011) (lf 15771984011)) (node (lf 53331750363153) (lf 107761266884616) (lf 53331750363153) (lf 53331750363153)) (lf 1693419988264583272) (lf 95665028358190)))) (node (node (node (node (lf 1138821) (lf 900827140072210486) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 9371846805035894243374) (lf 1433647) (lf 1433647)) (node (lf 990909030104334484) (lf 140746884055052) (lf 990909030104334484) (lf 990909030104334484)) (lf 2072701)) (node (node (lf 1155085) (lf 138549404860512) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 1135007169977778230) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564549) (lf 11140530214) (lf 7852564549) (lf 7852564549)) (lf 3440925)) (node (node (lf 1237127) (lf 116553870213136) (lf 1237127) (lf 1237127)) (node (lf 8523358271) (lf 140754333794312) (lf 8523358271) (lf 8523358271)) (node (lf 1941613) (lf 1153051262549065832) (lf 1941613) (lf 1941613)) (lf 3440993)) (node (node (lf 127005875364007) (lf 783720900679024684) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 1130538759688732742) (lf 114912455614601) (lf 114912455614601)) (lf 139104933028021) (lf 13087146000))) (node (node (node (lf 2483101701) (lf 109955995164736) (lf 2483101701) (lf 2483101701)) (node (lf 7010555477762724118670) (lf 9372080992216517935150) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135254360342678) (lf 140749300727828) (lf 135254360342678) (lf 135254360342678)) (lf 14093884496544365527102)) (node (node (lf 1171471) (lf 1144052852273938499) (lf 1171471) (lf 1171471)) (node (lf 66524279136309) (lf 117655261069376) (lf 66524279136309) (lf 66524279136309)) (node (lf 7986815079) (lf 17181311032) (lf 7986815079) (lf 7986815079)) (lf 3457325)) (node (node (lf 156134677839884) (lf 1144031961552699408) (lf 156134677839884) (lf 156134677839884)) (node (lf 565315) (lf 1130538756333289492) (lf 565315) (lf 565315)) (lf 62129856929839) (lf 3375473)) (node (node (lf 57728185999369) (lf 9297978762848117375020) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436383245) (lf 140754334629998) (lf 5436383245) (lf 5436383245)) (lf 66528440148023) (lf 92369916264488))) (node (node (node (lf 1006706695) (lf 138551552344128) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 9298059832039456702516) (lf 16308953267) (lf 16308953267)) (node (lf 16913244372) (lf 114359276273686) (lf 16913244372) (lf 16913244372)) (lf 17249042680)) (node (node (lf 1224988445433233416) (lf 963864884028997648) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1007679) (lf 9298122893429356281928) (lf 1007679) (lf 1007679)) (node (lf 16577781927) (lf 1099008063262589036) (lf 16577781927) (lf 16577781927)) (lf 3506491)) (node (node (lf 1466531) (lf 9150359772062875484200) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 1130531060959739942) (lf 125907571875973) (lf 125907571875973)) (lf 1657386792662171728) (lf 3473789)) (node (node (lf 1044931881915941000) (lf 963864885774172204) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114362766901390) (lf 8560036922513145774088) (lf 114362766901390) (lf 114362766901390)) (lf 140204310192311) (lf 1144008874291871788))) (node (node (node (lf 13356032135) (lf 1135023665269669972) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 1116992771199598646) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925351) (lf 107763145932836) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 10182981059645083369476) (lf 1144009971319816208) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575917) (lf 136347495825504) (lf 4362575917) (lf 4362575917)) (node (lf 128108608430249) (lf 114362363281476) (lf 128108608430249) (lf 128108608430249)) (lf 3424585)) (node (node (lf 8412490009117514285188) (lf 900812291967615016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 2056248) (lf 1646665) (lf 1646665)) (lf 68727329415221) (lf 98966985670672)) (node (node (lf 11068316684945203691532) (lf 7379517380278345973806) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5839167571) (lf 127552476479496) (lf 5839167571) (lf 5839167571)) (lf 141303956300021) (lf 1144009971319988270)))) (node (node (node (node (lf 1138823) (lf 963877534855512118) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 9371900848231422787630) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653250196) (lf 747675607227482126) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304224719085)) (node (node (lf 1140957189) (lf 136347495825443) (lf 1140957189) (lf 1140957189)) (node (lf 135801968418983) (lf 954873077803057216) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443580645) (lf 7674728331454972461094) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 14429642887) (lf 136347495432208) (lf 14429642887) (lf 14429642887)) (node (lf 12819292335) (lf 1130511268005314572) (lf 12819292335) (lf 12819292335)) (lf 68727060930605) (lf 3539297)) (node (node (lf 8486322021408760414342) (lf 810742495222071340) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 1130533262801600592) (lf 128106595131529) (lf 128106595131529)) (lf 139104664461525) (lf 138546787147792))) (node (node (node (lf 4630814725) (lf 117653516058659) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715618958) (lf 819754095744565300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 778315) (lf 1153030366190682132) (lf 778315) (lf 778315)) (lf 141304358887615)) (node (node (lf 1215997189231337478) (lf 810740295393411088) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 35737953542185) (lf 7516979264) (lf 35737953542185) (lf 35737953542185)) (node (lf 7449927719) (lf 13288996934) (lf 7449927719) (lf 7449927719)) (lf 3408175)) (node (node (lf 156134677839884) (lf 139646433230864) (lf 156134677839884) (lf 156134677839884)) (node (lf 1614019) (lf 1130512368188047382) (lf 1614019) (lf 1614019)) (lf 17114718443) (lf 3391859)) (node (node (lf 92919941079177) (lf 963864884029161516) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495239061718728716) (lf 792711608869699592) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 136905775538391) (lf 92366493474856))) (node (node (node (lf 4764852231) (lf 963880284506996808) (lf 4764852231) (lf 4764852231)) (node (lf 31339638579237) (lf 963869283820683316) (lf 31339638579237) (lf 31339638579237)) (node (lf 193520556818512) (lf 8560036937906308562980) (lf 193520556818512) (lf 193520556818512)) (lf 3227907)) (node (node (lf 1543675923) (lf 1135001672419213328) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 9372081006510169096264) (lf 1548467) (lf 1548467)) (node (lf 66528037642343) (lf 13288128568) (lf 66528037642343) (lf 66528037642343)) (lf 3440961)) (node (node (lf 88255274378863047984037892) (lf 783718700582027304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 140754334040102) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 111830139851395719213236274) (lf 3383707)) (node (node (lf 3154468875) (lf 1135001672419639340) (lf 3154468875) (lf 3154468875)) (node (lf 1712209) (lf 11812274184) (lf 1712209) (lf 1712209)) (lf 9150697582724241866934) (lf 95668450885678))) (node (node (node (lf 9740205152082650513412) (lf 117660831318102) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1098977826827436180) (lf 900819988549009462) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990891) (lf 17181212708) (lf 1990891) (lf 1990891)) (lf 3375377)) (node (node (lf 14295408773) (lf 98962489376784) (lf 14295408773) (lf 14295408773)) (node (lf 499765) (lf 1144052852273938528) (lf 499765) (lf 499765)) (node (lf 136904835670185) (lf 1153055658179723332) (lf 136904835670185) (lf 136904835670185)) (lf 3490125)) (node (node (lf 30239724216359) (lf 963862686750916648) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 17181925432) (lf 57729796874311) (lf 57729796874311)) (lf 66528305913909) (lf 10939269136)) (node (node (lf 97318390292645) (lf 9150404811357684154414) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 792714907673067532) (lf 14430150867) (lf 14430150867)) (lf 140754200477940) (lf 954862087988478004))))) (node (node (node (node (node (lf 548869) (lf 1116991674574110772) (lf 548869) (lf 548869)) (node (lf 130303739076749) (lf 963865983540789294) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 792724803277864972) (lf 16309182611) (lf 16309182611)) (lf 1040507)) (node (node (lf 13490004101) (lf 1144031966183538774) (lf 13490004101) (lf 13490004101)) (node (lf 31339772698647) (lf 954863184077553718) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929278100447367282850) (lf 11812519974) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3358995)) (node (node (lf 1252047976952643590) (lf 100059853537296) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12685058221) (lf 1130511267736879112) (lf 12685058221) (lf 12685058221)) (node (lf 7449976939) (lf 130855843250256) (lf 7449976939) (lf 7449976939)) (lf 3359063)) (node (node (lf 88859811120682653817520134) (lf 1134999473396514856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 1130533261996294212) (lf 57729259970569) (lf 57729259970569)) (lf 139104933028083) (lf 116553870237712))) (node (node (node (lf 1597579) (lf 107214598438966) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 1116988373153349678) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 140747018272782) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513900345131196)) (node (node (lf 368653) (lf 138546787516483) (lf 368653) (lf 368653)) (node (lf 1107989974220161190) (lf 1144024264971190336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15906676901) (lf 114361021104184) (lf 15906676901) (lf 15906676901)) (lf 3211559)) (node (node (lf 14429642887) (lf 1144024264971190288) (lf 14429642887) (lf 14429642887)) (node (lf 2089151) (lf 1130533258238197772) (lf 2089151) (lf 2089151)) (lf 138554371817700) (lf 3178857)) (node (node (lf 57727112241189) (lf 9297969755648862617644) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249747592) (lf 16846340214) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 9298276040563618513076) (lf 774711505823563816))) (node (node (node (lf 10000375941) (lf 6442999872) (lf 10000375941) (lf 10000375941)) (node (lf 11879678120) (lf 98963563216948) (lf 11879678120) (lf 11879678120)) (node (lf 1810635) (lf 7305658333195195957270) (lf 1810635) (lf 1810635)) (lf 1153061709118554302)) (node (node (lf 11745222791) (lf 1116985074618007568) (lf 11745222791) (lf 11745222791)) (node (lf 11511308769138242404392) (lf 138546787516480) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16577798375) (lf 15973351534) (lf 16577798375) (lf 16577798375)) (lf 3408183)) (node (node (lf 1335331) (lf 1144050653250650128) (lf 1335331) (lf 1335331)) (node (lf 5704851525) (lf 140754333909014) (lf 5704851525) (lf 5704851525)) (lf 16040911023) (lf 3539321)) (node (node (lf 97318121808009) (lf 1144008871808335916) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040730823) (lf 792723703497785352) (lf 16040730823) (lf 16040730823)) (lf 136905775440087) (lf 819749701120606252))) (node (node (node (lf 10134560903) (lf 963886879429279828) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 1135006070466281524) (lf 64325255864341) (lf 64325255864341)) (node (lf 942181) (lf 1098975077108449316) (lf 942181) (lf 942181)) (lf 3416479)) (node (node (lf 14161207443) (lf 900815587817930768) (lf 14161207443) (lf 14161207443)) (node (lf 2056383) (lf 1144030862041284692) (lf 2056383) (lf 2056383)) (node (lf 66527500509225) (lf 2097208) (lf 66527500509225) (lf 66527500509225)) (lf 3195205)) (node (node (lf 125905692598437) (lf 900812289283194920) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 138002669371472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577880243) (lf 3539327)) (node (node (lf 15772000427) (lf 6715425586424339398702) (lf 15772000427) (lf 15772000427)) (node (lf 6510223377) (lf 140749300629512) (lf 6510223377) (lf 6510223377)) (lf 66528440393785) (lf 95668451147822)))) (node (node (node (node (lf 548883) (lf 1144013269854871604) (lf 548883) (lf 548883)) (node (lf 8707709976289488486540) (lf 1135002771931004974) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531287650685304852) (lf 1071953477733564428) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 2089211)) (node (node (lf 9597722763) (lf 136347495694371) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 9371909859828724056118) (lf 65424633159703) (lf 65424633159703)) (node (lf 7047258181) (lf 1098975077242667046) (lf 7047258181) (lf 7047258181)) (lf 3293463)) (node (node (lf 1237139) (lf 100063074762768) (lf 1237139) (lf 1237139)) (node (lf 1564735) (lf 1130533257969762312) (lf 1564735) (lf 1564735)) (node (lf 15906726091) (lf 17181802604) (lf 15906726091) (lf 15906726091)) (lf 3318163)) (node (node (lf 100616656707719) (lf 783720897457799212) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614661) (lf 16845946950) (lf 114912455614661) (lf 114912455614661)) (lf 139104664576181) (lf 6442999824))) (node (node (node (lf 1089541) (lf 1135014320695902262) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 1135002771931398190) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804116066455) (lf 747678905762365460) (lf 135804116066455) (lf 135804116066455)) (lf 2089087)) (node (node (lf 11543879818) (lf 1135043456478969976) (lf 11543879818) (lf 11543879818)) (node (lf 9076653868811560468630) (lf 1117009263874179136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003074085041038983332) (lf 130853695766584) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457321)) (node (node (lf 1237129) (lf 1144030862041055248) (lf 1237129) (lf 1237129)) (node (lf 175926223028284) (lf 1130533258372415502) (lf 175926223028284) (lf 175926223028284)) (lf 1135037413930598572) (lf 3359083)) (node (node (lf 31338833158153) (lf 7896026213243641315372) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925323) (lf 1130538761970434152) (lf 1925323) (lf 1925323)) (lf 66528440377399) (lf 92369916002344))) (node (node (node (lf 13221666949) (lf 136347495456832) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 900818887963639860) (lf 12148170899) (lf 12148170899)) (node (lf 2056395) (lf 10066788374) (lf 2056395) (lf 2056395)) (lf 141304291885304)) (node (node (lf 44531361898509) (lf 819749693805658128) (lf 44531361898509) (lf 44531361898509)) (node (lf 1007677) (lf 1144052852273938496) (lf 1007677) (lf 1007677)) (node (lf 16040911047) (lf 1071984266475061352) (lf 16040911047) (lf 16040911047)) (lf 3277113)) (node (node (lf 1351843) (lf 7379472340983537303592) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 1130511269750145062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856946257) (lf 3391869)) (node (node (lf 1044931881915957412) (lf 954857686519414828) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040681615) (lf 792724803009429512) (lf 16040681615) (lf 16040681615)) (lf 140204310421687) (lf 94568939520044))) (node (node (node (lf 11208351879) (lf 116561319559252) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025196665124454420) (lf 963870381587300406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1990885) (lf 1098968476816965668) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 5704425491) (lf 95665028186128) (lf 5704425491) (lf 5704425491)) (node (lf 1126004373065187498) (lf 1135024762163953750) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 108807751456828358694338600) (lf 140753998102584) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260743)) (node (node (lf 125906229502117) (lf 1134999473396121640) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 17181311099) (lf 15503909063) (lf 15503909063)) (lf 66528306159701) (lf 94568939094032)) (node (node (lf 8633859947400709554314) (lf 9297969756748374245422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843385361) (lf 108860778528776) (lf 62127843385361) (lf 62127843385361)) (lf 13872496543863466164280) (lf 1135002774548742190)))) (node (node (node (node (lf 1204357) (lf 954863187500105782) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 954858784957300782) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269653364884) (lf 107761535320076) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14020088513050675347516)) (node (node (lf 1140957195) (lf 138551552344160) (lf 1140957195) (lf 1140957195)) (node (lf 93696104703966975552176150) (lf 1144014369366736950) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7852564517) (lf 1044926379994841126) (lf 7852564517) (lf 7852564517)) (lf 3473693)) (node (node (lf 1499287) (lf 117653516058640) (lf 1499287) (lf 1499287)) (node (lf 4228309039) (lf 96766419492876) (lf 4228309039) (lf 4228309039)) (lf 7584194667) (lf 3473761)) (node (node (lf 6715398561535624495238) (lf 9150368781461153497132) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595147913) (lf 140750776918086) (lf 128106595147913) (lf 128106595147913)) (lf 136905641205973) (lf 136350381572112))) (node (node (node (lf 4630585349) (lf 109964249595968) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715651750) (lf 819754092523339828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135254360244374) (lf 140747420925972) (lf 135254360244374) (lf 135254360244374)) (lf 115457101795695841518534718)) (node (node (lf 25839664226315) (lf 1144052856904466556) (lf 25839664226315) (lf 25839664226315)) (node (lf 35737953558569) (lf 1117010363385823296) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047274567) (lf 936856486444400708) (lf 7047274567) (lf 7047274567)) (lf 3506477)) (node (node (lf 19059081228) (lf 7516979216) (lf 19059081228) (lf 19059081228)) (node (lf 581699) (lf 1130494776001740822) (lf 581699) (lf 581699)) (lf 62129856897071) (lf 3408241)) (node (node (lf 10920940896786378440712) (lf 9371765739143089799212) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7315529741) (lf 1130538762775740532) (lf 7315529741) (lf 7315529741)) (lf 69826975260759) (lf 107213658783784))) (node (node (node (lf 1543577607) (lf 139648916504640) (lf 1543577607) (lf 1543577607)) (node (lf 16308920467) (lf 954862083492184116) (lf 16308920467) (lf 16308920467)) (node (lf 6510338135) (lf 17181098006) (lf 6510338135) (lf 6510338135)) (lf 3187075)) (node (node (lf 1225023080250851340) (lf 94564442800144) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 417835) (lf 1144024264971386952) (lf 417835) (lf 417835)) (node (lf 15503777959) (lf 140753327489132) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 1351717) (lf 9371720700947792756776) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1130533259983028262) (lf 125908377182341) (lf 125908377182341)) (lf 1657386792662138960) (lf 3506557)) (node (node (lf 1400875) (lf 9298122878036193493036) (lf 1400875) (lf 1400875)) (node (lf 130855844003982) (lf 1153012773199069192) (lf 130855844003982) (lf 130855844003982)) (lf 9372063017957968363734) (lf 810743594935025710))) (node (node (node (lf 1122313) (lf 1144030864524427348) (lf 1122313) (lf 1122313)) (node (lf 846776247694688404) (lf 1135007169977516086) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990887) (lf 108862657576996) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 12147925139) (lf 819754091852234768) (lf 12147925139) (lf 12147925139)) (node (lf 532541) (lf 139646433362016) (lf 532541) (lf 532541)) (node (lf 136904835899593) (lf 127556503011396) (lf 136904835899593) (lf 136904835899593)) (lf 3457353)) (node (node (lf 8412526037914533249156) (lf 9298059825442386935848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 138004279394360) (lf 44535120453701) (lf 44535120453701)) (lf 68727597867093) (lf 98960543219728)) (node (node (lf 11068532857727317475340) (lf 7896026214343152943150) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7718215763) (lf 17180983304) (lf 7718215763) (lf 7718215763)) (lf 136905775554793) (lf 819754099167117364)))) (node (node (node (node (lf 1204359) (lf 100066497658934) (lf 1204359) (lf 1204359)) (node (lf 11142112669538808283150) (lf 963865985285799982) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 96766553161742) (lf 1761367) (lf 1761367)) (lf 141304224719069)) (node (node (lf 3020038157) (lf 136350381572208) (lf 3020038157) (lf 3020038157)) (node (lf 135801968418967) (lf 109957605818432) (lf 135801968418967) (lf 135801968418967)) (node (lf 15638241477) (lf 108862791794726) (lf 15638241477) (lf 15638241477)) (lf 3195173)) (node (node (lf 14429905047) (lf 138546787123216) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 1130512367516958732) (lf 1564855) (lf 1564855)) (lf 7584194605) (lf 3162467)) (node (node (lf 8486322024707295297670) (lf 7379508371979579588652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035209) (lf 16846225512) (lf 128107132035209) (lf 128107132035209)) (lf 139104664461493) (lf 138551552344080))) (node (node (node (lf 9463472261) (lf 117658683621440) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 900818886352961588) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1007711) (lf 114359142055956) (lf 1007711) (lf 1007711)) (lf 140204310388927)) (node (node (lf 1215997189164187654) (lf 819747494782369808) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 66524816023605) (lf 136347495694400) (lf 66524816023605) (lf 66524816023605)) (node (lf 7986798663) (lf 13960085584) (lf 7986798663) (lf 7986798663)) (lf 3457327)) (node (node (lf 1237135) (lf 136347495825424) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 16845553686) (lf 1630403) (lf 1630403)) (lf 140203773485231) (lf 3277173)) (node (node (lf 128104447402149) (lf 94564442964012) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495254455284219916) (lf 1153002877594271752) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 136905775538359) (lf 1134999476013858856))) (node (node (node (lf 2617434119) (lf 109958679560259) (lf 2617434119) (lf 2617434119)) (node (lf 29140480991253) (lf 98963563479092) (lf 29140480991253) (lf 29140480991253)) (node (lf 193520556818512) (lf 1153012775078117412) (lf 193520556818512) (lf 193520556818512)) (lf 3260675)) (node (node (lf 10109185075051545919507) (lf 1144008871808172048) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1548459) (lf 963886876006727764) (lf 1548459) (lf 1548459)) (node (lf 66528037642341) (lf 13959299128) (lf 66528037642341) (lf 66528037642341)) (lf 3473729)) (node (node (lf 88255274414891845003001860) (lf 810740298346299432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276495052932) (lf 11812167736) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16577896691) (lf 3408255)) (node (node (lf 7181033515) (lf 1144008871808598060) (lf 7181033515) (lf 7181033515)) (node (lf 6510223433) (lf 1044931879700856840) (lf 6510223433) (lf 6510223433)) (lf 9372063017957162926262) (lf 900827139535339566))) (node (node (node (lf 9740205152083120300038) (lf 1135024764781297750) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 9002857884217955877012) (lf 9150485880549023481910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1925315) (lf 1153049058962374692) (lf 1925315) (lf 1925315)) (lf 3408145)) (node (node (lf 14295670933) (lf 98963563118608) (lf 14295670933) (lf 14295670933)) (node (lf 8389107765) (lf 1130480481410842632) (lf 8389107765) (lf 8389107765)) (node (lf 1117020816129425608) (lf 114362497499206) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539277)) (node (node (lf 30239321546759) (lf 92366493712424) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535120453641) (lf 1130512371275055172) (lf 44535120453641) (lf 44535120453641)) (lf 68727329300533) (lf 4496818192)) (node (node (lf 97318390292621) (lf 9297978763947629002798) (lf 97318390292621) (lf 97318390292621)) (node (lf 16309199059) (lf 792716007184711692) (lf 16309199059) (lf 16309199059)) (lf 136905708437736) (lf 963869287243235380))))) (node (node (node (node (node (lf 90119) (lf 1135006073083625524) (lf 90119) (lf 90119)) (node (lf 6936768500368374268044) (lf 95663954591790) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8929188018558074372242) (lf 96766418944012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1007731)) (node (node (lf 110512261111941) (lf 10939662432) (lf 110512261111941) (lf 110512261111941)) (node (lf 65424767508519) (lf 9371900852629469298742) (lf 65424767508519) (lf 65424767508519)) (node (lf 1876069) (lf 1044931881714122790) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 1252047979033059346) (lf 900819985864507408) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 16980091061) (lf 1130512367248523272) (lf 16980091061) (lf 16980091061)) (node (lf 7315742763) (lf 134154378182736) (lf 7315742763) (lf 7315742763)) (lf 3359067)) (node (node (lf 100617059377319) (lf 1144006672785473576) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 1130534361507938372) (lf 57729796874249) (lf 57729796874249)) (lf 136905641320661) (lf 117653516083216))) (node (node (node (lf 1335443) (lf 1116999922186387510) (lf 1335443) (lf 1335443)) (node (lf 131403519221931) (lf 1135002771931267118) (lf 131403519221931) (lf 131403519221931)) (node (lf 12618104419007622332438) (lf 17181032462) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9445872513900345000124)) (node (node (lf 94567463469188) (lf 139648916504688) (lf 94567463469188) (lf 94567463469188)) (node (lf 1107989974220161174) (lf 963886874261880896) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16443547845) (lf 1441848) (lf 16443547845) (lf 16443547845)) (lf 3260711)) (node (node (lf 14429905047) (lf 116554675683344) (lf 14429905047) (lf 14429905047)) (node (lf 1441187619047702584) (lf 1130537656284774412) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1135037413930598572) (lf 3211625)) (node (node (lf 31338833174537) (lf 9371756731943835041836) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044949476249731208) (lf 2097403) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 9150688575524852891828) (lf 783718705078321192))) (node (node (node (lf 11074117765) (lf 13087014976) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 1116991671687970868) (lf 1466419) (lf 1466419)) (node (lf 2056413) (lf 96767090032662) (lf 2056413) (lf 2056413)) (lf 1148555360443678910)) (node (node (lf 1171591) (lf 1144006672784883728) (lf 1171591) (lf 1171591)) (node (lf 516157) (lf 139646433361984) (lf 516157) (lf 516157)) (node (lf 15638257863) (lf 16376004724) (lf 15638257863) (lf 15638257863)) (lf 3424567)) (node (node (lf 303139) (lf 1144052852273938448) (lf 303139) (lf 303139)) (node (lf 46734143692805) (lf 140754334023716) (lf 46734143692805) (lf 46734143692805)) (lf 17114718383) (lf 3187075)) (node (node (lf 128104984289445) (lf 7822320301741961707564) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027382927) (lf 738665109437841416) (lf 14027382927) (lf 14027382927)) (lf 136905775440055) (lf 94568939257900))) (node (node (node (lf 11208302727) (lf 963886874261880899) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 1144013269855240244) (lf 64324987297813) (lf 64324987297813)) (node (lf 106994141370981130044981282) (lf 140749300858916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3449251)) (node (node (lf 945853788350218387) (lf 954858784151683088) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1466539) (lf 1117010363385905238) (lf 1466539) (lf 1466539)) (node (lf 108807751488355205487820872) (lf 140753058463800) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3342661)) (node (node (lf 99517145063557) (lf 954855485616947240) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 2056368) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16309182643) (lf 116559171977283)) (node (node (lf 11745452171) (lf 810743594733699118) (lf 11745452171) (lf 11745452171)) (node (lf 7583965201) (lf 1044909887320424456) (lf 7583965201) (lf 7583965201)) (lf 66528440295481) (lf 95663954616366)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066497396790) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 1144009971319963694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704470204565) (lf 140749300662284) (lf 134704470204565) (lf 134704470204565)) (lf 2056435)) (node (node (lf 11476787339) (lf 136347495694403) (lf 11476787339) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 100063075106870) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7047258149) (lf 1107982276497424422) (lf 7047258149) (lf 7047258149)) (lf 3375389)) (node (node (lf 12282159251) (lf 1116992771199516688) (lf 12282159251) (lf 12282159251)) (node (lf 4362592311) (lf 1130534357481406472) (lf 4362592311) (lf 4362592311)) (node (lf 16040943787) (lf 17181868148) (lf 16040943787) (lf 16040943787)) (lf 3375457)) (node (node (lf 127005875314855) (lf 7822203208151649861676) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 1130531063107223622) (lf 110514274869385) (lf 110514274869385)) (lf 139104933028069) (lf 13087014928))) (node (node (node (lf 872488965) (lf 1144014371850010678) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 1144009971320356910) (lf 96218744414351) (lf 96218744414351)) (node (lf 135254360342726) (lf 96766955814932) (lf 135254360342726) (lf 135254360342726)) (lf 14093884496544902529086)) (node (node (lf 94567463469188) (lf 1144050653250650179) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737953558581) (lf 1144030862041055296) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892455) (lf 134152230699064) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 1220745) (lf 117654187327504) (lf 1220745) (lf 1220745)) (node (lf 175926223028280) (lf 96766956363796) (lf 175926223028280) (lf 175926223028280)) (lf 138554371768492) (lf 3211631)) (node (node (lf 57728185999397) (lf 819749696624312364) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663115) (lf 140754334580840) (lf 1663115) (lf 1663115)) (lf 69827109511255) (lf 954855490918711336))) (node (node (node (lf 13221798021) (lf 138549404860480) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 900818889037381684) (lf 16308936883) (lf 16308936883)) (node (lf 137453719142602) (lf 140747555143702) (lf 137453719142602) (lf 137453719142602)) (lf 17249059068)) (node (node (lf 44531361898505) (lf 94562295316496) (lf 44531361898505) (lf 44531361898505)) (node (lf 516147) (lf 954873079682203720) (lf 516147) (lf 516147)) (node (lf 16040911015) (lf 1108013063494090856) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 1368227) (lf 774711501327269928) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 1130512369261789222) (lf 125908377215173) (lf 125908377215173)) (lf 62129722695761) (lf 3416479)) (node (node (lf 1044928033423917192) (lf 9150539918246993887276) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040648847) (lf 747672308692598792) (lf 16040648847) (lf 16040648847)) (lf 140204310323415) (lf 107213927219244))) (node (node (node (lf 11208417415) (lf 116555749425219) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573477) (lf 100062001102902) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876163) (lf 1107975676205924388) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 3556941829) (lf 1116988373152940048) (lf 3556941829) (lf 3556941829)) (node (lf 1548349) (lf 1144031961552912470) (lf 1548349) (lf 1548349)) (node (lf 136904835915977) (lf 108864805060676) (lf 136904835915977) (lf 136904835915977)) (lf 3293511)) (node (node (lf 6641602578041397330052) (lf 1144006672785080360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430036103) (lf 17181925552) (lf 14430036103) (lf 14430036103)) (lf 66528306159669) (lf 95668450738192)) (node (node (lf 1417261) (lf 9371756733043346669614) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 1153030365385375752) (lf 62128917192721) (lf 62128917192721)) (lf 1693419988264583224) (lf 1135002771931029550)))) (node (node (node (node (lf 1335429) (lf 954870335600754742) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 954858786031042606) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098995421161226388) (lf 134149814779916) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1711436586065756220)) (node (node (lf 3020005387) (lf 139648916504672) (lf 3020005387) (lf 3020005387)) (node (lf 93696104730989123407757334) (lf 1144014369366868022) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6778560549) (lf 1098969576328593446) (lf 6778560549) (lf 6778560549)) (lf 3490077)) (node (node (lf 1761431) (lf 6442975248) (lf 1761431) (lf 1761431)) (node (lf 8523341879) (lf 138000521592844) (lf 8523341879) (lf 8523341879)) (lf 7584194661) (lf 3490145)) (node (node (lf 8486322024707362447522) (lf 9297942734051098345516) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035269) (lf 140754334302278) (lf 128107132035269) (lf 128107132035269)) (lf 136905641205941) (lf 136347495456784))) (node (node (node (lf 2483200005) (lf 116553870237760) (lf 2483200005) (lf 2483200005)) (node (lf 8781442908838841073806) (lf 7379517383576880857140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108003719927611542) (lf 107762072190996) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358953199)) (node (node (lf 25839664226311) (lf 774711497837576208) (lf 25839664226311) (lf 25839664226311)) (node (lf 66524816023607) (lf 1135024762163740736) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274535) (lf 13154779204) (lf 7047274535) (lf 7047274535)) (lf 3522861)) (node (node (lf 19059408916) (lf 136347495694352) (lf 19059408916) (lf 19059408916)) (node (lf 614467) (lf 138000521674774) (lf 614467) (lf 614467)) (lf 69826572574767) (lf 3457393)) (node (node (lf 10920940896786378424328) (lf 900814488306450476) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7315431437) (lf 140754334695542) (lf 7315431437) (lf 7315431437)) (lf 69826975031351) (lf 92366493253667))) (node (node (node (lf 2617319431) (lf 139646432993344) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 954862084565925940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8523620447) (lf 792724804888477732) (lf 8523620447) (lf 8523620447)) (lf 3195139)) (node (node (lf 1225023080250851336) (lf 94565516541968) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11585104751533025017898) (lf 1135017065582559304) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9076870068535266164902) (lf 140753864360052) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425)) (node (node (lf 29140078370853) (lf 6715398561528040243240) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276696404162) (lf 1130534359494672422) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1657386792527921232) (lf 3539325)) (node (node (lf 3154485291) (lf 94565516967980) (lf 3154485291) (lf 3154485291)) (node (lf 130855843971214) (lf 96766150508552) (lf 130855843971214) (lf 130855843971214)) (lf 9372063017957968363702) (lf 819750800632234030))) (node (node (node (lf 40134926016521) (lf 1144030862041055299) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098981675319574692) (lf 1144014369366474806) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1892547) (lf 1153030367264423972) (lf 1892547) (lf 1892547)) (lf 3162383)) (node (node (lf 14295408787) (lf 98960341893136) (lf 14295408787) (lf 14295408787)) (node (lf 8389140541) (lf 1135043453861691488) (lf 8389140541) (lf 8389140541)) (node (lf 136904835899561) (lf 135253084520516) (lf 136904835899561) (lf 136904835899561)) (lf 3391821)) (node (node (lf 8412526040113556504708) (lf 954855486422417448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 138004547862584) (lf 57729259987013) (lf 57729259987013)) (lf 68727597867061) (lf 100066497314832)) (node (node (lf 11068532865973856059404) (lf 819750796135940142) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7718232147) (lf 1153049057083326472) (lf 7718232147) (lf 7718232147)) (lf 141303956300009) (lf 98966985769012)))) (node (node (node (node (lf 1597575) (lf 107214598307894) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852390) (lf 9298122879135705120814) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426780905495) (lf 936845489046421518) (lf 65426780905495) (lf 65426780905495)) (lf 141304224653533)) (node (node (lf 139277) (lf 136347495825475) (lf 139277) (lf 139277)) (node (lf 135802505322663) (lf 109958679560256) (lf 135802505322663) (lf 135802505322663)) (node (lf 15638241445) (lf 114360350015526) (lf 15638241445) (lf 15638241445)) (lf 3260709)) (node (node (lf 12282159251) (lf 139646432968720) (lf 12282159251) (lf 12282159251)) (node (lf 17114325175) (lf 1130517865075179532) (lf 17114325175) (lf 17114325175)) (lf 8389500973) (lf 3195235)) (node (node (lf 1384489) (lf 7822230229749414133804) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 16846258284) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104664330421) (lf 139648916504592))) (node (node (node (lf 10000343173) (lf 117653516083264) (lf 10000343173) (lf 10000343173)) (node (lf 97318524526761) (lf 954862082686713908) (lf 97318524526761) (lf 97318524526761)) (node (lf 680011) (lf 134150351650836) (lf 680011) (lf 680011)) (lf 1153061709118619886)) (node (node (lf 11745222795) (lf 92363272028176) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119913) (lf 138546787385408) (lf 66524279119913) (lf 66524279119913)) (node (lf 7986798631) (lf 140751448440912) (lf 7986798631) (lf 7986798631)) (lf 3391797)) (node (node (lf 1564823) (lf 138546787516432) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 1130531059885998102) (lf 1663171) (lf 1663171)) (lf 16040943791) (lf 3252619)) (node (node (lf 97318121824393) (lf 94565516705836) (lf 97318121824393) (lf 97318121824393)) (node (lf 1495254455284170764) (lf 6124994647185017716744) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 140204444672231) (lf 1144006675268616232))) (node (node (node (lf 4764917767) (lf 1135017070347386952) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412501) (lf 1116991671688233012) (lf 64324987412501) (lf 64324987412501)) (node (lf 23623114846) (lf 96768029556772) (lf 23623114846) (lf 23623114846)) (lf 3293443)) (node (node (lf 12013707411) (lf 810743593928343568) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 1117009263874277460) (lf 2056381) (lf 2056381)) (node (lf 66528037642313) (lf 15570108472) (lf 66528037642313) (lf 66528037642313)) (lf 3506497)) (node (node (lf 88255274414894044026257412) (lf 810740299420041256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 16845766712) (lf 1630279) (lf 1630279)) (lf 16443662547) (lf 3441023)) (node (node (lf 90068884478223274941366282) (lf 1144008871808729132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965257) (lf 1071953477465128968) (lf 7583965257) (lf 7583965257)) (lf 9372058511608756486326) (lf 954858789453594670))) (node (node (node (lf 9740205152083120300036) (lf 1135024762163740739) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1098981675319459988) (lf 9298059833138968330294) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1925283) (lf 1153051257985663012) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 954862087049461892) (lf 1116991671687872528) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499757) (lf 1130485978969063432) (lf 499757) (lf 499757)) (node (lf 1117020816129425576) (lf 127556637229126) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391829)) (node (node (lf 30239724199943) (lf 1116985074618466344) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 1130517868833275972) (lf 57729259986953) (lf 57729259986953)) (lf 68727329169461) (lf 13086752784)) (node (node (lf 97318390243469) (lf 9371765740242601426990) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 792723703766220812) (lf 14295916691) (lf 14295916691)) (lf 140754200477928) (lf 963869282075697204))))))
set_option maxRecDepth 524288 in
private def p23894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xde0d780368cb30cec32c4d838676360a6c2c33b1b0915a6307856883db05440f6463f8c1a18fa321c60d0c85191630686448333053c0cc4197829e065a0bbc14d02ed05d60a6817482e305340b84173829a05ca0cac14f03290d6619d83588a23184428846278c16189a312c60b0c49188e305862286e30cf41b8425782a6095a203c341080d05be0a6816e8c57182c3154e038606185a1adc33b06b50d5e19d83569afb01bc6be407189a201c26c5c06d1b1502b630680ac9ae301cc6b846a186761a82700c10d005536d632885910c9d061625b81491b6a0612108c067029e06fc11481988417082c16e82109bff152c2734df1894637c26fec2431a7a091269fc31b1a7d378e0d48de29bbf06a46ef4dfb8352179c03f8db59b6a13b26bec14f054235f2375c6570dd51bfe3a786fe891f352419340e5891e113c072840681c30384227434d86660d326f9c1490309378e0a484b71be50676037814f054206726d9c4b506c53656061802a9b1f12d46f146779b6619da398c5471b1d01c619e8071085a0dc2367c4571b291a8e0d382870d4601fa345c75b0d9e0b5a338c68b0e6219c2113c22705d901f624c807c9bf30c1c13a4df7850a1caa6b5c14f1ad5106e2e482a8882f105c221841a8e8f172421a4503889210ba1cdc39b0a051a263a386889beb011407f4df3850a06126f8c33b00920d6a29cc2130a7137be26484fe80ff052403f4ded893a13fa6f4c3ff089d362e1148d8a9bbb37a43774dbd80aa01ea374c68b0e623772101cdbb04061ba225cc4b906c51d2602280a8853f16e4242429b85360a7c176471f8e921c7c233419b829e066a281c49d0a0502be01080ae897f052402b807f897e36f203ec50b0a51000603e800100fd37ae0f482ec8e57052426081848d571cac3554ddf850a17a413286a31ba919be6ef807a84071d1c337807a83fb080c0fe82ec9bd31c343544de7891213b26f2c4ed1bc70d8c6f0c6c90e49377e33a86d50de20d8a1b0c33506c1377619a86ed06c1376e1fd843282131574253848480070154084800300f5376601a807a8e571b5439584e89baf12f420f83648ce7372c02c872900f60aae386867285530aa417082aa806f051c01b4dd5829237526dbc149034e060c6db807a9bab12dc02e81849ba71a9c13fc7310d1509ee13f82db04f535ae0398d6a9ba3045c2194d73864635ca6e7cdcf14920c044cd4dcf85ee0bc417989a49b9b111c18f86428a5f0534023816e8a5714bc235852a8ea7180c0508da90a3e07dc3a986b38e721aca35bc6e30d6d372e25a84ec9b9312ac0bb4dc786360a8a6e2c46908d615222eec4a31abd02ae04680aa8bb31834305864c88eb176423a85dc9b87053c0cec4d303391b1e3a186c69b83082410881e30151364604680a887fb0ff42b44cc19b2233026dfc15103c600aa6dec287030936ee2608363866a0d8a39ec33500c20d9234fc69f0e621cf26dcc14f099e12126dbc7650cdd36d63b287249b671d1c337475188161d44380c7430e0134b63018d2c8ac712143078563089d36c626184fe8e9b0c4419446658e9a1994388845e8e830bd419546678cce1d02364c7470dd1056e0a3815a8c2b180c30a448f8c1e157c227403784c2123c01b815c8d470b0c35187470d9136be2cf86268163045c0a140ad864a1912009c0ad002602c26d6c3e501a936866d0845e8d970c443654dab8b36162c2424da98602147c30c4da785ee369622a8da388c236861968d9f8e2e1c6436f4d9d8c1611442c8862a9b3714646964d99875a184429d864505c61442314c60b0c4e18a42ae84a10909196602683588caf003c32c86569b2f18342dc86429b2b11843198d939a4e1c3a6c8cca70bce33226c7c3230c8d36362e986509b17053c26481c10331362612582a48d970bdc196469d8d3a1b2a323c60d0c8d1b3639886cc86bb0cec1ae4d8786760534027802a9b0b12741ab4d8389460d5a350c4ab009e0d6a34ec7490d39198e33186a09b03058c0154d7f8c1a067426784d30c8d35f6269819a9af7053c0ce4d7983c208fc11c4d7781ee03ec0154d759aca11826b9c60d0a8e19126b8c14f09aa06726b7c649157d35b630586288dcb1d243724d6b89aa066a6b4c70f0e0b1d6c3824d678d221c42358c74f0d61359669487109ac713ec1d34d618d821d0c34946418c1a1902500c313063228026afc50b0a4d1cce39985529abb078411a4d5b88d2175a6acc6970ea9355e04985131a9d355626585d68eb31554399c7590eb61cca39bcd410a361d4c2a986698cd21cda6a0c2ff1a81354e693874a9a9b0bec6a64d5182a2054c1764d4f83c2083230bc6030c2d353630185770c2d352e1878d349a931b64348c74f0d211a0669d83288cd719ac3404d4782c20c1410346bf8e9e1afa6a2c33f0682113a6a1c3f3084934ae69585569a83146c30c4d3f849634f60f0830505d934ee69486d89a73083469bc161048534d612482929a671a6c3b2c7470d451c763b286e1865219b633686e08cab195438e84669a631d8435ec7390d791ae63ad86b89a5f059c0e74d2d8aa61864695c7351a531d3c3a64d278eb61d62692c32d1a471d643ad86d69a430c4468fc2f51a3b0cb404e8d1b8dbe04e434bc66b0d2d346604e81391a2f0354198c6910e9e19f2197c331058e0cba68ac2f5026d) (q (ReplayFast.packedGroup 6 0x3240a14f0f88ae117a786c4850c1e093c69e4e979d2e3c2e3298d7284630c7412581151df63b9c15382310b86194c0564f0988aa117a783cb21089d3c160938da89e07092c1828d3f1a6e09d2145cd270c5e0a2c3454f01856a0cba732c3250c8e04547328ee69dff117c6c9cd930c613bf619286429df7045418e82a29df3164c3124ef785ce0b6c0b082089deb0bdc6a5463f8a8216fc31f4ef387ce0352778c3031ddf04e434c87570c313bb60368dc29dd714ec2424ee9813e04e214fc5bf053d3b9e1928142852f011c1028176852b0a5c1678294815f01140578df481bf037c7174ed787263b5a6f1c04d1bc537fe2448dfe869b00ec24b834c9dcb0a140c24ee38b22189a0adc03b092e056a6bacd750c313b760238edc9dc3013c73f4edf8ba60ab276ec4a5040a05ca1cdc4c507353b6e1cf808a9cff080473f4ed9814a232a76bc03d01153b5624481ab09d53b4e18186189c3701cc70d4ed18b8210ba767c11d0b920a9a766c11d02613ad60258eb49d97142c6dc4ec986760cf41d14ec7834e01ea296c4730a593b1619e83d882bf1144183815e9d87029409c4ec181fa04c275fc341067a10c275ec5c9024e10ca75dc32b1d731b1c36d4eb7824204940154eb584e63a6a759c1e704713ac62c6859d09093abe22b8bd11b26117a756c45508ae2ae25e8c31717a13aae7508ea99ace117a753cea11d4b359c2304ea388c60354341c6830e3507e6224843283eb07e416581f49d430bfc04e81389d3f0c943284e9d85e639ca74dc4a902ed3a662a3823684771704321423784760b8c11b4111822210ca74bc5c10e613a1e0c382a894fb174c7434a5194fa294415b8a3694fb0af41578a7c9d2b1cd42aa45eb89b217aa194c3291d27348c3184e918d720872747c4d3032d3a3620180e69d1701b40ca4e899ad60f5a743c11d054d3a162708cd09d07096c34542698d8209a2740c3af01211cce1f187329cff12940b94e3f81d238fa73ec59304ed39ee03781949cf305ec10e4e778a6e18ba73ac07107ad2f4622b8bd09ce7075c0fb4189831200aa738c5930c4d39be29886328da316cc14941918322371a32fc65f0da1393e22c8e4e9cdb15ac7014e6b862618c2734c2fd0afe185a71ac7330aa610ec71a87349ccf058412682749ccb1cec1544e6382c209d2730c5370c65397e12582789cbb34ec30b46818d02185a72dc3291cb334ec30c46d58daa0ee272bc4e10be1395626781969ca70ffc0734e518d321c0a3a2c66d0e89393e2d786309c9b0c0c725c5130c3139260b08e451c8f186c1044e4582c209da721c3fb086139061b684849c7f15ac13c4e3d82f60a4271dc5370e6538e61f3872c9c6f1be422d47338e6618ca71ac6d30779352e2ba861699ef0d1467b4c458b6e18c25e8c5b10c612f065e083ba827703c409d4bc18dee1a5236ac6d50ea905c62548170977f31145e0806100be2efa5e0cc4517a201745e04c4580aa015c02c8c44872b0e546a5469d82ba098c34e41838982060a702c06d1c0938ce2fc84fe89271024249473b80da1cea718c04702e538be2b082569c5b066469f819a9c57012c254827302e938a602483589c4f12ac027835c9c4b1b641954001813e0002708c1bd1c2112561e5844e82bb098c24a815c9c470de41b14e2181fa09e270fc24b054d1a7634e82c29c3b084c39b4e1b89aa066270cc05d050a37ca70bc37700be377270ac3051a9d384e08880e68dcf0fec22746638dce198c0ae4e118992127c707c19b033205d469f81729c1b12ac0ba4e0b895605ca704c1ff02e5381e03483950115381611884cf1af51cee118873a9bf70c741534405880a1594073468588be1a143884df7849609d26f2c4d3033102ee12983fc817307a424240078176001c05c4de3881e0d726eec4b5091a37926ebc31f05d936ee02e8de29b6f1c943648dba9b5f122c2f484ec8927124c1a64da9863a050a68cc2851a31070e0e180670115366e12880e68e9f1d3c62f473f837e019c39f4d7f8e4a139a6a5c0690e713506081827f001d34666dd872b9bba1caa630c6010aba17fa3adc44907a51d4e1d7802a8e9f31843a1c1a918ad1cfe115873b899e06621b8c4d506e11ce6263837081cb3514072473780ae36da339c37f0ce51cb63018d9a8e47180c39b472185fe346238cc4b71bf51a8e02b86a28e2f0c043a9470d829e35fa084c33b02111c2e19a8dd68e1301846fb47078c0636a20afc60b1b5d051e0a3815e82bb051c0ae46fb855e352a1b2c33506c9060e0a481828c5f181431746358c0a18d2318c6050c611b8e3018d4086cf0cd41b346198c061862319c6050c651a6637186988d071b8c34146f98e321c5a36ac7190df5198636a86608ceb1b5433a465f8e1a197a377c70d0ddd1a36386868c8def1ce437c46f58e721bd2356c7390d5919fe39c867e8de71d0c37946c18e861b022adc74f0ab51a163a786848cbb1d3c32e46d38e9e1bda284c75b0a111abe3ad86ae81bb1d6c06e46c38eb61b0a0efc73f03bd156e39d855a8a131cb428444678e46119a368c72108cd110638584408d5f1c1c22046858e12110216bc6d305ad197636882d683bf1abc0ef40dd8d0a0372007c65d001d196e32d800e8cbf197c00746618cc2003a25cc05b09711cae030872a9b9305346e443fd8c1e0ff26ddc0611b75) (ReplayFast.packedGroup 6 0x264428d852b19a9272e659852b19aa146c4ec82c11dea253c4e58089022a3b0231dc24b05ee0c146a882ed03ca18ec1218f031e8e1d5c33686cb0fd23bec07a80f9031a36fa31dc4cb05ee32cc31d8f470eae19b436587e9144a1214160849b1d8a256a31dc3050c0e09dc13c816d025e12146d88ec88aa3288c36586d90d22154431d4fa18ca63bf2794c32d0db215461828e3e88d7222c7a48f1508d602b47b686390be617dc2a84f1d818200aa386c19d0e1a365e0368ee68aa33db42e182f71efa0cb436c8d290b7e3d1c17b8f7d065a1b6434885510c773a844eb45518aa2090c0448161039e09ec386806d1f25154678e81971f7111ae4458f491e2a11ac31b855109ea165c2fe45519e2a3d24445846b0c7618dc29882f71b2e09047e08f7d065a1b743348f291f42136427d85511caa146c4c889af1f6a253a702ce050e1a3f0e03781429e530bdc7be832d0db234a47b48f2902f23ee427d85fc9f8314c412582a7054a05e4267806f033213ec7b485fd05ee3ca43ab866d0d963efe79b89909ed3275c511831103ae1b2c790821e9b2f18ec31b853105ee18341828d971ed23df419686d90dba1a443348fa109b213ec2a882430a263ef67b18fbb85ce38fa7b1cf6304193e8617b8f7d065a1b646948f9b9cda17f27b4c30504960a9c15284cf00de06640b0860709f609d42c48f6902563b227b4c4cf029e121472ec1e505d9365e18282f714461b2c36c8d291b2e3ca42fe84fb048639547dc4d97849638fa3e7c1d505d911ae3e7846f08e211ac7d047cf9cba357c12083251dfa365c2658f6919aa146c29d87ce9ed314ec4434e5d860a397427d824309f618341928efd1aa2170c2fa8cb30a763e6c7b44fb994462a3c4be8fb582f60ad46404e5d8c0216242ff863d1cb934e669c827a9cbb132c182860d1aa20bdc2b5853b090a1fa472e86ca91173c544458f0a9f672bcc79b89d891173ecc78a8f490e6235cc2f98fa70646222c0648f111f6a09140b48fb7825209ea7d6c2e705ba09da762c1690112074a445cfa71f5a222c0648ec5053e07a41d6852b0a213b1619f8ec49f6b08e417382dd025209e22b4c24f0ad13ece2a38f149f6309dc13c804b02e53ebe187832c8f9f1f343e7848491173cdc3e64887910e222c2424fad8e2e275a7d3c5471f4d3eae30c8fa99eb61d5a7d3c3231f4b3db40f080c91f473c446bc8d7d04793e862cb8f689f3f0eb42884f9d849a00aa7cdc81f056a1ed27ccc11302853e5e1828d3d1aa2093c2424f959b223e4e09481429f2302cc0694f8f8602147c30c87550d2e3b0a7c6c56b04f93d9e2e88f669f1719ac36f4f8988920f427c3c1e7047902e66a880b905d93e161878f169efb0c447be4f8380da066a7c0cd49065d3dfe04f8c049efb0c3c4fb4f7b849e0bb27bcc46d08d2176a7bbcf2d04f912e639286c909713dd60bd8c909ee7019c0ca41b78cfe1ab406c81b7012605541074f718a62191a7b7c2d5043d3db619286469ed7150c2424f678b9a12127a4cf1514c23d243298a4314ba35cc4f486cb0db234a417b8f469e93298452182f714ba3d9c4f48f490d953d9e5218f6714b93da630085fb09ea0a7a7b3c2f71e8e1d5c336832d061e28e47b2c5c30e613d8e0498e0a9ec33d3436544ad869e12b27afc30f1ebb3d341954f159e2a298a38bc2f70e0e1c5c3ab82d11eb719b41964f59863a0bb27abc311061e28a47aacd3f15293c5657d8f1515822be417b8f4d1ea938260238e089eab0cbc36582c1056e28a44c18a951ea7061c7a8c24b1df53d3e1978f4d8db23d2e3488ee89a5714641f38d2b1e8d3d2636c8d291e8f146430c4f4581fa105a7a1c7550d2e3ba27a0c30f1a393cfe36c8f3d8d223a8279dcea10d321d5c3834f3984963cd608a82a69e6714c410f4f1595f62b043278af51e2a3ccc79a89dd1e6f1b8c6ac8ea09e6b2b0428982f70c0217ec24c84fb13063cd454a8e591e013cd61828899112e092c7938e3f0c221b6469f86cb14513cce17b8899112e165c2c48f290eaa1d5c34b866d0d960cb4514830d061e2a541258f2f0c2234fc798cea113b93cbe2428f2703260a92796c2e7041d3c567978af51582180427d84f513063c5479882db05b20b7c1828f2c9e2b2b041868311061e3c545144f3185ee0cb436c8e3f04962a5415a8ce48ae315c438f4f2f95820bdc2cb8f290eae19b4365832d14520c341878f15952a04541258af51132225c78a82a71e4e184469f8f2d9bfa277428d8cd49e5703a409b4f298ad6185a793c5bd0b8e1212792c0a103ed3c8e12382789e431ae436b4dfb849637ea78fc6b303ed3c76044816103a53b561b484349c770c6471d4ec786ea363a367c6050d9d398625b8ed49cb70bdc72d4e4580ae3b1a6eec3771bb9388e18c8e609bff11546a14a7d896237fa3a1c0591c45182618f8a7c8223100c0884607860a3912284c6090a11156e303855a83bf06bc3a1414b8296077a78dc23f1e353be617f8ec2988b0c5c6224ed7860e3be2705c30302711c2e0348ed6830701840c144938072124a14bc05f0e1509c6252829681bf09c406f4de3894e378a1b8c04f1c1501ce03983709b93013c6e44f1b8646150c0c58d5c9e330f8c2304f17865635247614e3f86061a4469481371c7e380a78ac1871b8d311622c8c449e270bcc1934f118642))) (q (ReplayFast.packedGroup 6 0x35ca7d1cdcd03da06dc57d83231f46092c6cb4fa3836e2a4c7cbc30f1fe13d5e1918fdf1f2e165c7f58fdd1ead3e5e1918fa31e4b150c29e8f969b9b07b40db8ff504963c942c9830704f203a46e68a2905ea3e261888ff29b9b19242e18dcd0c4d3c9657d831f1b2f170c79a49d78b2e05a413d497f9f1210c2287c3ad0a761442117c369074107b60db900512fe092c0f6831b1e4a0c1c69f822f13ba2bd417a809d1d421a5417686b303aa14740fb422f84960c1c18d81151df60bb41178ee683db25fc0db90051ffa365c80089d704960c1c18f8115015a0bb4773850f03d9365e0db900512fe3ff46cb8a291f6b0bd47fd4d9793ae0bd418f83070496045477d80ad1dfa35441768ee702f2134c298850f03aa1cec0b0860704ea3ac407487e9026e0c447da821e93af365c328831f04960c1c08a8efb05da3b9c0bc81d501660bd44eb8fe7065a0c444c883e70e413f9e36b86d90d721a447f383110439275e5118d2113ad365e328831f060e092c08a8efb1aa20bb415384d303ca365c303861d1a8a3ac27fec97f049606dc8028afb144e0c7c17a83111ffe0cb418286d705da1ae40ea8ffc8c5335143144f259e162bea4bfc97f1e49404618782f51e7e0c9a792cfe91e4a40427abcd951f253c9617a8ee905ea1a5434886b30db20cb4168830f135e3c6e28e8f249c93059c13d4e058646150c11a84d31ed925fe7fa897f1c0a35cc54a82b715f138160db90051fea25fc6b982f51eae3d724bfc6530ca207841828e051fd225fc78d8d471c923bdc0a9824f0a42186c29184851fba00940544e0585ea08fc4bf8f4e8e1b1c347028f6ca027027c68b5011951e0adc579500f9efa3d72806cf4d0e99402e1218cb2a01305841928fdd0c0e09ec12690079e3a3e4a802c60d0c162bea801c1871df540065148d2113b93ffe57d8a2713b60c440eb832d0dae1ae47fec1151df63b9c0bc80b304393fee188863a9ff30bd478b4ff781f209d27facf7d1fe30bd431d4fe9865e1b647f2c6910b9b0bd477441b7836e3b042e64fd79e6e2bd27a0c4fb0c0106de0db82f71fae3d047e24fd785ee26bc187863a9f8b3cdc5474f3181fa09347f24eef825a3b9a725c1531f3925f67a3897c9a73045c78841b7836e0c4c7e541b78b9a34e457a861304b211ac56a83ed03c20c1417b8ec1152a0c3c19686d91c2a08fc4c184e300ee0bdc78082b50db21b740db8d291c9538fe0498eee9c2b34a43488e0b0c32024c2898e149a733e9c2e649cb9a521a441828e3f026e382c701861905ce03a4049856b1a7117362e689cb05ee3cc41898fc49e6328a436586d90d223cc24e5c5cd05ee272c7dfca291e530c4c31d49cb9e52272a72ec6111cb93ee6182816d0b2e09da794c3111e510a2e145821e9f173e2c06b4e01822638027b4c063011517362e68fe89ec73da47908fbe8b9b3d8c18f824b060a18343098efb022a17346a882ed02f2133c773853103c6365c05980c702c209d479080f501f21fa40154d398a2634e27b1c3251f7202cc0a181291efa0c1417b832d0db21a446948e6d1ec60b9c13c4fb9864a3ee470285311efa184c12c862d08d60bdc7f88a2314220fb419686dd0cfe19a406b855500ea01dc26c8fd712b53fc67dc85311efa0bdc7f880e91fe73b1409b4ff19efa0bdc19686d70db21ae43488d29044607547b14fb9864a184c7b680ad0e1a194c2fb85f31fe23df417b832d0db234a47b683250e1a090c7a38fb89ec70c1417b8e6d04f605841218e4b1ec53fc60b081cf1fdf04bc13d4f218622089479086ca9fdb0c14176827502d636fa7f5c16d0b2e09ea7f4cfe90e2e26427f4c2f71ec11736182831f049618347b681151aa2170c2e885cd1dce365c0b0860704ea03d407c80fd1e3a11bc2d14fe79d4226427f2c10d1ca53c760638f1c9fc73df41964fc98d861ae40bd82b51f913d266cc829e9e2b0b5410b829083bf11ac7a48f1503be3f864de8f3715753f7e1268d3c9fb7181c7ecc2750ad603a47bfc30319173f4409b4231857232ca0efc3051086211c306832503be092c1188efb022a0bb477382a703ca031c2e185d11ece066432984f90c0e191408483cf07920e7a0efc843108e077c2a38fa283bf29bc19281df1c0a14ec2a08c8b1dfa194c7ed8a0712d2090c7bac17b1909322e42188470c6e32240448161039e13e4242824f0aba181a644ca0712d2090c7ba41df94de0c940568f6d1916194c38685f71fb22aec5038969048605ec6408c8703be152c6448edd1efd3e8e192860d1a7a09340f080ad1eda194c2f98fdd1f4636560628d949fbb05ac07c827a9fb713ec7ec4c8b94de0c940568f6d0ca617dc3868c8b1fb302247ebc161039d322e5038969048605ec6454fd5983a3a2c6404d979df604546cb81989fa73ba47e8cd591c053f3e74e8fcd8d661a527e5c2f70c753e860598ee692ff3f2c7d0897e9f970b0415a8a909f9338f416a821c9f8f1a4409b41ed818207b27e2c32d0db21a447508fc49e53092c17b8f289d230c4436581d71d221b5a7e2c2f71ec226427e0c5a304f13ed635c868e9f430adc4b04ec59a920cb2760c1151e21222e36c832e8aa309ec1b8841688d73d2478a888b08d6194c056855113970bdc31ecf7d0c773d3419645519f4218f4329860d049617342a8863b0482272c3ab866d0d96) (q (ReplayFast.packedGroup 6 0x61c1908187064a061c1709037060a04fc0b08fda827f090c0db89690cb6386c5608187063a04fc53781971d1e3dcc2648435156216dc6588be30366333a589c303026d196e0db8ac1140e061c186903715760c74537865b207a2af232dc65b02c206dc81b818715820c141708275140e2aec09781cf09b214dc74a465b848606dc0c3831d14de2fe43278c888ad310042dd85890ad108a67cf84848297052c32d418d86063ba20c3d037031a308c1148187191638120c3c1b71846210c423818d1626092c0c981871a7e3cbc71689690bb205b4820903e962706dc5608a6f062e08a40c681e1206e3e3411c853116262af42d8862f1c2a1d72589c229031a07840db8f8d1fda08e2114cc23031a08a4115823f16263b9c6be8f6c962706dc0c6823f12d2308c1148843108e40dc182864f18fe092c0c98d3f1cba183c0a18485025a41045894c7f847e35ac3278abb12d208a41158843108e3c4403783d9033611341d783ad08d213247ef85190a4a00ac6748d1302d606bc63f4f578a8e08f2611c18d18463d5c7e18f51031a35cc0db8a6f031a08fc4b48ac120922af415c85b116f633b46fe84cb049e175a824c1b7031a3fb642188471e1b3c4429f854502523fac7864fc3831a0784064823c9f070c0c7a54f57836e0634329864f1086211c3068f569c5b34fc3078611090938160f0860d1c0a34fc7168f8300de3b9a7c6c0c903193cd61e784349c2b0c0c70a4e3f84960a8a611c1e11fd92f961818f8c97770f9c1de46158eae1852141cc2317c9077e6938c44831b06340ef8d471776063c182824b1cba181c0b081b71086211c141811503a638fc1534bbb831a077c6a3816105062eea6a3cd471cdb4124125819909a63cd26a3c1951d163f0a0efc1b703be3d445374c1f825a072a0efc18d03be2fe60b081cb0507058481b8305025e351c13a41df836e25a4503817b031a077c0c68c9083bf40dc0db896902f6320418182b9157a0c5430182591cda349c0ef8c4305060a243458c8f03aa2fe20efc12d022e2f345588077188a077c54e4bf9836e25a46408843108e0c142fb85f3190e3f740d9873517992eee0e984c9209235ea068cbbb17f2034460f504b888a0f62820c305208141260368fc2819b2eec5dc80cd17b138fe2ae849b0909322e0b083050606351c30382750ad603a46454d4786060b9c77b8d470a2638fa736c303060a1a3c3a581371c1639b430c80e9012609e428982e70419411e26286469f3b0c1413d827902d63e72822c17b05723202821c36907a140868108bd4a08305b424d8276a07f2dec5d781af168d2c4e5bd8baf03662c4a81dc4d300da0662804cd7d0e763b9a695c3031a55190627f8db1098a19027b8c4c50bad3bae26f85548c7f18fc77586449eab0c64727497d86063ba46ac897c9e933d2477e4dbf83ca3e7a0c6c18d04851d4e78e814307aa044c3a94bb399322f540d68c5c8e6b04b409781431e3a0934073844b05d9063639a81c1036e2aec503884702c20c147818ac10c9e14dc7aa824b031a063c13a8e5d01ea15245d98dbe9eab06dc560864f206e29bc7aa8f710bfe2af27b8ca07063240f455d4f038c1a1c34781824b031a03d46df4f55833a3bb40a147359ea206dc55d8a0702c240dc81d8abd0e6a14dc7aa8075039e136474ac4fb1d293d5639a862d0c9e06dc55d8a070a6e40ec55e8a6f062a058481b8f55039217fc4e585ab0eba18ba7aac1cf17d22f5426c84fb050e2a7431783ed0eb11cd60db8ac120762af455d8161206e09647aa81df153a272c1f6867d0e6a402403a81cf09b217dc7b88554a013210c423816101ae02cc7739009025a17e40e74f55836e2b0455d8161206e0964056853103be2a7418189cb07da34b433e87350a26155426c81cf00ea04bc06c80931ea940ee0db8a0714de0c5455d9037207640f673b875d13970c0c4e5503b8bc2194c0db8843108e2b0477e80ad207a40ec0b08075039e13640db8ac10bc2194c0568531157640dc12c81df1d2b2a7418189cb07da3a5281ec4cb02c20c1417381e51f5a09d42ae8485093604bc0e7503b8bc2194c0db8ac1015a3bf4265860d060a0bb412785db036e2aec81b82590162077c0598a9d0606272c1f6867d01ad3fb606482329b7f0c141768fed01f236fa81cc067033537366e68be8a06f06dc55f503598162f6c0658c20a067183c242503180ce370a792c3231e4940be2e18efca05b1164711502b82023b9a814c3211a79408e72a9022a04f0ed430c4d7f8caa35fa812c75b0861408e6b88e8b07ad40865e581a517ed3cbe1258fb91a7e183c7974f8d826e380c0748f8c8e1b0c94386501f815a3e4c29880b30445185e17b8616a03b174c323501785ea405a80dc115063a406678e8142a02f0c4c7f950159f8e1b62805c1291e21308e60780cb184540166a4874c9cef16c473b50019e2a18ba7ffc2f51eb93ff617a81389fcf19448054f2f849634fc18d86111e5d3e4603a8f908aa316642a84fe58b323e8e07e827a9eab0c1479682749e5301d40984dcd9ee632620dbc1b703db0bd479441b783da37347d181b71fce277417983070b2602747f286d91eaa2a54125827904ee3cac0aa86950d6607cc168832c9eab3f9c4ee8fe50db20bcc7d741b783da37347d18fe7036e40147cb8f549feb01f43004fe78c92) (ReplayFast.packedGroup 6 0x307615882b51485196e0bd82b104923074640865b04321a2a6f5c2bb196535866b0826a9a2716542424615860618547054bdf8046005c05445838b6216dc5734581813a26f2232c58308ca16025ddcc070e032f7c60e42318a7a3daa0dbc3d906d20fc2091c2f303ed00e66f583070c16344c01c8321036e35444de8847013a048c1188bbb1b821c04173824d1b2a3e64799802a9a3b311479e875c977706dc55d8039137a02746898deb0c16167c30e8ea10d2a1bdc7888d3901ca0ea428e8bba846306dc68981231ea600e453789bd013a211c1908deb060e182c6a88ea10d2a1acc1188dc10c4a1c04289824d03ea36540aa8fb7028508c601c81b7137a37ac0af8aa91d421a3c3828d130b262af47888d391ae604045588d1d1581048e01c81b7137a02744238d13064237ac183860b1aa209147e98039048a06dc55d8969137a027468983211bd629bc1188f2f0ca22af427082b91952301c09f81230b3a13fa797c039048a26f404e8d13064237ac183860b0b263cbc380423194de09144b48fb104622af27d8c321060e164c7978fb09fa7092c7e98c091d621c027edc30700323ac47ebc279009609da7e9c24b032638fc152813d099608da5fecc05050a2ff27e8c01318fd3f160b38ff69f870c1c2cf84510c550816102823c9f0f11dc2658f8700552f560d48bd4844f183411380ac9f633ec413b849f0c013e961f380a101b13e766b98a949f2b0c3c1934deb807237aa7c6c36920493dee7eb89dc9d133a2411b447b88f611cc2ed4f718c9e32ca7acc4a10a4d3d4638e86329e77079c74041899b2a08cc74081889e0712942934deb836e26f479d8abe8c6b16dc31a4c098c2237aa2a2c53f0a8a1212091cf031811047e091811f00553cce0098e809e5f0b9c795c0c91e2201be0cd806f04653c9626485fc9e1b183c7bd4f03808a011c13d4eb3929e1d844c0419b833608e2604c0ab014e006c0f38eb3033708cc267819a81a30c943238ee7085a0f5a066c0cd01a2032c0678c089def0bcc1964e9582f20a8a73bc1791e6539061ea83d7075a3902736c31d1d9d395632f8a6e9c63392471882749c9309d425482789c6b092c7ac47cf813e0cc2380c7cf0e0138b617f809d03ae38567508fcd03ed38162528d5e85170c6435c828a9b8303e47244d5d824e38fa32fc313065906060c0817f0cbd351e18a8d270d8640043454d3f8b860a9a69ec3031e860c0c7a3470185fe09dc13c81550e023caa689cd13013a0bfc0db8a0715763a8434a86b30a3a39ca68ec5b107e611642124d13807206dc4de4ced85ea33a61898d1c999f174c70f4ccd862a0c6454a4be389a6175a5e9c6970ec518261258608979f1a3c7744bc393b60c0c7e947619fa23a8239ac17903951c067e681f28dd73f144d741af835e321a30ac6990c2913ce04e89da884f2f3c5e181af17a506462258447082504fe2619046807306440b0813f036e211c42180390c0e3f7413d824f01d203f455d83e7013e061c55486950dee109c28985230a420efc1ae8485068a2a7404484f306d60e8a213c0390322058413d860705c23eb47ee83051f2a083a1b1c1e1047e082201cc1b7027e210c423819102c20c1455d809f0072144c290861b0c423ac43148ac10662281c11f818b0642357426181cc86630f9c18c85371c6900e60db809f03222aec1f38331157a210c4238161060a00e413a80e901f203d409481871b821a3c34a823f1a4e19fc50380d501663b9c5608c89203629ba01cc09f07ce06dc09f859f155215ac421884703220584182824705c20b9c1258ef714de08fc50380391dd20b2c1b18ac11e061af421381cf01061cd235ec53b17c5109e7b684c51f3e3ac21b1c315191214dc3b0867f0d7a19a406c821f0aaa01d40bc84d9039d00e618a884510821a3c34a86931a4e1b0c382867f0e02322406c80d51582014c05980b51dce02c40808ab10b660fcc213829908161034260837906c600e407686ea866306dc0c88161027e164c3038fdd04f60b841268843108e401a137c33101b108166b583d88323064409f860b040a09bc1258efb1a7a39b2137c191036e08144b4826f036e04fc3058fdf03c2210c4238305199a3f746ca8f931f3209ec7ce820103fe0244222862a999b04fc3058d3d049e2aec53788470b26167455e82b909c233347928fa4999b2af45378ac10ca216c46768f7119cd09be1218190840b0c841214191840a04fc3058d3f04dd046608c819084df06dc4218847040a04fc3058ccd1fbe07846678abd04de3f746ca82330162381455884750ca22b042d78cd884df06dc5378969027e08146668ccf157a0ae40f0813f0c160c1469e826f0412186c6594ccf9086211c3058fdf03c2164c7ee8d951e1a08e2666c3210409322e173826f041118a63058efd015a132c3144205840a06dc4b48a071a8e3d447ba8a6e840b0c741024bdf81962f5a102c205027e06dc74f8abb12d229bc503817b0c922b0429b865b1909081609f8bdf05c206dc4b48a0714de2aec0bd8c8b040a164c55e84e1057232a46f78c80840b0c1413b8205195b027c6054c8b92d23b5c55e832505723f9a644c3151ced31fe04f8c129847133c2a44bf98c8a190c29d8f6697c715047584bdf860a167429186248cb7065c72a8f7309922f7c65681b31999061e04f8134827f)))) (q (q (ReplayFast.packedGroup 6 0x2cc39a8ea081a7075c1888c071e261b5c36c86b90d622eec0f98ee702aa0454096870d039501165b6824109e6034c503825d013a301c68f80451ef9097615e82af144a27dc12dc649205d034e0eb809d05fe2db412084f304ba192412d8311062a25a455d8a6f0d8a045477380b30e6a04cc074826103e61ad43358f2901a51cd60eb809d05fe1a3c34a86b90cfe1acc06a80d303e607dc2a6807502aa1cd411046c5980e011608a8ee7015600f4022813084b7075c04e82ff064a1b1475086950d221acc36c81f3065a09844b48b2f1f26075c347825b0d722eec58a46c583ae0bfc1928b5d180e253c35d86c50db20cb44b48abd17763b9c0588101022a2ac467485b314dd2eee05980ab043a011c01e873484bb0bfc12e831115763ba40eb809d05fe2eea12ec09d05fe09747504ce9864e34d4537425d83ae0c9434786950d721acc80f81f3165e098412e8b5d0d152db601c8b6d148634844f44b6d96da194417c8ce91f7e281a674c2f903ae3a84732868f0d22349c36c832d15762b0429b8605205a0a2c3458ab114de091c7364b6d85f22db45038ce914512db612081d71cca3a8404e8b6c965f30bc597825a96db2db4659825b85f2096a732c31106322b02666ce731f9a3b0a63fcaf31dd22eee34a851d1e3d169e22885a693b733344fb83171451253e17f86910d621974099825d03e51bae27d81d089e71bac4ed8abf00722984279894f177631fc57b82bd1c1b3cfc1974c7f85fe00e45308c7f15260abc7c24c7f85fe170c63f832d0622289c08a8e8698ff0bfc36c86dd0d2219fc09980e9022a04c47c88ee697772afc6768afa935f075c188821d0cba05e41238efa8ec326bc15789bc8c2b0c0c30a46eb929e383437587611f660af46a68d3b065e3f82375ce0d17761bac1818f4f1fc11bae7f082af0dd52eee18e81151776170c77386471d0e0aa40598fe10a6205e47b14bbb860638347bd8fe10cbe1b643488d29026e380c1328f1104823dc212dc68f0d2a1a2c359825a93030a940bc821e84b70b5412d81f28e03026c075870092fb170c732494f803626044a78ea10d221b6434a86b30d1e0274301803912ba0bec4b48ec112b60c440eb83271d0607ca0bac4a502e914be12983fd8b0e0ff2112c157181e14bc6334175808205d2110c22505a208820cbc5c9023a106c70d84348037065c00d82ef12c225a418780391f6e2572380c5730afa06020fed02b0525065e00d81970072307418587011e5e00e418582df05b60b640fe8c7e8fcf3aec37d47018036065c16e82d91e5516562ca85870461157e18b828f052204042d585b7156237446ed85fb0bfe157c24d85a8832f006c1778039183a065c5138a93157e0c547ae4197803600e418582ef12fa090c0f78039183a3ec438086030072307412481970e1a32040a4817d02f61f9c5038f7d064e1b5c36c868b0d2234a409b8e0b0c3203ac07780950a0e052a0cbc039183a1c043268f4302f632045dd8e8f032e1d2c2648f9a9e87403c503470180721c0451c4f3d826e31c46e6c2671c0525f61218f3c8037006c4be8980803700e460e801b14c22a4c55f82fb1ebd09a617d80f1026d006e01c8c1d003628e453782fd1e9d006e00d82691b9a0914797cfa70c9d373600d8f6b007230741818f5f1fc11d864de87611579355e36c8f94984b0c0c3488d2918491d862bb8760986b1d2c6a64c259c16355c30c401b8072307400d8a2715262afc18a8ffe97770c545ae8fd50166196a00dc2430c0600e460e801b147227dc53782fd1efa0cac69086d70db226bc3488d29026e382c701861904be024c289868b03aa083200dc70105fa00e460e8c2502f63f5464080b31ee606545dd801b002202a2612ca071efa0cac7c186d88e0300e460e8a4313d23df417b832b02f61b647ea8c810d2202cc7b987011c151d067a18d4c84d300e461a895d12c225a4157830f04d21d0479f894e84d300e461a895d12c226046e68969055e09a4797822718493cbe01c8f2e9b9b30d401c895d12c2260417e895b062a3edc4b44c358072307461a8a93157e0bd47af4c35807230747e88039183a37341348f6b044e30946758c131471089e1908227015a3bf411685651dce043412b4c25807233ac7e98c1381923c44612812d02522fa461a80cb04ce304c0ff8c709fa7290c53182f7061e0c9c36b8d271a72311452c4f6b83c23ace1908f2a9c1b00e44d08f3714b937361348039183a37345308a2715262afc124831505ea0c9c36b86c31c7a16ac77e8afb0b6217ec57b4dcd807230746e68a391c1a29ba6e6c039183a3acc0bd8039183a373464c4c2d84ce30b26e6cc1d032e06542648469002205d46388dcd0362339a759c03913d2281c706c2fd201d2f0e0278e0c8c2b1a44694813704ca380a134c56b1ed63acc7b5856b04d226bc549809d0c2a146c547426980723dac0b8856b1fa60ac41348bc313b509a62b582689787055c63842699fa60bf415882491786055c1348ea09fa700e45308a5d1342027428d861484d309a43494f6b8ad600e47b58fd312ba25a44c0896105fa0abc18786809fa700e460e832103c22dec1768e2f01c63c427dbc2af1eb93dae1218f6a9f63403c5374f9985ee1a027b5c0391e5e3cf601c8f33983a32ca797c95d12d225841578cb2983b307451c82bb14dd) (q (ReplayFast.packedGroup 6 0x403204dc53105f61d0417d8a25111e223455e83110d963c8436b86d90d721a441ae82231c1604dc62781db013603ac02e8d40851f1484314420b8a26082a138ca611a7a297212ac4851ece1504323410782f214c41104029820e00a4560803914c609c47608a951ce60abc12a42718072133c53142558072298c17d848e805300a40838969062600e44ae82fb1d823edc4b0415984aa290c0ac8a3884ab09540ac8e8684ab2af41598a6e83130c4c7a840df9c162982014c045020e00a418482ef05b6400c32780c9047e0c846bc85311e22040405880df007206245308e3914b90626124825481bf00e451c8a6f1ac22a4a014c107064201140f081890c160bb412380df047e00e432885610a463b0401480c91af208cc76585651e2204040588cd904aa160c51c4189820e0c84022823f03120d8c0648d790a163c4409681d3093214920c4c039008a041c11f80df0c9a0c842d38ec10d8207840b286c51af208cc0c581bd03120c842a28565016209c42c18cd884e3330454841898642302481982ec81bf041c1908045047e078401c853f0c160bb46a880df1a9e081c290852302c63b0401480c91af208cc0c48db881bf00e419081e10c160bb47608029048e354411f80c90466062c06f85210a4609c424285850ace15947888101025a02c409481d30bf613ec30f8df10832095451c8a5514b229342db8cf684ab181417d84cf0d1e1a4469386d91caa0c5c1478c45055e2ac206fc23f03c20c84119860b05da0d8c0b181bd0376037c054802104ae15942fe40df9c5e037c0718130831309540c446c58192041a29fc1071d8214fa360c803108e225440f82fb062630941578e248a7f041c1908045047e00e432785a70a7e200c4238895103e3094157888a8b4f2dbc6a8453f8c9e041c1908045047e07840648d79046608fc788853f025a169c1b181d309ee14922d3c165037a31842a242558c1e09541764029890200a412b413397a604ca2b0c3630c4a35b40b285610b4d19e634884ce8c6b0bd419644cf85f63ba20aac4590c69042e04f8ef2820f041c4ad84cf12d1041e01c81550d82276c33c8039020e042c51c82f502b23d7a085c9db165d02f612480bc820f00e45038a4314de2af417d8249056602f45e740098216002408346c182aa00e436089e91452289450382fb1e9a1d8233cca63158219e436246c19cca00e43608ff114851b0673282fb0c763c4a349c60b08a20fec2afc4950861133e7328ff086bb0af430a8af682ab00e457a89db02aa27a44fb826d140d055657a89db0072055454a8a63158209b617a8fb682ab3ed40aa42158d2209a20aacaf513b6011401c8a4314de0bec0aa864f06122aec29b809f1dd21f3c1f3868f0d2a144c69386f71b3a3114711862f15522ac421d85ab022e0eec21a834506d22a720e0c2691ab239a20aac03914860bec2af83091dd21a4c36086950dee19fc3028a6f0492276c347868b1a8e2aa4078809f157614dc1f380d501b202cc10a80750382055427d8d85153a0fc41a28cb482ab0c240aa81d103a614841388c23181907061848d47155229bc124826d038213ec6c28a9d07e20d1464d426d8612055428982010a420ef40e78c23075235c41ec41559a8e35b431284450ad6163c1368155039e35c41e983d907e2133c6bd83a300220d722afc03914de276c55d85370abe31143178ab10b56045c6e885ff0bf6376c20084f70b51157e55f80391486092417d8845108218143ae875f0d2234a432e86150d8e382c09b8e0303b60774380855e95eb3c5c57a8ac105ea0c747714f179e2e07b45034f179f6a3c4e18e803914862aec17d8ee3813e3ba41f386950cfe03540598ec5822a050a279c0b309e53b0e04f80d48dc318543704d6185f632cc6b0865e9d7705340a781cc9d070f240a14d618c2a1b626a3c4511dc5260616a8247130131fe0788d60807b00f405449d988d2152232bc251054d13ce0bc8220817b18142d88d46808b02f401c89a109e6011432b89bd1ae619244ec89dd857a2c541974657817a195c022476186261cd615e832a8caf27744de803913423b043b083130e69056615782b714bd02f632b82ff02b213cc01c80bd1d06192463f8a3914be0c3c15b8f1698ff027417f8f4d065a0cbc16882bd18fd3a1e15e8a909d07195c05e8d1f1ce70c3c1898a949c5b00e452182b304921a3c34a86c30cfe0354368c0b31dce02c408086d1156102f632b80bd008934d60e485fc9a3704547d04159808a195c05e8159061e07de17f8ec51d85056617f85cd0d221b6432f8f9c817b027417f82130072290c4208845157629bc1248ec30a3a0f9c34786950e4219fc35986f71f4a07d40fb83bd00a6056405e467995820af457c46579d82011221fc0ad045a076608a8ee681bb15742eb40bd83b210fc05e8f110cf2040432b80eb01b90a3e361868b051e07540bc823299d30bec04f8ee907ce345a5ddc31f20392db62638484932314747164045808a26444de831100722684597c2fb0c752c5617d8f4c929f0c4468d832c8e6b00e44d086c585f63d7235ac5910c0119ae2c8862281a70c447fc404596da09042798039008a257452e803913d220044018a43013a0bfc19280d30cd628e438682b714be192477e85b90d6a02cc773812d0c7e13dc0e846b58e6a1732335c1151dce) (ReplayFast.packedGroup 6 0x129a1e8c44d07a12f6618189c297a70e146794a95860a05ac7ee8a9504e92f3e0a88208979b0bdc32f49db8806276a5e4c3111ded19c63388104978f0bcc32f44a79d16379470f43578d420d5c32c84a704f52dbe6528bd9034e320a597c5b10b6e2ad258ac09f123d2bde189865c95eb0bd46d04049809e012254ac30519152a461838eb10c55297e22b8efe911f05344474a5582ce014251cc24b063e0a8a4edc24d1c2514b6234852c934335f411b49839dd2238a4c0c6ff0815256e0748d14929f3be44e0488f829e072a446c6911df1210667e8d0306fe2fc23f3c0f900a100f601e87498e9204c23e7c31103ed01a6034804101151d86142869c8ebf01047b447418c1a092c6eb44278e821d843af81a50362109a3b0c741036606a4213475f978e06ac62c47418e821d7c0d081ad084d1d7e64a81a317cd1d066358c5b034e2f2238ec13d02611c0607c80f51e3901261828049009a3dda37dc2e705ba09f2368c6d11902321c0d98bcc8da31b445ee81a917ad1b460d581a719511b1e08b84308d8b2ff4603406b80d601b471f46c185e60bdc3e8466b9a760cba10dc21b1989197617b8fa90c2d196e64282851891190618a8e3c8c7b1c6c336832e8c7711241ec462d84f215747248fc08c533e2c197442188aa108200ec48108ee176a008c01d002203fa2c3c5871a25188e189871d1c9d18662288d990c4635b46d582d90a8219122d2c4510cd514d6052851d1999082e18186911a52382c30c8093041510fe2bd8534836f09240db429d8932357a113c4a90b4907d61f883d6821730744b0895d055e25a2071c3c9197d008614e80e280370c3c0104015802a067c00d810b1dfa02b4192822720123244659819f034206a463381f519a1089e0858015003600e48178c1d194d07d624f8640803700540cf81f50216090c21f8015033e00e400d8309044d1896291858f0c4913f60e681cb011213f2071c0e304ad16060b380830395095e2b2825682770bec09d456382f60ae47b78e3c8883114420843a98ac630d2137c71d188905562cc8e20821700e40aa8a630216260c56082bb05e23ba434886d9064e39947398ec1145105560aa803903da290a0aac1f504de078419084410c160c2417681551d8200e46598f11182604347178cea82ab0ea400a82bb057e055455e44418216006c760826f802a042c01c82431e6609bc78943a9957609be1898b2e844b027c1378ee882ab07d41f383091a8e2aa408582fb1dd2027c34786950d32349c33f80d5016608940f08605064202c4558845907e611041d48ec1040a29bc298831702a908961f3809f05f63ba434a867f01aa02cc34789690c0a281c1218e651e26196c53741f5821600e40fa8245044a25744d082f3007202744a789e91d823cca112c1f5021609146f5801483eb042c112803914ba268428e809d1d421a5435981f50cfe25747e881ad1f4908960858039002a09144de85810449161612485348217067c085426b85e209aa2c1c1010df5158e17e80bc88d716ec200842e87ab13442b141b783ae0be432e4045836e0f52014c3a307e1005601480151f4e0112147c249061e3e5475c829084bb0c242c2862683b70c24176410b805235cc00ac01512d2256c01c858312b9026e6e68136802b011400a830905de00e404d89e914863d8453040df8c2a19f204dc029002a026c02283090ca6042c17780df1efa2c54196410b85b20b6c6cb409b802a0b6401486450a62011418482ef0c5a00e404d89e91486298452e831108d60cb452686d90dba0fb469486690aaa380c26c84df0ad6180452f409b802a011418482ef013618f406fc1db157d026e02280150612026a010c2af0fcd005600a82f5005200e408582f504ba3ed45138d3d1445005601c8a4305f63ba404f8a0701be00a402283251e2629bc18a801503b635bc55d8abd07ce38b200ac03914863c4c19282fb1dd21a5433f868f013e00541478451155203c401080b31f2630ca010cef31575005677e80ad140e29bc18a8a4304920c943068abf0c061a2c0ea82ed0aca095c010801501520834103850b0b4f1294292453585f631fc13444db8a6a136c2aa40df8072037c2d3461f8b6617ba2d3ca4305ea042e7fd89e881bf00a406f810b05f609762c1825d1e9d160e17d8ffa8acf14842918f66851f0c943068d51051e35b22b0c2d5048e3a5410e410b85f63ba406f8f130052281c55d8a6f04920c5419280390d1e1b0c2b0864902b22af436886950cfe042c55d45618d2a19a418a8847064a18346a880ad0a62027c1f385531c5a144c55e86250b1e3d2229fc5c11bb510662e1864684e305e479040df807209c406f82fb0832289c55f8a93062a18ea20cc0df05f63ba417d86910db210647f18a0688331b2c0edcd3d1575037e0148325008a18b401c81db14c227a45218a5d0c060c0c188846b065a293436b86d90dba0fb435c86911a5219a406f86190126144c20c86530b863db429889810d16075410781b909e704541544419815a40bc2988eeb14bd076e01482fb0136194c2e18f6d0a62076c5138abf06220cb436b86b9022a3b9c1aec4f30551076e014809b0ca6170c7b6853105f6045477382a9016605e4774868f0d321ae43ab82210c321464511409b85f60a0401480ad205e045477380b30136289c55f8af7057a))) (q (ReplayFast.packedGroup 6 0x2c3c5d5837f00060b1453f81ad15010d9e30684c706ce2a02263c53706ce29ea21bc9f306cf2e741bf8b08846b0ba417282a30ec2067c225814d03a2127c4bd881b095e13c426184c7086e2e945df82e505d20a8c5af8b6305d60b9411a860d06ce2cd45ab8289083e2674546853715110d9e03f86a90dde0d9c59b499d93f627d42d789fe9037053417482e505461d840e8849f12f61844307873d090a0cf417482e50546261c4ce84fb16e62d4419e844b086e2cf430682851062206c41385af17492676225833d086e0ba417282a30c1a204c42d88630b6e2de45ac82851685261e5848b8d06f22e024bdc6110c1e183426285df1d7e12124bacb7b0bce2eda4b2c3c516fd257e2f38b7292a30e3c1ad494d87622da23b0c1c516cd1cf6308860f029a0cec25584848e1712d425b8b4e8d3f2e3c5c1837916151a761f185191ae9147e28e851f127d1a6e24683771b9517d625b84ec86cf017c20f836689ef130c28044c1862635ea24cc311065a0b2c11144658a6e1b3a1efc3010a3635d21e0c6df0df2117a1cac2b71f2907c602681c3808604c20c1c37307e105765d981a703422f2a0adc7ab0f5a0abc3d4413383423242057c1ff06e101ce260873c807f17dc66584c509ee070c0ad83950b9240e427a8071007e02bc099849f0bea178412182451c0e01cc01683df19ba31e46838c530ec2327a0adc15b0bee34020adc5f719ca17dc2fa8d0f0bee127c27b803f0386131424e8cf902b61a6c3b285e1199631ec01d824304261a740c1828103e1056e2fb85f5093e127401f8cf902b631ec01d8cb302ba331a0adc5f7093e127427b803f19f209140f7815b18f5070e24e85f719f217dc5fa85f709ea02bc672803f09ee127c2fa803506f2178463d8d0f0d3a0a044c3403f8bee12644a8803e828f35cc121403f8bee13d424f81470782339463d81a108ca00fc0e18ca088cb12742fa85f719f2343c2048c40828f17dc2fa894d0bc2127424f8487028d01ce0f084f70932127c38583c500e6083a0a3cc7b19f2343c672803b04c6119434f8146929b13dc0f782450266126428e8cc2815f04cc27b8499093e13d42fb895f129a2a8c4b28ed70b4a189451e8a9b136e03c40ab80a50a3a30ac0578c02929b257c09984f7093213d42fb897b12ea1894527894c92f717dc2fa84f5093e1264099895f09ee29944ce8ed719ca25d415a897b0b5617242e18a36933b294c312899d149f14746864a379dae09ec5698adb01d2116417a8e6b1f8e1d724bdca7f1dae28da4afc5f7093225461028132868f03a418982f71fe506b618984591d262f32099c4f7093a126424f84f50bea17dc2d58951035a257c13d80e914ae04cc4b98a9f056a29ec2e485c315a22b5c56c41338bee127467c813314ae257c2fb85f5093e13dc2628347049609dc16f8c331bfa332a1a3cc7b078206840f8d039194104ce099834714ae17d424f85f709ea13dc0f88bf506f225ec4b189879a0201c46b58c55050a32824bdc5e10502343c34e8c7a83e317d424f8fef12bd04ce2fb85f509ea127c24c849d09ee25440d6895f14ae25ec17b827b01d216ac7f28979056a2a142e485c304962b745728fb908b227344c38d0d1cd607c4099497b9fca2aaa4afc5f70bea13d424f8499093a13dc4a881ad12f629144af8a4f14ae105c07485ab056a28ec2e485c314b6299c56bc4591cd61d74567c6911625295e2fb8ce4949f25ec2fb84f5093a295c527497b8bee13d427b897b12e6299454f49c988ae31fc735497b8bee17d424f849d139225ec20b812f078125ee4bd85f7130e098c6724987893e31ea4bdc4f712d612742fb84f5093e12644a881ad0b562b3c15789630b92170c4bd898708b2380c6a98e6a959f17dc2fa8cea939317dc2fa84f5093e126424e84f712a206b44e48aab12f2299615d8ce4939315fc67d49519dae16943128951148a26fc54f896b15560d140ab8c7292a325444b98a4f159e272415d80f102ae029461480af18012546532895f12f2254407880a5068a30dc0578c1494cb339415d8a5799f20d1452b41ad8bee17d427a849d09ee2b1456b8985093e339415d8a6504f63f94571812f130a0d145f581ad18e533ee1a28cfa9b270f941ee89229b0b115c63543c199ca31ec0d68bf4840b1464686407385ba0b6427b84f507820f1c102823d0b9201ca6bdc2f71e1e297c388871b1a5219b430b85e5065535e61258e209ac30bdc28d8e591ded321e2c98c869abf154c33487149ab30af45f3462385e20af43114d4f85e21cd26a0c2fb026d30d681d8c349a770c6452f4bd985ea2f62312c3090c49030e0618f3a9a270c5c4f8448f85ea123a67bc31306220c3c4ff438197d60e045f9421b8436321266cc2ff0271334608e87468aa303f42a84ccd85b20a9a5ecc2ff17b11f9e0b587e6891f123c09c49db81ea276a662c6911c16024c1828fbb0419330626a84848453054c173824f045132d66be842e897312e453e404980920d62652c4571b45326e22b8bfc992b1124222841499170bd46d14c87860e18aa63fce370ec531ae6c9846098c30bd47f94c5b88ae39aa5fec2f517f9313e18e8ec4986b35f46d48e8e98670b8416c8276984b35c47828072983b0ed46614c1385fe303622b8bfd8626368a5f3c63d08c52f3e0a68bce97bb0c4c36744a780da) (q (ReplayFast.packedGroup 6 0x1cec02d406180c21c62172c1a916ce08ac5a8412b82562cf211acb530b560b941748b75054a069c143896280b701946d9805b165508ae308860d0456308a0b9c36506fe257c5c0848d097a16ac0b9833500ca2e7c2a5850514fa1c9411a8ba30bfa156444d8654846b2e7c5c0823508d2000430782df0c160ba471581910b520edc5908e3103fe2d9a1bfc173173908d625e85ab02e60d7c19a806508962e745c0842f091a08d425284a9173e2e8c2a585050ab2178c27387270e3e17f444d4235891a0194308860f0c1a0534242823506cf2e7c1b2c17716cd08d62a585050ed222ac43d85af0b6a35fa0b9cb6702ee05cc5cf849f058608d40008db117422e04282849f000213fc26284af1bde0cd42488ba3174a2d442ac81490e3e1a945b982c5834e12fa161c0010c1e182c71581910b4505ce0bb83f1093e0004308860f029a13bc242801902e607fc226844708962e7c5c082ab876e3c1a11acb09093e0d7c000844d073a13dc3af83d880cb0dcc11a80650d42261a14bc6110c161492032c29705ca018c0328142852f00040208373011508d611a83730d422e02139cb8502ee2d8211ac227070a0dcc584800100d1089e5ce8185829a127c0c24001800206e45b342038c22183c19e8cc080e7183c30684d30ba9000e1bb84928003000c5ce800109e201ca0e8ca5114d228f41598aa080e717645d34001829a127c0c281c703a22dcc00087610c22183c39e848500e62df401a8987033e183c3068227040617dc5cb4227969e2e4c25f86a905563912039c2e50c1a0ba42258b8106f2089c1528b6b00e613ec43188130b6e10bc42d407385d20b94152819f0c1a2d441438831104e16bc0394227844e17dc5d342278c1e1834101c5d5023a175a039c72b00e5074600187611616071c58141858c22183c19e8b6c800710dc001876109b207440cf8227030a01646ee837f096a09cc1bf80591b1d061611380030ec213640e88b730002067c0a68203169a2df402b84b7030a12fc3b28725052e0e1c5bf83c5170e0d9c11a4297896e09ce6f3823582ee2e120c2cb7d0c1e18345c5807f085a134403884870bbe0dcc14081848407067c1138385091a080c15587290bea2d42101c19f04062d42113c00316e6183c30585e10bd22e8c25485a3044e09cc0c8420380ae0b0a03fc611089a111c5c58b7d067a0f52001cb73000610dc03f82030bd22e8a101c76109b20744001843700fe067c10182350912122c0bb8bb0846b00bc339407f80fe103c71342038ec213640e882030e7a182c244848b164e2ec40ff852c8407067c001843716a20dfc6db85f480ff2d441bf8059033e080c0188b3080071cf425784ab06761d8426c81d116e6067c308844d05ca111c30682e9029a000c5808b0702920f5426682a516222c3c2f3828706ca05dc54b8823161a122428283670e4e1c7c2da836d1511000e001876109b207440bb8b9e8007067c5b9876109b207440018b8d0e7a12ac0a6833b088e184422683d5091212bc5d28b510bce1aac25f400382ee0d0c263854b173d00065b982350002071c5ce4001846a000c03f8b5102ee14c42f384b3086e16ac0cf8057097e1aa43b282ab0e4a0d9c351825900020b0c5c2400182ee071c0cf873d09ae37240ff8b25005e000403c838701962e6c1e38b2c80ff000c11a8437033e0a5c0bb82c5091201fc5aa42c58bce12cc27487250eca0b141c384bf0d4e2d5a162cb5100ae1c6214bc5e7096605dc03f8b55166a2d5c244854f00aa1a9c27687250e521b24155829705860b12353c38506fe0b1634f8b4e82ef184430582c480ff015c03f87650e4a1aa415585e709661a8c12c86a70e3201ec0008de7090e00b40bb820103fe2c92353c05700fe1aa415582c306fe131a34fc4cd0e7a2592263cb8d17022e84266873c886f1d8458443658c22182c2a58b0d058b080478141ad878a2c3a001c235038e0ba417282a30ec2067c0018b0916a206b42688ba485870e146ec41ad80ae0cf4308860f0c1a053439e8485090e12a40d68b9d058a0b0c2ef42c596862ed42f48ee48587015c307860d089610cc2eb85e11dca2cf20d6cb9d070a2e02001c235038e0ba417282a30ec2067c0d6873d130e2efc307860d058a000c5858b0116222c1414285d7091a17840c24003858a000c16142c58c1e183459f8b4316762ce438585df0bae10742f083651bc21a6a001c28500061c246dd8b8e8007183c30686a70d5209fc155800300f6107401a85df17150b0e307860d16a62d3c5ac8b4d0bae123401a85e10ce506b65a884af0ec22efc11a81c7033e06b42658bad16222d0c5c9837f1b761aa43b282ab0e4a000403d8daf165200c45da81ff1d6a2cca0d6c4af0ec22efc11a81c705d20b94151819f0c1a135c0d6828515fe2cfc59d837f058611d46c782c48587112c21841ad889610c40cf84af1be61d9439286a70d9a11a40e387610c22182c30684750bc22e340d68213047e149c161843716162c3c58683678912152c27442c3895e1d840cf82c31616379c58642c388d212bc39b8367058506b63068475033e12bc6f987650e4a1aa415586a70d9a09fc0e38761035a0b1221bc761033e0dfc161869f04b237221b3c259005a05da162caff167e0dfc6d78b450be62d020d6c1ad06e634620d6c60d08ea1784305843706ce) (ReplayFast.packedGroup 6 0xc9411d42e5983e0a8a161c0011c1d0aae18e8f38854318346a24297867a0d0436341ad84d23944206407f835a224442382f500fe40541ca832f065a207c16082bd06221ed44018f530fd106b60d68899108e0c4c17a807f1fe506b605588950c9206b2139c593046b0c1c13c422b84960c7c69f42278ca2005203fc07f0156225203fc0e9044e21b4078807e844f0cec1a08451082506760b0827a83070c4c52f40a98e2234a4734406987ca1182012c5991e890066423806910a6114441c8019067600943bf80a907ca027c2318c19182a1c4430e8691182e10240c3405980b232ea01bc0ab10a5007e0ce833b003e00dc0c18227039208aa116c2871a11022e2f980ac806f067400f833d006e32740df8cba806f0cf40458c75003e067466d8cbb039233fc096812f18a230e46dd8d33006d022e19e801f033a071465d401f8032007c1b9808b033908ae65e8375196d089e1138cf306ee340a113c37b06ea33d2101c591040506761b983f10339080e19d8341088106b600a878e833b0cf419d819d17d62fb41ba8bf0833b0cf419d819d067a0cec679837919f906761c1837d19dd05ce0c8818c815701a4055412b867a0d047684069825601a438886911a52382c1db8ed280d301a42308455067a0d04363887b1a7a1e22095c069015604ac3c9818d013e05ca0c8c09f1781061619e833b02ef13ec04483a282e71a5434886f70e22118421d83ba82570c0c34e8f470a3210ec36a407980f2117a073c313065502be04484fe80d301a4055c47d08ee11bc240878f1a7a221a03fc78f0072200a03cc45510f60fbc3c4406987c60f943c9406586061a446948063a04e382a030c51301263bc202dc55d033a0a842ed85df0be635ca02cccc9083e312202bc0cb00f1013e2cf8d78806b142c4ec85248003000401a8b98808f00e446040038b8a10ba000c001008e38ac598800316e61cf425780650d420e641cb838d16122e745c680310366016433740478006389c000800317860b7c1748e20806b00040018035173e3b845b34035808e00d4581800100060dc428982eb05be00d410683db00ae000c0008bc3009e0cec22682e9089605341e98063011a361c3808e0101cd015e001838f0d4100d61ed80030e7a00d40c282aa806b00040018bc31c4e182c30680350b32193c30040358006016c39e860b0c1a192c02b80350996018457983e5127901864ba8bae80b7000c00080af0d42011c1c783b515f9011e03a83db00061cf4350805b0a9a01841d284cd008d01862618ba080b7000c1ed80010d42016c39e84ab067605340308185098600d2030c0750c22113422383a504060f5411a8bac80b701d41ed80030e7a136402d836b0749016e350800280af153c5d740478a9e15345d5403587b60f42001c03504e6000c1d98001089a111c2258190806b2e041d88003806a000c0238b8f06ce000424f800316fa2d8c70483b71639011e11380358006016c01a8b7d0d3e2e1a01ac05b173200d40348047035900d602d800300c22e4401a83670912000c03286110c1a2d8c1158b4f0e16015c5b887191726132c70e854880c3016c5cc83c51741016e5b38b9900d2016c25883670a962c2405583670912000c032814d16e606cc27587250eca01845c484a9040601fc1628b4c80c32e8c254806081572e641b380690a9612c402d8b09015614140008b730912182c0d989850ad6112c22384110f760b92055c4b10a961414244806500021c9c39784eb1cc206cc5a585391c3501a61b3800316fa2d8c1db82c31639016e0018b8d008f00041c980688007000c023805b163e2d941af844d0155016e0018b81008e016c1db8b9a80b705dc5b240479702000c1af8611089a18340958047093e130c14b854907a608b44a64047970200041d883b3008e2ea476e8b22808f016c0958b810766011a02dc12b17020ec402d800306be0004226817706922ea45aa81a916ed011e001835f089a0f4c000873b162e2d24023805b00060d7c00081ab1606018c76d40ab808e07fc05583d282570d7c00183d080b704ac308860b00b6169c5c2405b800604ac5bf8065000205cc5c1854f12e605cc02d43498e760f4a155c4c307a105ce00080030256127c5bf83b5163638245b0412b82560ec40b9412b80061844305812b0b4e2e6a095c12b095218443058525173d06465cf8edd1e0d04ae09580e90322000c1af806500020ecc1a4840912e20e7c1b282aa82570004223844b166238ac208812a869300045d88edd164d04ae095817380062e62095cb3107620ecc0b9812a8557127c00082ab164905ce0258001093e05cc76e82ab9c122da20b9c001164a39fc58b412b87660ec40008e2b00ca016c4b88349069604bc0958b19164e2c8c57e85e900b23b1c34d412b800238ac76e8b7717522ec458685e90ce5016e001835f073d000e032800100b605cc1bf8b8116e62e942f48003036606a45848b5116ce134c0bb873f04222e7c5d084b91655000e5b985e9174a12d46d787270e4a1b943b286c900060aac5988b0902562d446be8e1716790b963db857112f104ae6dd812a858707fc00942ab896a1d0a030c001089a111c225817700c105ce02d8ba5174612a416185f3174d01865cf8e090555016e5c0837f02e62e84246806500022dcc4af82e50d361c94364806116a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2443e85e906560abc20d8828812b009c00b80ff012a05143fa830f05ea052c19583c1076a115440587fd0a0b0c9412fc5c1022e02c40becf351ed9052e0a287f5061e0bd40a782b50f520cb436f86f91e120edc3fe880b022e170432d8d3502610256013801701fe02520a2c14f02a63bea04ac1c1029e025430a82af0e22205420d8f0910c902560e0814b0f5e0bd40a7815302fa02547ca8efb102902560e087670c060bd40a7814502a6053436b86d90d2234a468a8e0b0c2e3b4c07780eb0afa15cc12f8efb0f0620547508095061e1f2434585050a0e08fc0c087de82970aec0be814b1f0234520a5c2bb03821d9c30182f5029e05140a9814d01de03ac31f8c6d04be0cbc36b86d90d2234a47058ed31df61e0c40a8ea1012a0c3c3458507029518fe15d82670cd6185a0bec14f029a31646168c96829705ec0be814a8c33224c4008611838221aa24cc2f5061e3e5424c86808beb0c746ae45e986260c3c45885951051179e4568805038221c22f1c14d0bb70bd419684990cb917561888d608ae30c142b845b58f723cdc3b544998ad61b6424c827a868f2bdc2b5834704f516c641787d320221e7a2d3cd651e11168e77d87768b2b0c740a78153024e3b7a145c60503ae14dc14545878bde1d14197457f8c1a0c946a84527829e11e42388527029a13f2293cebb199617e42fb888f029e0534097812d04f60aa4143857f0fea203c3e28777103a0be42938649105e0c4c22b82088a4f1f1423f8471029a149c2b28cd318c6098c65545858cb6329a2bfc14f05520a1c410430184ce30ba174c3010d390a1e2bf82e9050e311a174c28d05d232022bfccb105d2312a099c14f029a319c0998cb28ae3054c0a68fd904ed159e319854d08c11596414851b1041152e2a58bc48ab3053c0a68c051772068c5ff45398a7222b4403857b10e514e629c87fb0aea20122a7cc65191a068c5f042a58bee0a922a5c1a718ad151662f8bd70346320229cc5770afe21c229ac81107d62072296c80b09d63e54417451f855e0cba282c20b1aad13b6694869105fa13b227bc30f06221f5a278c2fd179a1b643488d2909db185479e44eb90aa0abc41742b185620aec407441b823a106a274c3210fd9139e3288d6c89af174c39844cd855e1612263c937127616c448544c38a3e235c28c88da87ab08e41ea8232897f035c3418460897b00e449044b9804a1a847f244b78d06035a25ac5cf0b960152259c09d1c2912c617b8faa895f0da4218449f85ea4054073449981d22b3a1b2c365077106b607881ac8927150429d8054892313142b2805485d30a241428c8e850f312c1438c4284bb00543c54081810a020401540578c86354414f4053861209743128d6d0a420152017c053005e015a16fc2e90c160b7c00082750b5112362ed87410ba9006600c8a9084530064114448b8032392a244c0190e01121e00c8618890b00642c344818032159a08fc019023d11f600c8e0084ab006412a447780321512118c019046111be00c8594889b006435e444780321d4a220c0191c8110de00c863e885f006480c441180322fe2207c0191e39103600c8d948173006405c440980323d9a14fc019053d0f5600c8eca87a3006479343c980323ada1cbc0191aed0de600c8eb0868300646d5405580321212015c019005500ce02a80db0ce200ca18dc04312a106566f282a7032900ce0198dbc84130fbc6d1408d80320834104808d1b010a5e0f0831b05d901fe17382dd04e9007e22a8af4803b0b041974019803201fc00e8297072e007c19ec31315e904ae787871b0cda0c4c31a401f910a01fc00f80799ace3c2200fc01905ea0de409c401d867a0d04363801f1eda01fc0958019003a045403c87110e361a443368f1105ea0cfc00c82f51dd21dc201bc5af1cd5006601b860b003235121e2c3ef17cd0ede1898457028d0ed67878d9f01cd0ece1f7846281cf0bd407343b188ae388a1d0c3ef07330c64232437f88ae01a20d8d021034606c465141af8e9e0dfc0d081ae872f115c22a8884872702cc751438f88ae3aaa1bfcc81034a32a21bcc09f0f450dd61ed853117b90cfe188832c8543357c23140af9d4a04e2055c3071ce1007e298847d08ee007c1ed80af0a9202ac305807f1a723b046a2801905ea0a84189830f10610a863678da5110902ae055807e815f01fc095801f07b614c41e48eef0542313c00c83f11d92136417a84630e2a1c6c334866d0aaa22841ca8824815702ac1ed80af08ae1b3c23082c70f3a0cee7a58710830b0bfc29a40af815622d200fc07f003e14c423e8477067a0cfc1a08375030a0f4c2a480b3027a0a842188019015e216c784871b0cda1c3c35c84990fb902be19e833b015d0dd603f847d08ee04ac0c2854884070de43b14185867a0cfc06483d2815f0e8423b846f067a0cec057839e828f0bdc6d0412b86ea080c1bf801f0256051c4348859107211540c2845f0f621c6c3368f01205e205a0a3c37506fe007c095833b028e216c41a845508be33e4388869104d234541c787f880f301e4231438f8812164c687414786fe06140a38cca86eb02ac1ba437f815619241bac37510a50de637c8f1886eb007c055885f030a04ac440845505ea3684187897d10590d9e1f18d9286cb1bdc38a434b9b3e0caa1a4c88d0e210bae15b832e8477) (q (ReplayFast.packedGroup 6 0x4cc0cf847908e2054c71982768267037c013813281bf009c665802702b6149c0a883090ca6009c0ad852702a20c24182814b05b2053c0a9814d0c9e07340e582e51dde13ec2fb8075025a02cc143880f0eee14d406f882882a3009c0ad852702a2054c0c08d5103b618343274181804e056c2938bcf061a144c0ad802708f211c40a7814d039a072c09684fd0bee0aa4143877701a606020c4c2f11819060640784b1105105762e08f6c82b71eb40ae87bd029e054c0c0815b061e3bec3d5418182ba1ef42da87a482bb034c3b5415b85ee009c0a6832d04161b620abc0a51f9e3be20a2c15d193231c40d18be8812b06c48108c5d035631f2013c095042606240d08027030208fc3de81571162193c0a284e902b505160a7814482b7213c6a882ef02b5055e0ab80948303213c10986c109d2056c45881578192055a0adc14f02a2115c189832d0dae03246938e6f0479055e0a7815106463d5a013c0270ef621240d08157004e0fbc0ad8095064206240d08157004e053c32788550f5a115c230871104ba35440a2c181028a2d6a12ec24502ae0624327814d060a13b40a5415b812a08fc3e3885508ae08620abc027034202540c488490ef6055c11f87c70432115474b883c82af02547d38244804f0bdc04a818902a605340ad82452006009c2bf830b0bb60b4418787770f8a159425940278c9e053412e80270bb60d1c0ab425d829a13c427585b082b7062404a814d047e09743278ec10ae2052c0ad84ed111509767d38094834302540c4847908e2120c0a9825d0c9e1e2c01c860d064602e47d3830a828b06845bd4095812a05140c483b5101e20bc41487d710421b2c36b881d1a4e0ec21dac189012a193c12e84f708fe141c3cc87ed11620ed4451450788fe0bdc258865d065a15ac36b8d270a0e115c62d8bd1181a18cc2d5854d0bf62272283c47f05ee0cb436c8d291e8e229a27bc09510aa21243bd83a10fb50256120857f03120c140a582ef028a0f7c27b832d0db21a4404a8ffd013e1e6204acff3065a1b6432e82650129037e31480df01ad0f7e0c488490ef634f4427406380c6118216bc5770cb908661f783de842f0c143a0418981a60506283877b02821e5418e83250eee1e7c3c58bd11a460baa0a0c50701a61e2c3bd830d029e0bd4190831d02820c943b787770f3e0b5c30284570ee6183c197824903121b5c3458219042e306a283c50701a6184418485e90ef518463058d508a0f034c3bd80d3029e054c307850705ae04a43ca82a3056e1dda307c77b029e054c3b982af0b4517a63b6832f111a1b622a2c32103b512a60a7814d0a8905960b2836280070db4001448b9ad632d2161c16b0915019e033804109520b0a129c5bd04a60a9a2f3c5191de1165615e82ec851f0bc4147457d862a3f2216fc60f05bd00de22b803680b7134c02d415b8562056a000c0011c210b5e18382d68923054c248404f860e013a0c0c001168d05260a481808ac70c542b14561859e15822b9c4d31f0d0a3e157828e8a7303e454a40499b06012200dc2f10035095618f82548a5b005c7ed4411862a3c521e0c31f08210d2e1fd84ae85f319246a342ed8696117a0edc60b03b50b5e0a9814d1cf909ae157824904d5034e30580d30612354418682d701a60c240a8814d06420c7417683e517be083c2898ff110aa1f6c42484571c750bb616b83c10fc90b5e06983090afd034e00b8023014e034a0abc30f105d034e16b857f013e0c1c192815701a6053c0a8853907ca03540598f5704810b5e17c815701a6182c0a8815305ae0c1c176832104810b5e0a982d720060c841f28d5105de15cc60687d3029e054475087210d2202cc36c823d0a622f7429645738f8e21544248ea108ae1a443888f1885af15cc17f83e50ae615f442a87f70fb63a8439086050632075c34b80b305ae0924627880e8afb053c0a9847f194a202c7fc8efb09d515ce3e3847f1fe10be612280d283e70c4c7ff415780721f3440080a11086053c0a981570f6607cc7fc82af1df620720f9c153061e0c4440e90030fc9055e77c86950d660be40ab82bb03e60b447fc45398cfa1a4429c8ea10f8114e633c867c85630ac43fb82b50fe9034e29380d3025e141c29c809f0ab3053c0a68bff180a06846034539829a1e943d480a117fe2fec1308c068a0f054c0a68df881a7149c305814f02a20534283809f17f62ffc2ac87b30f5a1e941f28721016614e416c830704661ea43d3826101a514e66a8857f061a14e2283c1450a0d14e63d987ad0f4a1efc1798ca48a0f149c0a781290a0e1eac3d280a10d89141e04f855888ff0c4c18887f088cb0f9c80985cc878311fc23c82130a9211c42418843110e207444b80390a6e20041578ce0876b0fbc232414b804e1fda04dc2b50655025617b8d290d22026c0a68c68804f009c4008807028a0bd43fa830f0cba0cb47f9856b0db21b7c07486911a521be470580950ffa11548138460812b11c408b8131082e0c6c721402785ea025429c80271002201c40286170eaa1d5c26086f90cda202c78483950ffa16543fa4027812a009c00b80ff02961844449414b8a7211c424185a90bce052c15e82f510e63534340875506260c3c37c8875102a3c242ca8864829703c461f409588e2120c2d482f5029e186404a8873100e09a434886d90e22) (ReplayFast.packedGroup 6 0x5cc3c3400b909613b41f184630e221b4c1dd877c800b15ac27683390666064422f87110dfe102c19b8685059a1a4409b871b0cda1c3c38282d3001a002c002833507a20bac39a80f30d0e1a24081842305dd0f46084856b09da0ce4199819108be1c4437f840b0e1e1c1419a88371096166c2c58389054a20cc7b683d10b56108441f41918ad613b4199833908aa064441f884b071220cc1e8883708161bfc388844787c6118a1e8c1090c1a114424b419189da11540c882ef85ea13b4177886710de1e1469c83b30fc21c6c1888f5a85df15ac08483250b36162c1528f6d0b560bbc08b869301610bbe2498586832315ac199833909e2102c38186ff0cda1c4417584ed08aa064443c83b30f0d064627684550212045c31a83111e22111a0b9c109064a045c3bc8ccf0ee90426031850310ae22bc08482ef08fd04260b984510c16140c27683d109fe1b9c0c883dd021221820c8c50310ae06443d043d182e6018c28188af10ae13b42868fc3101a0d9615e847684bf0fec20641738a0622cc28181730f41018e031850304be22a2177cd390fe63ed43d0425f8a06018c42b84370f41018e282806283830a04386828680c713b403181c10b560bbc12f844d107d0bbe276844d1031097e17a81c10b56097c2768f95055e11341e882ef09da21fc3ff86491dae144c1b2887887a3018c2768455107e206418783d085df018c12f84ed0606120c22a883f1f5e20620e0c25f09da0ce419b8efd1eda192417786030d0a13b422a883f0a8e1212031c06304be13b4140825b0b863db4177853f08aa219c41f854703821b2c223453f84be096c2e18f6d05de120e30184ed06720cdc34242ef90a20bd42a3833f0fdd018e25e806309da0bbc22a883f10f210dc3c342ef86720cdc29f86af059a152c388869105de120a2a5c4ed08c23c641f287908a7f13b4347870f05de1184214c3e50f35018e2768339066e180c18184bd08521154357868f0e1e1d2c031442982e61e1a12fc6df0df21b6434886d70e0a13b419c8335066e14fc2a5825f0c9202b477e85ab0a9a115421486af02022e541e78ee68a9b192411d80ad064a1834433883f04d234543ff80e90b263b5c183827b0a16015c0b6840884bf0c942768f0904be21fa2a5c6d7064a13b419c83370c061abc22a825f09da20fc243c879090e1e1a29fc6d90d221b5c2768339066e12f4177853f0c061abc22a883f081e21e229fc6d90d22214417a84839dd21e6a1c4c4ed06660cd426f83e909060e221e4c335079114d6199833506d20a941a78cf082e713b41f28172893b12741524527863604c2286c50309da144c1b288a885df164432482f90b4a0b64177813701d2141e20b84a30c861914285814088ff13b4281885708fe220a281c4ed08ae0ce419b86050d0913fe276845508ae220a27ec42110fd13de2e285bb005513c619c81ac89db211444484370f1913ae12482b3087d13a6291862a897b045c29f44b58b8205f60be8ee689670d9c23043df86d218cc31885310b560f7a254c36f08610d96199833707c60d9478c4499856e0af441586091011125e08486e689270adc15e8819009e1ffa244c6530c85103e1f1840e890f0ecc388871b1a5219b437186cb0f963e9c3f144858d961f8a241c4630de61c4a240c325016111fe43b847d88aa0ccc19c845f089a11dc38885e5130111de19c833708be11dc38782cd0d5d11e62d38d4c88ef0ce419b82ed05a61a12238cde9029d11be3278014889b0ce419a84211ad23c2214ac17b05290eee1998337013e0eea0b9c333066e05ca223c7d90fc618243ea43c1913e21bc1e088a4881f0ccc19b82f7081d110644f843787ce0642084c333066a0da41d78e4319de0d4408441ad8af606b2217c24b1cd9103e28c86d51e8d10361b486c683230ccc19b81910b99102677c87ca87bf140c82143d19fe21e1a1e4c3691a010f0619983390aea1d4477a43b5849639240998e1e872f05340a143798072245a1a6cce717ee069c6514235849608d21a3c37f0683359c267403b862a39e2011c03b00450c8e25e8a4c86031b7c37c86d71a4e0c4c22b85670961080e10183b085cb146425842b187de3a9a040c4a10a1a00aa00bc01701010a9600b8492853f005c25a4053802e014a046c0170119006600b801884ef005c2444263802e121a12ec0170909095600b8480823f005c08f4231802e11f2105c01704a9073600b85728397005c23b41b1802e08c20d7c01708dd068e00b844c8343005c2234181802e11020adc017086d054e00b842e82a3005c1e0414f802e103a0a6c0170819052e00b84088283005c14f4133802e0f42084c0170791037e00b839681a7005c1bc40a7802e042202ac017068100ae00b8054804f005c0154023869a125c3314017804e005c653814b05b20f7c013814f01be05340d7813302a60b0415d82b1054a201200bc14101a6052c1ef80df004e053c00b8153029a008c18280a70ab2027477d87d10f8a0ad424c414187be053c0a981410f3205442f1830f0b4505461ef802701be1dcc15d8ca6829704cc1ef8027029e037c0a681af0296056c2fc818101a61dcc15d815118be32bc0978300830304cc2bf864e82b70534013814f01be06bc23c819f08e213fa0a8c0df004e053c0a684a90a9e098c2a5414b804e053c06f814d035e))) (q (ReplayFast.packedGroup 6 0x18ac047849b014e0c020e8c05d022e06a676a84930b82193a0b1c3090b1e13a202ec36707e2342c02e865102c604742e9817c82c7017432883f106ce107469c811702fa1c3431b897f06be118c6298d05193e1c5425d86f502c60a1466e80090d1a1aa470c8dbb00ee0e2a0b1c1d119b901761b383f11a160fc469c8117096a193c184805d1e0a172475e8747063a3b3c0cb83cf01820444200836d03420b9c21b816301061d24107405d86ce0fc402e8117096a34e461e812f0cb22fc466e8cf3051216ac2fb838503510a26629841d086a34246b88289193e00246e982c48353125c5528fb51425017608b8d3901d2017478285c90e8e0c740cb871d079e044404181a080bb03a408b84b50c9e34e462980db00ba17cc2fb8cdd0262341c68190311bbe327a02ec11718a60c2469c841d1a1210d42418dd106da35c42008c9f086e0174146862b020a17e43468d0319ba1aa40d48dd4892f115c5008c6a89270c241b4846b095e10d422185f30b8a10dc315448d85e2040a142cc9f050a33721a2c345120d0b461b49043045e12741d242bb85760b4445d42bb85760ad447a4019886e36fc00c44878ca612161f883671a150e161c28d02860325fc21883f108060c0223ec73b08f9120e221843288ff247c48c891d11ee115c177447d84960ab223bc1831a76238a233c0a70745081e0f0823f040d06ce0d9834c88cb12dc231444d86260c64689443b829e100c2af43f589de13d401543bd86da171421a439786420e5a1cacddb1b3a148c29084f686eb10c431d83750eb50e2612882a286cb18ec218417786d205da1a1c2b707890cde1b48cd0866b0ae4320433387c624f2180c01707450b4615788bc849b01fc723827a83fb0f9464d41ed849640a46278115063a129c77d40b7816e018c19c8ab1002a07f40f68aea83fb00e452c864913ba2b9a05bc063016e07f455983e505ea0cd20fec0b700c60fbc126833303fa3fc2126c0b71d5a118438886910e1e349c0318ea713760c0455c8339068e3ba40c38a41058e03a436786310a6209345978ec114d909360f083090b263f7472f827b04f20584170824d029a08f411c8d6b0402412c64340b780c602dc1688ab31f4e274c68f830f0192313c54442d180c60cdc16882f507de027c7fe86950d2219fc36c80d5065a02cc1878ee7022a02844d6433780c60fbc16889bb013a3a84753869508761bdc28e83bc85a33e9c05bc06307ca018c05b8365016e018c7f884651a360cda076c0b3189d02de5598a05016e06144dd40b7940a2acc19c8447156a118c031809f10760ce438887150d221b4c33f8669099e061c77480d501b2136c2118429148200c416480b3016e02d46278a6d01da2a9c7e182d10a260d0c1df40ed81da0e541c4856d07ea16b42ad4447864a0b4a007c27f001d11062dc81b085a303f42cf841681430bcc1f780a10a3a110478c843b077a1bf433686b705a1110617987110e361ac433682d19e360b4477b44378a461484015442989ba145c2ab44238a6614542a9440b89a6177a19cc3390816018c5748ab715da0fbc4ea87211a3e02cc1878c4f1515108617d8138881f359c2e6440b8672018c5748aed156e0fbc7da8a1f05ea30347d38af086670ccc7f843bb9bc604c21b2cfb514390ce61dd833900c60d947e581fd9d8207f2204c3e508c50d961dd80630812027c2f3836488133e9c19c433386260cca19bc311066d0ce61dd80631f6a0ce2148c00505210f76094815286ff0f041bf43d18d223ef21dac3050496045418e8c4f1cba09dc1da41b383662f521e4c161039e17e413d422b822a08aa1e0cf830e210eee5598d3d00c50ee61e383a283fb0c4c1878a8c82931b0c0fe4005800a0522007c005001d0e5600286608713001423343658e2e274a1a4c4df0be10ce669e8a1c866f0c3c4fa4335981a2bba199c31114410c0655c8a0507422aca17ecf0d09190bbe17e869c859b029474e41578a26055a031c063122a24bc17a8931059a234c7d388e906220cb436f86f9088d0bb61a1841685a71924312815a859b2454498812383ee14740528ef905a23f34091415b8c8616e40ad406380c624cc22b892e83230c4c6928e2280c7018c49741738cca352a081c3111b45018e081891505ea24c403188d31f4e23a4084c31107c6368a081c93312620f8c5fe891481e70c045e64063926200361a48f1880170bdc396400580c6001442684410f2d0016276800b08aa003441f800500c6194c4258389079220ca006c4ed00161154084800d090e13b4084800500c60c94244800d0ba603cc231871b0cda0bac207882281e713b41ee800d081e04240028063064a12242e586530782217429a80ac801b0bd4276800b08aa04240028063064a122443f85d310560e5436f86f908c610a4276400b821200140318325091216ac2768339066a0cdc342845f0c060b4c166870f10a20bb4382849909f90016002800b09da003422a88791a721e447da87ea801b13b422f87110d2217343c8400581e6003400584ed06660cdc21b83e308c61c4434886d31df20ee428987850016001427684511f8618ac18484090f8611541b240f3801a002c27680f3057a0f140848325022e02c4349878481e7002c276843707c6118c38d866d05d605ca006c00b09da13c423e843707c6118c38d866d05d6) (q (ReplayFast.packedGroup 6 0xd4e15983a8869b15f436b809b8622026a082cf05024e0d72007c00f02090c0e713820e82cb0c242918164855b0c7c3238e770559082e2c5859b041505ae125814b060a05aa10bc24b0606085c0f28fb90b12082a1a2c1e7004d078e184824b1cba078a199cfa714590c0e10b814b1f590c061828e3485e70b1c774429f93861a744df4057860a18343248ed70c4a148402b41fb864a0c1477e80ad08f63de4265802b05fa15740fd8fac83c7092c18f829e82d734a43488be48297058430683051c6a078c18f824b1cba05b40b5814b023e3db423e8ee6853f181c06985d1031e362212ac5230c36148412a80bb0415076e4da8bc913fd0346125831d03b6078c1828e5d01a1049617382dd04f1048677c88ce81a3164c7dc8fd70266047c70f4087965e16bc53940459e22135c3988547019203440228121024a10b421583f1075a0ebc013829f010e122c1228e98810f0d4c04384f907450b4617982f111950b1617b869c852b0ae414a42c387c60f9447641b7863218140db42bb94661c1c4cc428d87ca06aa052c09f014a2372144c3e5066506ee1828e6680cf06ec0334281800602da13fc2f3135d015e324805684fb0bd40c8425f86220c4c479424d9df2271211dc27d0a263cb2117c2f30e9906ce69481b282e70c0c0b941f986061a720d9ce4d07a106ae1f189408237046c254409181220b0c10741a78c16114437340ab86d20e94117813f1bd901762368d5a809b2eec2e98f34809704c425480de805b0584126401997b6329c0d38c8480170d340d98be903563262004cd711b8610d2001c01900060134004802d0909000e69c800b0a0a000c01ac8e303f22462001c0090ad2013401a80ab0096110c00140358012013428289db090a0da4363823b006a017431d423b86d2002c1f2804d0012276c08b86c70476090c29c8153029e0c3431d85310d9e2b1c56683030e5908ee0bb808907763d02106c117072d013669c804c812b0e7c02183a4809b013400580951232238c28281f9923e06061f18398812b0254026c0090ca2120474f865304ee013204ac1170a0a07e4282864f07ca00241f885931fba14142b489db022e002c0a9820d077a053c170830d025e40947dc8607184a14040c082430da214c4367896e80a70c3c18888e0809710dc76b40498b2e00fe01f86008017002c00cc00904be09fc004811707f610c412f860d012a012c329400b8016002400c8d390091006608b83f1005a0da425786530ca23a7c21a844308023a0c2e78018809b045c4ed815302d63f7403f859d0346186c7cf829f1ed901260058009009200b408b8651009a18dc1b4897e809b045c0be40498016045c11d800906ce342c62984630ca21c6c304870d0cda01341ab8285068a33ca005cd390012141408b89db047601241f884af077a110c22481f900a601741f8836907b601141ba85311282002c4a341f98926193a024c23b0012141408b89db009212147c6805d8182005c0fc4049822e0ef42b4864f0926164c106843706ce012402e812f190e120c5f88cf30bee0e1213fc65102be0fec08b84af090d097e07e8025022e3fac2938e4284af10e422f423b881e1022106c59313b6045c7ee827305c2054a016c369060a045c363802d0886112c1258f0503da3f1421d41f9827a074613b81308353022438e414586ee33ca08ec1e10a89036e324823a814f045c349408f84d224aa019c09f0725002600483fb0066023c2068484812b02b41e78480811f194432985d90095017e22883ad075e015406f841480970c2422883fb0902113c1d683cd1eda172c2e7843700aa18aa019c0090066097c2424033801212f408b864f06120e52004c0330096017c08b80090059017e019804b0ca60c243288369022e3a7c363848102fa110c20084030182173c2e98257086e005c72e862b053e126c233404b890a00cc328804b022e05f42e9805f06ce118a02fc7110e361a44336804d00be01ee13488f680bf09a447f82eb11e90136489892b05d62422019c05f06d23344235804d009608ec69c81170d8e0ef476a80330886112420183db00a6410c1e9847f1b8a03042d480171e820e9415d8a5680bf1214026c1170352045c1de8d39009612d41b383f10c9e0c2402685ab0b9217cc2dd84370c56110c2188d7108ee314c142891080bb23944928399124501361848117077a07e421a84830866058c200802b086e0794288862b0a620f3c2b58f0501620c343678903125a247c266891080970174047804b00130da408e841d05020dcc6808c550012017c374404b811e01740258117005b12bc200844b08860da421a8373009a2f8c6aa85d70c76131421d80c1010a00b2026c4af0802112c2248443015a12041928e8308760214168404b9a72023c08b805d07ca00ce1de84af0886014c0198ed50b82100c1b4846b014d00ce257844b08863b541b483730c763bb421d80c1010a00b452b81310096051462a8d011a323282016cbbf005a10741808e27009a025462a803306c21bb4378827f0cea041403d80db177900ce61d8c7700662fba053cdc50a9200d42d481e51e82090c3008cbf1d060e7416c81311bea0832047c05d06d2023c08e87471b1a10d2047c05d06d2074432886530612045c25784350886112420084030b9e18e412b863707b2397421b81db053e) (ReplayFast.packedGroup 6 0x7dc48f89190632010446740d181a207f400183050502080418e824b189e04546fd8e3f04ee398c61a42019596194423a8a770b6634420fecac713222712068c31907422b0c052828101a107de00180a5016d00ee36186b90572158c208803a83673aac4d44077803e06cc48f8ac707de06144e28003076a3ab453b8461062a1c3c38887150d721a4433f89cb159a164c7ee8b151dd2061c06a80d9059603a4059807504e60674170824312de050c0bd8077046239ec10f8aa5075e1b445b7853107220f620d9c1f7000602dc1da84570366080c48c41b386320e840d98a7083ef0c6406888cf00822462068c31908ae0e844df81d71d423a9c068868f07b60fac5388d27153e31141ef80b68383233c7c7891c83670f94079416b850a314a0aec59f1f8608047d140d18632092c62782ab1df602cc2d581790c6234c410e40ab8782117a020c4570a6e14743994023829637da00fc01f0046237c020815d1311010600f802311be347c18789e513d6313c1f780b30e41008e00f804101a223bc01180ab064a05ac1408f090e3619b4175801d11c2078c45c416b9192048c47640ab91de23cc0b580ab016d05ae479811703063abc2d58dfb11c1008e00f804101a223bc47884c111e6008c00183391e121c4438d816b0cda0bac470402381a2007c02088ef11e2130447982f7119223c4477865311da0904056851b19aa14c429d829d1c0a3d642ee8d2d1d0a319c66b8cb907d215d401140d1803e0104068815d8502055e2078f0882070fbc06dcea50b99034608180db01a2264c17a8157016e0cec78441578c120d0c4c540d184820c947508d1f1c1a1a4418782c10e223c2405b89db022e182406840db81b607f44cc40db99da0f9406d4103932a3a843488711076628aa068c1530e1a16044ab401f9f6a007c18882f5065a1b7c37c8f0905020572055c5af0305007e7da8041003e09041888af508ae115405b811713b6040c06883250c12054c38685810156118c38d866d1792007445b40ab87b60d9c04280aa8207276c08b831111b225140eb8bc9064a182424086d702a61c3448780b30d72160410e817b118903460fb88dc814b16bc52f401f8622007a050cfdd07ba09ea00fc01f0501023675089e080db0ad4137404180da0104140808d0142237c068805700a6238447982c301e502860368041011a0284140845505ea23f40c8844712050286068805705ea0a0422a80a1020606440d540a186220a0448689410b6e297a046c041050201b47da808d08aa0bd44f583ef0382303418789ef04b62792046c45501a2015c1f28cf7038233dc4fc80f3145d0106036808d0082028409188c881430c4405081f7119502862c9830706220bd4630832d01d21b5c36c827b04f2349c348824f07623ff40528649015a3bf476b85bf0a1612940154041811a01b40208157014226220abc3ef02ae0bd460680da82af164c0ab40db9332347c39080ed19ed010618880410742070468f8455134e036c05b41578c9202b47fa8ed68083164c18383110382318422a80e9016e09ec13c89db022e0b84020408d811a23b4046806d02ae05763e788ca82af164c183831111ae075c0ae864902ad057617a89411dee318430286d701d23c8c34540f38b6e3612046c06d1f6a27ac04680b71326026e75086910e221154034408d81b610bc4c98cf71a3d0106098804102a501b604d815d03660a0422a806d058a2402036c45507de082c4f682f701e6369c6ba846113de0c3418785130e22279434885c3022a25f418f82a71dce0aa416d82e71ffa01b4049808d0372083a0d9c09b02ba06cc46589010baa237a0d9c09b02ba06cc4f68f37131106ce1f78dcf06220cfc36b8d27076206cc6d38d61016e14144d341b39b9e0cfc36c86911d4226920aec15d076a0b941c2805305ee0cb436c83050bb634dc0d9438585ee0a0422a83ef1aea118428987110d2234a46628d150c2e090c074856b03390b960ae828108aa0b9447882f502110b961da8455041627f410cc30f0381082e22a838a83830bd4104415d870a082c172822b02ba23240298d6082bb0e14115824104160b941f7815d067211546d38219061e262a0aec609022e17040ae81c10a621c8c4c542e591e2265c1f783951d4d082e18882e506220bd419686d90d620e5c10588da872f0e141c583958a0a115419c438b87de0bd40814385870a0e2c07989991e6e23ca1c5c8f1132e33b4519438585ea0c4419686d70db2349c34883b105ca278c75089468137026c4f588ed070a0ed47cb89f8870b23b44c98d1f06260c3c517822b13f1026e04d8fb511f9085e2de852e81370e141888fb5127e0e2c10b890d01360e4e0b085da81370bdc1828243118606cc36c809a871724fc1db894080933bf4192804902b50e167da8311127e130c2584265925a31144844057864a015a130cc3104c209946318e9b19a50c7e18f85c30703043c32b437781661582151c38117e106560ca82a2866b0b2419a43039b060c0a07bc25101ee394a0dbc1b70eb90dd615c8e5686c30c1c64384e680cf019c098435f8c4e35b42508150859b03a424f415782ae3b5a137c31304dd082e28e82cc83cb1144315820b03ca143a16cc31f083101f613182f90d6a0b6403e864481eb03d407c802686bb401413441dd875614cc28a81dd0a11)))) (q (q (ReplayFast.packedGroup 6 0x34e480580c3025a08c46e0816714aa001c2c48599005e13ec1ab400780163c440968d390192067c0034019822e0064046400ba016002c09282451d65002e0148f11025a193c089900b1a72032401b855108a6165c2c482df039603941d6802b001613bc39c81f4801702dc22a85ff00b6134400583d707b6012423040379a7202dc22a803700fe00ec23040498e221a443878d2700ee3a844aa8c45129100be0e7864f0169001e0148213016e11543268049184e2fd40658007005d02364ed820c8093117c3888691011a012203fc07f08c1020604281308053182c18380290496045408c8e351b8e079c0c980f500cd00a601485930102370478882310026030a040c0290b260c1c19080c91e2204340898245014100de05b845508be0f9401b403b8e3619b438886910e1e349c22a8037007631140d9801d182626c201dc03b003a093201bc7110d221c3c6938455024200c46228037121d01fe38d866d0e221a443878d2700ee3a844a5894905d6254a014c3070c160c84328815f1a7200a400980c91e22030c1188dc11f8a16742c682e7039608f40c58229010218840724029848a0c1c19080c91e22402c759810d022604b417381e703d201fc05080271c9214b41b8858d039608dc7448d6b099200a2068c3131ac101062cb8041036202b2067c37d19fd001e33b8006816b102c2ff40418b2e16242f98040815f05a40d840a1833602841738fd681430d140cd408d8e221a443878d271d42382c4d98c4513c501de45e8c45118d019e1908c0901a609e202bc9a11ed901267058cd911b501060d88f6c807f062c697403b811a2512018c8dd1d523be2016cacd1f1e2712012c0030381007e22b8af4803303e40984005800a007c4f388e307ca0064507802d004a000c1da80b713e21134079402d8032283c22b88e307ca282c0128003016e116c38787111a4e1a441798e4e804b0064507845711c60f94753898c8033238c012801900ae283469e8a08804b238c04f83e514160064140845508ba1c3c38886c30e0a1a440c68139026a283416382c901d2008c4f885b31d4602cc77381011bfe0a4c50182b9005a256200cc98d1412238c1f78ea70e42115405984811409001600c801f11ee009400c801f00760a0422a8a4507de118438787110e2a1b0c38286910cfe19a401f8a470846027c21481871dd2035406c8031058e0b2405980b51dce313c0808a350b66001201fc32505a634f4524403b804a000c00c801f148a292c75683ef18fe0ec2012c019003e23dc00c801f004a266c52283ef0e423a9c059845509022902019c0831ac5009600c801f14960e3c4cd4019807e007c0208201003203f4011870d00662414012891b007600b445f82b902f6324a01dc919064a2474244865308f63de429282048067006407e80230e1a080405b84550066178401d8fc30a260f94016824308ba1c3c38886c30d2201241508531013e086c751404994e225ac77485b3066900b60af80fd060a00b201dc0fd0046194c0a84033803203f410080b708aa00cc223859f1f862b0c28983ef013e118438886d305da0efa019c019004a00ca016c15d0059008e182802280672b2469e8ac2804b3cc407e8305064a05542cc80251fd63f741278c95029e0a9425c81a1071a0f6200cc201016e0c9430680190076019c0358049006501ae78480b68067006410080b7007624142d9870d00ce244c1f98455064a1c3c38987050cce033c212827702021784019824301a100ee1008019064a18340ad80490402006405b8f090e1e056c38986670e0a1b0c192870d00d609dc0598f090e26199c387803b07de02cc057403b8e0a29c455585b3007637fc4b58101006501ae2f083251dce3bbc0678101021a29ac2d9807702c2028403581ce82b7178418283250ca61224056854105fa0b9c0ad8c4f04ee18b20adc5e102a307ec665404983c607b2019c161037602840a9856b010617ac697401984020064556891b15860fbc05b845508ba1c3c3828711009200cc067c305064a3b9c080810d025237fc2d58f6d0346028413c816d049e0a92024c9cb1591006602b8201016e115422f87110032272c48e40198092015c4e58ac507de00640598277015f04f47948464803308ac38680571dce3bbc09483c9048600644b6403b8b6600ea035c56b0bd5019e22a891d02e6244a01fc041064a007c01f80671e6202bc1258c4f0556013c035814f1df6194c6f281510b423702057c201007e09040ad80af1f86144c05b84551d5626fc1f782a10a623db423d8f790a51019e020801f007e0904067824b189e045415582771df617440578307046a019c13a40cf840200fc05b80cf02b724640c288ce819f115406784551d56117c4d489bf13721c3c2d983ef0e0a350c08080331dcd033e75589c0815f194c665403f84820804192822b0e1a02bc2c986491dfa00fc0ad40af845602dc22a80af119e2464174891c815f2f6422a80af016604f406783ef0b0a29c2067cbd908aa1c8414f40af9dde40d46108bdb0126033c057420180060904304870d090202cc4ed814f0b02080410181851eea26a2101c8bf03ee252a100ca711eea25aa0fec91b138207dc5614005884a0a641fc83f7000907de1f7872081a3241445f9045123501de5358aad052a259a020c01f00ee034448f891b0632) (q (ReplayFast.packedGroup 6 0x3e08d801e801b038407f400b8016001c00680210482004c012800f0a56194c66a8c0f013e130a007c02d018e002c06080df001e004c1b38007001a008412084511816332c09e8081029e0ffc20a861b183900b600780250512004c00583db000e00340108241000a120477780cd016e3c243888ca70d220af409040258026002c0078367000e003401083db04820014192802d018e030406f80310a5600cc01283e5098500ce1a8808500660102018c6490b22141c131402d802600841208c4f1dde3b9c066870d02521bac02082311d020b7417c852b098600961308caa801f001c005800d00420904012800f005a194c07180ac805b18342288cbd078611c406380c101be0fc4042871c801f004c003800b001a00841208c4f09023bbc05b8455206a003a012c00d0016009408a831f12fa313c0a7808301f604c2012c00b001a001c0108241097a02dc22a8013001e00940228030804b001c005800d004212f405b845504820094007870d0a56004c1f8802d008b02cc06380c1027a12fc06f8f28805b3bbc773828302521bac020823102de3a0417381eb008a17cc0168140808b3db41fe8541054a0fd412e84ac80830d4420b817100a1003e23087110d22003c09040258c9201f2010c0450e62151c6b980c920163b0478880130042044c08680c3004e009423d865300820fc473a404188a20d4420b841300aa0dac31d4025864a183432480250b7216fc185841706aa02e2018ceef019900b61a78416804b00940d78f6c804b06bc045400f800e0b440298da2801b003c006800b016e045c1fd84311bb613442548d39003e001401283e50b56115c23089c91b0a1c4418c844d0d2234a450685c91a9a253a012c00b001a02dc1fd81170862376c26884a9003e16ac00781830049003e007800d016e34e401689c51f6a2662016c00b001a02dc1fd81170862376c26884a9003e34e40078ea10d321d5c0168fb50575007e1fd805f034d003e00388dd1206247c77c87cf0d2223cc36c8ec10a3e2442006c455000e003c006801f068e0f9475389a2803f0ac400d801e801b001c0188a67001a269a018c02f13be0a34753402f87de00a61a08460801f11540038031001e23f446b891900561f3c4868ec111d9003e22a80071e3200340c088cb1192003c76088cc803f001c1a3899a80370fbc64d400f8e1e1c6c693866d188a147c48f400b803e00a40058913001e12044dc80b303ee2aaa007c0290016244c05b809b1371002e0058029003e0104017800f00363ed44c7401b800a348470682bd1431003e24080b3083a001446887811256239c15e83111792075c2478c610dae028c04b80eb0d72088c10e85311eda2eec2d58909003605fc0074041803e1414017c00b000a0bc401480b708aa00bc468898f062208244e6402f88aa00bc1588d21142d00be3e788e6801700a400589b9005e00a4005809b1225002e69c8029000e02dc22a800b0082026c4cf89cf057a0f144e64041800e23e4495803b806e3c22005c029003e3d94005803b135608644e6403b9a3e0ac41878a848017002c4684029803e00a424080b30076012401f850503f900ee014801f090202cc17a803b000a141413486910db200fc020833f132a07dc5154041808223ba01fc2690d221c4401f404186222f246a788d8807f095c0d6403b9a7200a201bc2bd0c7900a601480b708aa3c24388869104d200fa014c02902ae02da014c00700c63c24388869100f6018c78487110d22001c16882691db204e200fc0370052001400f834700822aba00fc029006e239c49689130632007a014cd39005200dc01d8007155e0d1c51f403b805200dc4894029806e0bd405b8455007600140148041062633b4015898f13560cfc08a831d0dae318464581431a4e03a41f580c118b604c44e385ab0702005a020c9d11a42286a014c03b000a0bd401b88e704be23444968bc903ae00a430286d70d16045418e8c4f0d720dda01dc037000e00ec0208ced133e00ac76089aa8083274468f830f1d822a1a01dc037000e24b447c802b1d82242201bc03b006e115c0208ea904d101060208036809334e4002404188ae00fe00388f71d56266a01bc007006e1a54348867f0e223c2401f8041016e3c1448f89c5016602746d64041800e00dc348871114960bec3478a0f123e271453b81d704920c54345843d00d100fe69c8007006e1a44388806a807700ec00280f1202e001413486910e223c2405b86d90a3e03c417a81db1e0a02cc01f833f13320f94390403f84be318201dc02f000e115478487110d220cf401bc26912063a844d3402f9a7202da015cc451a46147a014c92d121206dc132400784b2001c002401987ea17f2005c1231251001e0058007019200647b283211dce044c094827b024a00a44eb802b0372071c11e84410bf900ae11c82330a7a06f40a085fc805309140cd40198b120102005c00700160324777400b800e00ac183800b003200a4773810d022604a401780371eda150c29e80d300ce09ec12780ae806f3b9c09483071ef211ec01b803b1b8200fc069403b822604341908231039a079c17e4037860e0c8409f849100cd00be773830706420914050859d0b1a06c402b402b9e16001a014c0bf018a03d438e400b8496045408c8ee70e3a02fc07a40079d8200a4009800b1e22) (ReplayFast.packedGroup 6 0x37c00380df01ee03ec06f40d381a6037c07c80fb801601ba07cc0f501a6037c07bc2b700160352069c0d301ca0062076c05b057a0122069c00b01ea01bc16080730082092c18e8efb1ea6063c06680ed010e0c140b086071cba37dc2b580d301d23dfc03340ed8c0a2f2436b86d90d7203b413f40f581ca030a025c3fb009503ce1bd81448003000423740ef80020c8a023c001008d03ae00084c681cb0004113401580020052071c001021503860008e7281bf00040ac40db80023df206cc0011add0356000890a819b000447540cb8002289a062c0011269030e0008916817f00044fb40bd800229e205dc00114dd02e60008a92816b000449340af80022a0a056c001155102ae0008a148153000456f40a580022b82051c001156102860008abe8137000454e409980022aea04bc0011579024600088fa811f0004521408d80022982045c00114c5021e00088d4810b00044de40818002257203fc00112c101ee000896880f300044bb407380022302037c001126d019e000893880cb0004511405f8002281a02dc0011449014e0008a8e80a30004560404580022bea021c00115f10106000893a807f0004514403b80022b5201cc001124100d60008a108067000452e403198d2337c0d28c92805f05ec1f38c82805b000448b890b055e23ea014c13309e500962d9858280430a8c00d8d03070633d200dc38717a5006600088fb122e0af449b400b800200e2003c00106f1001615980bc8007000400a89168003002c095800b00020dfc00c40018016006c003800503c2000c190802100fe00940008ac5005229d2000c0250016006c003800503c2000c190802100fe11541f284610e1e1c446938691188a061c77480e9058e02943678d8501923c4453985310b56044c2c9823d0bfa3f74000827a804b002c00cc01b000e00140f080030642008403f8919120a0c5c2db805a801701fc22a8025003200b4012801b000e0014309801903c2000c190802100fe1154005402d861e051a00cc0250c2601fc22a801900cd0096012807f08aa0064016828d01b500b600c8025005a0c3c17a807f08aa06ac6d1402d804a006c003800503c2000c190802100fe115400c891102062a5a012c01b000e00140f080030642008403f8455060a0064566891f158e182c08e83ef1fbe2c5423087110e2a1a4433f818701d200942c98fdd033a09ec0a680d900ea04c4089806f03fe39fc020844506c1009600d8007000a00640f080030642008403f84750ca201446884021860a0ed471a8115055601cc71f401b804a00b422b845f0e1e349c03f8c45004228d447a801b147500b600c802500fe3c243888691120617345254029862e16dc1f78d84804b00a4010834700fe115c22f870f0e36349c3368c45004a2412014c02100fe115478487110e361a4433680190066147c2e68910804b0bc432f40219d820012005c01915320b1454b40058016009422b8021000a0b0c23087110d22173402240258016008400288e305860622005c021003228bc00c8021000a002c14088f308aa00ba010c021000a0d1c01a4021804a00d418c8457028e0082012c0350632002c14080a508ae00140108029005a0bc40c8802b121a313c06380c1006224a42c8802501be1c740a78043082d00ce00c8032806b001412c800b0502115401d803f0502115401a403f87ca123201dc01900160a0422a80050067247c00c8b150066108201bc2f1067d00d600c890303561232016c019128a060449e40298032251c0c0893e804300d400cc0191f4e002a00cc005006e002c14084551f4e00b401d80290156002c010828108aa23b4188805f08c212cc03280190db2147c48640298076002c140802d005211540558928807700b4005828108aa0bba016c00b0042111c016893f1f6a0cca016c00b050211541788021088e3e9c0168311020623c201bc00b050200ec22a82ef006d00ee0058021088e021a01bc0ab123100b6104810911e1008601f800b005a008404580b71e121c4434885cd011602dc01d8f090e3619b428f802d006d008604580b708aa008448d403f805a00fc04580b7005a3c2438886910b9a023a01fcaad001609a403c8280806f015c487402d801600fc01683e51ab100b601d8037011602dc01f82f1005a015c7d38052807f022c05b8085007d011617d8982807f022c05b803700762464784800b0e1e1c4438986910cce015c48285b3056617bc2bc84210132350407580ef05f6022c05b803f1f4e260a01fc6c303ba020412485b3008a15bc2f7403780fe3c2401b808d00fe096478487110d2201ec1f7803f1555023612c84630e221a44267807a8117000c005407b80f6244a040c057120900ee01d800b000602dc22a80ab001600ec00180b708aa0bbc040403b8016021c01d89431f6a3e9c518403b810e000c01d80b6810f000c05b891d010b0d047844081927e11e449e407f8502002a03ecd17084101de1788f9480d70b6c666405180a22b2c2d98a7680d302b416c865280cf2b340fc8ac680bf0bec38886e10e35016e1f18d848033170c16c853b0a82097405d801880af0c24228835f04aa0c240f240559c520c0a028c41d010d012600289e8808b0c54148404185ce0242019c3e51d4900c678482150e2100b622a8594805302a47844025821e03da010c3e50051))) (q (ReplayFast.packedGroup 6 0x13ac05a845105d61b6c33386d90d7e1a4400c813d008e0a3c0bc8349007200742b5862b1a2a03a4133871d082e02240ba807318de0e6c018401d84d6007407481a900e5011e2d585b31bb602da01fc0c305ea00ac00c80468037045402080430122030c17a802b003201bc0028623003603e2016cf55007d00ae02980d5009a030c016804100960244001802b00c5012e06182f50082017403983050096033402d806702c20d8c030820680bb030c15a826f0021016e190830503c23c3430585931fbe3f74106814d00c6016c036807280b707841828161047e05941ea83628097030c0198041008609f2016c0d501860c3c22380670096019c06a80c3061e00b415a839300e5014e061805305ea3b04019825b0082010c02e405381860bd402980410186010c02d803280bb0644066405b83223b04066405380ce030c7b285c303b201a406684f3016614c4138404d809a014c066404d809a016c033825b0082010c019808705fe0644061405b810e016c06680330baa030a02dc0870066013406480c303b2034402040539d82013606a804d061e030a026c0d50066021c026804101862f1c36b80031a4e3114031404d818635840338649030a35cc066404b8186184c0698e5a80930bec17a808e808f030c02080eb008b03e4021c459007f000c0314033818a00fc0298099061e002c1368032807f3b0406280651f6a0262013c11f0712009a017c099002602147d380c300a2000c051802f1d821a3c0ef80ba805f002c267808e803f210406780fb17d9007627082bf0bd9006e05b85ab1bb5004600180b6801f003c02f831900a1003e1898311007d002602482690155001606180b5008e03c404840038036000c07a802f001e007469c800500923ed40484005801e02c4186801d0036000c00c8d39022e0014021804b05ae0fec721804502360db400f4005801e02c41868c4f000634e4004800500b602fc27580aa800b0bd400c832b000a1b6410a80ae800b0bd419586d70db20014348804c8013003c627801b0006006400481171bb6390c1b680dd059a105a007cc4f0006007400d8d39022e017c028808f012e004405d8e4306da003c1a980a0805f006c0018d39005e0394066404d84d202a2017c31105ea00740018019022e0cac36c86911a523ed403780911a9a09a4017404b85ea00fc045835d0149011e00c849f0081007600e800b0186011c78282771d99011e69c80db003a006c001811701d60744001801b008200744ed80190012045c05882e301ce1b5c693862f091e14c404983651d020dbc7fc80270fce021a00ec01b0006006469c801d189e002c06180cd00de010406a80e70dae349c64480c4803b01d44ed80031a7203040a780170106096400c800b01de011c06180cd00de007427286dd0d5a06d40bc817b0bea035200dcd39022e0c94773804d02fa006c05985ab0096002c4ed8277019a03540a9813105ea020c1a680468097045c0018ee7009a006c69c80db0096015600c8fe8809701bc06a809105ae13ac017c0670d2602d2008c08f017602b427580968013000c08b81f100120da425784350886112c200843b189e12046aa83648013000c08b81f10012313c24083591bb601741ad4009822e0304004804b00e1002608b81f1029e100c218836d0222000c69c812f1b363a3420282db05ce175c18d801b094612ac1ac80a71b22083c00880671f1e021a001cd39000600bc02a800b01c6090c6534003822e34e402a800b005e00241de85050002003c0388002801f0fec0074003822e34e402a800b005e00241f8801100060262004c34b011213ec0bb8e27001100be02a8505022e34e418e8f050b92065c66883370182031c1e380ed03e2020c017809b007628047f8402f883600846c583e11979004606d8ff0801304c40088009039e109c071802e80e319640e1835880ab141469c80c305ea0334020825f022e031429b832d0dae1b6469386b90d2218bc09c81370b56024c0748ddb086a041409880b51ae20354078828b050e02440438243038a067407e859300cd00be03d807f010201e41348d4900ed006e061801b010a004c04c401b8016023c7d3805f090204f428280970032005432980a7015a13ac134843f01761a3c16a8247059e174c35c82ac800702ec00190230035000e001809b0112358a00dc0c300be01ec121802e8007030c1b983ed000613642718021197a01ec0df8c9f01e605ac66e8cfd00e208b2001c00301860fb465e8d0317e20724121400381860fb402a80b700be000c00d809d00a234ac06c409d988a14dc3ac40558186017c00980850006002c2828117011e000402882fb061214dc04f83e701be33a4267833101661a5428980b10cd2367404e82e30aaa026c02a83f1003502762578ed5088617cc31540138026061402f4013818634e405b8ec10176004c68e805080273b0469c800301863cdc04e81ef01b21cc400c80131ef211ec28e8529182103f6182865d096215ac11d40fb86f62fca067c387019d03e6189832881ef18340a586fb060103b608f8657004d037e1f3822481a7031428c80668033037c07b80d300323ed476080ec81a7034c06f80f70c1a092c005806f018a0bd41608123008e021c1828161052e37dc06680e91f1103de06f80d3000f001c04781d90166030c674809881bf) (q (ReplayFast.packedGroup 5 0x946da8451001a004c0078ff0801b058c184862b0a4210dc01481331e4900260198025000a0c7408a8011000e03943278003189e3b0406080c7016e02cc0048017001a0b6c184806b032a09042fb81d31b920082006c02d003a0c740198005022a004400380e51d82313c06080c70166009400180b70012005c327860b1d86045409883db0046009c6b184fb03e2007c1e5800c804f031c0608ec100060c7408a8253032a066412884f3004e101c2fb84950129005e03a80d70046022400b82510329002600780490cf619f433f8d270d221b74004832d205a0142016c033000a004462780c70182001c07280250092045401684f3004e17dc0f8802100ea037a010c02107720fc2016c01d1d8200140088c4f004a001c327861d001e02cc30580e5009204540168d8b042205e42fe8131053603a40ea81370d1e1a4435c86d9043a0cb402f402d800a313c0608115007a32b200ec003016e3b04002800701ca045423484730b8e00a40c784d504860162003c007003a0154002402b805e017a009c01301090076015801d0142000c05185c30022023c7b281d91eda0454279805f01660f3c298817904421aec30a8034803b00ac2e18011003a00b404680370dae1ae40ec8f6d09e602cc083401d803a00ca015c02b000900d66268cdb083e338a018c0970146393c028402d9d82032a011c3ed0045009e18e80268057192400a4025802a0012010c021074e008a00fc3a5003e008e04d80391fe20c3c1898311017a00ec0188034803b34f4002401b9a7a02e2008c00b000b004400280310022030c17a802b003201bc020804301f216ac2d780b7024e37ec00d4005818603341888005010e004417a802b00320c9c36b86d91a4e1a44012801d0046015c05a402385ea09a409b809101d2008a012c06f005a010200ec019018601bc03382d71f322c4c048856b01d203da002c01d0022030c17a802b00320094020800500860aac2d580f8804b007405a8011022a00ac00c80c303b202cc01f8025019900fe008803181920762012c31103ae08bc36b86d90d721a4410e826902f228e4048401d83de0044061802b00320074197801b0dae1b640ec86b901660324066824116ba09fa00dc01b002100760088115063a030c17a802b0032013c1558e3f0b5605e400e80450081007603380110186076406480b31d220332008c0c3006600440918086802300cc061802b00de035417586db0cce1b643488019003a009400885b30c3e15ac1ba827b02c201ca012c95b01850076061802b00de035417586d70d8600fc048801d09023b9c0128062803b030c03780d5061e024416b80670612) (ReplayFast.packedGroup 3 0x14006802b006600241f38033001a004c0008309002a194402880070176002c00180b7188a11643ae8e3b0d22144c6ce80ad013e04ea004c00d000e02ec18a8033001609640248009012e006400180b70b66027c1f3824900fa04e405981490d1d002600a800d001200ca005c00d0016023a006c00d000e00cc7cb801a801b004400a8049001a192400c8f4e801b001c0708ff0801334f406c4007800e002400c8005001a3fa4028400d801a0024008808f05f60014774868f1a4e3b04007800300610036004801903e60012004cec10066002410b80050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23894 : (runProg 6 (evenMask 217) (s23894,get4 s23894 0) p23894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h64 h76 h79 h80 h92 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s23894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4450 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1134,(R Z5532 u96 96),Z1134,Z1134⟩,⟨(R u109 Z2121 109),(R Z6948 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u76 Z176 76),Z4688,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1360,Z5671,Z1360,Z1360⟩,⟨(R u113 Z2518 113),(R (R Z7567 u24 24) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3397⟩,⟨⟨Z512,(R Z4836 u72 72),Z512,Z512⟩,⟨(R u29 Z1509 29),Z5980,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2677 u120 120),(R (R (R Z7781 u44 44) u64 64) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3710⟩,⟨⟨Z954,(R Z5410 u112 112),Z954,Z954⟩,⟨Z1830,(R (R Z6544 u44 44) u108 108),Z1830,Z1830⟩,Z2969,(R Z4021 u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4498 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1171 u24 24),Z5576,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2210 u44 44),(R (R (R Z7111 u24 24) u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3201⟩,⟨⟨(R u38 Z263 38),(R Z4712 u120 120),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1406,(R Z5714 u96 96),Z1406,Z1406⟩,⟨(R u113 Z2553 113),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3496⟩,⟨⟨(R u79 Z551 79),(R (R Z4863 u72 72) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z6076 u44 44) u108 108),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,Z2769,Z3773⟩,⟨⟨Z991,(R Z5438 u112 112),Z991,Z991⟩,⟨(R Z1866 u108 108),(R (R Z6640 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2992,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4533 u96 96) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z5602 u96 96),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z3259⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z4794 u72 72) u112 112),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1431,(R (R Z5746 u96 96) u112 112),Z1431,Z1431⟩,⟨(R u49 Z2591 49),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3566⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4900 u72 72) u120 120),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6284,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u103 Z2830 103),Z3860⟩,⟨⟨Z1022,(R Z5461 u96 96),Z1022,Z1022⟩,⟨(R u103 Z2004 103),Z6770,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z3031,Z4318⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4587,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1321,(R Z5645 u112 112),Z1321,Z1321⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z7506 u24 24),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3327⟩,⟨⟨(R u65 Z441 65),(R Z4814 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1489 93),(R Z5846 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2646,(R (R (R Z7714 u44 44) u92 92) u108 108),Z2646,Z2646⟩,Z3619⟩,⟨⟨Z920,(R Z5358 u112 112),Z920,Z920⟩,⟨(R Z1787 u39 39),(R Z6456 u24 24),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2928 113),Z3884⟩,⟨⟨(R u93 Z1070 93),Z5507,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u38 Z2043 38),(R Z6826 u24 24),(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z3052,Z4395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4463,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1143,(R (R Z5538 u96 96) u120 120),Z1143,Z1143⟩,⟨Z2156,(R Z6974 u24 24),Z2156,Z2156⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u76 Z187 76),(R (R Z4695 u112 112) u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1370,(R Z5694 u120 120),Z1370,Z1370⟩,⟨(R u49 Z2523 49),(R Z7573 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3422⟩,⟨⟨(R Z536 u12 12),(R Z4842 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1535 93),(R (R Z6004 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2705,(R (R Z7801 u44 44) u108 108),Z2705,Z2705⟩,Z3735⟩,⟨⟨Z968,Z5418,Z968,Z968⟩,⟨(R Z1839 u44 44),Z6560,(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2976,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4506,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,(R Z5580 u112 112),Z1180,Z1180⟩,⟨Z2215,(R Z7204 u92 92),Z2215,Z2215⟩,Z3208⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4719 u120 120),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1410 u92 92),(R (R Z5733 u96 96) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2557 113),(R (R Z7637 u24 24) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3505⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4885 u72 72) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6096,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R (R Z2783 u102 102) u120 120),Z3799⟩,⟨⟨Z998,(R Z5443 u96 96),Z998,Z998⟩,⟨Z1871,Z6656,Z1871,Z1871⟩,Z2997,Z4262⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4538 u96 96) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R Z5606 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3291⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4799 u72 72),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u29 Z1469 29),(R Z5750 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2605 113),(R (R (R Z7671 u24 24) u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3581⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5315,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u38 Z1729 38),(R Z6404 u24 24),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R Z2835 u120 120),Z3868⟩,⟨⟨Z1034,(R Z5469 u120 120),Z1034,Z1034⟩,⟨(R u103 Z2013 103),Z6800,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3035,Z4342⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,(R Z5653 u96 96),Z1329,Z1329⟩,⟨(R u113 Z2506 113),(R (R (R Z7515 u44 44) u92 92) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3335⟩,⟨⟨Z459,(R Z4820 u72 72),Z459,Z459⟩,⟨(R u93 Z1495 93),(R Z5855 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2650,(R (R Z7726 u64 64) u92 92),Z2650,Z2650⟩,Z3642⟩,⟨⟨Z924,(R (R Z5368 u96 96) u112 112),Z924,Z924⟩,⟨(R u103 Z1796 103),(R Z6476 u24 24),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2942,(R Z3958 u120 120)⟩,⟨⟨(R u93 Z1083 93),(R Z5516 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2047,(R (R Z6838 u64 64) u92 92),Z2047,Z2047⟩,Z3067,(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4474,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1147,(R Z5546 u112 112),Z1147,Z1147⟩,⟨(R Z2183 u108 108),(R Z6987 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z244 u77 77),(R Z4700 u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1382,(R Z5699 u112 112),Z1382,Z1382⟩,⟨(R u49 Z2528 49),(R (R Z7577 u24 24) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3452⟩,⟨⟨(R u76 Z542 76),(R Z4848 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1555 29),Z6024,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2731,(R (R (R Z7832 u44 44) u64 64) u108 108),Z2731,Z2731⟩,Z3759⟩,⟨⟨Z979,(R Z5426 u112 112),Z979,Z979⟩,⟨Z1850,Z6588,Z1850,Z1850⟩,Z2984,(R (R Z4035 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4512,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z5584,Z1193,Z1193⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7233 u24 24),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4730,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1415,(R (R Z5738 u96 96) u112 112),Z1415,Z1415⟩,⟨(R u49 Z2576 49),(R (R Z7641 u24 24) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3528⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4890 u72 72) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6208 u44 44) u108 108),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2787,Z3823⟩,⟨⟨Z1005,Z5451,Z1005,Z1005⟩,⟨(R u38 Z1936 38),Z6680,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3006,Z4288⟩⟩,⟨⟨⟨Z87,(R Z4547 u96 96),Z87,Z87⟩,⟨(R u93 Z1292 93),Z5614,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2361 109),(R (R Z7363 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z366,(R Z4806 u72 72),Z366,Z366⟩,⟨(R u29 Z1474 29),(R Z5775 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2615 113),(R (R Z7677 u24 24) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5323 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,(R (R Z6424 u44 44) u108 108),Z1753,Z1753⟩,(R (R Z2862 u24 24) u64 64),Z3876⟩,⟨⟨(R Z1040 u92 92),Z5493,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6809,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z3043,Z4362⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4662,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,(R (R Z5659 u96 96) u120 120),Z1343,Z1343⟩,⟨(R u113 Z2510 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3355⟩,⟨⟨(R u14 Z478 14),(R Z4824 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1501 29),Z5862,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2663,(R Z7740 u64 64),Z2663,Z2663⟩,Z3651⟩,⟨⟨Z931,Z5375,Z931,Z931⟩,⟨Z1815,(R Z6500 u92 92),Z1815,Z1815⟩,Z2952,(R Z3996 u72 72)⟩,⟨⟨Z1114,(R Z5521 u96 96),Z1114,Z1114⟩,⟨(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120),(R (R Z6856 u44 44) u108 108),(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120)⟩,(R (R Z3077 u44 44) u64 64),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1164,Z5569,Z1164,Z1164⟩,⟨Z2187,(R (R (R Z7021 u44 44) u64 64) u108 108),Z2187,Z2187⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u38 (R u14 Z256 14) 38),(R Z4708 u112 112),(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨Z1386,Z5707,Z1386,Z1386⟩,⟨(R u113 Z2549 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩,⟨⟨(R u76 Z546 76),(R (R (R Z4855 u72 72) u96 96) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1568 29),(R Z6060 u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u38 Z2748 38),Z3763⟩,⟨⟨Z985,Z5430,Z985,Z985⟩,⟨Z1857,(R (R Z6604 u44 44) u108 108),Z1857,Z1857⟩,Z2988,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4528 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1198,(R Z5593 u112 112),Z1198,Z1198⟩,⟨(R u45 Z2302 45),(R (R Z7258 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3244⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R Z4785 u72 72),(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1422,(R Z5742 u96 96),Z1422,Z1422⟩,⟨(R u49 Z2587 49),(R (R Z7651 u24 24) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3536⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R Z4896 u72 72) u112 112),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6256,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2810 u39 39),Z3830⟩,⟨⟨Z1016,(R Z5457 u96 96),Z1016,Z1016⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z6719 u24 24),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,Z3026,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4564,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R Z5638 u112 112),Z1307,Z1307⟩,⟨(R u45 Z2394 45),(R Z7490 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3320⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4810 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1484 93),(R Z5785 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2628,(R (R Z7687 u24 24) u64 64),Z2628,Z2628⟩,Z3615⟩,⟨⟨Z900,(R Z5329 u96 96),Z900,Z900⟩,⟨(R Z1760 u102 102),Z6444,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u49 Z2895 49),Z3880⟩,⟨⟨(R u29 Z1050 29),(R Z5500 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6821 u24 24),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z3048,Z4375⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4679 u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1356 u92 92),(R Z5667 u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2514 113),(R (R Z7539 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3384⟩,⟨⟨(R u76 Z499 76),(R Z4831 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1505 29),(R Z5867 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2670,(R (R (R Z7753 u44 44) u64 64) u108 108),Z2670,Z2670⟩,Z3675⟩,⟨⟨Z936,(R Z5399 u120 120),Z936,Z936⟩,⟨Z1822,(R Z6528 u92 92),Z1822,Z1822⟩,Z2961,(R Z4003 u72 72)⟩,⟨⟨(R Z1121 u24 24),(R Z5528 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z2096 45),(R Z6889 u24 24),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3089,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4452 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1135,(R Z5535 u96 96),Z1135,Z1135⟩,⟨(R u109 Z2122 109),Z6954,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u76 Z181 76),Z4691,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1363,(R Z5688 u112 112),Z1363,Z1363⟩,⟨(R u113 Z2519 113),(R Z7570 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3399⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4837 u72 72),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5984 u24 24),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2678,(R (R Z7797 u44 44) u108 108),Z2678,Z2678⟩,Z3715⟩,⟨⟨Z959,(R Z5411 u112 112),Z959,Z959⟩,⟨Z1831,Z6548,Z1831,Z1831⟩,Z2972,(R Z4022 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4499 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1172 u24 24),(R (R Z5577 u112 112) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2211 u44 44),(R (R Z7117 u24 24) u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3205⟩,⟨⟨(R u14 Z264 14),(R Z4714 u120 120),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1407 u92 92),(R Z5715 u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2554 113),(R Z7622 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3498⟩,⟨⟨(R u79 Z555 79),(R (R Z4864 u72 72) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1594 93),Z6080,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2778,Z3774⟩,⟨⟨Z992,(R Z5439 u120 120),Z992,Z992⟩,⟨(R Z1868 u108 108),(R (R Z6644 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2993,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4534 u96 96) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R Z5603 u96 96) u112 112),(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2314 109),(R Z7320 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u103 Z342 103),(R (R Z4795 u72 72) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1437 u12 12),(R (R Z5747 u96 96) u120 120),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2602 113),(R (R (R Z7668 u24 24) u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3572⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4901 u72 72),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1712,Z6288,Z1712,Z1712⟩,Z2831,Z3861⟩,⟨⟨Z1025,(R Z5462 u96 96),Z1025,Z1025⟩,⟨(R u103 Z2007 103),Z6793,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z3032,Z4319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4588,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,(R Z5646 u112 112),Z1322,Z1322⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z7507 u24 24),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3328⟩,⟨⟨(R u65 Z446 65),(R (R Z4815 u72 72) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),(R Z5848 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2647,(R (R (R Z7716 u44 44) u92 92) u108 108),Z2647,Z2647⟩,Z3620⟩,⟨⟨Z921,(R Z5359 u120 120),Z921,Z921⟩,⟨(R Z1788 u39 39),(R Z6460 u24 24),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2933 113),Z3885⟩,⟨⟨(R u93 Z1076 93),Z5508,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z2044 38),(R Z6827 u24 24),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z3054,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4466,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1144,(R Z5539 u96 96),Z1144,Z1144⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R (R Z6975 u24 24) u44 44) u108 108),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z190 u72 72),(R (R Z4696 u112 112) u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1375,Z5696,Z1375,Z1375⟩,⟨(R u49 Z2524 49),(R Z7574 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3427⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R Z4844 u72 72) u112 112),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6008,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2708 113),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3741⟩,⟨⟨Z969,Z5419,Z969,Z969⟩,⟨(R Z1843 u44 44),Z6564,(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2978,(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4507,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,(R Z5581 u120 120),Z1181,Z1181⟩,⟨Z2231,Z7210,Z2231,Z2231⟩,Z3209⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4720 u120 120),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1411 u92 92),(R (R Z5734 u96 96) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2558 113),(R (R Z7638 u24 24) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩,⟨⟨(R u76 Z593 76),(R Z4886 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6144 u44 44) u108 108),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R Z2784 u102 102) u120 120),Z3800⟩,⟨⟨Z999,Z5447,Z999,Z999⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6660,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,Z2999,Z4266⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4539 u96 96) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),(R Z5607 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2323 109),(R Z7341 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z354,(R Z4800 u72 72),Z354,Z354⟩,⟨(R u29 Z1470 29),(R Z5751 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3582⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5316 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u38 Z1730 38),(R Z6408 u92 92),(R u38 Z1730 38),(R u38 Z1730 38)⟩,Z2841,Z3873⟩,⟨⟨(R Z1036 u92 92),(R Z5489 u112 112),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u103 Z2016 103),(R Z6805 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3037,Z4347⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4654 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,(R Z5656 u96 96),Z1330,Z1330⟩,⟨(R u113 Z2507 113),(R Z7516 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3337⟩,⟨⟨(R u14 Z465 14),(R (R Z4821 u72 72) u112 112),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1497 93),(R Z5856 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2651,(R (R Z7731 u64 64) u92 92),Z2651,Z2651⟩,Z3644⟩,⟨⟨Z926,(R (R Z5369 u96 96) u120 120),Z926,Z926⟩,⟨(R u103 Z1797 103),(R Z6488 u24 24),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2946,(R Z3986 u72 72)⟩,⟨⟨(R u93 Z1088 93),(R Z5517 u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2048,(R (R Z6841 u44 44) u108 108),Z2048,Z2048⟩,(R (R Z3073 u44 44) u64 64),(R Z4407 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4476,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,Z5550,Z1148,Z1148⟩,⟨(R Z2184 u108 108),(R (R Z6991 u64 64) u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3158⟩,⟨⟨Z247,(R Z4702 u112 112),Z247,Z247⟩,⟨Z1383,(R Z5700 u112 112),Z1383,Z1383⟩,⟨(R u49 Z2530 49),(R (R (R Z7581 u44 44) u92 92) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3454⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4852 u72 72) u96 96),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u29 Z1557 29),(R Z6028 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2734,(R Z7836 u64 64),Z2734,Z2734⟩,Z3760⟩,⟨⟨Z980,(R Z5427 u120 120),Z980,Z980⟩,⟨Z1851,Z6596,Z1851,Z1851⟩,Z2985,(R (R Z4036 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4515 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1195,Z5586,Z1195,Z1195⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7237 u24 24) u64 64),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R Z3235 u64 64)⟩,⟨⟨Z300,Z4731,Z300,Z300⟩,⟨Z1417,(R (R Z5739 u96 96) u120 120),Z1417,Z1417⟩,⟨(R u49 Z2577 49),(R (R (R Z7642 u24 24) u64 64) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3531⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4893 u72 72),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6228,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2791,Z3826⟩,⟨⟨Z1009,Z5452,Z1009,Z1009⟩,⟨(R u38 Z1937 38),(R Z6700 u64 64),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3009,(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4548 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),Z5615,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R Z7370 u44 44) u108 108),(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4807 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1476 29),Z5777,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2616 113),(R Z7679 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5324,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z6428,Z1754,Z1754⟩,(R (R Z2864 u24 24) u64 64),Z3877⟩,⟨⟨(R Z1041 u92 92),(R Z5495 u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6812,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z3044,Z4366⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,(R Z5660 u96 96),Z1353,Z1353⟩,⟨(R u113 Z2511 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3357⟩,⟨⟨(R Z483 u12 12),(R Z4825 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1502 29),(R (R Z5863 u112 112) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2664,(R (R Z7741 u44 44) u108 108),Z2664,Z2664⟩,Z3654⟩,⟨⟨Z932,(R Z5378 u120 120),Z932,Z932⟩,⟨Z1818,(R (R (R Z6508 u44 44) u92 92) u108 108),Z1818,Z1818⟩,Z2953,(R Z3998 u72 72)⟩,⟨⟨(R Z1116 u24 24),Z5522,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3079,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4492,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z5571,Z1167,Z1167⟩,⟨(R Z2188 u108 108),(R Z7096 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3195⟩,⟨⟨(R u14 Z258 14),(R Z4709 u120 120),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1401,(R Z5710 u96 96),Z1401,Z1401⟩,⟨(R u113 Z2550 113),Z7589,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3488⟩,⟨⟨(R u76 Z547 76),(R (R Z4856 u72 72) u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1590 93),Z6064,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2749,Z3764⟩,⟨⟨Z986,(R Z5432 u96 96),Z986,Z986⟩,⟨Z1860,Z6612,Z1860,Z1860⟩,Z2989,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4529 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1199,(R Z5594 u120 120),Z1199,Z1199⟩,⟨(R u45 Z2303 45),(R Z7264 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3246⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z4786 u72 72),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1424,(R (R (R Z5743 u96 96) u112 112) u120 120),Z1424,Z1424⟩,⟨(R u49 Z2588 49),(R (R (R Z7653 u24 24) u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3538⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R Z4897 u72 72) u112 112),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6260,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u103 Z2827 103),Z3835⟩,⟨⟨Z1018,(R Z5458 u96 96),Z1018,Z1018⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z6736 u24 24),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,Z3028,(R Z4299 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4568,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1309,(R Z5639 u120 120),Z1309,Z1309⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z7495,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3321⟩,⟨⟨(R u1 Z408 1),(R Z4811 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),Z5788,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2633,(R (R (R Z7698 u44 44) u92 92) u108 108),Z2633,Z2633⟩,Z3616⟩,⟨⟨Z906,(R Z5335 u112 112),Z906,Z906⟩,⟨(R Z1761 u102 102),(R Z6448 u64 64),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2916,Z3881⟩,⟨⟨(R u29 Z1056 29),(R Z5501 u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2030,(R (R (R Z6822 u24 24) u44 44) u108 108),Z2030,Z2030⟩,Z3049,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4680 u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1357 u92 92),(R Z5668 u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2515 113),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3392⟩,⟨⟨(R u76 Z500 76),(R (R Z4833 u72 72) u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5868 u112 112),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2674,(R Z7767 u64 64),Z2674,Z2674⟩,Z3677⟩,⟨⟨Z941,(R Z5404 u120 120),Z941,Z941⟩,⟨Z1824,(R (R Z6532 u64 64) u92 92),Z1824,Z1824⟩,Z2962,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z1122,Z5529,Z1122,Z1122⟩,⟨(R u109 Z2110 109),(R Z6905 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3101 u92 92) u108 108),Z4442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4458,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1140,(R Z5536 u96 96),Z1140,Z1140⟩,⟨(R u109 Z2128 109),(R Z6959 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u76 Z182 76),Z4692,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1368,(R Z5689 u120 120),Z1368,Z1368⟩,⟨(R u113 Z2521 113),(R (R (R Z7571 u24 24) u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3401⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4838 u72 72) u96 96),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1531 93),Z5992,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2682 49),(R (R Z7799 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3716⟩,⟨⟨Z960,(R Z5413 u120 120),Z960,Z960⟩,⟨Z1834,Z6552,Z1834,Z1834⟩,Z2973,(R Z4023 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4500 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1173 u24 24),(R Z5578 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2212 u44 44),(R (R Z7127 u64 64) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3206⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R Z4715 u120 120),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R Z1408 u92 92),(R Z5716 u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2555 113),(R (R Z7635 u24 24) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3500⟩,⟨⟨(R u79 Z556 79),(R Z4867 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6084,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R (R Z2781 u102 102) u120 120),Z3793⟩,⟨⟨Z993,Z5441,Z993,Z993⟩,⟨(R Z1869 u108 108),(R (R Z6648 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2994,Z4254⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4535 u96 96) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R Z5604 u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2315 109),Z7323,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u79 Z343 79),(R Z4796 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1438 u12 12),(R (R Z5748 u96 96) u120 120),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u113 Z2603 113),(R (R (R Z7669 u24 24) u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3574⟩,⟨⟨Z830,(R Z4902 u72 72),Z830,Z830⟩,⟨(R u38 Z1723 38),(R Z6292 u64 64),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u103 Z2832 103),Z3864⟩,⟨⟨Z1027,(R Z5463 u96 96),Z1027,Z1027⟩,⟨(R u103 Z2009 103),(R Z6794 u24 24),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3033,Z4322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4650,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,(R Z5648 u120 120),Z1323,Z1323⟩,⟨(R u49 Z2492 49),(R Z7509 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3331⟩,⟨⟨(R u65 Z447 65),(R Z4816 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1492 93),(R Z5849 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2648,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z2648,Z2648⟩,Z3633⟩,⟨⟨Z922,(R Z5363 u96 96),Z922,Z922⟩,⟨Z1789,(R Z6464 u24 24),Z1789,Z1789⟩,(R u113 Z2934 113),Z3886⟩,⟨⟨(R u93 Z1077 93),Z5509,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z2045 38),(R (R Z6828 u24 24) u64 64),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3056,(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4467,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1145,(R Z5540 u96 96),Z1145,Z1145⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6978 u24 24),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z221 65),(R Z4697 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,Z5697,Z1380,Z1380⟩,⟨(R u49 Z2525 49),(R Z7575 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3428⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4845 u72 72) u120 120),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1553,Z6012,Z1553,Z1553⟩,⟨(R u113 Z2713 113),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩,⟨⟨Z970,(R Z5420 u96 96),Z970,Z970⟩,⟨Z1845,(R (R Z6576 u44 44) u108 108),Z1845,Z1845⟩,Z2979,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨Z35,Z4508,Z35,Z35⟩,⟨Z1184,(R Z5582 u120 120),Z1184,Z1184⟩,⟨Z2235,(R Z7216 u92 92),Z2235,Z2235⟩,Z3211⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4722,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1412,(R Z5735 u96 96),Z1412,Z1412⟩,⟨Z2574,(R (R Z7639 u24 24) u92 92),Z2574,Z2574⟩,Z3512⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4888 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6152,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R Z2785 u102 102),Z3801⟩,⟨⟨Z1003,Z5448,Z1003,Z1003⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6668,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3003,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4543 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),(R Z5612 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z7346 u44 44) u92 92) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z357,(R Z4801 u72 72),Z357,Z357⟩,⟨(R u29 Z1472 29),(R Z5752 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2613 113),(R Z7674 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3585⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5317,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z6412,Z1736,Z1736⟩,Z2843,Z3874⟩,⟨⟨(R Z1037 u92 92),(R Z5490 u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u103 Z2019 103),(R Z6806 u24 24),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3038,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4656 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1332,(R Z5657 u96 96),Z1332,Z1332⟩,⟨(R u113 Z2508 113),(R Z7519 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3339⟩,⟨⟨(R u14 Z466 14),(R (R Z4822 u72 72) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5858 u120 120),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2652,(R (R Z7732 u64 64) u92 92),Z2652,Z2652⟩,Z3647⟩,⟨⟨Z927,(R Z5371 u96 96),Z927,Z927⟩,⟨(R u103 Z1808 103),(R (R Z6491 u24 24) u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2949,(R Z3990 u72 72)⟩,⟨⟨Z1091,Z5519,Z1091,Z1091⟩,⟨Z2049,(R (R Z6849 u44 44) u108 108),Z2049,Z2049⟩,(R Z3074 u64 64),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4486,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R Z5567 u112 112),Z1160,Z1160⟩,⟨(R Z2185 u108 108),(R (R Z6994 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u14 Z249 14),(R Z4704 u112 112),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1384,(R Z5701 u112 112),Z1384,Z1384⟩,⟨(R u49 Z2531 49),(R Z7582 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3455⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4853 u72 72) u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1564 29),(R Z6055 u24 24),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u38 Z2737 38),Z3761⟩,⟨⟨Z983,Z5428,Z983,Z983⟩,⟨Z1854,(R Z6599 u64 64),Z1854,Z1854⟩,Z2986,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4516 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1196,(R Z5587 u96 96),Z1196,Z1196⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7247 u64 64) u92 92),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3237⟩,⟨⟨Z303,Z4732,Z303,Z303⟩,⟨Z1418,(R Z5740 u96 96),Z1418,Z1418⟩,⟨(R u49 Z2578 49),(R Z7644 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3533⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R Z4894 u72 72) u112 112) u120 120),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6244,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2794,Z3827⟩,⟨⟨(R Z1014 u24 24),Z5453,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u38 Z1940 38),Z6704,(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z3011,(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4550 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1299 93),(R Z5633 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3318⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4808 u72 72) u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),(R Z5782 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2617 113),(R (R Z7681 u24 24) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3613⟩,⟨⟨Z883,Z5326,Z883,Z883⟩,⟨Z1758,Z6432,Z1758,Z1758⟩,(R (R Z2865 u24 24) u64 64),Z3878⟩,⟨⟨Z1042,Z5497,Z1042,Z1042⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6817 u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z3046,Z4371⟩⟩,⟨⟨⟨Z141,Z4670,Z141,Z141⟩,⟨(R Z1354 u92 92),(R Z5661 u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2512 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3359⟩,⟨⟨(R u76 Z488 76),(R Z4826 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5865 u112 112) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2668,(R (R Z7748 u44 44) u108 108),Z2668,Z2668⟩,Z3656⟩,⟨⟨Z933,Z5380,Z933,Z933⟩,⟨Z1819,(R Z6512 u92 92),Z1819,Z1819⟩,Z2958,(R Z3999 u72 72)⟩,⟨⟨(R Z1118 u24 24),Z5526,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z2089 45),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3080,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4494 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1169 u24 24),(R Z5573 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2189,(R (R Z7107 u24 24) u92 92),Z2189,Z2189⟩,Z3196⟩,⟨⟨(R u14 Z261 14),(R Z4710 u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1402,(R (R Z5712 u96 96) u112 112),Z1402,Z1402⟩,⟨(R u113 Z2551 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3489⟩,⟨⟨(R u76 Z548 76),(R (R Z4857 u72 72) u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6068,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u38 Z2750 38),Z3765⟩,⟨⟨Z988,Z5433,Z988,Z988⟩,⟨Z1863,(R (R Z6632 u44 44) u108 108),Z1863,Z1863⟩,Z2990,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4530 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R Z5598 u96 96),Z1200,Z1200⟩,⟨(R u45 Z2304 45),(R (R Z7265 u44 44) u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3255⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R Z4787 u72 72),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1426,(R (R Z5744 u96 96) u112 112),Z1426,Z1426⟩,⟨(R u49 Z2589 49),(R (R (R Z7660 u24 24) u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3540⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4898 u72 72) u120 120),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6268 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2828,Z3847⟩,⟨⟨Z1019,(R (R Z5459 u96 96) u112 112),Z1019,Z1019⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z6763 u64 64),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,Z3029,Z4306⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4575 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1315,(R (R Z5643 u112 112) u120 120),Z1315,Z1315⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z7500 u64 64),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3323⟩,⟨⟨(R Z429 u13 13),(R Z4812 u72 72),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1486 93),(R Z5839 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2639,(R (R (R Z7705 u44 44) u92 92) u108 108),Z2639,Z2639⟩,Z3617⟩,⟨⟨Z907,(R Z5347 u112 112),Z907,Z907⟩,⟨(R Z1763 u102 102),(R (R Z6451 u24 24) u92 92),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u113 Z2921 113),Z3882⟩,⟨⟨(R u29 Z1057 29),(R Z5502 u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u38 Z2041 38),(R Z6823 u24 24),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3050,Z4384⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4686,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1358,Z5669,Z1358,Z1358⟩,⟨(R u113 Z2516 113),(R Z7556 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3393⟩,⟨⟨(R u76 Z501 76),(R (R Z4834 u72 72) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1507 29),Z5956,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2675 u120 120),(R (R Z7769 u44 44) u108 108),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3679⟩,⟨⟨Z944,(R (R Z5408 u112 112) u120 120),Z944,Z944⟩,⟨Z1825,Z6536,Z1825,Z1825⟩,Z2964,(R (R Z4007 u72 72) u96 96)⟩,⟨⟨Z1124,Z5530,Z1124,Z1124⟩,⟨(R u109 Z2115 109),(R Z6920 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z3102 u92 92) u108 108),Z4446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4462,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1142,(R (R Z5537 u96 96) u112 112),Z1142,Z1142⟩,⟨Z2133,(R (R Z6971 u24 24) u92 92),Z2133,Z2133⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z183,(R (R Z4694 u112 112) u120 120),Z183,Z183⟩,⟨Z1369,Z5692,Z1369,Z1369⟩,⟨Z2522,(R Z7572 u24 24),Z2522,Z2522⟩,Z3412⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R Z4839 u72 72),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨(R u93 Z1533 93),Z5996,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2688 49),(R (R Z7800 u44 44) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3733⟩,⟨⟨Z967,(R Z5414 u120 120),Z967,Z967⟩,⟨Z1837,Z6556,Z1837,Z1837⟩,Z2975,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4504,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1178,(R Z5579 u112 112),Z1178,Z1178⟩,⟨(R Z2213 u44 44),(R (R (R Z7157 u44 44) u64 64) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3207⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4718 u120 120),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1409 u92 92),(R Z5732 u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7636 u24 24) u44 44) u92 92) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3503⟩,⟨⟨(R u79 Z557 79),(R (R Z4884 u72 72) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6092,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R Z2782 u120 120),Z3794⟩,⟨⟨Z997,Z5442,Z997,Z997⟩,⟨(R Z1870 u108 108),(R (R (R Z6652 u44 44) u64 64) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2996,Z4258⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4536 u96 96) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,(R Z5605 u96 96),Z1254,Z1254⟩,⟨(R u109 Z2316 109),(R (R Z7332 u24 24) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4798 u72 72),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u29 Z1468 29),(R (R Z5749 u96 96) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2604 113),(R (R (R Z7670 u24 24) u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4903 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1727,(R Z6400 u64 64),Z1727,Z1727⟩,(R u103 Z2833 103),Z3866⟩,⟨⟨Z1028,Z5466,Z1028,Z1028⟩,⟨(R u103 Z2010 103),(R Z6795 u92 92),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3034,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,(R Z5649 u120 120),Z1327,Z1327⟩,⟨(R u49 Z2505 49),(R (R Z7511 u24 24) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3333⟩,⟨⟨(R Z455 u77 77),(R Z4819 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1493 93),(R Z5854 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2649,(R (R Z7722 u64 64) u92 92),Z2649,Z2649⟩,Z3641⟩,⟨⟨Z923,(R Z5366 u96 96),Z923,Z923⟩,⟨(R Z1791 u39 39),(R (R (R Z6468 u24 24) u44 44) u108 108),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2939 113),Z3947⟩,⟨⟨(R u93 Z1082 93),(R Z5510 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u38 Z2046 38),(R Z6833 u92 92),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3061,(R Z4403 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4470 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,(R Z5541 u96 96),Z1146,Z1146⟩,⟨Z2182,(R (R Z6981 u24 24) u64 64),Z2182,Z2182⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z232 65),(R Z4699 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,(R (R Z5698 u112 112) u120 120),Z1381,Z1381⟩,⟨(R u49 Z2526 49),(R Z7576 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3451⟩,⟨⟨(R u76 Z541 76),(R Z4846 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1554 29),Z6016,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2720 113),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3758⟩,⟨⟨Z971,Z5424,Z971,Z971⟩,⟨Z1848,Z6580,Z1848,Z1848⟩,Z2983,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4510,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,(R Z5583 u120 120),Z1186,Z1186⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7227 u24 24) u92 92),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4727,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1414,(R Z5737 u96 96),Z1414,Z1414⟩,⟨Z2575,(R (R Z7640 u24 24) u92 92),Z2575,Z2575⟩,Z3521⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4889 u72 72) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6187 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R (R Z2786 u102 102) u120 120),Z3820⟩,⟨⟨Z1004,(R Z5449 u112 112),Z1004,Z1004⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6672 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3005,Z4286⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4546 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),(R Z5613 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z7352 u64 64) u92 92),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z360,(R (R Z4802 u72 72) u96 96),Z360,Z360⟩,⟨(R u29 Z1473 29),(R Z5770 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2614 113),(R Z7676 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5322 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,Z6416,Z1752,Z1752⟩,Z2852,Z3875⟩,⟨⟨(R Z1039 u92 92),Z5491,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2022 103),(R Z6807 u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3042,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4659 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1342,(R (R Z5658 u96 96) u112 112),Z1342,Z1342⟩,⟨(R u113 Z2509 113),(R Z7520 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3351⟩,⟨⟨(R u14 Z476 14),(R Z4823 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1500,(R Z5859 u120 120),Z1500,Z1500⟩,⟨Z2662,(R (R Z7734 u44 44) u108 108),Z2662,Z2662⟩,Z3649⟩,⟨⟨Z930,(R Z5372 u96 96),Z930,Z930⟩,⟨(R u103 Z1809 103),(R (R Z6492 u24 24) u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2950,(R Z3994 u72 72)⟩,⟨⟨Z1095,Z5520,Z1095,Z1095⟩,⟨Z2050,(R Z6855 u64 64),Z2050,Z2050⟩,(R (R Z3075 u44 44) u64 64),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,(R Z5568 u120 120),Z1161,Z1161⟩,⟨(R Z2186 u108 108),(R (R Z7019 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u14 Z255 14),(R Z4706 u112 112),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1385,(R Z5704 u120 120),Z1385,Z1385⟩,⟨(R u49 Z2532 49),(R Z7585 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3456⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u29 Z1566 29),(R Z6056 u24 24),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u38 Z2746 38),Z3762⟩,⟨⟨Z984,Z5429,Z984,Z984⟩,⟨Z1856,(R Z6600 u64 64),Z1856,Z1856⟩,Z2987,(R Z4039 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4527 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1197,Z5588,Z1197,Z1197⟩,⟨(R Z2241 u111 111),(R (R Z7250 u44 44) u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3242⟩,⟨⟨Z306,(R Z4784 u72 72),Z306,Z306⟩,⟨Z1420,(R Z5741 u96 96),Z1420,Z1420⟩,⟨(R u49 Z2579 49),(R (R (R Z7645 u24 24) u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3534⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R Z4895 u72 72) u112 112),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6248 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2796,Z3829⟩,⟨⟨(R Z1015 u24 24),(R Z5454 u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u38 Z1943 38),(R Z6712 u64 64),(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3018,(R Z4297 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4551 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,(R Z5634 u120 120),Z1304,Z1304⟩,⟨(R u45 Z2385 45),(R Z7489 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3319⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4809 u72 72) u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5784 u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2626,(R (R Z7686 u24 24) u64 64),Z2626,Z2626⟩,Z3614⟩,⟨⟨Z894,Z5328,Z894,Z894⟩,⟨(R Z1759 u102 102),Z6436,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R Z2866 u24 24) u64 64),Z3879⟩,⟨⟨(R u29 Z1044 29),(R (R Z5499 u112 112) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6818 u24 24) u92 92),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z3047,Z4374⟩⟩,⟨⟨⟨Z160,Z4671,Z160,Z160⟩,⟨(R Z1355 u92 92),(R Z5662 u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2513 113),(R Z7538 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3382⟩,⟨⟨(R u76 Z489 76),(R (R Z4827 u72 72) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1504 29),(R Z5866 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2669,(R (R Z7752 u44 44) u108 108),Z2669,Z2669⟩,Z3672⟩,⟨⟨Z934,(R Z5398 u112 112),Z934,Z934⟩,⟨Z1821,(R Z6516 u92 92),Z1821,Z1821⟩,Z2959,(R Z4002 u72 72)⟩,⟨⟨(R Z1119 u24 24),(R Z5527 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z2095 45),(R Z6873 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3083,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4496 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),Z5575,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2209,(R Z7110 u24 24),Z2209,Z2209⟩,Z3198⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(R Z4711 u120 120),(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1404,(R (R Z5713 u96 96) u120 120),Z1404,Z1404⟩,⟨(R u113 Z2552 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3493⟩,⟨⟨(R u79 Z550 79),(R (R Z4858 u72 72) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1592 93),Z6072,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u38 Z2754 38),Z3767⟩,⟨⟨Z989,Z5436,Z989,Z989⟩,⟨(R Z1865 u108 108),(R (R Z6636 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2991,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4531 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1228,(R Z5601 u96 96),Z1228,Z1228⟩,⟨(R u45 Z2306 45),(R (R Z7275 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u79 Z340 79),(R (R Z4788 u72 72) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1428,(R (R Z5745 u96 96) u112 112),Z1428,Z1428⟩,⟨(R u49 Z2590 49),(R (R Z7666 u24 24) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3564⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4899 u72 72) u120 120),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6272,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u103 Z2829 103),Z3854⟩,⟨⟨Z1021,(R (R Z5460 u96 96) u120 120),Z1021,Z1021⟩,⟨(R (R u38 Z1950 38) u46 46),Z6766,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,Z3030,Z4310⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4584,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1317,(R Z5644 u112 112),Z1317,Z1317⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z7501 u24 24) u92 92),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3325⟩,⟨⟨(R u65 Z440 65),(R Z4813 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),(R Z5844 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2645,(R (R (R Z7712 u44 44) u92 92) u108 108),Z2645,Z2645⟩,Z3618⟩,⟨⟨Z908,(R Z5348 u120 120),Z908,Z908⟩,⟨Z1765,(R (R Z6452 u24 24) u92 92),Z1765,Z1765⟩,(R u113 Z2927 113),Z3883⟩,⟨⟨Z1065,(R Z5505 u120 120),Z1065,Z1065⟩,⟨(R u38 Z2042 38),(R Z6825 u24 24),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z3051,Z4394⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4687,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1359 u92 92),Z5670,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2517 113),(R Z7560 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3395⟩,⟨⟨(R Z510 u78 78),(R Z4835 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5968,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2676 u120 120),(R (R Z7776 u44 44) u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3708⟩,⟨⟨Z953,(R Z5409 u112 112),Z953,Z953⟩,⟨Z1828,Z6540,Z1828,Z1828⟩,Z2965,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z1133,Z5531,Z1133,Z1133⟩,⟨(R u109 Z2116 109),(R Z6947 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z3103 u92 92) u108 108),Z4447⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23894 ok23894)
