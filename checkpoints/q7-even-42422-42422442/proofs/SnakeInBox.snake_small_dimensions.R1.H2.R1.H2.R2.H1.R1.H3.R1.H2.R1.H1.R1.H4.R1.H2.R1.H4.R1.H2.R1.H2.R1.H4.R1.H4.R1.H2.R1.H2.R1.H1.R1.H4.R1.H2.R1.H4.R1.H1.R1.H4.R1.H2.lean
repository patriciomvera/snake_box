import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s17480 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1062934734143586324) (lf 90119) (lf 90119)) (node (lf 7046750217) (lf 7674737337554715590692) (lf 7046750217) (lf 7046750217)) (lf 59928820162629) (lf 3506485)) (node (node (lf 24740957921293) (lf 882806692436803640) (lf 24740957921293) (lf 24740957921293)) (lf 131403519221927) (lf 843811) (lf 12886237208)) (node (node (lf 97316511015053) (lf 7674584199774221926408) (lf 97316511015053) (lf 97316511015053)) (lf 65424633159703) (lf 130307430383788) (lf 11543085080)) (node (node (lf 1269907) (lf 9076861015148939018260) (lf 1269907) (lf 1269907)) (lf 12684992669) (lf 1711431637323710524) (lf 738675560167014408))) (node (node (node (lf 7158066364012550996100) (lf 108862053597216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 8707691956389057855526) (lf 3020251147) (lf 3020251147)) (lf 8707854109071898083468) (lf 3342661)) (node (node (lf 95118293049477) (lf 1062957274601717828) (lf 95118293049477) (lf 95118293049477)) (lf 401455) (lf 7315726437) (lf 13087522846)) (node (node (lf 12013707411) (lf 8560172030501967134728) (lf 12013707411) (lf 12013707411)) (lf 135801968320663) (lf 909417) (lf 98966515908636)) (node (node (lf 86441664369572614550798358) (lf 7674638250666331865110) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557171377) (lf 3178761) (lf 1130533257969762312))) (node (node (node (lf 13221798021) (lf 1071946881670430756) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 9076861034940148318264) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 46734814781461) (lf 3424597)) (node (node (lf 87420906365067) (lf 1071971070926241872) (lf 87420906365067) (lf 87420906365067)) (lf 1466419) (lf 7449927719) (lf 139651668533324)) (node (node (lf 85771907383428) (lf 675618011578810382) (lf 85771907383428) (lf 85771907383428)) (lf 105565532897460) (lf 7986913395) (lf 12886310956)) (node (node (lf 1400995) (lf 1044925280483049504) (lf 1400995) (lf 1400995)) (lf 11953940561512599404548) (lf 3424537) (lf 1130531059214909452))) (node (node (node (lf 13355835527) (lf 828759098861748272) (lf 13355835527) (lf 13355835527)) (lf 8707655931444491223180) (lf 1826971) (lf 3309941)) (node (node (lf 26939175854093) (lf 1130538762238869612) (lf 26939175854093) (lf 26939175854093)) (lf 101716973740197) (lf 1925227) (lf 86871082516496)) (node (node (lf 100066162565266) (lf 6789194530728616263694) (lf 100066162565266) (lf 100066162565266)) (lf 1466523) (lf 16577880247) (lf 12886392886)) (node (node (lf 100617059360903) (lf 1062963868517138464) (lf 100617059360903) (lf 100617059360903)) (lf 15637995657) (lf 3375405) (lf 936833944174329870)))) (node (node (node (node (lf 1204357) (lf 792718756635082774) (lf 1204357) (lf 1204357)) (node (lf 3825508361) (lf 8781587017975575740452) (lf 3825508361) (lf 3825508361)) (lf 100344827939109294114947140) (lf 3473719)) (node (node (lf 81000833945388945089052676) (lf 1130517868027969592) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 131403384971431) (lf 1925349) (lf 548888)) (node (node (lf 114910844559501) (lf 6789149491433807593480) (lf 114910844559501) (lf 114910844559501)) (lf 93696104703966975552176150) (lf 140203773485231) (lf 100061195714584)) (node (node (lf 85837127663781805736280084) (lf 828744798566613014) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228243487) (lf 1148555359906676926) (lf 1130500272620437512))) (node (node (node (lf 4630585349) (lf 129752774836256) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 9076861025044543668262) (lf 11745468587) (lf 11745468587)) (lf 7449665551) (lf 3260743)) (node (node (lf 7526974222789667537028) (lf 1130517868967493702) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 3288702993) (lf 7852564549) (lf 13087637548)) (node (node (lf 1220629) (lf 9003056017858387312648) (lf 1220629) (lf 1220629)) (lf 9076626847213796245654) (lf 909361) (lf 10469687324)) (node (node (lf 855771350710796430) (lf 7231952421693516349462) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115624304816) (lf 3195149) (lf 698136016963354636))) (node (node (node (lf 1543577607) (lf 828753601303609382) (lf 1543577607) (lf 1543577607)) (node (lf 97318390292645) (lf 8781713142954398154832) (lf 97318390292645) (lf 97318390292645)) (lf 65426780905495) (lf 3490135)) (node (node (lf 96217938927759) (lf 1130538760359821392) (lf 96217938927759) (lf 96217938927759)) (lf 16308936883) (lf 16577798375) (lf 2080931)) (node (node (lf 1237015) (lf 738668406630514702) (lf 1237015) (lf 1237015)) (lf 417835) (lf 9224480056519836713138) (lf 17047060524)) (node (node (lf 99517413499013) (lf 936839987327189024) (lf 99517413499013) (lf 99517413499013)) (lf 1026932878448541828) (lf 3473693) (lf 698139315632504846))) (node (node (node (lf 1122313) (lf 891809493645049904) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 9224371956932425629850) (lf 3187075)) (node (node (lf 18143082815497) (lf 6051207670890045292552) (lf 18143082815497) (lf 18143082815497)) (lf 101716973625493) (lf 1941613) (lf 98965710602256)) (node (node (lf 18143619768341) (lf 6051207677487115059220) (lf 18143619768341) (lf 18143619768341)) (lf 9224227824150015983770) (lf 2023657) (lf 1572948)) (node (node (lf 1035923583015338118) (lf 7674593222366639472676) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1613961) (lf 3506477) (lf 1062934733740933134)))) (node (node (node (node (lf 1204359) (lf 1071941933532561430) (lf 1204359) (lf 1204359)) (node (lf 7046897713) (lf 8781695104366632828964) (lf 7046897713) (lf 7046897713)) (lf 130306960662733) (lf 3473723)) (node (node (lf 95117487743115) (lf 1071957876786708536) (lf 95117487743115) (lf 95117487743115)) (lf 8781505959783715651750) (lf 1925351) (lf 107212853379100)) (node (node (lf 7674638247921714299016) (lf 6789194527430081380360) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 135802102669491) (lf 131407344877742) (lf 17046339608)) (node (node (lf 846763051944411276) (lf 6493992586751244533782) (lf 846763051944411276) (lf 846763051944411276)) (lf 17114341567) (lf 3195139) (lf 1130511267736879112))) (node (node (node (lf 10000343173) (lf 792723704772952100) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 9003056039848619868208) (lf 15772016811) (lf 15772016811)) (lf 1712209) (lf 3391821)) (node (node (lf 7527046286980976582788) (lf 1130533262130511942) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 106114751783057) (lf 15906676933) (lf 12080930868)) (node (node (lf 29139004497941) (lf 6051207673089068548108) (lf 29139004497941) (lf 29139004497941)) (lf 3825655861) (lf 7315726385) (lf 98966650126366)) (node (node (lf 18144022470681) (lf 8707691947592964833302) (lf 18144022470681) (lf 18144022470681)) (lf 581699) (lf 3408145) (lf 1130494775330652172))) (node (node (node (lf 4764917767) (lf 1130512369261789222) (lf 4764917767) (lf 4764917767)) (node (lf 97318390243469) (lf 9076870070726705397868) (lf 97318390243469) (lf 97318390243469)) (lf 12765570287955020955674) (lf 3490139)) (node (node (lf 711647915559436422) (lf 1130534363923857512) (lf 711647915559436422) (lf 711647915559436422)) (lf 1482805) (lf 16040911047) (lf 783705503086870544)) (node (node (lf 47832447000599) (lf 936826793187606542) (lf 47832447000599) (lf 47832447000599)) (lf 1548459) (lf 7852433461) (lf 11677630510)) (node (node (lf 1026915284114751620) (lf 891809487940616224) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1630405) (lf 3440927) (lf 738675560569667598))) (node (node (node (lf 9731907717) (lf 1044931880975925296) (lf 9731907717) (lf 9731907717)) (lf 91277957880799342247591950) (lf 6241755165) (lf 3416479)) (node (node (lf 44533509398541) (lf 792708304429383688) (lf 44533509398541) (lf 44533509398541)) (lf 6936804533563976614036) (lf 7315497005) (lf 9664380944)) (node (node (lf 31338296188949) (lf 792714901499150356) (lf 31338296188949) (lf 31338296188949)) (lf 4094009373) (lf 16443580601) (lf 2080852)) (node (node (lf 3825524773) (lf 7674638258362913259556) (lf 3825524773) (lf 3825524773)) (lf 15638077577) (lf 3440943) (lf 698140415546802196)))) (node (node (node (node (lf 1335435) (lf 96767425511456) (lf 1335435) (lf 1335435)) (node (lf 10920940896786848202760) (lf 8560081975002093977638) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 8117504253868195217548) (lf 3178821)) (node (node (lf 95117487743109) (lf 936856485035114564) (lf 95117487743109) (lf 95117487743109)) (lf 3288719405) (lf 1990891) (lf 810737553727979550)) (node (node (lf 1204243) (lf 7674674271766769500168) (lf 1204243) (lf 1204243)) (lf 135802102669479) (lf 7449976937) (lf 86871887822876)) (node (node (lf 8117414155484147122316) (lf 8707601875600417259542) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12819226783) (lf 3326211) (lf 1130517864806744072))) (node (node (node (lf 11074117765) (lf 936838892849070116) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 8560226100085774745656) (lf 26941055082509) (lf 26941055082509)) (lf 5436448785) (lf 3359055)) (node (node (lf 3154255887) (lf 1044949473161969744) (lf 3154255887) (lf 3154255887)) (lf 97318457409680) (lf 9003074085041038983332) (lf 1572899)) (node (node (lf 46732801187861) (lf 936825693675978764) (lf 46732801187861) (lf 46732801187861)) (lf 106115288719541) (lf 860241) (lf 17046945822)) (node (node (lf 303139) (lf 747687700647411744) (lf 303139) (lf 303139)) (lf 1630403) (lf 3162391) (lf 1130512367516958732))) (node (node (node (lf 11208302727) (lf 1130531060959739942) (lf 11208302727) (lf 11208302727)) (lf 130304007577741) (lf 1810587) (lf 3309923)) (node (node (lf 783713206178758790) (lf 1071986464089030764) (lf 783713206178758790) (lf 783713206178758790)) (lf 93089501971846011145191444) (lf 15503777959) (lf 7526974222785304559632)) (node (node (lf 100615985488019) (lf 7674584203072756809742) (lf 100615985488019) (lf 100615985488019)) (lf 1564843) (lf 2023543) (lf 112162266251316)) (node (node (lf 3691372583) (lf 1107982273275625504) (lf 3691372583) (lf 3691372583)) (lf 15638077639) (lf 3375401) (lf 882790748645785614))) (node (node (node (lf 9597722763) (lf 1071953478740197424) (lf 9597722763) (lf 9597722763)) (lf 97318524510351) (lf 778327) (lf 918841536031588368)) (node (node (lf 82209907429036952849072140) (lf 1062924286098145288) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 9002857884217955877012) (lf 130307833233580) (lf 10469212184)) (node (node (lf 237595) (lf 8781388850795878055956) (lf 237595) (lf 237595)) (lf 12953559213) (lf 2089211) (lf 698139315229851656)) (node (node (lf 3288653833) (lf 8560118002699601379364) (lf 3288653833) (lf 3288653833)) (lf 15772262603) (lf 3375413) (lf 891797948303196180))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1130534358286712852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606693) (lf 8560181053094384680996) (lf 3825606693) (lf 3825606693)) (lf 44535388872717) (lf 3359031)) (node (node (lf 42333143965709) (lf 891813891691561016) (lf 42333143965709) (lf 42333143965709)) (lf 105015240155279) (lf 942115) (lf 112163272884248)) (node (node (lf 97316511015049) (lf 8560027915313891016712) (lf 97316511015049) (lf 97316511015049)) (lf 93694038668630720082395158) (lf 1957999) (lf 95663149137944)) (node (node (lf 1269899) (lf 738672804677025814) (lf 1269899) (lf 1269899)) (lf 864795044384964764) (lf 140204310388927) (lf 747682759421771784))) (node (node (node (lf 1089541) (lf 114359611818016) (lf 1089541) (lf 1089541)) (node (lf 7181017131) (lf 8560226090190170095654) (lf 7181017131) (lf 7181017131)) (lf 7449747527) (lf 3162439)) (node (node (lf 112711552835717) (lf 1130533261996294212) (lf 112711552835717) (lf 112711552835717)) (lf 3288719377) (lf 7852597349) (lf 918828892922937388)) (node (node (lf 12013723795) (lf 8707745983091911983112) (lf 12013723795) (lf 12013723795)) (lf 7010591510958326464662) (lf 7449944145) (lf 100066027552796)) (node (node (lf 86441664369572614550798350) (lf 8560081966206000955414) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 869299194305118384) (lf 3211529) (lf 1071941932593037320))) (node (node (node (lf 7231862348606289805445) (lf 792724797103849499) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421184014633310388236) (lf 9076861041537218084932) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 64327135043605) (lf 3490133)) (node (node (lf 96216999387275) (lf 1130534362313244752) (lf 96216999387275) (lf 96216999387275)) (lf 3691421747) (lf 7986798663) (lf 688195)) (node (node (lf 98966516703378) (lf 6051207674188580175886) (lf 98966516703378) (lf 98966516703378)) (lf 499755) (lf 7852679251) (lf 918828887621337132)) (node (node (lf 1466531) (lf 1062939679260966944) (lf 1466531) (lf 1466531)) (lf 11953940565910645915652) (lf 3375389) (lf 1062934733606715404))) (node (node (node (lf 11208417415) (lf 1130504673351368752) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488486540) (lf 1728667) (lf 3252619)) (node (node (lf 18143082831881) (lf 5534662808028219293704) (lf 18143082831881) (lf 18143082831881)) (lf 101716973740181) (lf 7449976939) (lf 7527046280379342618640)) (node (node (lf 100065692762246) (lf 8781587005880947834894) (lf 100065692762246) (lf 100065692762246)) (lf 1400987) (lf 17114783975) (lf 12214517814)) (node (node (lf 127005875364007) (lf 1062977062656868384) (lf 127005875364007) (lf 127005875364007)) (lf 1712325) (lf 3391789) (lf 1130517865209397262)))) (node (node (node (node (lf 1335429) (lf 891797948437413910) (lf 1335429) (lf 1335429)) (node (lf 7046897701) (lf 9002947946860493013028) (lf 7046897701) (lf 7046897701)) (lf 100344827939109294114947084) (lf 3506487)) (node (node (lf 81000834017446539126980612) (lf 1044936279022436408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 131403384971407) (lf 1990885) (lf 1597464)) (node (node (lf 114910844559497) (lf 7674593206973476683784) (lf 114910844559497) (lf 114910844559497)) (lf 93696104730989123407757334) (lf 140203773452463) (lf 12214255640)) (node (node (lf 85837127663781805736280076) (lf 936831191234117654) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12953575607) (lf 9408965512754617893054) (lf 828747552714588168))) (node (node (node (lf 4630618117) (lf 130852286480416) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 8560118009296671146032) (lf 11611234443) (lf 11611234443)) (lf 12322920488879407054918) (lf 3293511)) (node (node (lf 7527046280383705464964) (lf 1044943975603830854) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 401425) (lf 15906709733) (lf 810743601377476654)) (node (node (lf 15944596496403) (lf 8781713103371979554824) (lf 15944596496403) (lf 15944596496403)) (lf 9076653869361651826838) (lf 7449747505) (lf 17046929436)) (node (node (lf 999903581552459926) (lf 7305739397988488773654) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115624272048) (lf 3244301) (lf 85221546655756))) (node (node (node (lf 2617319431) (lf 882796796832153638) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 9076861048134287851600) (lf 97318390292621) (lf 97318390292621)) (lf 12618104422856248672326) (lf 3359067)) (node (node (lf 96217938911371) (lf 1062977065811017832) (lf 96217938911371) (lf 96217938911371)) (lf 12282388627) (lf 15638257863) (lf 2080835)) (node (node (lf 17044108140563) (lf 747675606019473422) (lf 17044108140563) (lf 17044108140563)) (lf 11584834534455200006170) (lf 2007157) (lf 98967723868206)) (node (node (lf 125906229502117) (lf 1044926379994693664) (lf 125906229502117) (lf 125906229502117)) (lf 12027736550504384708614) (lf 3490077) (lf 698140415144149006))) (node (node (node (lf 1677860873) (lf 1130512369932877872) (lf 1677860873) (lf 1677860873)) (lf 26941189316623) (lf 6241820749) (lf 3219847)) (node (node (lf 26939175837705) (lf 6789077433839769534472) (lf 26939175837705) (lf 26939175837705)) (lf 134702591025317) (lf 893005) (lf 100065222246416)) (node (node (lf 13745439023113) (lf 6493929535256949604372) (lf 13745439023113) (lf 13745439023113)) (lf 4094074925) (lf 16577798329) (lf 1572950)) (node (node (lf 1035927981061849222) (lf 8560036937906308562980) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15637979273) (lf 3522861) (lf 1130533258372415502)))) (node (node (node (node (lf 1335431) (lf 90170355646496) (lf 1335431) (lf 1335431)) (node (lf 7046832137) (lf 8781713118765142343716) (lf 7046832137) (lf 7046832137)) (lf 130306155323533) (lf 3506491)) (node (node (lf 112709673787531) (lf 1130534360702631992) (lf 112709673787531) (lf 112709673787531)) (lf 8781505959783715651726) (lf 1990887) (lf 10469269532)) (node (node (lf 936845489248256140) (lf 8560081958509419560968) (lf 936845489248256140) (lf 936845489248256140)) (lf 105015777091751) (lf 139654017663150) (lf 704536)) (node (node (lf 990878240020267148) (lf 6789140491931134230550) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819292335) (lf 3219847) (lf 891797947497889800))) (node (node (node (lf 11074084997) (lf 828752501791981604) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 8781713125362212110384) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 663629) (lf 3457357)) (node (node (lf 1171471) (lf 1071965573368102982) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 15906676901) (lf 13087703092)) (node (node (lf 46731190542357) (lf 6789077436038792790028) (lf 46731190542357) (lf 46731190542357)) (lf 31339772813337) (lf 893009) (lf 100066161770526)) (node (node (lf 18144022470673) (lf 8781478923887937257494) (lf 18144022470673) (lf 18144022470673)) (lf 614467) (lf 3440913) (lf 792718755963994124))) (node (node (node (lf 4765048839) (lf 936839992360697894) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577765) (lf 9076897092324469669996) (lf 130304007577765) (lf 130304007577765)) (lf 1827037) (lf 3318163)) (node (node (lf 783705509597364358) (lf 1130537662458789992) (lf 783705509597364358) (lf 783705509597364358)) (lf 31339638579237) (lf 16040911015) (lf 9663873040)) (node (node (lf 47832447049751) (lf 1044913185855111182) (lf 47832447049751) (lf 47832447049751)) (lf 1548443) (lf 13724904574675183108148) (lf 17047076910)) (node (node (lf 1026919682161262724) (lf 936845484885409824) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 15637995717) (lf 3473695) (lf 747682759824424974))) (node (node (node (lf 79174032212100) (lf 1130531061630828592) (lf 79174032212100) (lf 79174032212100)) (lf 91277957943850287122169870) (lf 761885) (lf 3441021)) (node (node (lf 26940249612297) (lf 828737101985218568) (lf 26940249612297) (lf 26940249612297)) (lf 9002857885867424759972) (lf 130307900154029) (lf 17046831120)) (node (node (lf 31337759285257) (lf 828743699054985236) (lf 31337759285257) (lf 31337759285257)) (lf 499757) (lf 2007225) (lf 2080854)) (node (node (lf 2617548809) (lf 8560081973902582349860) (lf 2617548809) (lf 2617548809)) (lf 1908873) (lf 3457327) (lf 738675560972320788)))) (node (node (node (node (lf 1597579) (lf 138000520839200) (lf 1597579) (lf 1597579)) (node (lf 10920940896786848186376) (lf 8707655927592038826022) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 8707800064226900869260) (lf 3195205)) (node (node (lf 95118293082253) (lf 1130517868833275972) (lf 95118293082253) (lf 95118293082253)) (lf 26941189365777) (lf 1925315) (lf 105564056305694)) (node (node (lf 1543675923) (lf 8560117987306438590472) (lf 1543675923) (lf 1543675923)) (lf 135802102669463) (lf 909421) (lf 7527046286976412385308)) (node (node (lf 18144022421519) (lf 6494001593950499291158) (lf 18144022421519) (lf 18144022421519)) (lf 17114325167) (lf 3482023) (lf 1044920334828765192))) (node (node (node (lf 13221601413) (lf 1130517866685792292) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 8707800052675719594040) (lf 59926672416805) (lf 59926672416805)) (lf 14027432081) (lf 3408207)) (node (node (lf 2080497675) (lf 1130531063778312272) (lf 2080497675) (lf 2080497675)) (lf 864788446912544912) (lf 7047274567) (lf 1573027)) (node (node (lf 99516339626131) (lf 7674584201973245181964) (lf 99516339626131) (lf 99516339626131)) (lf 12416639157) (lf 860209) (lf 95669054717996)) (node (node (lf 319523) (lf 792723697592205344) (lf 319523) (lf 319523)) (lf 1663171) (lf 3277079) (lf 936833944040112140))) (node (node (node (lf 13355786375) (lf 1062940781927301158) (lf 13355786375) (lf 13355786375)) (lf 130303739076749) (lf 1827027) (lf 3342691)) (node (node (lf 1187857) (lf 1130534364192292972) (lf 1187857) (lf 1187857)) (lf 93091568025198314593337380) (lf 1908841) (lf 85771570872336)) (node (node (lf 100615985488007) (lf 8560027918612425900046) (lf 100615985488007) (lf 100615985488007)) (lf 1564827) (lf 1684411689229664310) (lf 12080283700)) (node (node (lf 3154436103) (lf 1044936275599491104) (lf 3154436103) (lf 3154436103)) (lf 14027382921) (lf 3408169) (lf 1130511268139532302))) (node (node (node (lf 11476787339) (lf 1130534360165761072) (lf 11476787339) (lf 11476787339)) (lf 131403519221931) (lf 6376054815) (lf 10939924496)) (node (node (lf 82209907429036952849072136) (lf 6125057697579801018376) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 9002857885867424645268) (lf 1067481769849749676) (lf 139648445939736)) (node (node (lf 253979) (lf 6494001592850987663380) (lf 253979) (lf 253979)) (lf 12953559197) (lf 2056435) (lf 698140414741495816)) (node (node (lf 7046832167) (lf 8707691955289546227748) (lf 7046832167) (lf 7046832167)) (lf 13758980235) (lf 3391797) (lf 936833944576983060))))) (node (node (node (node (node (lf 1106053) (lf 738675561106538518) (lf 1106053) (lf 1106053)) (node (lf 3288637449) (lf 8560226089090658467876) (lf 3288637449) (lf 3288637449)) (lf 59928820162573) (lf 3408183)) (node (node (lf 42334217707533) (lf 1130512370469748792) (lf 42334217707533) (lf 42334217707533)) (lf 131404458762415) (lf 106994141370981130044981282) (lf 13086933016)) (node (node (lf 114910844559503) (lf 8707601867903835865096) (lf 114910844559503) (lf 114910844559503)) (lf 93696104730989123407855654) (lf 909419) (lf 11677319192)) (node (node (lf 1286173) (lf 747680004065984534) (lf 1286173) (lf 1286173)) (lf 4228309039) (lf 1148555360443678910) (lf 1130494775062216712))) (node (node (node (lf 872488965) (lf 138002668584992) (lf 872488965) (lf 872488965)) (node (lf 3154468875) (lf 8707908129171172032550) (lf 3154468875) (lf 3154468875)) (lf 5436399631) (lf 3211591)) (node (node (lf 112711552966797) (lf 1071964473856475204) (lf 112711552966797) (lf 112711552966797)) (lf 3288702993) (lf 7047258181) (lf 918841537910636588)) (node (node (lf 14161207443) (lf 8707800026287440527368) (lf 14161207443) (lf 14161207443)) (lf 9076653869361651925158) (lf 7449944113) (lf 12886179868)) (node (node (lf 86441664369572064459407374) (lf 8707655918795945803798) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 869299194305118384) (lf 3326217) (lf 1130534357481406472))) (node (node (node (lf 1105927) (lf 792724804284579878) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 8781713137456840015942) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12544308438262509879316) (lf 3408215)) (node (node (lf 87420906365063) (lf 1098992668690514000) (lf 87420906365063) (lf 87420906365063)) (lf 12282405043) (lf 7986798631) (lf 1597524)) (node (node (lf 98966046916740) (lf 6789077437138304417806) (lf 98966046916740) (lf 98966046916740)) (lf 516147) (lf 16577880275) (lf 112161729380396)) (node (node (lf 1351717) (lf 792724797103849504) (lf 1351717) (lf 1351717)) (lf 15369609413) (lf 3391773) (lf 1071941932861472780))) (node (node (node (lf 13355901063) (lf 882802294390292528) (lf 13355901063) (lf 13355901063)) (lf 8707709974640019669132) (lf 2056395) (lf 3309943)) (node (node (lf 26940249612303) (lf 639585916024897544) (lf 26940249612303) (lf 26940249612303)) (lf 103916265447589) (lf 16040960235) (lf 94567664025616)) (node (node (lf 100066162565254) (lf 8781713106670514438158) (lf 100066162565254) (lf 100066162565254)) (lf 2056363) (lf 17114783927) (lf 17047142454)) (node (node (lf 819750800901554310) (lf 6494001601647080685604) (lf 819750800901554310) (lf 819750800901554310)) (lf 14027366537) (lf 3440941) (lf 1044920335231418382)))) (node (node (node (node (lf 1597573) (lf 1044920335768289302) (lf 1597573) (lf 1597573)) (node (lf 7046733833) (lf 9076734923155465437220) (lf 7046733833) (lf 7046733833)) (lf 100344827939107644646129676) (lf 3359035)) (node (node (lf 81000834017453136398098436) (lf 1130531062167699512) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 131403384938639) (lf 1876163) (lf 105564056289308)) (node (node (lf 792713258540826760) (lf 8560036922513145774088) (lf 792713258540826760) (lf 792713258540826760)) (lf 93696104730988573316399126) (lf 139654017663206) (lf 1572888)) (node (node (lf 85837127663780156267462668) (lf 1044917583901622294) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12953575599) (lf 3162371) (lf 1130504670667014152))) (node (node (node (lf 4630683653) (lf 138004682096672) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 8707691961886615994416) (lf 15772000427) (lf 15772000427)) (lf 12322920488879407054862) (lf 3342663)) (node (node (lf 7527046286980976582794) (lf 1130531063107223622) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 106114751783085) (lf 15638241445) (lf 13087653934)) (node (node (lf 29138736029715) (lf 9003074032256896827400) (lf 29138736029715) (lf 29138736029715)) (lf 9076653868811560468630) (lf 893033) (lf 94568603549726)) (node (node (lf 999903581552459918) (lf 7674674279463350894614) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115490054320) (lf 3244303) (lf 738675560435449868))) (node (node (node (lf 4764803079) (lf 1130511269750145062) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577771) (lf 8781713156148537688168) (lf 130304007577771) (lf 130304007577771)) (lf 12617996332616565440534) (lf 3391835)) (node (node (lf 96217938911367) (lf 1130533264412213352) (lf 96217938911367) (lf 96217938911367)) (lf 16308953267) (lf 15638257831) (lf 2080963)) (node (node (lf 30238650343447) (lf 792711602964267022) (lf 30238650343447) (lf 30238650343447)) (lf 1564861) (lf 7852679221) (lf 100067235512366)) (node (node (lf 810742502000967812) (lf 1062940778772611104) (lf 810742502000967812) (lf 810742502000967812)) (lf 126457193447558) (lf 3359007) (lf 85221680873486))) (node (node (node (lf 9739988966106397196292) (lf 936845489918836784) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 91276186993368266130636814) (lf 761941) (lf 3375485)) (node (node (lf 44531361882121) (lf 738665108095631368) (lf 44531361882121) (lf 44531361882121)) (lf 134702591025301) (lf 892973) (lf 12886081552)) (node (node (lf 18143619768329) (lf 6789077440436839301140) (lf 18143619768329) (lf 18143619768329)) (lf 4094074909) (lf 2023609) (lf 2080960)) (node (node (lf 8486322024707295297670) (lf 8707610890496253411364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1908945) (lf 3359023) (lf 1071941932995690510)))) (node (node (node (node (lf 1597575) (lf 91269867290656) (lf 1597575) (lf 1597575)) (node (lf 7046897673) (lf 9076861023945032040484) (lf 7046897673) (lf 7046897673)) (lf 130305886822541) (lf 3350935)) (node (node (lf 112710479093899) (lf 891820488761327684) (lf 112710479093899) (lf 112710479093899)) (lf 8781505959233624260750) (lf 1892547) (lf 10940022812)) (node (node (lf 936845489248256136) (lf 8707655911099364409352) (lf 936845489248256136) (lf 936845489248256136)) (lf 135802505339063) (lf 139654017630382) (lf 2080792)) (node (node (lf 990895282651873428) (lf 7674584207470803320854) (lf 990895282651873428) (lf 990895282651873428)) (lf 12819292319) (lf 3293443) (lf 1130512367248523272))) (node (node (node (lf 13221568645) (lf 891802896575283236) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 9076861030542101807152) (lf 1417261) (lf 1417261)) (lf 5436448785) (lf 3490125)) (node (node (lf 25840603766799) (lf 1130534361642156102) (lf 25840603766799) (lf 25840603766799)) (lf 864788446912544912) (lf 16443547813) (lf 13087719478)) (node (node (lf 29138736029701) (lf 792710503452639244) (lf 29138736029701) (lf 29138736029701)) (lf 3825655833) (lf 892977) (lf 12886196254)) (node (node (lf 18144022437905) (lf 8781695096670051434518) (lf 18144022437905) (lf 18144022437905)) (lf 680003) (lf 3457297) (lf 1130500272888872972))) (node (node (node (lf 9597689991) (lf 1130517866820010022) (lf 9597689991) (lf 9597689991)) (lf 103915728511117) (lf 1810635) (lf 3514795)) (node (node (lf 783713206245908618) (lf 1108013062084804712) (lf 783713206245908618) (lf 783713206245908618)) (lf 64324987412517) (lf 16577781959) (lf 5829873768000938803216)) (node (node (lf 84023517438318590189256710) (lf 1062927584633028622) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 2056381) (lf 16443662517) (lf 100067638165556)) (node (node (lf 8412526040113556504708) (lf 1044931877552914464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13356277897) (lf 3490079) (lf 792718756098211854))) (node (node (node (lf 1138699) (lf 1062946279485440048) (lf 1138699) (lf 1138699)) (lf 91277957943850287122137102) (lf 14832738461) (lf 3473789)) (node (node (lf 44533509398537) (lf 936823494652723208) (lf 44533509398537) (lf 44533509398537)) (lf 9002857885867424759956) (lf 130307497500845) (lf 105563585478680)) (node (node (lf 31338296188937) (lf 6493992585651732906004) (lf 31338296188937) (lf 31338296188937)) (lf 499741) (lf 1908921) (lf 698134917183275016)) (node (node (lf 7046750245) (lf 8707655926492527198244) (lf 7046750245) (lf 7046750245)) (lf 1044949476048404616) (lf 3506479) (lf 747682760227078164)))) (node (node (node (node (lf 1335443) (lf 101165472088096) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 7674674288259443916838) (lf 1400875) (lf 1400875)) (lf 8707854109071898132620) (lf 3227973)) (node (node (lf 112710479126669) (lf 1044942876092203076) (lf 112710479126669) (lf 112710479126669)) (lf 3288719405) (lf 1925283) (lf 918841536971112478)) (node (node (lf 5570224147) (lf 8707691939896383438856) (lf 5570224147) (lf 5570224147)) (lf 135801968418967) (lf 7449976913) (lf 94568469331996)) (node (node (lf 86440483642843358226989070) (lf 6789149499130388987926) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 17114325151) (lf 3514795) (lf 1130531058946473992))) (node (node (node (lf 11074183301) (lf 1044925283906158628) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 8707908139066776682552) (lf 59926672416781) (lf 59926672416781)) (lf 14027423888) (lf 3457359)) (node (node (lf 3154370575) (lf 1062963871671484496) (lf 3154370575) (lf 3154370575)) (lf 105564995960976) (lf 7047274535) (lf 1597632)) (node (node (lf 99516339626117) (lf 8707691942095406694412) (lf 99516339626117) (lf 99516339626117)) (lf 12953526455) (lf 7047094321) (lf 98967589650476)) (node (node (lf 1351843) (lf 828752495148040224) (lf 1351843) (lf 1351843)) (lf 1728707) (lf 3375385) (lf 1130517865075179532))) (node (node (node (lf 10134610055) (lf 1130533259983028262) (lf 10134610055) (lf 10134610055)) (lf 6936768500368374268044) (lf 1827019) (lf 3285391)) (node (node (lf 9346855575561) (lf 1099008061853302892) (lf 9346855575561) (lf 9346855575561)) (lf 93091568025198314593337364) (lf 1908967) (lf 6420178585559972954128)) (node (node (lf 819742003734659206) (lf 8781388847497343172622) (lf 819742003734659206) (lf 819742003734659206)) (lf 2056383) (lf 13798700558169410289718) (lf 12080300084)) (node (node (lf 6912598055) (lf 1062950674377408544) (lf 6912598055) (lf 6912598055)) (lf 1908935) (lf 3424553) (lf 891797947900542990))) (node (node (node (lf 7453250302387237781643) (lf 1098975076504469552) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 105015240155303) (lf 778271) (lf 13087408144)) (node (node (lf 82209907429036952849055752) (lf 6493992579054663139336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1499191) (lf 130307833036972) (lf 105563719712792)) (node (node (lf 1286299) (lf 6789194534027151147028) (lf 1286299) (lf 1286299)) (lf 12685058221) (lf 2056427) (lf 85221278220296)) (node (node (lf 3825524745) (lf 8781478931584518651940) (lf 3825524745) (lf 3825524745)) (lf 15772246155) (lf 3424565) (lf 1130517865612050452))))) (node (node (node (node (node (lf 1138821) (lf 747682760361295894) (lf 1138821) (lf 1138821)) (node (lf 7046832165) (lf 8707800041680603316260) (lf 7046832165) (lf 7046832165)) (lf 59928551661581) (lf 3424567)) (node (node (lf 42334217805837) (lf 936849887965347896) (lf 42334217805837) (lf 42334217805837)) (lf 131403519221903) (lf 1892581) (lf 1335320)) (node (node (lf 97316510998665) (lf 6494001586253917896712) (lf 97316510998665) (lf 97316510998665)) (lf 93696104730989123407855638) (lf 909359) (lf 12080021528)) (node (node (lf 18143888187405) (lf 792716001010778134) (lf 18143888187405) (lf 18143888187405)) (lf 4228309023) (lf 1148555360443547838) (lf 792718755695558664))) (node (node (node (lf 1409359877) (lf 127553751547936) (lf 1409359877) (lf 1409359877)) (node (lf 7181033515) (lf 8781713119864653971494) (lf 7181033515) (lf 7181033515)) (lf 7449747471) (lf 3227975)) (node (node (lf 6346382602072256233604) (lf 1130534361507938372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 401453) (lf 7315693637) (lf 11544059948)) (node (node (lf 7748434236364146507923) (lf 8707908112678497615880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653869361651925142) (lf 909393) (lf 112160655638556)) (node (node (lf 122606218043535) (lf 8781442895090918227990) (lf 122606218043535) (lf 122606218043535)) (lf 106115624304824) (lf 3178765) (lf 1098963530357309448))) (node (node (node (lf 1006706695) (lf 1130500274633703462) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307602444) (lf 9076861042636729712710) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 65426781003847) (lf 3473751)) (node (node (lf 96216999387271) (lf 1130537660848177232) (lf 96216999387271) (lf 96216999387271)) (lf 12148170899) (lf 16040927463) (lf 704579)) (node (node (lf 98966516703364) (lf 8559964868217642598414) (lf 98966516703364) (lf 98966516703364)) (lf 516139) (lf 16577880243) (lf 11543429164)) (node (node (lf 3557138469) (lf 828753594659684384) (lf 3557138469) (lf 3557138469)) (lf 13758931077) (lf 3440925) (lf 1130534357749841932))) (node (node (node (lf 13356032135) (lf 1130511270421233712) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 1663131) (lf 3449251)) (node (node (lf 44532435656719) (lf 6789068426640514777096) (lf 44532435656719) (lf 44532435656719)) (lf 103916265447573) (lf 16040943787) (lf 95667175669776)) (node (node (lf 819742003734659206) (lf 9076861011850404134926) (lf 819742003734659206) (lf 819742003734659206)) (lf 2056347) (lf 16577781943) (lf 13691781196)) (node (node (lf 1035927981531652258) (lf 6789149506826970382372) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1908933) (lf 3457325) (lf 1130531059349127182)))) (node (node (node (node (lf 1138823) (lf 1062934734277804054) (lf 1138823) (lf 1138823)) (node (lf 3825606665) (lf 8707908128071660404772) (lf 3825606665) (lf 3825606665)) (lf 130306155323589) (lf 3391803)) (node (node (lf 86321394720907) (lf 1062950677531951160) (lf 86321394720907) (lf 86321394720907)) (lf 7010555477762724118670) (lf 1876131) (lf 918841536836894748)) (node (node (lf 936828446616682632) (lf 8707610875103090622472) (lf 936828446616682632) (lf 936828446616682632)) (lf 101717107957927) (lf 1144045712696983726) (lf 13690830872)) (node (node (lf 103914386137229) (lf 1062931982679539734) (lf 103914386137229) (lf 103914386137229)) (lf 12953575583) (lf 3187075) (lf 882790748243132424))) (node (node (node (lf 9463472261) (lf 747687708499165220) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 9002839867066505691184) (lf 11745452171) (lf 11745452171)) (lf 12322920488879004368910) (lf 3375437)) (node (node (lf 7527046286980775231620) (lf 1062958374113345606) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 97318524526737) (lf 16443613413) (lf 918833290969448500)) (node (node (lf 15944596496389) (lf 9076861008551869251592) (lf 15944596496389) (lf 15944596496389)) (lf 1515577) (lf 7315726417) (lf 95668115193886)) (node (node (lf 8191210140077751713934) (lf 8560117995003019984918) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 565315) (lf 3375377) (lf 747682759690207244))) (node (node (node (lf 4764852231) (lf 891803996086911014) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511141) (lf 9076861061328427384936) (lf 103915728511141) (lf 103915728511141)) (lf 12618104422856248672278) (lf 3473755)) (node (node (lf 6420178585566483398790) (lf 1071984265065775208) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8929043885775664726162) (lf 16577847527) (lf 711647907975200784)) (node (node (lf 47830836387863) (lf 828740400520101902) (lf 47830836387863) (lf 47830836387863)) (lf 1548467) (lf 7852564533) (lf 12886327342)) (node (node (lf 1026919682631049378) (lf 828759092217905184) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14027382981) (lf 3408159) (lf 137998239006734))) (node (node (node (lf 9731907719) (lf 1130517867491098672) (lf 9731907719) (lf 9731907719)) (lf 91277957943850287122169894) (lf 761933) (lf 3391869)) (node (node (lf 26940249612301) (lf 747672307484590088) (lf 26940249612301) (lf 26940249612301)) (lf 134702322458773) (lf 7315497005) (lf 9664364560)) (node (node (lf 18143619751945) (lf 738671705165398036) (lf 18143619751945) (lf 18143619751945)) (lf 499765) (lf 2007273) (lf 17047322700)) (node (node (lf 3288653861) (lf 6789194542823244169252) (lf 3288653861) (lf 3288653861)) (lf 1712265) (lf 3408175) (lf 1130534357884059662)))) (node (node (node (node (lf 1204363) (lf 137999849668640) (lf 1204363) (lf 1204363)) (node (lf 10920724719606016802824) (lf 6789194543922755797030) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 8707854109071898132676) (lf 3547567)) (node (node (lf 86321394720901) (lf 1130512371275055172) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 1892515) (lf 13087506460)) (node (node (lf 936845489248239752) (lf 7231952413996934955016) (lf 936845489248239752) (lf 936845489248239752)) (lf 101717107859607) (lf 1144045712696983726) (lf 864778000342958108)) (node (node (lf 990895282651873420) (lf 8560027923010472411158) (lf 990895282651873420) (lf 990895282651873420)) (lf 17114325175) (lf 3318163) (lf 936833943771676680))) (node (node (node (lf 10000375941) (lf 1130512369127571492) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 8707746009480191049784) (lf 24741897609229) (lf 24741897609229)) (lf 663569) (lf 3539277)) (node (node (lf 2080514063) (lf 1130537660177088582) (lf 2080514063) (lf 2080514063)) (lf 105564995961004) (lf 15369543845) (lf 112163273834572)) (node (node (lf 46732801155093) (lf 828739301008474124) (lf 46732801155093) (lf 46732801155093)) (lf 3825639449) (lf 7315529777) (lf 10603905054)) (node (node (lf 18143888220177) (lf 9076861016248450646038) (lf 18143888220177) (lf 18143888220177)) (lf 1614019) (lf 3490065) (lf 891797947766325260))) (node (node (node (lf 10134560903) (lf 1044926383417786406) (lf 10134560903) (lf 10134560903)) (lf 130304812916909) (lf 2056413) (lf 3162467)) (node (node (lf 783713206245908614) (lf 1130538761970434152) (lf 783713206245908614) (lf 783713206245908614)) (lf 64325255864341) (lf 16577781927) (lf 6420169578360718196752)) (node (node (lf 84023517546404981246148614) (lf 1107963581577822222) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1564851) (lf 16443547829) (lf 12886376500)) (node (node (lf 1368103) (lf 1062946276330831904) (lf 1368103) (lf 1368103)) (lf 1712327) (lf 3522847) (lf 828747553117241358))) (node (node (node (lf 1006739467) (lf 1130533260654116912) (lf 1006739467) (lf 1006739467)) (lf 97318524510375) (lf 1826911) (lf 3383707)) (node (node (lf 82208726765350394861289480) (lf 1044909887320227848) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 9002839869819446395028) (lf 130307833233612) (lf 85767544340504)) (node (node (lf 84626873552489231146975240) (lf 7674584206371291693076) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12953559221) (lf 135256306679992) (lf 698136016694919176)) (node (node (lf 3825606695) (lf 7674674287159932289060) (lf 3825606695) (lf 3825606695)) (lf 630859) (lf 3522863) (lf 792718756500865044)))) (node (node (node (node (lf 1597587) (lf 138001057775648) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 8560118003799113007142) (lf 3154485291) (lf 3154485291)) (lf 8707854107422429315212) (lf 3293509)) (node (node (lf 112711552868493) (lf 1130531062973005892) (lf 112711552868493) (lf 112711552868493)) (lf 3288719377) (lf 8929278100447367282850) (lf 10603749406)) (node (node (lf 10134659219) (lf 9002839845076273135624) (lf 10134659219) (lf 10134659219)) (lf 105015642742935) (lf 7449976881) (lf 95667980976156)) (node (node (lf 86441664234464075638292494) (lf 6789194535126662774806) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115691389105) (lf 3547567) (lf 1062934733338279944))) (node (node (node (lf 13221666949) (lf 1062939682415673380) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 8781713129760258621496) (lf 59926403915789) (lf 59926403915789)) (lf 5839167571) (lf 3539279)) (node (node (lf 81604190059559036492267526) (lf 1130533262801600592) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 105564995944592) (lf 7449927751) (lf 13691805772)) (node (node (lf 810733704834072708) (lf 9076861010750892507148) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953526453) (lf 663601) (lf 100067101294636)) (node (node (lf 1368227) (lf 936838887815544864) (lf 1368227) (lf 1368227)) (lf 1613893) (lf 3408153) (lf 1044920335097200652))) (node (node (node (lf 11208351879) (lf 1130534359494672422) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488486564) (lf 2056415) (lf 3482023)) (node (node (lf 18143082831885) (lf 1108015261108060268) (lf 18143082831885) (lf 18143082831885)) (lf 93091568025196665124454420) (lf 1908965) (lf 864777999537651728)) (node (node (lf 86871553228934) (lf 7674593210272011567118) (lf 86871553228934) (lf 86871553228934)) (lf 1466539) (lf 17114783987) (lf 17047126068)) (node (node (lf 3691307015) (lf 1044949469739221024) (lf 3691307015) (lf 3691307015)) (lf 1630345) (lf 3457321) (lf 1130512367651176462))) (node (node (node (lf 1155085) (lf 1107982275759226928) (lf 1155085) (lf 1155085)) (lf 97318524477583) (lf 17114587295) (lf 139651064135696)) (node (node (lf 79724190736521) (lf 6789140484234552836104) (lf 79724190736521) (lf 79724190736521)) (lf 65424767508503) (lf 1067481769849749676) (lf 10603446296)) (node (node (lf 1302683) (lf 8707691946493453205524) (lf 1302683) (lf 1302683)) (lf 12685058205) (lf 958573) (lf 137997836353544)) (node (node (lf 7046897703) (lf 7674728330355460833316) (lf 7046897703) (lf 7046897703)) (lf 1679437) (lf 3473717) (lf 1044920335634071572))))))
set_option maxRecDepth 524288 in
private def p17480 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27dc01f8011140208044f4855d13e220ec41c811915160b8c173827d078228342248712878306fc18c84d703cd04660aa84db07e900fe4ca890106ae00fa04ac1bf03d607a4187827c807f24040aa821513ee02ec4bb8a01076208044f48591141a0cac314865d0b7611240df84db10721a141fa803f078207a40f2848705fa0f240ab81190042050423a8094878328040aa8901040227a42ae841513e102ee5008ae501762bfc50640bb82aa240410089e900be2564002816b07620cac2248625017619ac06e861b078224ea57fc155120208044f481bf042a27dc2ae89f10632135c20a81e695cb24040b5811b02aa28041d8820113d206fc10a89f70aba27c42c88a0d06561124314865d0b76055c17e8ae48b2306fc2c84afd80ce29ea57dc44315f30ebc1e14aed862e018c572c41503c92b762678aea940b10540f4463d89a612862908a0883db018c0df832103d9105613f828115c90f0606d855d13e224040aa800f09420f0420a45b9837e16e2306c04b0c1a06fc4f4460d809601244f489950b730c5c31e459189ae2bb22aec53b02a9154e25484430aa5130e33b860d069505565028add02aa15d403389e900b624040fe89f689030c042ae4155940a2b742ba81548177009c08d80bb00d905561f98a01120227dc57c89f7076201144ca85690ade283450584c308920bfc19585410ab902ee2d086690b72169430a862d0b4619ac2c883b10796055424080bb00052be603181fd13d12bde24c851085f7112417f82fa95bb2b7448083f314092b8e0818ae295eb12242884af385ce0b8c1b44a5b89c6296a578c27f15192ba624a84970041157e2af849e95bb281457481fd041e27a44f881bf099a07a41ee8add140118ae26183b1065611242aec62b0aba194c33245978b2e187a558cab100d92bbe27284fa95db0c640f54aeb89ca1442574c57513ed2b9e2db85ce846308c41b44ab19562186a56ecadd04fe2b965048ae388522562570c1bf03d52b7e23f858695bb0a045464adb873a11fc0d54ad984aa092c1b444158a5a281a1e0c25901560ffc20a89ff00520f02250c005001e128450384a504b227fc20a80aa95af06ec25e84848cc70ebc028844905f70cac17d815686af05b44df42fb85f618a2195c4c308920f2a194c32906ae0caa2d6c6630b592b56004800502b92b4e002815e85f719742dd42f785f60d3c17b463d80ce18f2568c45708a60e5c2c34165805e01cc00780aa82c305940088160951f15945474acf959e2b444e0820913b52b46106821513792b3e47b88f3041623b2289c1bd00720732280c11f027d025600b80950a2513f6280848909f9179e32f85e68bd7185c2f54acd843e09ca18ac4b703a90c4618a831106d12b2e1c983229593047c0af4ac7871e0e9a562c11f028901e603c80aa9587299c1b48547059d2b0638081b50e5904960bf812508d106b60bf8453035907b626b81ec8e2f034c115807904c9181e333860683671c5c37c81b30dfd1c5e0da81b70e311bf638681b50e6906b606981ac832f05f40cb46f58e2e1bd40d986fc8e2f06d40db8716957f060c0be80a8957b01e40684abb871a0e8a55cc013093d2ade2698510956b06fc269849e9567134c02c81e882270154089458980aa1622558c66b0b45188e31186690b412abe0088aad802e0342555c229051d190633986670c81151624f857b0a8a11a2554c3af07812a9e3348622954b2a9455389cb03de2702553c20703f626e2552c9bb13aa07d44e2496d88b2119c20c417582de05b40ba896c9547209c3ff816f02d21e6c02b880c95431fc43bd81690ef11fc60b7816d0fe12a7e1d784a507811626114807b019d02c623f839d0b1102b6056800701612a760bd8389017a068a0d5c17f03550eb62bc83910b11051e38681b70e49050e0a18009028d0eae0de8033096a0bac0e9434d875a0d341d545938006164c2c84a9b8af2157c2c3845b0a9129a61568a688b83199c2e04a9987362a1a54bc1bf03d12a460df8a90952b09fc549c1bf09b207a2548c31703d52a3e1cb8584951b06fc26681e8951700fc0a24a89823e058a543c5790b152a160df81e495070edc0de80410041165e2cb86608fdb1fbc3f68468824304841b4407d830601f213ec27d04ee0da2540c57903da134c26b858a94ff135c0f54a7d837e07b21e6c3b9079929ee1dc84d9079929d60be8a7494f30dec1d445ab8cc616aa31cc6770c7129de335861a8c7b13640f5459b8b3618f22f1c6710bc5192632a864894eb11d41bd819694b311d452c4a5b890a296c30c45858af21612539c17f03060342538c4e509f129be114829094db121c244850c94d701ac4784a6986f20e8a533c1c103860da22e2c22904c503e62cd85b501f116de33885c48b3b16742db45fb819a06b2092c12503550ef633885fa87770eec1de8468888b10fc2224a5786e611cc52b444f887e113a532c4ed0489195e16285f784520df41b4451582f211cc0c44513832e064c1bf814481af144c248851481ab035400780d68b3f167c2fb458f8b1e195c24245f38cbe17ca2f6c6770bd9298e08f802094c305fc0d6466f8ce219ba2e6c6770b99175632a85d494bf0d3c1924a5d86ee0e8a52dc6690cad29660be80a50702065a2e5c59d0b95295e0bc8081031603e452ac5c50ce216c20cac17d0329) (ReplayFast.packedGroup 6 0x9fc08280d2808f12941ab892f041a28541098a35042a29041008a2911c2237c33385b909b2259c4db8095008e03740b5824f05ca01b40e685a3096a29dc57d8a52850729441ab892f11c2237c1418a470cb2259c1ec8a4f04020854109820d1452290451a8a1500ce136404a824f05ca069a1ecc42707b119661ab892f0cce293c32c8a3500ea19ae51481fd0cd315d4520466780c20d5c4978201042628a454a8a3485070d5c49788e111be108c525842912ce0a0c5278201042a084c1068a29148228d450a805f04fe2a1454b830f0626121c32dc1cf035e0b941cfc24906d10a0e1ab892f11c2237c32c8a35020a01d451481f303fa285452084ad039e06bc127824905c20da4141839f057919661ab892f11c2237c0fc82051452285402f86588c47188c03645a78b4e022a1abc357146a0fbc1f9865a8ccb14ec51a4661806612d40e7465f813e106a32ec4ad035d0f661ec8a4a8cb7293c29e8a4a8cb313342568ae1152e073c30681ae8caf12dc0e74655896e06ba329c251035d115602b8072884300cc0d3435786ae0f7c523435787de292c1ab842512cd0d5e081805500e60d5c514810300aa001c0198a1503ea293c1f083f1148e292c21180d3050e29421abc10300aa0d5a20dc41b08aa10821e1c11f07862b222fec28d0bf919461ff84f68c9f135c54b4491892213da319c38f075118c61f9863307be18c2326c38d074d192e26883cc8c870e7431ec47f14c1185e01586168c6b12a457c463392b614e401f4631807e109429c8a028c570dec0ca4629871e02ea307c60f13f2279c0fd89ee8c3f0164301415588fe0552234c835106e11a230dc53d0a5628421d2ca5f0749185e2018a9e8c2b15a42b781e7093d184e04780208c231094211895c8c1f183c4f981f713d5183e0ff821113c9180e14085fd89a62a5a2fdc0510c55177e0df8a808bbb0dcc5324415805e1052173c05505cd0cae1d8832a831305e40c4419d82f606720d1c17b0345062e0bc818a831b05e40c641a582f606920d0c17b0341067e0bd819e87970ec41e545d7873217ea2ddc6170bad16d632a86428b53195431a43158c2a0c522d2c6150b490c7e329831e8b33197c31945958cbe177a2c6c65f0b69162e33385fc8b0f199c2ee44a18ce212821e4c671079115763388630894719dc25145498cee180a282c66b0b51000e3348002890b196c24244e18cb21212228c64f08a1128e325845089431934228434b8c220d2a1e4c60f0695000e2c68002863f165400143158b32000a17dc1bd06290b3e23e8a9c84fb0e34534423380c62a42093c181024d079e2bd854883cb070411941d58af2161a0e9c1bf03cd06460be8190832705f40c9419982fa06620e8c1bd03a9073e0de81d2839b06f40e741af837a07420d6c3b7079106a60e182ce834f06f40e6415582fe06ba05dc17f035102c6031827c80eb017c57840538af202c2027c35f06b20c9201fc2fb140201d402989e9009e256401f80bb00ae05540d3810303ca27c418b821113ed069e17d8a0100ea014c4f4803f0176015c13e804f12b2055441c883b00e6001c0048031005e058c0af897712760c5c18f81a713ee26fc1088171030e27c4133827f09a606b42c581930df507a6010849503d107960df81610192079220ac10700e50f0e060802085f70f7c01f426780b206fc13f81e884c309841a88266817702ec01f899500a20f7c50042e7820601ca08cc451069616ec32840bb807e0f7c03ac2e70942128c0dd80bb02aa28041d8803f107620e408c897705f6265402b855d13e20fa44ff802d0ada15cc5068a0b082a110c2a082fd0786187c30c86530cd21964330858d15ae154c27085050a5a0b440968a09140e0d040018163073e0e8403a801d02460da4126827b04650bee17384a305f62802306c3930cad0b9e25182e713ed16ee32a86128ab7134c28644a393d206fc01f81550a7614844f88a0905022aca250c03f02aa12941f489fe890301642c840bb8176046608c8a00850b0c3c1b44119807e00c408c89e905ce27dc17d899500ae047c544833b0289046601f8059006215744f88073020604620abc10301a102ee05d815713d22804142899505f7055425d83b10ada15cc5068a0b0a821124240832a850b28044bb80bb02ae27a417d8a0b007e0fa44ff81550ada0a1450682fd082b150425184bb076200b422183c30c3e194c332855a850b15b401f805702aa20ec0b08163001201cc1f489ff03f6110c4f8870915c6076450487030e220a1456f42fb8ae602ea0f5c163002e034a0abc0bb12ee280401f80590b2228340df815507620bec4ca811b08920cac314865d0b76055c17e81ea85f700fc02c81bf02aa0c5c0f5c63d03d502ee4fb8155017607fc4f440bb807e02ec4ca805714020bec20a81198232256220ac03f00ae040c1abc27f064301cc00380d285f727dc0aa821113e109f60df832114fd04660df8415085207a42698a08817727dc4bb8a01007e046c13e8a0d05ce27a402c811901750b9e0ff81548233280426b811884fb0ec417d4119837e281205dc55d13e100fe0aa8901042a27dc01f804d0c1a280201fc55d13e20554480820113d206fc01f806709b207a414084a0807f05544808a01040227a40df821513ee15744f88aed120226541ab8155132a02ec4bb8901042a)) (q (ReplayFast.packedGroup 6 0x185446a81f9041e215c4458237152e2b8411987e504d20bf4406807706561894313862d0b5a169405f806d029617ec24185928c2b15b42dcc20f111512ee2b4800109ca11841ad81d507cb131c28643cb82860fb43cd40f581ea03ac3dd42ed83aa14320a1c53b004502260c0817d007a0502028c4e5156901260fa88308047050c43887b302fe0bb402488690976008c3c3803500662194418820b03ea0fbc430884510da120430b87ad10fe18644048aa700a211241e54023841a0854100883110c2211401e85910fee21fc026802302fe02243d68809065605ac311404985da008c0a188710f660f7c3c3820d009220c401e87f6809306040c1820d042a08044188861108a2a0c2dc804910ca20240b583d710da185c0768ab0877f072412e4049809a012c0248869108a16e440442ed8302060c1df8021091a0bb40a1887107de1e1c11d8215041a08044308831108a2acc0e743bf828621c40de8831037e07d442242ed90da050c29c887082871ecc233818108b2060c0a182ed00420edc43283ed10da106420183f30f0e03b408b867885db00040de835306c6097424e823f895613e211dc18103062ba20a1c00b001a00041f6886d07ba21a40a184c7084621e20a1c4ab06c2118c211887909ca1852000c3e5047600044328041006a20c43c3820d041221c4021c57510c1000611d87b310ea0f942538407008608fc418803d0fee00cc3c380231552187431085ab0b4a050c000808981d22062000c06d00021b8c0444143807a1fdc019878702de2062021c45908ce0efc20f823b0f6621d420383e506a60d8c1318043006600f43c3814305da218410a856f10e10bb60a184b514b9050e3fb8a8b10f9010e22c8467077e107c11d87b310ea101c1f2835306c6098c38d8043153a050c176857f10f92a763c38831041221820a1c17d02851c6e0be871b00621fdc371c187103108ee1f2835306c6098c23384590a6a1f0c54e841f11422b2c3cf8033047601c407883ef117903c607884030dc52b2e29a835306c6098c565853b11952b2e102883f095a07e410781cd10b6223c2668ab386762b8254ec041006a08f441f4a9580ee03840454a918406081c3c585750f352a2e221874294ff0d84231859114fd2a060c3882694ff29740f347ad862e2b5211ec2050f3d07a60df81e8847708f411d87c2847b08e411e883e880b060c0bf80d887cb0d4c1b1826308ce060422c81830f5a21d43d98a7f1062101420e83e5083d1016418823f0302060c3518405080e21b443283e5876e00840df884507ca07cc3c34a7f86a60d8c13186a58302060c0d781bd091a0082351c18103061a8c352802094d3298c1f58a6594ca07bc102878294cb20bc0fc878094c7298c10381fb105d298e41e81ef10ad1eb629a835306c6098c3d681810306216c5318021037a2992531c35306c6098c3d6885b14c629960f7883e94c712340d747ad88ce060422c8183037e00841db848d083e14d43e187ad035e20fa3d6c3b7114208e43528403117a081c465820507e21e7a11dc23b0f59297617581cc94a70a9403580fc848f0e540ad80ba8487091c1a182428c830dc4040818a894711b42a885810c821112220c905141e08044f642df86920b7a206c17b08fa0fdc25184410819294604e8192949f135c0e94a4b8aa20b72523c05f1509290e10f80bd04e529061c883a6946b0e3415883a2945312cc0d74a15817a20de1398837085917861bb83a68987130c2f08240941b27fc1394a0b867e0e9a504c063150926fe1b582c30662071c16c89bf048d281e25981cc940b15940ea4a03838e0e2410f84ed048217842f680bd0a0e09ca500c13712fd27fe2ea85f493ef0dec49749f1813a29d2122c21f053a09124f4c4f108de16024dfc58b0bc9102e1fb840a936f0784565499585660ea24c0c099012200824bbc45d083910261fb840892cf181c2e8495d89a6074a4adc1f3143125660f080c7051d24fe25981ce90770de4156883a860b0764182493b87ee10b2304c2750be618221a5c38b067a0e8a137c2c303b20d2c2f9826e925f0e2c19e83a6920304c40c448e1856220ee1c683a8907313340e948378b3e18fa2dfc5bf02ed1c4604d81968b7f16dc2df470987160ce452e4703807a069a37dc33d06991a1625681cc8cef07340d38487000a2a5a338c58d0ba50a561c98285052919ae36880bd0d9d19a601981ae8ccf0174531466584e617cc1a54635873a11fc0ea45fd870a087c1e485ef053a09ca26cc4430c6908de02f85fc823308dc08c435789262bda023c04714520d5c49784d903fa290226cc575149e011c5148357040224ba141c03d0505011e26c8a4f0cd20d5c4978047041e28d232dc005039d196654b860d15c10bbe01e84b505de073a26cc0470cc906b625b80410359114627381e4808f011c14084d315ea011c14084d3152e00140e98357125e238446f8451149e08541068a41142a0c4c187865a88a30d5c497804711c2237c2ba8a41041228540d781cf049e09241628369072e035a1ecc40b0b321142141c4ad012b0ba40e7404794a20a0c0238a4f06ae24bc04a8a35041e19a204ac047149e0d5c497866b00ea259c21483d9148d011e0118005000e0d5c4978201042608345148a35142a010401e80391486260449f8047148e108c2148a4b12ce) (ReplayFast.packedGroup 6 0x8341ee88ca804b012c41f80010f8610c42338459030605fc01d887502020094030808d019e105c13f8abf10b600bc0f9879e804b00ec43a80010f8604040bf802501df0a1c06a4025804a22ba046c0010f8600ec43a8101030605fc03080cf050e23641e98523119500ee025883f00021f0c218836306a60a5c12f803b01fe08f201dc46702fa11640c180ad014e00ec20b404b80021f0c2188467030205f422c81830072012c42d808d1506105c55f80af04a221d407780ff03f21e7a077c0010f86060c01c8181011a06f401083b9065502360ab88af011a00043e1803902fa060c07788750202094405340ef81de0f9c29e88ca81df0bac077880e85d7055c457805d011903be00087c3007210c422c8467082e2afc06d88a102ae22bc022804b084a1fa407f879f01de0fd425682eb039d055e02d879f0096216c00087c30862055c12881f910e9012e025805f00ce0cae31387e885d700a414182eb100223740b58ab109b1055e01c846702fa11640c180af0caa105a025c0010f8600e40de8181030600841dc88af0096023621287e8809700043e18183007206040de8021077222bc11b802588462362000c07f07961fa4012800110b500960ab879f0096075c30d802501da0f2c3f481fd0c2a223c1418801011a018402e88af101e05ac03685a1154e0cac2b588de811b186c1418801095a055c3cf802501da06040c18a831142100c414818702de01b42d18a770a0a136404688dd046a297230dc1570f3e20fc30d8623841a232a000c05f000217ee13f85fa8c3720fc0ab879f07961fa4102887500ea07cc42d415787961fa403f818302fe01540ab8000879706040c183cb0f3e188c42d8425115e0ee402d83e11196189401081bd0c351896019861a8c470f2c3cf807f00b2000430f8622879701fc31283cb017e019c31343cb8c4a188c14083cb0c4f1094457462590b607f430a8575111d188e21388d88c3707d441f461590b6080446545fb830605fc02f80d88b5b1b840d886da8a7f0f1c11c44838302060c038802102fa05fc346868103621a6a1e5c06715250f1e2138425116509ae420820d119d08e6233846108b2118c3f087ed08461f720fbc7e503f61f4a0f3c819104e07ec40a414b86b60d841a0856d0659044608888450426215a088c1f9040221c2077c85b03fa223a072c0bf000a1e1c072877700be03bc1a983630222098c32e8a6482231e1c1e580ef017e03943bb805f0f061e1c0fb878b01e7004c00a84c703cd03be3c3853b0f35039605f80e500c61dec05987750f0e03841a9817d06b605fc086877d03361b5454881870f021de42c983a30dbd0396059878706c60d6c3c1828f04d603840be817f021a1df436b86dd03621b42070c0e1017e03943d980e901be1e1c02a87d481cb03cc07780e50eea01543d440e1817e20643d580e101d61f3402a877c81eb1234247802081e3210421487d0817f008c1f780be804703d401184d300021394230835b09062b82011c53f004603c44608525117103c605f80f5037e04440008181030603c42598033039e08ec0108ae107721c2411c814b08060f1a0a5c3b9029508e6233845908321ada078c023017e03d429f823908ce11640df8111083200041b1835304ba17ec30a80f10b5a22920a5c14b112917ee0c081830042123424d84fa847308d430b82390bf5185e01986a48473185411c861a8bf71eec11c803e8a7f0fcc05f44a390462084211882a847f04dc25141118302060c1db8035004103d601180f5022202fc233846108b2118c53183e1109e07bc23440f581ea08fc29f8363047e119c1a9811104ba03d405f802308b229a420c85fb0806185c202823901e301c407846178d4608e4202c4250fa108fe0888023080a298c00084e506a60d8c088825d047d10161b1835b0809185629e87be8bf710943ec453f884a1ea2088c0f503060604541846708b2106405f802302221ebc1f981fb0f7d050e345869703621a82088c183030206f4019802115060444425814303f615d444e414383ee2202088c17d02fe100c347869d0d0606c440a81fb07e6209a07ac8530f7602fc011818102fa060c0fd81ef03ee22e401f8887037a2a0c01982830756008444c87fb118a110c3488187104502fe05f853f0f2e008c0a180f50222083c2ba8886878f0f1c3db453f8a7e008a258c4ab14e10f1e21187c48297108c45241118f3606040c18205107a2a0c1fa40f5817e050c01185fb117203d429588ce81eb008c05f81430bf61e6c07a88b90f7e060c0c083b9029606fc010846702fa11641e38419113a100c102883d007a1ffc11b811115021b621e3c00109ca060c0c083b9029606fc010836306a612c4541825d078e13ea2fdc0bf000217ec25584e508ce11641e9841909ed17ee01180bf0a7e14a446045718aea1e2a0f3c4ab06c2118c272849f0ae215ac0f345ad8a5622620a5c3dd0286008c0a5879a817f050c1f68023017e14a44674593830205f401e82e9027d10161488404897708141078832879714a43d140bf8002139405f823f0795120e502850c8797000405f814300461e6c27281f9040a083c42b883d111606fc26984b30d4a29fc006849e817f050c011836306a609741e584bb0f7e060c0c08a83113a02fc269814b83f2215a05fc3d7115601341d780eb004a))) (q (q (ReplayFast.packedGroup 6 0x11a4074861080c302b43c0878303e21e2a025c047004601842ba804a80c3119c22c805b8076094c01c804100c1012e02585fb00de180c02d826b01e2109c057406f8096019c03787970f2610943bb406f81e201bc21280af807e083445c405b8f2e1ddc21387a2809702bc025879a808f011c02d811307da10ec0a580af0336121c54b82af09f9066e08983ed00b6052c05780470876066c1578491152d066e0238187887613f20a5c0470876094c27e41418b2e154a089c05b008e001401d810507da0f5c057806f01d209ac21480f18fca08343e840e989a60a04575406f9156083441a405b808e0414011877707da1e6c1eb843b0f2601bc3c081f50f0603a4140805a81d3008c3c984290f46134c575406f804612cc1298aef00b5011e01180470efa011c03784b30076094c01e81cd057e0cfc1a9836105ea15bc40e8215104d01be02383ed00dd02b6056820903fa20ba056c84903e620ca037c813041a209a023c17f07da01bc08980ad000a017c0318047007603a40a0820d0fa203c4402414181d205fc3f2880d01e305b40cd86ce815b044c03783d707da055c30180ad01e208340a5411b911608344194035842a00d2074c0e301d21ea2056c35306b6094c056811a822701bc1f680af0076094c15f81e7000a02b2057c0af10ae07cc41e40af8402083441740ad84a60afc25981cd007600f40c0817f067205743f880ac80df0f8c1f68023030205f40bf879b0f1e01bc3c181ff03ea1e2c3c084b30076094c2c98a5d007200140e682bf0ef21e9c3ba8339030e110c0ae8aa10ded01be011818102fa05fc037800500be018c02387770ef61dd40cd80df0daa061c0a0877880df0f5c3c981570c061ddc02dc4290f45012e3c181f50f01012610582150f0100d63cd82091079008e089806f006a008c024805b07e602ba024c3df00de044c02480230095079e1a9835b074d055e0c1817f04fe033a0a5c7e5115610a446740f188ce118422c846301e211a2025c61f00b206fc0be817f07de17ec025814b036606040c1867d004200c405681710a7e1fea025c05902ae012c376415782fa05fc37a411380de008c089861f11220f7c44181570846221a0abc1e707be220c30f88910216055c15e41e787be052c30f88911106079c0abc27f02ad079e02c861f1122060c0bf80cf02af10a43eb414b80b20d4c51a807104762a5a08dc3a7057d044e011806f006a016c1f9888a81eb12cc12d81ae80df01241ad802306a60e8c07a817f02fa1bd403786ec81eb01241ad802306a60e8c05f802f009601ca024c3f3009102be41e81f110ad016e02d820b03fe20ba02dc83303ea2122024c023103a209c1058211102600d440c404788262afa011c023008e012402a805900b6015c40388090f96202c0fd80ae8093011c01180bf005e08ec07a83f3009208cc4028809040e203207ac25b0c2d011e011818102fe00d4023880501e7015c0af4047808e008c02a805900b6015c3e58807101607d4057c80d01e610a44084047804615d4023404b8d7a120a023c18102fe057c40681f5100e187c4088a7b1016012c542827f008d012e30f88111016012c13380468097202c408818302fe08ec0f18071019e011e21487ca806b00cc01d40238046012c01a84e507de208c293882a806b008c0238467006a116401783ef00c3106427e404b800a00c403880ad02d20f7c1f787f914e61fec21287c8808f008c00280310066012c03080f510762a5c05780ad02d21fd41f98046815f204c1f980ae81eb001407a83df07de20845398823084a1f3207ac17d02fe1bd437640ad82fe05f40d986d280c3121c011802f006a13dc1f7896c8097008c002802f017e00d4233845902160acc15784190096121c27b404b804600c4019800502920d4c1b08a9709ee12bc17c814a8047119c22c83ef00c2008c173804b082a01cc089811b07d2106407a84fb055e08ec54b80ad07be08ec0398aeb0906128a056c3b915d608e41e383f3015a00fa07ac181030603d208dc2b309fa0fa44b641138302060c24d849d0041012e01182e707de016c02c806107e6044c056811b084a012c427411b8fca07d43e9411388c2119c22c8463007e101423440af902a07d441340ad90a607d445c402380c2008c02c85750091008e03083ef00e6008c07f80ad07e60122056c23b06c60604230835b030606fc2c88a9700420a4c24d82ec8093298c4388049108901861f7836306b605fc25981cf007606bc174825b01c202fc02a8059051e15d405680af0cd6079c03081690fed02be08980be815b07dc3ea408d899e1442030c1e7154605a40fd87f4809722ac0fa8834808f1ffc0fa87f28077094c5144001800222f4023803b107e000445e83ed0c4500ee00088bd00760fb4465403b800222f401d804787de1e7a01dc001117a00ec1eb88ae8077136c30a8213042a21d44478593100200ec46c84290bf61fa201dc03b1142180c269828100c6074c1e0880f05fa011c08d816b0cc500ee00083e3117900961b1835302fa060c05480ad0072097a000c0250fd2189c00083d50f3e00ec012832a800300943f48627009610c422c8467082e00043e18061011a00ec3cf408d86c60d4c0be8183005e041c12f80ae8077012c01d883e80c310c422c8467082e012c41f80010f862afc017879f0077) (ReplayFast.packedGroup 6 0x17a30ac1ab00ba2982308c0730c1200c40c84609805e01ca2ebc5b90f1a08443ce45b98f12218c10a88728acf1324543421986fa0bdc17a81c90655033e0ec8335142d020e1af825c80bf011c10c837d07461d3c06d829f139e020c16280cf064e135c54b805f048e253405a8734819f273c04182c500c62a5c26689d5042a033a041c1d703a6020c266821513a908661be83a30e9e0df41d180db053e09fc4e789c50ec207f41628323019f0bc447840478bae033c19f833b0e9e075c06d8a85148e018c05d8735016a1f3c02382190acd033e2eb833b019d03a61be821904a20ba407440cf8bae0cfc3a7876103b2036c386806b11de16e439a80cf016a252a2dcc32108ab115402b800902c5033e02a80cf000e0b9a17fc5b909060bfc4ab40f7815a295407b45fb8bda09241b4877f03fa205a2f6c5ed041207f44dc45ed91de07c447645df8bbe07fc0fe88f68bbf272c10a88ee8b7f0dd42df85148baf175c1be83a68bb72bac38b43218176015419045d781b60af22dcc8e3128a08544a342f186fa015c17880728b47082c4dc42f183920bc2023c0470f9916863b686350aca116225cc4b90ec1165e16285650649060e3048304804b036c30684bb0306008c070802109d2028c012459592ba293c2c2405985260a3c269805915c1164e5428a4700c602ea185c39b061516462b286348ae30534183426d8a9217b453081ab01660524136834906050bc601882f082270e6c23f811302c606aa22cc47f073a1162185c50b0a120c2a11cc55d0471159e1328839129515860e1832a8abf10dc4e94553850e298229fc45312ed14162be822d06d113ee276821f04810b8e05282e289e70e74059863c89b3072c2ab82f681f303e42e9446788ce1cfa25dc181058e17da25cc0b505460e1c28382cf0ba617cc0ec8274880b033420244a392c2291c50b4483929e291c4e344698bce1722233c1f70e4505062a0814088c7018c54b413d94c201ec069413b827604f4010423b88de13c411d44598bbe017c31e4435890e2bd20f3c4f503cd105621b80fa881f1c4c0a986fe880b032c0104125835604940b143dd8e161d8c0a7873287ab11b42c043d3816e1cb21e5c28d0c7905060a0802c878f0bcc17a803d035d0f162768744873f0b242aa8a9a86c3107c1f1841c86b711bc239872686570b1c010430b86fa17dc53382c9093d0c263ab82fd80de1db217dc2cf07122832171c47503310a4614882e305250be64ef803f03ea2722176c94b129207d44a942eb80721972171c05f15c10b863a7829f129a1d3c3b08a4704ff076414f89c484d707644a542659292254c10681f511ca08fc4a5425b81aa253411ec0b9016e1cba069c1ab14c20174069421986fa0b841cf41eb88fe0e740d580f194c201740f54017802e058a037c2ab00de1d0415f84ed13ae13f4155843701e21c9404089d3082624d2078c37f08ea065c20989d280df1c3403582ab06761d84078806f057a1d3c0ec808391e208fc4e2406f89d2008c15586bb0d7a15e41cd85f705920b8c21b82190e4a020c27984f5093e01bc2858584810710dc3b3843d0106274c12c893884330e6c1be8579043210f4209847504d508660c8825913a503c6386806b05560cec3b0832f047a0af43a781d904ca14b427582190ece176c12d85b701e21c92132c915143608fe02c8a84847b0df4386806b05560cbc2bc839b045210dc11f872501e217242c6826501fa14b403f8001047903c6078876884cb16342ca80fd043601fc0e28264847f0e6c2bc823f0ece10f427589e084d70df40be819905c617da0d1c0b708fa068a046c635011a014a133c2e106d1098623f839d150d096e1be8475014a06641748260847f08a41be817d014a08f62fb82e104c908ee0428239886a102a119c0b5029a0672102c0390ca507de239864083cf0f1425c41e3893e079c0f1832483cf15842b3849e83370dfc0ca4189871e26520abc36f047d05561b68900815b0dd4056402d805a13620a5c37313d1046e1c08710822705fc2eb41118082195207ac04105f503c6236813306ea0622074c457033103962b28326817f068c33880fa815f11ec0a781a0815b11cc0c5408988ea065a037c5630abd01861ce815480b70c2c1a28308808b015c544404389a2143201ac40f09ed009e00a8ab88047000401a8043004604440308049017e019c021802300c212cc02480bf000a06bc11a805b039e0ba4088805f00c60114070808904261ffc3df880d0fca009c0b58077115612cc214806f119d022602180230222018402480bf00be12cc00281af046a016c0e782e900c6011407088690faa1fdc3d9880900ee10a4013816b10f201be03684e50b461414328808a80c30184438820d1061018610982051079008e021802301ca1e1c3cd8049040e1e0202dc05b042a084c430405b8b7221c2025c33b02c1010e0218049017e001425581cf0aea0d4c1b0856f01120bd2024c03901e9010e01180430f0e1e0401182030ae1010e02188310aea12ea021c209040a010a01dc041007500d601a8000808f017c0ab403588ce011c22c805b0096011c01180610bf600d43cb87770f1601243cd83dd084a1e4a01ac0470046012c03085fb006a046c3eb888707ba10944414035808e008c02580610bf6119c230845908c6082401a803f07ba)) (q (ReplayFast.packedGroup 6 0x943af833d0e2a1d940a882708b0f1db406d859d0b7e0ae41bd80250ebe1d240e384ed0a1e015c2c38a0711f11676012875f0e92071c15581cb0e5509d60e382ab00d60cdc13a42ef83320bbc12e4309829216f4184458786f6015c47645458bfe08742f3824084eb09d412185e50bd2161c2ce821b0a72294a13ac52d0a66086c13a8a5289ab13542a243c9843e0dac1e445bf86f618ca2b8c2c3066615c22d9c36f0b010b562f183c905aa0902169c21f06e6178c1e482d309f50f1627583c48abf036c21e855e8b4309742728593896613da2c6c437087a2542183c333060d068e1b68131034605520a8c1510ee50b6e16182da8b130ccc16c45678b5e03f22abc5070ea50c9e16583268aa70de41d444f5816e1cd2265c053050e190a25cc4cb093d119e1a78326874b036c15c42f185e21d4a1c5c38b0aca0e92208c3870a921734181819d03ae0eee059828e851705fc2bc839d08fe190c02981ab0c2a058c091836900f70a2c03d42fd851e075c18142f3895a073a13ac5870b65072e27681ca84e301ac09885be847709d41a38270846304e452541f788e605540fb8700839702040e581f6843300943aa87230e7e119c27681c70431010602086568347171c2c582d8819f054c23d830712ce0682066c76106621d5a05cc0cf13b501be05b86a0804b009406d80cd017201ba07cc643073208c41d440cd804a0cfc3b640b9867e009202bc39900ad00962c6823b01f202e41cc85670c8602cc2a9802509ea0b1425c80db019a0afc0d1423b81b600942a984f50aad08c61438052819b1c9421b8a5680af18440668057017503e606d823b05fa08ec05c80f90776009427a8393058a036c15f89cf0aca165c19381e10821068e40c80b9004a036c1bf861104620bcc47881a313ad1046386815f159200244b8807302e623c21ddc76d047702e407c839306ee0ce41d341a389da0eea07cc0db03460bf407c41a3867e03e62a987610aa61cd42c4837f0b1a00942a984f502c2068c2e7855d0e1a053407c8437047613b403f898b0ece263c20881968b1316342a985890e6916362a980250e8116260d185cf0b6e07dc39245678aa61db22abc555057e273a2aac761066a1c322a9c0b909070ddc32642f389060bca28ac281151d143e035871489eb0a943a044d982a2053439b44d78b82174225cc15b136d120e25784f888a3259c181442d896613e20f1c2c50aae15540f142318afa08c207cc0b7086e03e40d1415982b6056401042ff85fe018c14741a3870e068a17fc293051e032e2698ae08173032c19d82ff0171101647b88ef03ea23b2053c00700e501ee03d8450805f1824017800f014d0eee0358700864301ac38542b58642015c30440b9804a036c15a80b885ff0cfc06542bb83b225ea14dc17d077611d435f425b81b6096a146c3971409032e17f8025051a0a6c06d840505761d3c2d085910195101614680250e821d3c10f829b0e6a02d4170406580ca058a14dc29b0e9d0f2e10f82e0878f11bc275858085e70bcc25983c6846708cc3b2429b85361d02191c4b314e10c2e1bb8a410ea50c2619a806b02ed0bfe146876c85f70e3c53042f1870a1d92170c50705f50a7e2e485e70bb90a461058a18851b036c01282b9069909f61c4873884d7242447d820b121908fe39680810e31086604081cb8b92179c12141138bbe23cc4e3820113b50386263856681731d3c05c82e0815b02b44f9895b122502b60568201041a2792067c1f5138d032e3b080cf0e1902b647e81f5120d017e06e8936806f134c2874025804a00dc1c6839b0ed900de012803707221d3c1ce8735072e12e201bc0370ed9011e1ba8514806f0cfc012838f07161d9401b81d703a6293c5238a85047e133403182ff0e7202d43a94037804a0e2c3b28025071e00dc39c8753016a09aa01bc025071602cc3a981d909060cd438a402585a2036c13e830900be00dc13e86bb0d7a011c2c48579015a078401240ad84fa011c01b8589015a1cd42bc86bd0ec20e1c0658503051a02dc23e84370346173c2e985b70b3610b41fb876714b21c941ba85150f9a04a426c830a8197011c01b805f0b1208a42c284d7052102b61e5805280bf09f402380370502017c39a85890af20c8c3b580ad0c1a11842b28a98815b1d841c3829708f6054c17881a0806f00dc13e80db05f902a61c382f10345017e023858908fe154c029403784fa1af4023822901b6044c537828f0a0602cc01b87350eda15e414f805d08fa10dc02f8761070e068c2e785d30b6e166c21683f70ece296439280a9015a0c2c03f80e0806f011c1148113051e29bc13e86bb0d7a0df40bf80cd019616242bc830b0976072c202825f04ba00dc2578218822709f408987610b2e1db2089c27d02261cd414b838709e90bc62e9858d0829044e023837d01b605fc08982c500be183417885fb103d044e02381130b1309f43b644f58346174c2c68323082b02dc20a432380d61c32089c5790976044a07bc0b701ed09f619f827c81530014007837d0396097c12e84f501510a7e114837d0af203445398abd003609740e5830a84fb09f4023405f858a0c8a023c04700be0cfc14f805f0c2e0cec2c9429f8e9e0a7c39a80b506fa036c40d82e11032253416283690e1a162453546178c2e1d3c02f8047067609fc3b04617867e) (ReplayFast.packedGroup 6 0x260a077c5130e06064206ac57901aa03bc13c8aaf1586161207dc33d01f502de05b81c707a503f625584af0aed034606883dc816f02dc39840fb80ae00bc1bd8a4081ef029c1b440f381b6035411e80e981b629642c640d189b2103a051c76103b21d3a037c057073a16442bc802f08fe01bc2df82ab035618540be80db01521154091811f01460dfc14583690bee04f2051c555068224444e7897d02de1c32037c05701b6028c03740a98b22058a053c31d01ed028e02b863500a6133c1ce847f005e05f406d837b158e190c30a84cb00be02a407485da80bf18d41bd8ac7073a11fc0d5831b0c2a190c029817d0af203dc1b4807b15b22a240c8402f80be051c02f802f00ae0e441bc83a710760ea414b832f067a0cfc0e580fd02ee06cc161838503b218d402986430ab2140c059818280bf0aac02f80fb00ae028c1cd825a814703cc155805f01b603ec0178057014605444ec858504b608a428580a70ec203444e2828f0602261c02e8aad02cd0346155815e814f036c155825b004a1c3403588f103aa0a3c02a80a701a1075618b81e1130e0f3403989d1006211244b8875d02621ca20a8c56d01470aac012805701b6273c0668565151e157c0a881d5137612b40e78007000a028c01980d1126a23c406e894c83ab0aac0f889c502bf08dc27a894c82a3273c2bb89d5042a082c4788661137503ee02b80f30c6a164401280cd0556017c2b689ce81e7017c0178057019f0e442a940bf806601ca037c4cb0579017e05f805f004a0d0406d80bf057a015c1cd80cf0b0a142c284828103aa118422e8453099600bc114857902a201bc127825104a60da416680fb095a03ca07dc0db06c210f421b89e10a5a277a037c05701b602fc15e839b0996033c2c2828102a2142c284828701f601bc1668a9a82a3070c00e801302be0cb2037c02f00de137c07940fb8ae6017a079c6bd093d01be07982ed03ce01bc24f40f381b610f421b82f880bf015c06d80bf057a0e6c012802f019e18d42c28281050e1424285805f019a13d44a7405f80ae18d401283250652070c16682cb01e603ec128805f0bbe12b424f800d039d017e4a7805f11e503ee2f689c7137a07cc07988f2819f015c06d80bf057a00942ac8565019a132c3b087570ed6033c39a40bf852e00bc02b80db07220ab40a880fb067a16540b081f704a615b40ea8477047a03544a089551296255c18087330e9a0c842998389017d07de0a880fb067a00bc15680db047a03542ba826483d706a41b4415180ae00bc15680db0b2207aa07dc057005e0de452040f78246151c0d440cf858602d61c380ce8153132c15c402f805e051c3928741004a05443ab402f816a06cc01282ab005e1cf439087310e0e020403580f6805f06cc15580fb00d600bc054871d0e5a07dc52a841481530aac0a88719067a02a410c402f836603ec0358337004a036c479802f126e08fc12c871d0e8e053c138425989da071c0cec9dd140e26f205ac0570722036c31a805308fe190c30a81ab016a0674154823704b203e42658377069a0c6c2b581630012069c03980ac84b3067402b839108fe06ac0a486430166036c0bb82b904b20ea41bb81ca84b30aa41b980530a0618d42ac821f0b2203f416183850cca09cc0bc85f10df2181c18340b580ae0e4423f81ab0c2a190c0298635004a08dc05a84cb069a0c6c2b58163154a00240d340b580ae190c0298237055600941c8847f035618d42ac80db05720d34197831b016a086413f874a81f71be40a88700816b0aac10c82c3016a0e140ec8305108618142db83c903ee1c7205ac71f02a21cea042c52d0afe28c202bc76d010a09d402b8a590ede10e441d875305460dec06d8715036a1ce42df8ac700d60cbc1c78a590ede13ac3a9837b067a0cfc3b282f10ebe07641b782c3016a065c0c88453025209b43b885f9149502d612c82b50169015e3a484ed055209d41bd808501b61c540da8739158e0b8c02b806b01f629d423a807f032a04a419e833f0eca26fc3af42e384ea0e942df4275810a1cac0db8714847305e40bd871884671cc40da870684371cbc0da8704842f1ccc0da870a83971c1c0db8720833b1c040db871c82ef1c7c0db870481fb1c8c0db870a81f7036c27e83c5086e02d621e8924810b02143b640a587020b8a042c0250ebe1c5419b806b010a072c1bd80fd0e720aac05281c5016a1d4c11482ad071a0d2c3b282c3029a10442d785d90436085c29c81d7077603ea05ac0250ebe0cdc035837b0e7209f405a823306960cf4129817705c61dbc2758a010ee105de3af833702ed0296012875f0e2a0cdc035837b0e720aac0ce8229055a0e341a5825d0eca01fc05282c3029a1dbc20884390acd067639c875304fa0672119c0250ebe0cdc3b28233058605340ec8450833b1d4c05a871500d600941bd82ab033a1dbc21c80bf08f61dca0cec75f0e2a0cdc1718177825208e40bb84d7033908e60a78772810b00943af87490e2a09d43a481cb00fe021453a876e839700943af872b02a21d241bc80fd0e721c5419b8271029a24bc3b241518556071c0e540fd8eda161c1bc8151158e296441d876f09d611bc21c8753065e0e3c155833d0e2a143c3b282f103b203f403f81970322114c09481ab04da0c2207ec0fd047216c20a8c38f0b0e0de41d3832f0e56)))) (q (q (q (ReplayFast.packedGroup 6 0x15f4232857b06ce117c22b81bd09aa025424f88c90ffa13442a0802d14b6230a01cc033115209d445d83b90afa15ec0de84b5093e13440454037842208540ff886f0f32187c42a403384be0af4182804d00aa22ec03688c7006622fc03b80370f7a00e40d783010af201e43f18429017f29b4461403784be0af4182804d00aa22ec03688c7006601dc45f857d0af202fc38182e9111207fc108885510de146401b88c2817f101c46387fd088613b43a14033809212cc184886f042608440fd8799111221540198481012a0ae446481410ff901de12f804d00aa22ec45f8077011714644614077809a097c45f8055117601dc3de8251060101de026825f117e08d41828055117612942be836506aa15e403f802b080e09c4131861d006e16ac42a82010f320b9c3f180770116037c412406d8afa15e405f886f061222fc28c88c3006e215410081ff00d902fe109821100db1e641d5888880ab097c15e84ad059a12b4026830504be15f42bd81bd117e01b446184bf09c602fc24f84c9099a232442a82730f7a0bac128886f03f21e6402a84290fc509ce0dd84a7076209c430c858f0a8215bc46340bf809a097c45f8305095a0af42bc80bf040a1ef420386c0817f013412f88bf00da230c28f886e80db15f426382aa809b15f42bc804d07ca013412f82bd05e202fc466806d01db14dc439406d8af209cc03640bf809a02fc176825f057a0bc4297885d04021e8417382e4817f097c15e82f1009a0d941aa857901da02fc03f8263050600cc53681ae850714bc17140ed8afa0d941ae85790a1a035c269828e817f08dc05f80ed108e084c02a878481db08040fd80550f1102fe3da81fb0f6101b621287e680ab015407f80be809b108c12f8305057a0bc446d830711a2013429b887a809b12b417888db094e08143e3802b04e218842d283f30f4a0134076806d084a1fbc03a885f03fa224c141880302de20b2183c42304be0af4178852f11b505061688140860b097c15e857d060e227c2568305060e227c12f889b0afa15e428e83e5114d0c262be84b304a613fa183c25f1136108c21288a70fb608dc426820103f61e4443382e780660b9a182c4f711450c06298886e85f3164c45f4271805609c2178c57d0b250b9621287ea85c71e84109887684bf0b8c1f682e5113e234417888cd04be21cc176885907de1e742bf88d30ae607f4446425f87da227c12f82f18afa0124259826d09ee10b43e0887307fe08d401582f91552187417885ab10b22a5411b87e685f312a4469857307de04f2178c26d10e607e41f7879c85cb0b8c172852d11b609b429d887a85db15f42bc8037850200da172c57d0af2143426982e50a7614b410083ef0f4209b43c442e58a76211c136852d10b90b8e29082e2812b00f404a42e387da0b8c136851b11990b8e294887285c321ec0fc885e859b15f427b42bf88ca115c136821b083d0af623284570832012420b41b3836616b436942b986ca0d540d381cf0966098a145c2750515044623284570076044420e4275837a12b413a42b58a7a21aa155c5790a190aa629e852310f500d62be853d0a621e6401a87a084cb15f42bc8264854715b446b428b84b613444688873079e14ac45d427f8a36234213ac57d0af60ee425c407980720944080807884e70a1c06b4271880e2aa2136c57d04d909be2be80438af2010a136c253085909ae38682678e6a06c4392426589a2145a12fc5351199096e2be857b037a0edc25b849e84b3149445a423f86f6064211ec405041a08044dc4233817a0f2a088c2510221086e12882ea843307c4485421785620d320fbc1f7120a24740f8890e83ef07dc10481fd13d907de4fd81f3144106860238ae7034102be0aa8ae7015d079e1cd858483ab02f417041cb83a62a14243865a8313069c0e68005090e2b820c1c33b0b2d02861c380a082ef0dec563416786f206220b2c363004613a41a9826282bf11ac2064151870a09ba02ec05d078503ee0de80fa815b02b406a88730f120804423413d827a16e20a3c377157504f62eb820f0426223207dc1c104bd03a62598668817302e44de40d585ca099a05bc0b701d203540fa820d04d503a605b821503fe09aa06ac8ff0402279a05bc0b701aa07c4104826a81ab287c0f9891a816f27e44f581fd12050226533832b06d1005e04e8088801f003c00b40a188f6054c0d2406f84c600f449f406b838e0a9c4ba405f8a26106a02bc05f0b7d00be03780b7005e1bf4012402f80de015c017839b016e01ac06d82bd0556096a017c02f00d701bc05b86fc805f0aac050802f01f601aa050c06f014200bc035838102fa015c06d80d5016e01bc01784f501d10286017806b0556028407dca590abd028605b80db057a015c2b28ad10af200bc0be806b070208a41b482cb032e0654050814480d702dc03786fd00d503ce0e3899080d702dc15580db057e1c3403580f311e210844dd40f3816e039e3a081c70ead02de017805706f60e445058057072200bc1bd80b70751038e4d28a07132102de07d8057072200bc1bd806f02fa036c06a80b7055a2964079823d0b2a10dc21e895f042e076410d40b781b6015c017817d00de0dec1c880fb01aa03bc06d816101a202dc1198ac1038e250c06f80e301ce24c4474803f02ca104c1f889990a5a265a05bc941016e) (ReplayFast.packedGroup 6 0x144433e8507002e13dc01a81d9144d003635e80250d2e0dec00d834b0d6a010c3458495003e00542df83a90d4205741c68ae1036a053435681d90cfa266c00682990d51010e02186bc801b007c0068381013605140c8401b805e19f402a86970936123400f8015001a006c35e837b13e213dc01a892f11c207a435a86ad03b22732033c4330815015635e8025830a009424a801f002a003402180550d5a019c039833d027e2a5c35a82a1057501ce02a86ad00861acc0c2802509361254246801f001a00bc288867d0a0e0acc0e786a9038e04fc4bc4067869a01cc159806680e70154021849b092a123400a800d076e1aa40e8807300fe0204043867d0d7e2a5c27c84ed0836042c0fb407380aa1ab410f829708e6010c359836d004a0a7c0c640558d9a010c246800d10761aa40e880550c860324033405580861acc0c28025003e003409f8143038e25ba026c2b100cd010e1bb804280930ddc0244043867e2904366402580861a2c094849b091a0edc012816f0d8a04dc359837f03360644229845708ea0a6c02a809b00f201dc27f804d1246110c49640558252009434586c5026e1acc0cd847508ae0dfc0c8817d00aa136c24a848d002a003400d867d015606d435e86a1067e0e3c1d180730cb2081405b40778252009434586c5026e1acc0cd845708a60a6c23a837f032205c40b7849b091a026c27f804d00f215cc48e40258d1601dc36281370d660dfc012845708a60a6c23a81290936123435e833f0322026c02684ff13ba05cc03c88f880ab025400a8055001a01ca04ac0950087010c34b409580aa01e6094868b0d8a04dc359837f01161afc246800d03360644229807f013603fc35481af009a0dcc03c854b029619b433a85e70b3209140af86ad00661a8203cc07905ed022e23a809d033101563458055026e1b1203bc129032a0dec35e405580aa01dc34b868b0cfa1acc012837f036a1af402486a080ef19f43458131036e009202ac68b0252123400f8015001a0edc045856f0aea015403b816b07da1b1402181370d2e1acc1bf82f705ea06bc16280a50136058c35f89331352100c4d640558d1604a402a40778aea15bc1db891f00ee245a045c3b70116248404a891b0ae601dc49440958d1605c447b408b8d1605bc0b986c5026e1acc4ed8079867e1af202ac337066a1af435980550d6901de22186c480ab0ddc02a406d88ea2942034c2c5072e0392033c02f0cf90156162833905e9013627886a880930e3c50540438d8a04cc345403b872e060a01cca49148a10944b24037871a2aaa01ac4eb0d7d00ce1cc8a60805b0ddc1d440258cfa0094359402986260a12013c02707c600cc014802d117500ce1f38026805b00b40148889004e096c0d6811110de149446184d303fe2152016c029004e12dc1db857d0af600cc55a802d006a230c28c88bf0a4a00ec437403587c6009a016c02704b600cc266802c8067009c2ba803307c6009c014885507d208043cc4033804e00b601483e3117500a601383e90086009c014802d006600d413a828b0076233201ac02704b622c4456803b099a01544354033804e00a40218033116200ec15a403387a2009a016c0270052010c12d87a10f2a00ec13a84d105521e72014c431004e00cc2be8027076e15ec25b8029156a096c26682a9005900a6013825b096e00a43c480350a561e7426387a4805300a429e852b05c2009c12d84c7006d00a6013825b008200a401c88728053131c01440438862009c019852f004e0f9c076403980d20d941b3835d027a084c0564033822206b2016c42311a100a6211887a804f00cc57e8039006609d40168027005214bc439803783f22162014c039006609d40168027037a00dc44f88590052129c20081bb155218640fe888d0ae6234c02688d100921304021404d877215f42bd857909a229b424f40498fce109c4684043913e129c1d7804311a2138c2c785410545010e1438264806f00dc01cc03304ea009c21882bd0072010c019403985e22332019c033004e019c29988b0805b00cc0168275007221ac0138431057a14dc17888b0807300b40198275004e10c415e857d0af20c24458851d007100b60138033005a22b4033852f116100b6016804900870134033857d0086236a033c02708620af4178404d8a46009a024c3df0f3900b61ef802c806f14bc013402d804e14bc3ce4027806600b40268027009200dc456404984ea0fc43ca4027809a00b4024803300ce22b401385730afe22da013c4dd0066221402481bd0af615f4256849f001a197400f801b004e00cc44b820f03fa21ac42882bf00ea08140f487df0f720abc20380dd0cf1019e016804904ea0134137827e809b00b4296804980660f5c44b88b104da21ac02688ad04b2019c3ca80e9046a01243dc802b009a22b4136886b05e20ffc54f861d0b562a543ef823703f62142033c04d115a09b4435857d0af2149445a855b00ab07e4428404d84da21ac02487b9096615f42bd8579037a0b341f8879501d607e442884cd093e10ec33f403987ca22d201bc3db0f3900b62be82bd05f200cc45482751176022c0168889006622a413a8037117500b601988a904ea22ec016885500ce14644618603060100b601988a90072231c44d802d04ea22ec2bc8519017d00b613a88bb097a06ec25283af0772)) (q (ReplayFast.packedGroup 6 0xe0408d819108a600c40a28ac5150e0b2c30f832c83e702d44f1853913c1048607a80570682159409081bb83de099a090c34102422a3c11b810e824302d40dd40f580ae0f1405a80f5024208b4210819381ce27ea090c3c5016a03d402b822d017103d602b82b7078a02d41a08121021615941cd858515a20a040dd80f5032e064c1a781af15920cb20ddc8f913c608044e64121856e0484081842101ce18c20b6c1c70e5904861a0856507361614143810e817324744ee816f02da25fc0fd89b0816b13f40c080b9055e02d41a040b989fa0abc1298057030208b405c84ab09ee139454781d301a205844ce89b3132607cc475810307c2251421489aa817313f41578181017202d40e940b989fa015c1168253049a095c2bc80b7021602e40dd8267023606442298031051a051456281210432160c2728202845b0cdc3ab422784d62b3a10cc0d11366148c4d742138e5a02f439d421185421d3a107c1630a0103d601a826680bf03d402f40438842010a102c205089d043628984210219081e0b8870683bb1c7c0d8872e82e31cc40d8872081770e5405d414194561a144f7412587f2049208ec11d0e61028605e8507014227fc566411d83321d2a028c35f05920142015c2a10a0e10cc1fb84eb08de05ec23e8389028220dc31d863f06860894113855d0cde12842dd859f00ce10241e381a5047600ac2548543023a076c0ee8170840703f427b41cb8e7a072c3a540b595d62a3a043c2c10169015e101870d00ae0acc067871480af080c38a870d0e1e1c04277846f00ae1be404380670c6e17ac0ac80ab0e0d015e02b81f90e19015e38087050e1e13bc02b86f908e20dc404382450bd216a403340578e1e1c3438a820700ae1bfa103c7050e02072e219847d0395081632485f4840700bc36940f181e22b6a0fdc081158907e61bd88e080d32a3c01d81c100d107c61bb892e824f0e442b2892f067a119a052c127014907be568811a83d72b14193814481570a9c05541e9871e026c08d823f08a6185454481aa8277032417f813a83c70a9c0e389f483a30e0404d82af0b8a13dc1c08229013606da0e7c0c3018e004a0e5c29d043e0e241fb8507142901de0e384c280df0d641bd809b00ee01bc11f401d843e00720e4c33500b5070e1bc82b306950706269846281bb0e6c06e415986ee056200ac1b1002902be0d880ae803f007c47a41b595d606d428841bf84c606dc27b41bd807e06f448c81f3143906f61048218817302e40de81ff0b4506f64e081f1139506ee01f81bb041607c451141bb947207d450e4181890e1242090c181024106de13184b304b9044e08981cb159d02fe05f804e836b08b4131416b8af208a40b5402189ba137c01041af802200140a2419b8a0e2b320afc15f035105c60b8819a835b0924127836882bf124c24c851104c103a60d680e902bd06b60748314800703a4001419b81d213820b8c0e9063d04ce1c3814d026606820aac47302a905a601786f082b30e44505406b834e01aa01bc0b3006d051e2f3858b05be090209ec2ad067e051a06fc5070712290a05dc0df017503a636380e90d1103fe062824681f704041a540e981d21b0a02bc04900ad03a607486cb0d3e014c28186350ab20ed41d883b308f2112c323859b09e610ba02dc1d900b503a623d817b076a0ecc09e8645076a0ec40a7844c81bb0c641408a86807b00f4179400b80160372052c00b01490036005800c81cb002c07440df80160392056c00b01bd0176005805c8043002c05640138042002e00986bb00160de407d84e9004605c436440d98882006600c8a2503e6249a00cc20d03ea243a009c6c901fe127424b848f002606f400c86bb05620acc28884f9075a014c353845308ba118406c817106ee0e840ac810b020e18c420e81c70d5e1a640b486aa82b3123c24e84f9037e06f40ac81f681d707240754163801200140b14127862e0c3c09340dd830203740b240df8676037a0ccc29d046505f614e817c80d30cec03441258c2a04920cac29d05a506161c082ee81bf0e4c06f40858a6a02120c1c375046105f61b984fa81ab009c06a4175870e15c20b9c33d071505c60e081c30af20e441b4416b87360da203bc38100ed05a605e85070866258a0afc54f0a9a12120aec56d0c69002e00583910d91007614c815080170ea41bb837b0d621a9c00e800b027e06f43438695026201aa0acc4ed0d4d052e11e8405139607cc4e0414382f611f41fb83d8803f007c4e44141886624ea028c29300a20a3a09ec46d094104ee1cc80c9017504a62b1850b03cd044616a85b281ff00bc33d40ed883603d401f400d801a199a075c00d0ac10226006808881d3003409d40e5801a056206fc00d03c50146006805081bb00344c0405d801a017205fc00d156902b6006849e8043003401040ab838e090a052c00d012e184a04ac095131223cc0b58972812b05d4473816911d502060048ad280f308a4157829280ef026c12e404d8c1e0134101820703de287a026c04d03e20a42039c3910b0901561538a32809b285c0fa8a2a8087040c3184033819200ca01bc2ad006d00d60648642804b07940f5401f83e600fa00dc397067a1594233834a802b0e24057400d8d7a009434b837b092a0054006892f009a1ad453e86bd009a1ab4012869706f6126c24a848d005e) (ReplayFast.packedGroup 6 0xdec04b808f01f602ea041c2c30262162203dc16101a209ac4c681f5130901d61bf808a80e30df41b4808901d602641a7808280bf0cdc19a876d0ebe07c43b2405b845216842e24057805e1b9a028c1c70e7d010e01786ec808300bc379403f87220cf454785650df624bc1408a5e802f005c135403d871a0ac4470834d06a20cf409d403b836204ca015c099005500ce1b581c706620b6a016c5150075004e2bc839b09760df4157809f002605940b5401386fa08a4157809f006600ac13181b7005a004a019c22f01860fec049807c805b031c028402b855e08a41be83be804b0e44016401f817a00aa001c0030b4d006614e819a802b03f4538400783620552000c0010ebe015c159800105621d241b5875309da071c0be85e70cea00643b8400180020054019805705660ac40298073004a017c3218237000e01c200ac057056200044f882b3052e007c0598105020200543af875304fa016c3a4836d043e066c2f785e3038e00fc2998240802b015c158800113e20acc00a873d040e047200ac01f02020414059800100ae27c411c82b105660a5c020805b007a1cb42398014807b0db4239821f038e00fc293803d02a20e243998a8f051a01cc29f404180ae0ac400089f105660a5c39d871f06de071c27687510aa2006409c8673028e19d201fc03f140e03b200fc057056200044f882b3052e007c3af855704721d4c02d875304fa11cc3a48739017a00f200fc05705620acc14b80410e7a1d2c3988389017a11f400f85f50eba175405081a50eaa05240934041800210ec0208507052e015c159800113e2016c239836d056208e403a872d02da13b410f817d02a217a42f380430e66172c33a807f0a262a3c19e8581031a01cc16b89fa80eb141c239805705660a5c1c480bd007a00563a380150e0101ce575848714e100f6276821f159a00f42f7405b8e3a1c641b78a028083015c158800113e20acc39d871f06de13b40e38473008601fc02081dd0e09015e000805700e6296439282af0e9e1d5c3b6863515b616442ac81490ec2033402d82c30c0a0ef40c1876880e7015c000817f0eda014c31a8579073a11fc56d85910ac6029c32180c900f60da41c18475024a144202bc05700021cd41578a590e4a11cc3a783890eae1c34036c0af0ed5015e00082b700ae0274036870308761d5c3a081c70eda010c01f82870a72149c0f38a8f142203342b589fc80af0adc39a826b0e4a11cc1c1874109da008c3ab81c70eda0dbc000804100fe015c21d80438086043a02bc76b073615e4143827903ce2a3c1b48559019a021c3b04041815611a40c5403d86de19bc088401f817a066a00cc55107a90006000876d05660ac427e83c501ae155c00c8a130ebe071c3a440198d0a108433b8a4d125608045134001807a00040038adb003e0acc01a84fd078a190c00c868500ea07da00cc0290032118c24381cc803f00040208adb003e015c157847f073a038423186350002001c01e803315b60e740bf8579014e06b4038c1f70a6606f202bc39d02fe15e412b824d09560da427b80a709ca0982020c001003e0abc01e8adb00ae056c02081ed0c060982020c00115b6001c01e801f00ae056c019839d02fe15e405b8041035a029c130864b07e9015e157800715b60e740bf857908b202dc0d68123014e057a01ec15d000100ce0828642804b2b6c1ce817f0af20e84321863500a601ec07b401f800211fc01982b6800f040c3214001803e0acc15880010842040c08580070c61000600f82b3004a1a1400084fd078a0ac40fb84cd03a6118c0934029828a00a40ff8215121d00a651281fd124d006600c80290412082c4934029923a083451e40258002007c15983c509fa0ac40038019039a069c3818487091200142888a9700e60eb40a284530c5615940898057066e081a00cc9fb141e085448240018aea007c15982b1000e0e841e284fd00021084081810b0c61001e0dc8007038e05b43a2873b042600aa003c75903961cc2000c001072215e400c802501b207340d384870912001c28881e5062201ca012c579078200a403984e7156d006600085790b2a006422081cd034e122c24480070012009200fc057007a08b4038821b003e0abc27e83c50aea064a00fc03d00e2086c02b822d020e04242bc82b70136095404c824b003e2a34266801100c6074c09f809500521184146401f84d6007c219876680e3015c116803d020e15e403882af09fa0f142898001016a02e41a082af020215e413b828103c2037414a845b0706063c05240b581ce1102038c107056e026c12a824b04a209ac0a58071044e00a41a04071904e1df41068812807b01c402b80b50ece13ac01e82af0d0a039c116857513f500f602b80f50ece13ac1338071016a046c02b822d056e24f41c08191007a06bc54681f702160fac0fd8a3a823715ac15b81ef068103d6090857500e3015c07a822d055e02d408d81f304ce0e040c881af0ece13ac49e81bb017201c43278a85072e07aa0ddc057045a28f451081bb03ea042c4fd8a3b008207ee2018a3683e7046c090c057045a02d409089dc837708b40a2ca3d123a0804510411b823604862758766823703d402b83410aca0e5c05a85790236042c0dd800111f2278c100820d139a270c18781ac823703d402b83410aca0e5c09081f304ce))) (q (q (ReplayFast.packedGroup 6 0xbc007809b00061db40088a8f0aca2b441ab81b5086a131c01f81850aed00461348211019a028c05e84a2801300bc00780030eda01a43b0870d029a1554108899f014600ac50b4007800a00bc007800d0e6a0e2413480030eda1c94239870d04d6001c4e7806d0eae01a42aa4007800a09a41084005801201041c8802f001e003401280050e0e001c00880d102c2165441d870103120a9c0794011803a006a003c02f001e0034002870702e603440b080cf0e020a9c27681c701c50016017800f072229e400680050e621c8423e800702e60042003c02f001e0034002873108fa0e4453c872102e2001c39e81990e960074008c75500761d6a003c391005e003c0e1883b0b290016017800f072229e40068043003a04a40688161000e2b840088005027e033c0068189006611f401b803d038e00d438e403792d2264409882a70e3900ce0b6872d054e2642003c02f001e0034021801d02c203441c88a79019e001c0b6872d0e320a9c09889910e0625aa003c33706de08e423e80070e460e1c161871d054e13b40198076800f11cc0d88007006a00e42e183450b9a068c0cf80370079010e017800f072229e4006801b01a205842ca80430e5e1d34022871e80870a844cd804903b21ccc23e83890071006e54781730382006a01ac38700690106004802f0082003a01ac14d0071002600486fb001200bc0078043067e013c4f881f9006a13f41e280d70aae01543a4404f80860cfc017800f0e2a003439587650e721d7c022c1b102620e1c0a6847d0341010e1a680098e2a00bc0078001067e0ac40048003008601144f884fd01ae155c02f8a3e808b00bc0078749001a1ce439581b10331010e017800f000613b43a44013867602b417b400f8de6003c0ac8042801f010c00989f7001d00fe27380be8057018c06580b103ce2822009c04300560de4009838f007e1bcc23f80f901e100fe01f80128057004c015803f8b221bca015c6db0dca0dc400981790dd600ac37482c30dda1bcc56d864300a602cc28185fd00121b4c0b1820f026201aa015c04302b21bca009c6db0de611cc00986d30dc2010c0ac86f1015e1ba2009c6e107120e1c37386eb0dda00fc379400b805615e41cd84bb039e08a4001828f00260df4022800b00c6018400c807900b601fc28481d103ae140c09e873504720d6c3b3847d09d610cc1fb802300ce0f640b5862f0ec20b0431c85490ed60e1c2158153088e0c32005c00b00e100ce19b81c7046a0b44019826b06820672019c719043e071c1688009006608d436d81b3054a275c50389ba8067087c38f838d00121c8c0a68349068e087419b804f0bf200ca027c5cd0a92014417e4033843e1c7c1c680090e460534110822306920d1c10e83370d26071c1b5823505a200cc16c804f0c161754028810d05fe01644c1816f11d10146059847d0349013e096813505860cdc0a68175060613140ef80e880931c8c0ec871e808f0dcc3a0403d80a21d5201ac06f14f100c629489b4803b0cf410b40198726256200bc289009d003600680170c861db200bc00d0eda2b6c006876b08f2052405980170e9e00743a085910c6a1d842ac8385003208143b440278eae1dac38681570ed10076006876d004e014c00e8181002e2baa013c591001a005c3a7876108b20764006801d0ece13ac00b80030422286a00ec017001a1db431a805315ba000c04f843b022e0fa432f4017806a1db4006c0170062009c006803d003a1caa018c02702ce1d2200ec37502f200c402480470ea61d7c00e8764808f012400084ed046a2b6c023805302c601cc0d381e2808f056432180b315b6052401a87550e960e1400c85f10c6a181c38385590391005e0f8833d00020d32001c2b30eda017400b82af05660a5c11a80db003e0ffc52c870d0d721d3c39a872503aa141c05e82cf06ea11cc11285cf0ba616dc2f9818b008e08ec097812b03b6000a00bc00106fa0abc1598057002e007e35c874f003e1cd202bc05700bb190c000837d018a05fc1ce8adb055e023405482c70a09015e159876c803f007c3b340458456024403e83fd037d00e609881b10341009e0ac800102ba0d32004c02f00720024013838d056201142f086e8808b0cdc3694009808a0ac415686e5004e002402b86e9038e27ec379805d13fa079c290856913f101761408287096202dc1f7863080af0ddc013864c808b0ac41568044804f0ac4017833f067a003a004c2b1055a0a5c02b83a1005e01141c6833f0dca0dcc0118027038a069c0e680ef0dd2002424586db067a06a437586d306d215140414057805e0ab424184210d0a281c158804500520a040c48a8f0de5011627686e48083056400040398072015c18580008073015c19f80008063140c0298556801f1b4c37586e90dde0ccc1b782c308da04dc2a882dd0c0216d42228168801b00340188045001e00e41c780d308fe0102022c02f15b6003437940398b7e003401784cb0de500c619e8176801b0dec00680870062065c22982fb020a0d2a006c00d00ba18a2006c00d03d227c402e82fb0c86114c315811f008a019401c81090b7d00e608a82b101ae155c1e284fd0071017600681010b7d00361c7837b0322065c22982fb035603040b1800c80630e3c1bd80ff010e06440cb845305f606ac060805d01ca00c40008116810f) (ReplayFast.packedGroup 4 0x6c1bf807506d21da43b384fd058211b421f83f70866050c08c8998803709ac03d8982803300040028341000d00060028007005e003c19d80010eae00143b5870d000e1da40ab85730109005e002802f001e1db429a8211054e1d040058026802b15d40034013800a1d82008c16101a2268a004c16101a22692003c005000e1d04276802f001e003439a817b0eda0a9c00480110aca0054009874f056e01a41c480df145a1d5c0ca85ee802700bc00780050012001c3b680110aca00543b58741054e13b400687350a12006c009802d0001004e00b8a2d134a00643868081159208b400980ad0cba15da00dc14f0e1900460048005000e1d0415384ed005e003c00687350ec2006c00881530ed5006e15b80a312ba286c2588323009900460048005000e1d0415384ed005e003c3b6839b0a12004400d801d0a7200842aa8a2c80430a04014810b0aaa28ea00ec5551479006e26d8021073e000407380cd02810046004800709fa12c4017800f000a003421d855502c226b429c89ae80130014003874109da00bc007800d0e6a1db4547876b0ec2054c2aa8161136626c429384fd087626b2003c02f001e001400180070e9e1db4005870d045a1dac3ab876902ae15442968535145e15bc5154007800a00bc007800d000e1cd413480090702)) (q (ReplayFast.packedGroup 2 0xbc007800d002e0004004852d09da004400187408013001c00c802f001e0034002801700021c3402580130e6a05343b6801b0012004429c89a1030e10ec005801e80370014011802f001e003400380190e1a1cd4000876b08f6012c009814d070e05ec3b685790006011c3a082b707360a0413d8af301aa) (q (ReplayFast.packedGroup 1 0x2415b856d03cd00260178009001d000e017800f00060026002876d00022a3c006816101a20054004853b006100264d38521134500060038575000a) (ReplayFast.packedGroup 0 0xa1db400380010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17480 : (runProg 6 (evenMask 217) (s17480,get4 s17480 0) p17480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h56 h62 h64 h80 h84 h100 h103 h108 h120 h124 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2285 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2288 100) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s17480 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z6214,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z999 20),Z7531,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1936,Z3569⟩,⟨⟨Z261,Z6494,Z261,Z261⟩,Z1181,(R u49 Z2498 49),(R (R Z4078 u32 32) u76 76)⟩,⟨⟨Z382,Z6798,Z382,Z382⟩,Z1380,(R (R Z2786 u120 120) u126 126),(R (R (R Z4961 u48 48) u76 76) u112 112)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z7285,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1534 93),(R u62 (R Z3183 u61 61) 62),Z5974⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6314 u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1050 29),Z7583,(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z1976,Z3641⟩,⟨⟨Z290,Z6550,Z290,Z290⟩,(R u56 (R u20 Z1208 20) 56),(R u49 Z2523 49),(R (R Z4236 u48 48) u112 112)⟩,⟨⟨(R u65 Z440 65),Z6842,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1406,(R u64 (R u56 Z2845 56) 64),(R (R Z5122 u48 48) u112 112)⟩,⟨⟨Z747,Z7335,Z747,Z747⟩,Z1643,Z3351,Z6012⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6386,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1117,Z7725,Z1117,Z1117⟩,Z2145,Z3710⟩,⟨⟨Z328,Z6614,Z328,Z328⟩,Z1254,(R u49 Z2588 49),(R Z4620 u63 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z7053 u80 80),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R (R Z1460 u76 76) u84 84),(R u49 Z2895 49),(R (R (R Z5459 u32 32) u48 48) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7405 u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1735 u36 36),Z3434,Z6080⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6450,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1144,(R u109 Z2321 109),Z3848⟩,⟨⟨Z356,Z6684,Z356,Z356⟩,Z1335,Z2681,(R (R Z4779 u48 48) u112 112)⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z7107,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,(R u93 Z1494 93),(R u124 Z3029 124),(R (R (R Z5658 u32 32) u48 48) u112 112)⟩,⟨⟨Z979,(R Z7463 u80 80),Z979,Z979⟩,(R u100 Z1854 100),Z3527,Z6138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6246,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1003 20),Z7542,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1945,Z3577⟩,⟨⟨Z269,Z6504,Z269,Z269⟩,Z1187,(R u113 Z2507 113),(R (R (R Z4103 u48 48) u76 76) u112 112)⟩,⟨⟨Z395,Z6807,Z395,Z395⟩,Z1384,Z2828,(R (R Z4995 u76 76) u106 106)⟩,⟨⟨Z694,(R Z7296 u80 80),Z694,Z694⟩,(R u29 Z1567 29),(R Z3261 u128 128),Z5984⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6330 u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),Z7625,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u39 Z1996 39),Z3647⟩,⟨⟨Z295,Z6572,Z295,Z295⟩,(R u56 Z1217 56),(R u49 Z2530 49),(R (R Z4352 u48 48) u112 112)⟩,⟨⟨Z459,Z6871,Z459,Z459⟩,Z1410,(R u64 (R u56 Z2849 56) 64),(R (R (R Z5178 u48 48) u107 107) u112 112)⟩,⟨⟨(R Z771 u80 80),Z7343,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1656 u80 80) u128 128),Z3373,Z6030⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6406,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1122,Z7808,Z1122,Z1122⟩,Z2209,Z3722⟩,⟨⟨Z334,Z6624,Z334,Z334⟩,(R u93 Z1287 93),(R u113 Z2603 113),(R (R (R Z4706 u48 48) u63 63) u112 112)⟩,⟨⟨Z512,(R Z7068 u80 80),Z512,Z512⟩,(R u29 Z1477 29),Z2942,(R (R (R Z5502 u48 48) u63 63) u112 112)⟩,⟨⟨Z926,(R Z7415 u80 80),Z926,Z926⟩,(R Z1763 u106 106),Z3455,Z6102⟩⟩,⟨⟨⟨Z141,Z6458,Z141,Z141⟩,Z1148,(R u109 Z2328 109),Z3866⟩,⟨⟨Z364,Z6765,Z364,Z364⟩,Z1347,Z2734,(R (R Z4833 u48 48) u112 112)⟩,⟨⟨Z566,Z7174,Z566,Z566⟩,(R u93 Z1499 93),(R u124 (R u108 Z3086 108) 124),(R (R (R (R Z5733 u32 32) u48 48) u106 106) u112 112)⟩,⟨⟨(R Z985 u84 84),Z7493,(R Z985 u84 84),(R Z985 u84 84)⟩,(R u108 (R u100 Z1859 100) 108),Z3533,Z6150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6278,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1007 20),Z7553,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1964,Z3594⟩,⟨⟨Z276,Z6518,Z276,Z276⟩,Z1196,(R u113 Z2511 113),(R Z4164 u106 106)⟩,⟨⟨Z402,Z6818,Z402,Z402⟩,Z1390,(R (R Z2836 u103 103) u120 120),(R (R (R Z5041 u63 63) u76 76) u106 106)⟩,⟨⟨(R Z718 u80 80),Z7308,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u93 Z1583 93),Z3319,Z5992⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6354,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z7675,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2030,Z3672⟩,⟨⟨Z299,Z6584,Z299,Z299⟩,Z1235,(R u113 Z2554 113),(R (R Z4450 u48 48) u112 112)⟩,⟨⟨Z471,Z6918,Z471,Z471⟩,(R u20 Z1415 20),(R u56 Z2853 56),(R (R Z5242 u48 48) u112 112)⟩,⟨⟨Z778,Z7348,Z778,Z778⟩,(R u49 (R u1 Z1675 1) 49),Z3393,Z6052⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6416,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1133,Z7844,Z1133,Z1133⟩,(R (R u45 Z2312 45) u61 61),Z3739⟩,⟨⟨(R Z348 u103 103),Z6660,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1307,(R u113 Z2613 113),(R Z4737 u76 76)⟩,⟨⟨Z522,(R Z7074 u80 80),Z522,Z522⟩,(R u93 Z1486 93),(R u62 Z2965 62),(R (R (R Z5567 u48 48) u106 106) u112 112)⟩,⟨⟨(R Z932 u84 84),(R Z7425 u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u108 (R u100 Z1846 100) 108),Z3463,Z6114⟩⟩,⟨⟨⟨(R u100 Z180 100),Z6470,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1171,(R u45 Z2338 45),Z3875⟩,⟨⟨Z369,(R Z6781 u80 80),Z369,Z369⟩,Z1354,(R u62 Z2754 62),(R (R (R Z4889 u48 48) u107 107) u112 112)⟩,⟨⟨Z577,(R Z7190 u80 80),Z577,Z577⟩,(R u29 Z1508 29),(R u124 Z3093 124),(R (R (R (R Z5846 u48 48) u63 63) u106 106) u112 112)⟩,⟨⟨(R u20 Z991 20),Z7504,(R u20 Z991 20),(R u20 Z991 20)⟩,(R u100 Z1863 100),Z3539,Z6170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6302 u80 80),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1014 20),Z7572,(R u20 Z1014 20),(R u20 Z1014 20)⟩,Z1972,Z3632⟩,⟨⟨Z285,Z6538,Z285,Z285⟩,(R u20 Z1202 20),(R u113 Z2515 113),Z4202⟩,⟨⟨Z406,Z6831,Z406,Z406⟩,Z1395,(R u56 Z2841 56),(R (R Z5068 u48 48) u112 112)⟩,⟨⟨Z722,Z7315,Z722,Z722⟩,(R u93 Z1593 93),Z3327,Z6000⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6370,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z7706,Z1107,Z1107⟩,(R u56 Z2046 56),Z3680⟩,⟨⟨(R u39 Z310 39),Z6606,(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1250 u84 84) u120 120),Z2574,(R (R (R Z4533 u32 32) u48 48) u112 112)⟩,⟨⟨Z478,(R Z6938 u80 80),Z478,Z478⟩,Z1440,(R u64 (R u56 Z2857 56) 64),(R (R (R Z5306 u48 48) u63 63) u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7398 u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u113 (R u65 Z1701 65) 113),Z3422,Z6068⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6428,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1137,(R u109 Z2317 109),Z3773⟩,⟨⟨(R Z352 u103 103),Z6674,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1328,(R u113 Z2617 113),Z4759⟩,⟨⟨Z550,Z7087,Z550,Z550⟩,(R u93 Z1490 93),Z2999,(R (R Z5620 u48 48) u112 112)⟩,⟨⟨(R u20 Z941 20),(R Z7432 u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,(R u100 Z1850 100),Z3508,Z6130⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6478,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1177,(R u45 (R u39 Z2393 39) 45),Z4016⟩,⟨⟨Z377,(R Z6788 u80 80),Z377,Z377⟩,Z1358,(R (R Z2782 u120 120) u126 126),(R (R (R Z4916 u48 48) u76 76) u112 112)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z7211,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1528 93),(R u109 (R u93 Z3147 93) 109),Z5962⟩,⟨⟨(R u20 Z995 20),Z7516,(R u20 Z995 20),(R u20 Z995 20)⟩,(R u109 Z1905 109),Z3563,Z6198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6220,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1000 20),Z7533,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1937,Z3572⟩,⟨⟨Z262,Z6498,Z262,Z262⟩,Z1182,(R u49 Z2503 49),(R Z4088 u76 76)⟩,⟨⟨Z385,Z6800,Z385,Z385⟩,Z1381,Z2787,(R (R Z4972 u76 76) u106 106)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z7293 u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1552 u126 126),Z3255,Z5978⟩⟩,⟨⟨⟨Z35,(R Z6318 u80 80),Z35,Z35⟩,⟨(R u29 Z1051 29),Z7606,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u39 Z1983 39),Z3642⟩,⟨⟨Z292,Z6552,Z292,Z292⟩,(R u56 Z1211 56),(R u49 Z2524 49),Z4334⟩,⟨⟨(R u65 Z446 65),Z6843,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1407,(R u56 Z2846 56),(R (R Z5133 u48 48) u112 112)⟩,⟨⟨Z748,Z7337,Z748,Z748⟩,(R Z1653 u80 80),Z3352,Z6014⟩⟩,⟨⟨⟨Z87,Z6401,Z87,Z87⟩,⟨Z1118,Z7761,Z1118,Z1118⟩,Z2156,Z3713⟩,⟨⟨Z329,Z6616,Z329,Z329⟩,(R u29 Z1255 29),(R u49 Z2589 49),(R (R (R Z4655 u48 48) u106 106) u112 112)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z7054,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u29 Z1470 29),(R u49 Z2901 49),(R Z5474 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7406 u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1736 u36 36),Z3451,Z6082⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6452,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1145,(R u109 Z2324 109),Z3854⟩,⟨⟨Z358,Z6732,Z358,Z358⟩,Z1336,(R u49 Z2682 49),Z4804⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z7148,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,(R u93 Z1496 93),(R u124 Z3030 124),(R (R (R Z5693 u48 48) u107 107) u112 112)⟩,⟨⟨Z980,(R Z7474 u80 80),Z980,Z980⟩,(R u108 (R u100 Z1855 100) 108),Z3528,Z6140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6258,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1004 20),Z7543,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1948,Z3578⟩,⟨⟨Z270,Z6510,Z270,Z270⟩,Z1190,(R u113 Z2508 113),(R (R (R Z4104 u48 48) u76 76) u112 112)⟩,⟨⟨Z398,Z6810,Z398,Z398⟩,Z1385,Z2831,(R (R (R Z4997 u48 48) u76 76) u112 112)⟩,⟨⟨Z695,(R Z7299 u80 80),Z695,Z695⟩,(R u93 Z1580 93),Z3263,Z5986⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6334 u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z7637,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u39 Z1998 39),Z3649⟩,⟨⟨Z296,Z6578,Z296,Z296⟩,(R u56 (R u20 Z1220 20) 56),(R u113 Z2549 113),Z4370⟩,⟨⟨Z460,Z6874,Z460,Z460⟩,Z1411,(R u56 Z2850 56),(R (R (R Z5186 u48 48) u63 63) u112 112)⟩,⟨⟨(R Z773 u80 80),Z7344,(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1657 u80 80) u128 128),Z3375,(R Z6042 u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6410,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,Z7810,Z1124,Z1124⟩,(R Z2210 u44 44),Z3733⟩,⟨⟨Z340,Z6654,Z340,Z340⟩,(R u93 Z1292 93),(R u113 Z2604 113),(R (R (R Z4707 u48 48) u63 63) u112 112)⟩,⟨⟨Z513,(R Z7069 u80 80),Z513,Z513⟩,(R (R u29 Z1483 29) u61 61),Z2946,(R (R Z5516 u48 48) u112 112)⟩,⟨⟨Z927,(R Z7417 u80 80),Z927,Z927⟩,(R Z1789 u36 36),Z3456,Z6106⟩⟩,⟨⟨⟨(R u20 Z158 20),Z6460,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1154,(R u45 Z2334 45),Z3868⟩,⟨⟨Z365,Z6768,Z365,Z365⟩,Z1348,(R u62 (R u56 Z2748 56) 62),(R (R Z4844 u48 48) u112 112)⟩,⟨⟨Z567,Z7176,Z567,Z567⟩,(R u29 Z1505 29),(R u124 Z3087 124),(R (R (R (R Z5738 u32 32) u48 48) u107 107) u112 112)⟩,⟨⟨(R Z986 u84 84),Z7495,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u100 Z1860 100),Z3534,Z6152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6294 u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1008 20),Z7557,(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z1966,Z3595⟩,⟨⟨Z277,Z6520,Z277,Z277⟩,Z1198,(R u113 Z2512 113),(R (R Z4169 u48 48) u112 112)⟩,⟨⟨(R Z403 u80 80),Z6823,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1391,(R (R Z2837 u103 103) u120 120),(R (R (R (R Z5042 u48 48) u76 76) u107 107) u112 112)⟩,⟨⟨(R Z719 u80 80),Z7309,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u93 Z1590 93),Z3320,Z5994⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6358,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,Z7678,Z1091,Z1091⟩,(R u56 (R u39 Z2033 39) 56),Z3675⟩,⟨⟨Z300,Z6586,Z300,Z300⟩,Z1241,(R u113 Z2555 113),(R (R Z4452 u48 48) u112 112)⟩,⟨⟨Z472,Z6921,Z472,Z472⟩,Z1416,(R u64 (R u56 Z2854 56) 64),(R (R Z5253 u48 48) u112 112)⟩,⟨⟨Z779,Z7349,Z779,Z779⟩,(R u49 (R u1 Z1678 1) 49),Z3394,Z6054⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6418,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1134,Z7846,Z1134,Z1134⟩,(R u109 Z2313 109),Z3756⟩,⟨⟨(R Z349 u103 103),Z6664,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1309,(R u113 Z2614 113),(R (R (R Z4746 u48 48) u76 76) u112 112)⟩,⟨⟨Z531,(R Z7076 u80 80),Z531,Z531⟩,(R u93 Z1487 93),(R Z2970 u60 60),(R (R (R Z5580 u48 48) u63 63) u112 112)⟩,⟨⟨(R Z933 u84 84),(R Z7426 u80 80),(R Z933 u84 84),(R Z933 u84 84)⟩,(R u100 Z1847 100),Z3464,Z6118⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z6472,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1172,(R u62 (R u45 Z2339 45) 62),Z3876⟩,⟨⟨Z370,(R Z6782 u80 80),Z370,Z370⟩,Z1355,Z2770,(R (R (R Z4897 u48 48) u63 63) u112 112)⟩,⟨⟨Z579,(R Z7191 u80 80),Z579,Z579⟩,(R u62 (R u29 Z1509 29) 62),(R u124 (R u108 Z3094 108) 124),(R (R (R (R Z5856 u48 48) u63 63) u107 107) u112 112)⟩,⟨⟨(R u20 Z992 20),Z7506,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u108 (R u100 Z1864 100) 108),Z3540,Z6178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6304 u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1015 20),Z7573,(R u20 Z1015 20),(R u20 Z1015 20)⟩,Z1973,Z3633⟩,⟨⟨Z287,Z6540,Z287,Z287⟩,Z1204,(R u113 Z2516 113),(R Z4210 u32 32)⟩,⟨⟨(R u1 Z408 1),Z6833,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1396,(R u64 (R u56 Z2842 56) 64),Z5093⟩,⟨⟨Z729,Z7320,Z729,Z729⟩,(R u93 Z1594 93),Z3335,Z6006⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6372,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z7707,Z1108,Z1108⟩,(R u100 Z2069 100),Z3682⟩,⟨⟨(R u39 Z315 39),Z6608,(R u39 Z315 39),(R u39 Z315 39)⟩,(R Z1251 u120 120),(R u49 Z2578 49),(R (R (R Z4534 u32 32) u48 48) u112 112)⟩,⟨⟨Z491,Z6951,Z491,Z491⟩,(R u124 Z1443 124),(R u64 (R u56 Z2858 56) 64),(R (R Z5426 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7399 u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u113 (R u65 Z1704 65) 113),Z3427,Z6070⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6430,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1140,(R u109 Z2318 109),Z3774⟩,⟨⟨Z353,Z6676,Z353,Z353⟩,Z1329,Z2628,(R (R Z4763 u48 48) u112 112)⟩,⟨⟨Z555,Z7089,Z555,Z555⟩,(R u93 Z1491 93),(R (R Z3021 u60 60) u63 63),(R (R (R Z5633 u48 48) u106 106) u112 112)⟩,⟨⟨(R u20 Z942 20),(R Z7438 u80 80),(R u20 Z942 20),(R u20 Z942 20)⟩,(R u100 Z1851 100),Z3509,Z6132⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6480,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1178,(R u45 Z2395 45),(R (R Z4030 u48 48) u112 112)⟩,⟨⟨Z378,Z6793,Z378,Z378⟩,Z1359,(R Z2783 u120 120),(R (R Z4920 u63 63) u76 76)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z7215,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1529 93),(R u109 (R u93 Z3150 93) 109),Z5966⟩,⟨⟨(R u20 Z996 20),Z7517,(R u20 Z996 20),(R u20 Z996 20)⟩,(R u109 Z1906 109),Z3564,Z6202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6238,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1001 20),Z7540,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1940,Z3574⟩,⟨⟨Z263,Z6500,Z263,Z263⟩,Z1183,(R u49 Z2505 49),(R (R Z4100 u76 76) u107 107)⟩,⟨⟨Z389,Z6801,Z389,Z389⟩,Z1382,(R u56 (R u39 Z2790 39) 56),(R (R (R Z4974 u48 48) u76 76) u112 112)⟩,⟨⟨Z671,(R Z7294 u80 80),Z671,Z671⟩,(R u29 Z1564 29),(R Z3259 u128 128),Z5980⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6320 u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1056 29),Z7618,(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u39 Z1984 39),Z3644⟩,⟨⟨Z293,Z6554,Z293,Z293⟩,(R u20 Z1213 20),(R u49 Z2525 49),Z4336⟩,⟨⟨(R u65 Z447 65),Z6858,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1408,(R u56 Z2847 56),(R (R (R Z5143 u32 32) u48 48) u112 112)⟩,⟨⟨Z750,Z7338,Z750,Z750⟩,(R Z1654 u128 128),Z3359,Z6016⟩⟩,⟨⟨⟨Z88,Z6402,Z88,Z88⟩,⟨Z1119,Z7787,Z1119,Z1119⟩,(R Z2159 u44 44),Z3718⟩,⟨⟨Z331,Z6618,Z331,Z331⟩,(R u93 Z1281 93),(R u49 Z2590 49),(R (R (R Z4656 u48 48) u106 106) u112 112)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z7057,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u29 Z1473 29),(R u113 Z2933 113),(R (R Z5476 u48 48) u112 112)⟩,⟨⟨Z883,(R Z7411 u80 80),Z883,Z883⟩,(R u100 Z1750 100),Z3452,Z6086⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6454,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1146,(R u109 Z2325 109),Z3856⟩,⟨⟨Z361,(R Z6733 u80 80),Z361,Z361⟩,Z1344,(R u113 Z2708 113),(R (R Z4808 u48 48) u112 112)⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z7163,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,(R u93 Z1497 93),(R u124 Z3032 124),(R (R (R Z5701 u48 48) u63 63) u112 112)⟩,⟨⟨(R Z983 u84 84),Z7489,(R Z983 u84 84),(R Z983 u84 84)⟩,(R u100 Z1857 100),Z3530,Z6146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6270,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1005 20),Z7544,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1949,Z3589⟩,⟨⟨Z273,Z6512,Z273,Z273⟩,Z1193,(R u113 Z2509 113),(R Z4146 u32 32)⟩,⟨⟨(R Z400 u80 80),Z6812,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1386,(R (R Z2834 u103 103) u120 120),(R (R (R (R Z5007 u32 32) u48 48) u76 76) u112 112)⟩,⟨⟨Z696,(R Z7301 u80 80),Z696,Z696⟩,(R u93 Z1581 93),Z3317,Z5988⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6336 u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z7638,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u39 Z2001 39),Z3651⟩,⟨⟨Z297,Z6580,Z297,Z297⟩,Z1229,(R u113 Z2552 113),(R (R Z4404 u48 48) u112 112)⟩,⟨⟨Z462,Z6875,Z462,Z462⟩,Z1412,(R u64 (R u56 Z2851 56) 64),(R (R Z5217 u48 48) u112 112)⟩,⟨⟨(R Z774 u80 80),Z7345,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1658 u80 80) u128 128),Z3385,Z6046⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6412,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1125,Z7833,Z1125,Z1125⟩,(R Z2211 u44 44),Z3735⟩,⟨⟨Z343,Z6656,Z343,Z343⟩,(R u93 Z1293 93),(R u113 Z2605 113),(R (R (R Z4708 u48 48) u63 63) u112 112)⟩,⟨⟨Z518,(R Z7070 u80 80),Z518,Z518⟩,(R u93 Z1484 93),(R u62 Z2953 62),(R (R Z5527 u48 48) u112 112)⟩,⟨⟨(R Z930 u84 84),(R Z7418 u80 80),(R Z930 u84 84),(R Z930 u84 84)⟩,(R (R Z1817 u103 103) u107 107),Z3460,(R Z6110 u80 80)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z6462,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1169,(R u62 (R u45 Z2335 45) 62),Z3873⟩,⟨⟨Z366,(R Z6779 u80 80),Z366,Z366⟩,Z1349,(R u62 (R u56 Z2749 56) 62),(R (R (R Z4854 u32 32) u48 48) u112 112)⟩,⟨⟨Z570,Z7177,Z570,Z570⟩,(R u29 Z1506 29),(R u124 (R u108 Z3088 108) 124),(R (R (R (R Z5746 u32 32) u48 48) u63 63) u112 112)⟩,⟨⟨Z988,Z7496,Z988,Z988⟩,(R u108 (R u100 Z1861 100) 108),Z3536,Z6154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6298 u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1009 20),Z7559,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1969,Z3613⟩,⟨⟨Z282,Z6534,Z282,Z282⟩,Z1200,(R u113 Z2513 113),(R (R Z4170 u48 48) u112 112)⟩,⟨⟨(R Z404 u80 80),Z6824,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1393,(R (R Z2838 u103 103) u120 120),(R (R (R (R Z5050 u48 48) u63 63) u76 76) u112 112)⟩,⟨⟨(R Z720 u80 80),Z7312,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u93 Z1591 93),Z3325,Z5996⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6366,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z7680,Z1095,Z1095⟩,(R u39 Z2034 39),Z3677⟩,⟨⟨Z308,Z6588,Z308,Z308⟩,(R Z1248 u84 84),(R u113 Z2557 113),(R (R Z4496 u48 48) u112 112)⟩,⟨⟨Z473,(R Z6934 u80 80),Z473,Z473⟩,(R u20 Z1421 20),(R u64 (R u56 Z2855 56) 64),(R (R (R Z5263 u32 32) u48 48) u112 112)⟩,⟨⟨Z782,Z7384,Z782,Z782⟩,(R u49 (R u1 Z1679 1) 49),Z3395,Z6056⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6420,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1135,(R u109 Z2315 109),Z3763⟩,⟨⟨(R Z350 u103 103),Z6666,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1316,(R u113 Z2615 113),Z4751⟩,⟨⟨Z534,(R Z7077 u80 80),Z534,Z534⟩,(R u93 Z1488 93),(R u124 Z2976 124),(R (R Z5593 u48 48) u112 112)⟩,⟨⟨Z934,(R Z7428 u80 80),Z934,Z934⟩,(R u100 Z1848 100),Z3465,Z6122⟩⟩,⟨⟨⟨Z194,Z6474,Z194,Z194⟩,Z1173,(R u109 Z2364 109),Z3877⟩,⟨⟨Z372,(R Z6785 u80 80),Z372,Z372⟩,Z1356,Z2779,(R (R Z4910 u32 32) u76 76)⟩,⟨⟨Z582,Z7203,Z582,Z582⟩,(R u62 (R u29 Z1510 29) 62),(R u124 (R u108 Z3098 108) 124),Z5954⟩,⟨⟨(R u20 Z993 20),Z7507,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u100 Z1867 100),Z3542,Z6182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6306 u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z7580,Z1042,Z1042⟩,Z1974,Z3635⟩,⟨⟨Z288,Z6546,Z288,Z288⟩,(R u56 Z1205 56),(R u113 Z2517 113),Z4220⟩,⟨⟨(R u1 Z421 1),Z6834,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1402,(R u56 Z2843 56),(R (R Z5097 u48 48) u112 112)⟩,⟨⟨Z745,Z7321,Z745,Z745⟩,(R u93 Z1595 93),Z3337,Z6008⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6378,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,Z7718,Z1111,Z1111⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3684⟩,⟨⟨(R u39 Z320 39),Z6610,(R u39 Z320 39),(R u39 Z320 39)⟩,(R (R Z1252 u84 84) u120 120),(R u49 Z2579 49),(R (R (R Z4536 u32 32) u48 48) u112 112)⟩,⟨⟨Z502,Z6987,Z502,Z502⟩,(R u124 Z1446 124),(R u56 Z2859 56),(R (R Z5438 u48 48) u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7400 u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u113 (R u65 Z1705 65) 113),Z3432,Z6072⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6432,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1142,(R u109 Z2319 109),Z3823⟩,⟨⟨Z354,Z6678,Z354,Z354⟩,Z1330,(R u124 (R u100 Z2662 100) 124),Z4770⟩,⟨⟨(R Z559 u76 76),Z7091,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u93 Z1492 93),(R Z3025 u63 63),(R (R (R Z5638 u48 48) u107 107) u112 112)⟩,⟨⟨(R u20 Z943 20),(R Z7439 u80 80),(R u20 Z943 20),(R u20 Z943 20)⟩,(R u108 (R u100 Z1852 100) 108),Z3510,Z6134⟩⟩,⟨⟨⟨Z244,Z6482,Z244,Z244⟩,Z1179,(R u45 (R u39 Z2397 39) 45),(R (R Z4032 u48 48) u112 112)⟩,⟨⟨Z379,Z6794,Z379,Z379⟩,Z1360,(R (R Z2784 u120 120) u126 126),(R (R Z4926 u32 32) u76 76)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z7227,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1531 93),(R u109 (R u93 Z3151 93) 109),(R Z5970 u80 80)⟩,⟨⟨(R u20 Z997 20),Z7518,(R u20 Z997 20),(R u20 Z997 20)⟩,(R u109 Z1917 109),Z3566,Z6204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6242,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1002 20),Z7541,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1943,Z3575⟩,⟨⟨Z267,Z6502,Z267,Z267⟩,Z1184,(R u113 Z2506 113),(R (R (R Z4102 u48 48) u76 76) u112 112)⟩,⟨⟨Z391,Z6806,Z391,Z391⟩,Z1383,(R u56 (R u39 Z2797 39) 56),(R (R (R Z4986 u48 48) u76 76) u112 112)⟩,⟨⟨Z682,(R Z7295 u80 80),Z682,Z682⟩,(R u29 Z1565 29),(R Z3260 u128 128),Z5982⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6326 u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1057 29),Z7623,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u39 Z1987 39),Z3645⟩,⟨⟨Z294,Z6556,Z294,Z294⟩,(R u56 (R u20 Z1214 20) 56),(R u49 Z2528 49),(R (R Z4350 u48 48) u112 112)⟩,⟨⟨Z455,Z6869,Z455,Z455⟩,Z1409,(R u64 (R u56 Z2848 56) 64),(R (R Z5160 u48 48) u112 112)⟩,⟨⟨Z768,Z7339,Z768,Z768⟩,(R (R Z1655 u80 80) u128 128),Z3372,Z6018⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6404,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1121,Z7789,Z1121,Z1121⟩,Z2203,Z3721⟩,⟨⟨Z332,Z6620,Z332,Z332⟩,(R u93 Z1286 93),(R u113 Z2602 113),(R (R (R Z4675 u48 48) u107 107) u112 112)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z7062,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u29 Z1474 29),(R u113 Z2934 113),(R (R (R Z5494 u48 48) u107 107) u112 112)⟩,⟨⟨(R u20 Z894 20),(R Z7412 u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,(R u100 Z1751 100),Z3454,Z6088⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6456,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1147,(R u109 Z2326 109),Z3861⟩,⟨⟨Z362,Z6753,Z362,Z362⟩,Z1345,(R u113 Z2720 113),(R (R Z4821 u48 48) u112 112)⟩,⟨⟨(R Z564 u107 107),Z7165,(R Z564 u107 107),(R Z564 u107 107)⟩,(R u93 Z1498 93),(R u124 Z3034 124),(R (R (R Z5720 u32 32) u48 48) u112 112)⟩,⟨⟨(R Z984 u84 84),Z7490,(R Z984 u84 84),(R Z984 u84 84)⟩,(R u108 (R u100 Z1858 100) 108),Z3531,Z6148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6274,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1006 20),Z7552,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1962,Z3591⟩,⟨⟨Z275,Z6514,Z275,Z275⟩,Z1195,(R u113 Z2510 113),Z4156⟩,⟨⟨(R Z401 u80 80),Z6813,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1388,(R Z2835 u120 120),(R (R (R Z5024 u48 48) u76 76) u112 112)⟩,⟨⟨Z714,(R Z7302 u80 80),Z714,Z714⟩,(R u93 Z1582 93),Z3318,Z5990⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6350,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z7640,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u39 Z2003 39),Z3671⟩,⟨⟨Z298,Z6582,Z298,Z298⟩,Z1230,(R u113 Z2553 113),Z4434⟩,⟨⟨Z470,Z6876,Z470,Z470⟩,Z1413,(R u56 Z2852 56),(R (R Z5230 u48 48) u112 112)⟩,⟨⟨Z776,Z7347,Z776,Z776⟩,(R u49 (R u1 Z1669 1) 49),Z3392,Z6050⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6414,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1132,Z7835,Z1132,Z1132⟩,(R Z2212 u44 44),Z3738⟩,⟨⟨Z347,Z6658,Z347,Z347⟩,Z1304,(R u113 Z2612 113),(R Z4734 u76 76)⟩,⟨⟨Z519,(R Z7071 u80 80),Z519,Z519⟩,(R u93 Z1485 93),(R u62 Z2964 62),(R (R (R Z5537 u32 32) u48 48) u112 112)⟩,⟨⟨(R Z931 u84 84),(R Z7423 u80 80),(R Z931 u84 84),(R Z931 u84 84)⟩,(R u100 Z1845 100),Z3462,(R Z6112 u80 80)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z6464,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1170,(R u62 (R u45 Z2337 45) 62),Z3874⟩,⟨⟨Z367,(R Z6780 u80 80),Z367,Z367⟩,Z1353,(R u56 Z2750 56),(R (R (R Z4884 u48 48) u106 106) u112 112)⟩,⟨⟨Z576,(R Z7188 u80 80),Z576,Z576⟩,(R u62 (R u29 Z1507 29) 62),(R u124 (R u108 Z3092 108) 124),(R (R (R Z5810 u48 48) u63 63) u112 112)⟩,⟨⟨(R u20 Z990 20),Z7501,(R u20 Z990 20),(R u20 Z990 20)⟩,(R u108 (R u100 Z1862 100) 108),Z3538,Z6156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6300 u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1010 20),Z7567,(R u20 Z1010 20),(R u20 Z1010 20)⟩,Z1971,Z3620⟩,⟨⟨Z284,Z6536,Z284,Z284⟩,Z1201,(R u113 Z2514 113),(R (R Z4172 u48 48) u112 112)⟩,⟨⟨(R Z405 u80 80),Z6829,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1394,(R Z2839 u103 103),(R Z5062 u32 32)⟩,⟨⟨(R Z721 u80 80),Z7314,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u93 Z1592 93),Z3326,Z5998⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6368,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,Z7692,Z1101,Z1101⟩,(R u56 (R u39 Z2040 39) 56),Z3679⟩,⟨⟨(R u39 Z309 39),Z6592,(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R Z1249 u84 84) u120 120),(R u113 Z2558 113),(R Z4520 u32 32)⟩,⟨⟨Z475,(R Z6935 u80 80),Z475,Z475⟩,(R u20 Z1427 20),(R u56 Z2856 56),(R (R (R Z5298 u48 48) u107 107) u112 112)⟩,⟨⟨Z788,Z7390,Z788,Z788⟩,(R u113 (R u65 Z1695 65) 113),Z3397,Z6066⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6426,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1136,(R u109 Z2316 109),Z3765⟩,⟨⟨(R Z351 u103 103),Z6668,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1323,(R u113 Z2616 113),Z4754⟩,⟨⟨Z536,(R Z7080 u80 80),Z536,Z536⟩,(R u93 Z1489 93),(R u124 Z2987 124),(R (R (R Z5603 u32 32) u48 48) u112 112)⟩,⟨⟨Z936,(R Z7429 u80 80),Z936,Z936⟩,(R u108 (R u100 Z1849 100) 108),Z3467,Z6126⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6476,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1175,Z2382,Z3881⟩,⟨⟨Z374,(R Z6787 u80 80),Z374,Z374⟩,Z1357,(R (R Z2781 u120 120) u126 126),(R (R Z4914 u76 76) u106 106)⟩,⟨⟨Z586,Z7207,Z586,Z586⟩,(R u93 Z1527 93),(R (R u124 Z3100 124) u128 128),Z5958⟩,⟨⟨(R u20 Z994 20),Z7514,(R u20 Z994 20),(R u20 Z994 20)⟩,(R u45 (R u39 Z1873 39) 45),Z3543,Z6186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6308 u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),Z7582,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1975,Z3639⟩,⟨⟨Z289,Z6548,Z289,Z289⟩,(R u20 Z1207 20),(R u113 Z2521 113),(R (R Z4235 u48 48) u112 112)⟩,⟨⟨(R u65 Z434 65),Z6836,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1403,(R u56 Z2844 56),(R (R Z5110 u48 48) u112 112)⟩,⟨⟨Z746,Z7332,Z746,Z746⟩,Z1637,Z3339,Z6010⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6382,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z7723,Z1114,Z1114⟩,(R u45 Z2084 45),Z3688⟩,⟨⟨Z321,Z6612,Z321,Z321⟩,(R (R Z1253 u84 84) u120 120),(R u49 Z2587 49),(R (R Z4604 u48 48) u112 112)⟩,⟨⟨(R Z506 u76 76),Z7029,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u124 Z1452 124),(R u64 (R u56 Z2860 56) 64),(R (R Z5449 u48 48) u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7403 u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1712,Z3433,Z6078⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6436,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1143,(R u109 Z2320 109),Z3830⟩,⟨⟨Z355,Z6682,Z355,Z355⟩,Z1332,(R u124 (R u100 Z2668 100) 124),(R Z4773 u32 32)⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z7099,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,(R u93 Z1493 93),(R u124 Z3026 124),(R (R (R Z5646 u48 48) u63 63) u112 112)⟩,⟨⟨(R u20 Z944 20),(R Z7462 u80 80),(R u20 Z944 20),(R u20 Z944 20)⟩,(R u108 (R u100 Z1853 100) 108),Z3512,Z6136⟩⟩,⟨⟨⟨Z247,Z6486,Z247,Z247⟩,Z1180,(R u109 Z2424 109),(R Z4048 u63 63)⟩,⟨⟨Z380,Z6795,Z380,Z380⟩,Z1370,(R Z2785 u126 126),(R (R (R Z4932 u48 48) u76 76) u112 112)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z7243,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1532 93),(R u64 (R u62 Z3169 62) 64),(R Z5972 u80 80)⟩,⟨⟨(R u20 Z998 20),Z7523,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1924,Z3568,Z6210⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17480 ok17480)
