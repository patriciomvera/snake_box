import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s32739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 1098979471933243424) (lf 57349)) (node (lf 2214846493) (lf 963886874261880899) (lf 2214846493) (lf 2214846493)) (node (lf 4362575917) (lf 1135001672554086444) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 16845766704) (lf 1843297) (lf 1843297))) (node (node (lf 1677795333) (lf 3457393) (lf 130855037943876) (lf 1677795333)) (node (lf 12416589989) (lf 7379517368183718068248) (lf 12416589989) (lf 12416589989)) (node (lf 117111747322053) (lf 9298023804341949300790) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621353597059760200) (lf 6789068426640514777096) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3288604681) (lf 954848888547205148) (lf 3288604681) (lf 3288604681)) (node (lf 131403384938639) (lf 8264952078723155656732) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960662733) (lf 792718755695558664) (lf 130306960662733) (lf 130306960662733)) (node (lf 2007157) (lf 8781316789903305113614) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 95668451393582) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 7379562407478526738462) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 1130538756333289492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3285391) (lf 13959856148) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3211591) (lf 15838576672) (lf 1335435)) (node (lf 6509830169) (lf 123158389571680) (lf 6509830169) (lf 6509830169)) (node (lf 16980091053) (lf 8265006131814288850990) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 1130537659237564472) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3408255) (lf 129757942218856) (lf 11476787339)) (node (lf 1400875) (lf 900803496814116888) (lf 1400875) (lf 1400875)) (node (lf 127008023044231) (lf 1135007170112225334) (lf 127008023044231) (lf 127008023044231)) (node (lf 8389501005) (lf 96766150443016) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004497941) (lf 810734798842003486) (lf 29139004497941) (lf 29139004497941)) (node (lf 532529) (lf 8265042150715703230492) (lf 532529) (lf 532529)) (node (lf 1504262753647902734) (lf 1130494775330652172) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 13798700558169410289718) (lf 1044913185855111182) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31338296188949) (lf 98966986276916) (lf 31338296188949) (lf 31338296188949)) (node (lf 1405158271937331224) (lf 918821193858514974) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810643) (lf 96765278027808) (lf 1810643) (lf 1810643)) (node (lf 3424531) (lf 90170020102166) (lf 3424531) (lf 3424531)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 101166210285606) (lf 10000343173)) (node (lf 15369347237) (lf 7379409281792660979736) (lf 15369347237) (lf 15369347237)) (node (lf 12953575583) (lf 1135002772065714222) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 13288824902) (lf 7852564517) (lf 7852564517))) (node (node (lf 918820095354028164) (lf 864780748853870616) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 90673421238059478307602444) (lf 6641539521041959993372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 9298167925027583557696) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298226494919463764140) (lf 666609712812425228) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670533) (lf 1008893184392585246) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638579237) (lf 1134992876461064220) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 698140415144149006) (lf 1744981) (lf 1744981)) (node (lf 16376463544) (lf 8781478919489890746382) (lf 16376463544) (lf 16376463544))) (node (node (lf 253979) (lf 918839882200670272) (lf 253979) (lf 253979)) (node (lf 1515701) (lf 9297942734051098345516) (lf 1515701) (lf 1515701)) (node (lf 8389402717) (lf 130852286480416) (lf 8389402717) (lf 8389402717)) (node (lf 3178789) (lf 792723697592205344) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 127555160834096) (lf 4764917767)) (node (lf 15503646887) (lf 6715398552731947221016) (lf 15503646887) (lf 15503646887)) (node (lf 106115624272048) (lf 9298059832039456702516) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449927719) (lf 16846340214) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 734173611149213724) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060967) (lf 7822194192156302082076) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 963882478899740748) (lf 1679437) (lf 1679437)) (node (lf 909417) (lf 6789194529629104635916) (lf 909417) (lf 909417))) (node (node (lf 84023517546404981246148614) (lf 1008900885470511148) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 8264925058224903012382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 1062934733740933134) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9335178535360133824700) (lf 738671705165398036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990878240020267148) (lf 954873077803057219) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 864785694911365164) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 114360350629926) (lf 14832738461) (lf 14832738461)) (node (lf 3408175) (lf 1062940778772611104) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 114362497417248) (lf 548871)) (node (lf 35736342749209) (lf 116559172321364) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389107765) (lf 7822230230848925761582) (lf 8389107765) (lf 8389107765)) (node (lf 15101313244) (lf 1071953475719790619) (lf 15101313244) (lf 15101313244))) (node (node (lf 10268778631) (lf 3449251) (lf 127556637229126) (lf 10268778631)) (node (lf 15637880997) (lf 819738703521300504) (lf 15637880997) (lf 15637880997)) (node (lf 8412670172896167502018) (lf 8265042165009354391606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241481) (lf 6789077433839769534472) (lf 15638241481) (lf 15638241481))) (node (node (lf 1225005489071439880) (lf 1008895937198424092) (lf 1225005489071439880) (lf 1225005489071439880)) (node (lf 8781505959783715651726) (lf 7379517370382741323804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132676) (lf 9127026696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980549861) (lf 936831195394785294) (lf 16980549861) (lf 16980549861))) (node (node (lf 7896026205551489900690) (lf 864790088998453300) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 8265006123018195828766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 1130511268676403222) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 134150351650836) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 1071984262045827104) (lf 7158066364012550996100)) (node (lf 1351843) (lf 5829873772398985314328) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 8265042160611307880494) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 114362363633732) (lf 1925283) (lf 1925283))) (node (node (lf 3020005381) (lf 3539327) (lf 134156257230956) (lf 3020005381)) (node (lf 15772016811) (lf 918817895323631640) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 900825487046672448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792233005) (lf 108860778528776) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657363) (lf 864777994370547742) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460909) (lf 7896125283639350624284) (lf 12953460909) (lf 12953460909)) (node (lf 123159329734856) (lf 1130511268005314572) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577781943) (lf 1107963581577822222) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330320810210796666888) (lf 864791188510081078) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101717107974297) (lf 954849990877544478) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 138001057775648) (lf 1827027) (lf 1827027)) (node (lf 3375389) (lf 96767089967126) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 127554489745446) (lf 11074117765)) (node (lf 125906229502117) (lf 9297870665461944008728) (lf 125906229502117) (lf 125906229502117)) (node (lf 864796144030826654) (lf 9297978767246163886132) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241445) (lf 1130538759688732742) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 900803493190197272) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577765) (lf 7526983236581629083676) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 9298077857433082495048) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735087) (lf 8707538819708075819020) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957885309074) (lf 1135014319085289502) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64325255864357) (lf 7379472335485979164702) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879316) (lf 738675560569667598) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072827) (lf 8781541969884674048014) (lf 2072827) (lf 2072827))) (node (node (lf 1302683) (lf 963875884313002048) (lf 1302683) (lf 1302683)) (node (lf 12953526425) (lf 8264952087519248678956) (lf 12953526425) (lf 12953526425)) (node (lf 6241820701) (lf 138005219033120) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 114360215437344) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 135251742343216) (lf 11208302727)) (node (lf 127005875298439) (lf 7895990173451506008088) (lf 127005875298439) (lf 127005875298439)) (node (lf 614467) (lf 918833288486420532) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1130538761970434152) (lf 16040927463) (lf 16040927463))) (node (node (lf 95668115988618) (lf 783715955829489692) (lf 95668115988618) (lf 95668115988618)) (node (lf 61026049777679) (lf 774704906270769180) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153092) (lf 9298167936022699835476) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315726385) (lf 107761535320076) (lf 7315726385) (lf 7315726385))) (node (node (lf 118207768879251) (lf 1135001672419401772) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796967) (lf 7379508364282998194206) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 1130534357884059662) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523849825) (lf 882786895388737556) (lf 8523849825) (lf 8523849825))) (node (node (lf 1302559) (lf 109959619084323) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 900814491930394668) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 1071947981182058534) (lf 794719) (lf 794719)) (node (lf 3375413) (lf 882802288551657504) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1071965570347876384) (lf 1204357)) (node (lf 53330676293663) (lf 117658683949142) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559221) (lf 7379517380278345973806) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 1130512370469748792) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3391869) (lf 15570960488) (lf 110511187370117)) (node (lf 15637815433) (lf 7896071238244798824472) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172895966150788) (lf 9298077847537477845046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 828737101985218568) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 7527136358968959959068) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 1130531058946473992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547829) (lf 738668406630514702) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 918833285130903604) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 7822320294045380313118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 1130533258909286422) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 828744798566613014) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 101166076067876) (lf 2483101701)) (node (lf 1351717) (lf 7084252369413516525592) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 9298077843139431333934) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 1044942876092203076) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 711652308504789016) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 8265105198911463276568) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 9298077853035035983936) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590605) (lf 130851011411976) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525670547) (lf 900827138461597726) (lf 117108525670547) (lf 117108525670547)) (node (lf 7717969971) (lf 7896161312436369653788) (lf 7717969971) (lf 7717969971)) (node (lf 123159329734856) (lf 1130531059214909452) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896633) (lf 8707610878401625505806) (lf 16577896633) (lf 16577896633))) (node (node (lf 101715094462601) (lf 954863182198366262) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 1008893186406088734) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 138001997414432) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 108861718052886) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3473751) (lf 101166881374256) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 6715389545532692463640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 7822284277342989189172) (lf 4362543153) (lf 4362543153)) (node (lf 16443547845) (lf 130855843250203) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497671) (lf 954846689523949592) (lf 2080497671) (lf 2080497671)) (node (lf 6936768500368374268044) (lf 9297870667660967264284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044945627757707400) (lf 9298122893429356281928) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407344877742) (lf 828739301008474124) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 783720904101576748) (lf 1237015) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 9297933719155262193694) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470319301) (lf 828747553117241358) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566573) (lf 129751902421006) (lf 8389566573) (lf 8389566573))) (node (node (lf 18143888187405) (lf 1008911876090257472) (lf 18143888187405) (lf 18143888187405)) (node (lf 499739) (lf 8264961094718503436332) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 1044925283906158628) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 1098968476816801824) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 127555697705016) (lf 13355835527)) (node (lf 11208532105) (lf 6715425574329711493144) (lf 11208532105) (lf 11208532105)) (node (lf 1663171) (lf 963869284760207412) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 1130538762775740532) (lf 16577847527) (lf 16577847527))) (node (node (lf 2214715405) (lf 864780749122306076) (lf 2214715405) (lf 2214715405)) (node (lf 91277957943850287122137102) (lf 7895990175650529263644) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285601103884) (lf 1008923972731666518) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986913395) (lf 1071971069919608844) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834823) (lf 864786790463569966) (lf 100615582834823) (lf 100615582834823)) (node (lf 30239992635415) (lf 810734802801426462) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 85222083526676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523620417) (lf 1071938082556870676) (lf 8523620417) (lf 8523620417))) (node (node (lf 86441664369572614550798350) (lf 954875276826345539) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1466539) (lf 9298077842039919706156) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 1130504673351368752) (lf 8523604055) (lf 8523604055)) (node (lf 3522869) (lf 1071953475719790624) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 129756331606048) (lf 1204359)) (node (lf 4362346525) (lf 1135030259721961539) (lf 4362346525) (lf 4362346525)) (node (lf 12685058221) (lf 7379562416274619760686) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 1130531062167699512) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3506557) (lf 16510484598) (lf 1006739467)) (node (lf 1044931881714614408) (lf 7822320290746845429784) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 56630687899719) (lf 9298122883533751631926) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023324234301610) (lf 1071931485487104008) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 774708756708950046) (lf 14161207443) (lf 14161207443)) (node (lf 401455) (lf 9298023790048298139676) (lf 401455) (lf 401455)) (node (lf 7449862215) (lf 1130538755527983112) (lf 7449862215) (lf 7449862215)) (node (lf 9298262528114529304756) (lf 882783596853854222) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 18143619768329) (lf 1008905279020490804) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772813337) (lf 900806795349000222) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 137999715434528) (lf 680011) (lf 680011)) (node (lf 3408145) (lf 1044917583901622294) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 129753378816036) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 9297861658262689251352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341871) (lf 9298122879135705120814) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 1130534361507938372) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093893) (lf 810737553325326360) (lf 112710479093893) (lf 112710479093893)) (node (lf 90671650296583557193433100) (lf 1008889887871205400) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614661) (lf 954868682575216704) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598604) (lf 936826797213990924) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190661) (lf 954849988058832926) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 9298122869240100470812) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 135256306679992) (lf 8707655914397899292686) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 101165338640520) (lf 100064014393398) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526453) (lf 7379481350381815316524) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 2056224) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 130851950936086) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 936857585955946544) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 7895981166252251250712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869299194305118384) (lf 864790092957876276) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449944167) (lf 15838961772) (lf 7449944167) (lf 7449944167))) (node (node (lf 253967) (lf 83571339714584) (lf 253967) (lf 253967)) (node (lf 8707709974640019669132) (lf 6715389547731715719196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 876619) (lf 1135017065716875336) (lf 876619) (lf 876619)) (node (lf 131407344877742) (lf 1044912086343483404) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447000599) (lf 900827139401121836) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 7084333437505344225310) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 114359612325902) (lf 134704470204565) (lf 134704470204565)) (node (lf 1139548161054703836) (lf 8781713106670514438158) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663781805736280076) (lf 1135014321366990912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 417835) (lf 7527136367765052981292) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 1130504672680280102) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 891803990382395424) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 13960249412) (lf 7305658333200028598407)) (node (lf 15637815463) (lf 8264952076524132401176) (lf 15637815463) (lf 15637815463)) (node (lf 55531042086981) (lf 7379562420672666271798) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781927) (lf 78074452492296) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288604687) (lf 918823944650850332) (lf 3288604687) (lf 3288604687)) (node (lf 131403519221927) (lf 7084360458003596869660) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871693) (lf 96767426125872) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880275) (lf 130851279847436) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 1008901984982138926) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 7822239229252087496734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 1130504671472320532) (lf 135804653068487) (lf 135804653068487)) (node (lf 794689) (lf 101165002326036) (lf 794689) (lf 794689))) (node (node (lf 999903581552459926) (lf 1135019269370642508) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056347) (lf 9298122878036193493036) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 1130512369932877872) (lf 8523603999) (lf 8523603999)) (node (lf 3178809) (lf 114361557778464) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 891820483057057824) (lf 155653)) (node (lf 35736342749213) (lf 1008922871206674499) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362575901) (lf 6715425586424339398702) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348640) (lf 1044931880975925296) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 4899020805) (lf 3482023) (lf 134153572876356) (lf 4899020805)) (node (lf 11879620745) (lf 7527091320773662916632) (lf 11879620745) (lf 11879620745)) (node (lf 112713432342661) (lf 864791192469504054) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257865) (lf 81372987424776) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035244966473235529736) (lf 963859940924637212) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 7010555477762724118670) (lf 9297969746852769595420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 1130500272620437512) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727329169461) (lf 675618011578810382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 107214061682734) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 7527136360068471586846) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 85222217744406) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293443) (lf 127553281785876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3375433) (lf 15972810784) (lf 1597579)) (node (lf 6510092321) (lf 138549404876924) (lf 6510092321) (lf 6510092321)) (node (lf 16980091037) (lf 9298023799943902789678) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 1130538758749208632) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3441023) (lf 130857453863016) (lf 13624270987)) (node (lf 3154485291) (lf 7822338305145354944536) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789314) (lf 7822320312737077985344) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8389500973) (lf 8781442887394336833544) (lf 8389500973) (lf 8389500973))) (node (node (lf 46731190542357) (lf 819744752982736926) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 9298059818845317169180) (lf 11879702701) (lf 11879702701)) (node (lf 1504262754990112782) (lf 792718755963994124) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16577880279) (lf 1062927584633028622) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 98964502765620) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937314840) (lf 7896161313535881281566) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810635) (lf 101158828113947) (lf 1810635) (lf 1810635)) (node (lf 3277079) (lf 7305658333195195957270) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 107763280150566) (lf 11074084997)) (node (lf 12148056197) (lf 7526983234382605828120) (lf 12148056197) (lf 12148056197)) (node (lf 12819292335) (lf 7084369478396991160372) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 16845946950) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891447050372) (lf 864774695835664408) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577771) (lf 6715326497336932417564) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 1008911878103760960) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413527748780) (lf 8781316788803793485836) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136348821) (lf 1008913529518686238) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579221) (lf 6420241643651337650206) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 85221680873486) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 107761669537806) (lf 2056315) (lf 2056315))) (node (node (lf 221203) (lf 918841539252813888) (lf 221203) (lf 221203)) (node (lf 12416622745) (lf 783720901618548780) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 138004682096672) (lf 6510321693) (lf 6510321693)) (node (lf 3195173) (lf 828752495148040224) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 129754184122416) (lf 4765048839)) (node (lf 15503515783) (lf 7084333434206809341976) (lf 15503515783) (lf 15503515783)) (node (lf 106115490054320) (lf 900818889976905780) (lf 106115490054320) (lf 106115490054320)) (node (lf 7986798663) (lf 1130533264412213352) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206178758790) (lf 711654507528044572) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 7895981168451274506268) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 1008918475173527628) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449944113) (lf 936845488911941644) (lf 7449944113) (lf 7449944113))) (node (node (lf 84023517546408279848181766) (lf 1008900880973979692) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002839869819446395028) (lf 9297942726354516951070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 1071934784021946382) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523800687) (lf 747678904554356756) (lf 8523800687) (lf 8523800687))) (node (node (lf 990895282651873428) (lf 963880284506996808) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 7896107278036934131756) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 16845684774) (lf 16980353181) (lf 16980353181)) (node (lf 3457327) (lf 1071947978161569824) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 13288128544) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 116556688949315) (lf 53328528793625) (lf 53328528793625)) (node (lf 4094009373) (lf 8264952088618760306734) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 1071953478740197424) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110511187370119) (lf 3187075) (lf 129755660517446) (lf 110511187370119)) (node (lf 15637717129) (lf 7379562404179991855128) (lf 15637717129) (lf 15637717129)) (node (lf 7822338331541218279556) (lf 9298059833138968330294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908965) (lf 7305586267904576503816) (lf 1908965) (lf 1908965))) (node (node (lf 1225005489071423496) (lf 1008892084880957468) (lf 1225005489071423496) (lf 1225005489071423496)) (node (lf 8781505959783715618958) (lf 8264961085922410414108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 10402988040) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980549845) (lf 82472901722126) (lf 16980549845) (lf 16980549845))) (node (node (lf 7896026202252887867526) (lf 878307492533633076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 9298023791147809767454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1130512368188047382) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 135249863294996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3391821) (lf 1071986461069115424) (lf 1089541)) (node (lf 1368227) (lf 6346382606463792283672) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 9298059828740921819182) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 13153894427) (lf 1990851) (lf 1990851))) (node (node (lf 3020136461) (lf 734172511369134104) (lf 135255768875116) (lf 3020136461)) (node (lf 8633859947400709554314) (lf 8265096191712208519192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 7822338327135587500096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639757) (lf 13959757832) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516071190675) (lf 878307491057238046) (lf 99516071190675) (lf 99516071190675)) (node (lf 105564995961004) (lf 8265060165114212745244) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027423944) (lf 891797947766325260) (lf 14027423944) (lf 14027423944)) (node (lf 16577650871) (lf 8781388847497343172622) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598996) (lf 900819985864613942) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416639157) (lf 9298122870339612098590) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 107762541953056) (lf 1827019) (lf 1827019)) (node (lf 3391773) (lf 8781442895090918227990) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 129753513033766) (lf 13221601413)) (node (lf 125906229436549) (lf 711652312464211992) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 819754096684089396) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1703963) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 918823944382414872) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 7822131141761518780444) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035209) (lf 918844283602698312) (lf 128107132035209) (lf 128107132035209)) (node (lf 909359) (lf 738667307118886924) (lf 909359) (lf 909359))) (node (node (lf 7822230218758660702340) (lf 89620801896478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 7527046288075924013086) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308434414017740820) (lf 747682759824424974) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056435) (lf 13959806990) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 963875879145463872) (lf 1269907) (lf 1269907)) (node (lf 1515673) (lf 9297969755648862617644) (lf 1515673) (lf 1515673)) (node (lf 8389369933) (lf 747687708499165220) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 11006148640) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 107764488110136) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 8264925054926368129048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 9298113875234985246772) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1130534364192292972) (lf 16577798375) (lf 16577798375))) (node (node (lf 95668115988614) (lf 810737553593761820) (lf 95668115988614) (lf 95668115988614)) (node (lf 91276186993368266130636814) (lf 6715398554930970476572) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249052438445024641036) (lf 1008922873220038740) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 892977) (lf 108861046964236) (lf 892977) (lf 892977))) (node (node (lf 87421443301511) (lf 94568939765804) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772698647) (lf 7822230222052832739358) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672326) (lf 1130538755930636302) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523849793) (lf 891794094777696276) (lf 8523849793) (lf 8523849793))) (node (node (lf 86440483642843358226989070) (lf 109959619084355) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564843) (lf 7822338316140471222316) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 1130534359494672422) (lf 8523620447) (lf 8523620447)) (node (lf 3391797) (lf 891809487940616224) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1107994367903711264) (lf 1335429)) (node (lf 2214830105) (lf 117656200593475) (lf 2214830105) (lf 2214830105)) (node (lf 12953559213) (lf 8264961095818015064110) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 12349300792) (lf 1892581) (lf 1892581))) (node (node (lf 13490004101) (lf 3416479) (lf 15839395948) (lf 13490004101)) (node (lf 15637880969) (lf 8265006119719660945432) (lf 15637880969) (lf 15637880969)) (node (lf 1630279) (lf 918834387998048310) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 114358336356360) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 89620667678748) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 7822284264148849655836) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898083468) (lf 1130533257969762312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443416757) (lf 747675606019473422) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143619768341) (lf 954862087988478004) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 7896107270340352737310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 1130534358420930582) (lf 778315) (lf 778315)) (node (lf 3260681) (lf 882787994900365334) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 108862657576996) (lf 4630585349)) (node (lf 29140078338053) (lf 7379400274593406222360) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 918829989951537198) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 1130531062973005892) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 878288798956634136) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941055082509) (lf 9298122867041077215256) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 918839885556187200) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590573) (lf 135249057988616) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321931657349) (lf 918823944785068062) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 8265096193911231774748) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1062926485121359884) (lf 1728595) (lf 1728595)) (node (lf 16577798329) (lf 6789194530728616263694) (lf 16577798329) (lf 16577798329))) (node (node (lf 828746454143238280) (lf 1008906378532118582) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 1134993975972691998) (lf 12416639129) (lf 12416639129)) (node (lf 1728667) (lf 13959913504) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 13959872534) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3490135) (lf 8560118009296671146032) (lf 1105927)) (node (lf 10847144912193109418018) (lf 7084324427007554584600) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362543137) (lf 7896071253637961613364) (lf 4362543137) (lf 4362543137)) (node (lf 16443547813) (lf 130855843618926) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239495) (lf 1008889885857701912) (lf 3154239495) (lf 3154239495)) (node (lf 8707709976289488486564) (lf 711654511487467548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249747592) (lf 963880279876485192) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407344877742) (lf 891789696731185164) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830433718291) (lf 810742501865848876) (lf 47830433718291) (lf 47830433718291)) (node (lf 99517816152213) (lf 774706005782396958) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 882790748645785614) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566557) (lf 130851414065166) (lf 8389566557) (lf 8389566557))) (node (node (lf 85835946946058649289785356) (lf 1008913531800387648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1007677) (lf 9297978762848117375020) (lf 1007677) (lf 1007677)) (node (lf 15101305037) (lf 1071946881670430756) (lf 15101305037) (lf 15101305037)) (node (lf 3375405) (lf 792724797103849504) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 129754720993336) (lf 11208417415)) (node (lf 15637733541) (lf 7084360455804573614104) (lf 15637733541) (lf 15637733541)) (node (lf 1728707) (lf 9298167918430513791028) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 936825697433911304) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288457229) (lf 864776894858919964) (lf 3288457229) (lf 3288457229)) (node (lf 97318524510351) (lf 8264925057125391384604) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082885) (lf 1135024762298269782) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577896691) (lf 1107999866938638348) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879239) (lf 900827139535339566) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633258023) (lf 7084369466302363254814) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 747682760227078164) (lf 135804116164807) (lf 135804116164807)) (node (lf 1024097) (lf 1098959680723746836) (lf 1024097) (lf 1024097))) (node (node (lf 86441664369572064459407374) (lf 963882476215304259) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 918828890439909420) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 882802294390292528) (lf 6376054815) (lf 6376054815)) (node (lf 3359031) (lf 1098975073886666784) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 130855843250208) (lf 1335431)) (node (lf 6509830173) (lf 1135030264486920288) (lf 6509830173) (lf 6509830173)) (node (lf 12685058205) (lf 7527136368864564609070) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 1130533261190987832) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3539325) (lf 1062977069367787624) (lf 9597722763)) (node (lf 1044936279761125512) (lf 7896107267041817853976) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 98531217821732469624815622) (lf 963870384271835190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 1098953083653980168) (lf 1941613) (lf 1941613))) (node (node (lf 14161436819) (lf 783715955963707422) (lf 14161436819) (lf 14161436819)) (node (lf 4362477613) (lf 864776898818342940) (lf 4362477613) (lf 4362477613)) (node (lf 7449665551) (lf 698136016963354636) (lf 7449665551) (lf 7449665551)) (node (lf 2023543) (lf 891790796242812942) (lf 2023543) (lf 2023543))) (node (node (lf 31338296188951) (lf 1008913530995081268) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737953558553) (lf 7896125284738862252062) (lf 35737953558553) (lf 35737953558553)) (node (lf 614427) (lf 137999849668640) (lf 614427) (lf 614427)) (node (lf 3457297) (lf 1062931982679539734) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 130852890460196) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 702645113209454616) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341855) (lf 963865986225324078) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 1130538759554515012) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835717) (lf 810731500307120152) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307651620) (lf 1134990677437808664) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147973) (lf 8265105220901695832128) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598572) (lf 78074720927756) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108257235077) (lf 963859941058854942) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308953267) (lf 963856090620674076) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 1130537656284774412) (lf 16309215443) (lf 16309215443)) (node (lf 16510779576) (lf 8781442890692871716878) (lf 16510779576) (lf 16510779576))) (node (node (lf 101165338624136) (lf 900825483422752832) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115288703129) (lf 7527055302971760164908) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 127553751547936) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 134150485868566) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3440987) (lf 108863462883376) (lf 4764803079)) (node (lf 12282355879) (lf 8264916047727113371672) (lf 12282355879) (lf 12282355879)) (node (lf 869299194305118384) (lf 7822320306140008218676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986815079) (lf 16846258284) (lf 7986815079) (lf 7986815079))) (node (node (lf 385039) (lf 89620399243288) (lf 385039) (lf 385039)) (node (lf 8707709976289488437388) (lf 7084324429206577840156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 8265096220299510841420) (lf 15772262603) (lf 15772262603)) (node (lf 7449976937) (lf 1062926485121400844) (lf 7449976937) (lf 7449976937))) (node (node (lf 47830836371475) (lf 918841537910636588) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702322458773) (lf 7379481342685233922078) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 10403037198) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1139548161054703804) (lf 675621310113693716) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 85837127663780156267462668) (lf 105564056043584) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417819) (lf 7896071249239915102252) (lf 417819) (lf 417819)) (node (lf 16980353237) (lf 1130511269750145062) (lf 16980353237) (lf 16980353237)) (node (lf 3506477) (lf 114360349671456) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1062963874422947908) (lf 1122313)) (node (lf 12416508041) (lf 9297969744653746339864) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 7527136373262611120182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 8707502788712033533960) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214699017) (lf 918820090991370268) (lf 2214699017) (lf 2214699017)) (node (lf 105015240155279) (lf 7379508363183486566428) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301381) (lf 698134917183275016) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577880243) (lf 135249326424076) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 1008901980485607470) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 8264961087021922041886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 16845537300) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 107762072190996) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459918) (lf 112161125810252) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227824150015983770) (lf 963864886713696300) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 114361021718576) (lf 15101321431) (lf 15101321431)) (node (lf 3211577) (lf 12348489760) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155655) (lf 3473723) (lf 13153894432) (lf 155655)) (node (lf 53328528793629) (lf 1135023665269669972) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094074925) (lf 7084360467899201519662) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 1130531061630828592) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 4899151881) (lf 3277175) (lf 135253084520516) (lf 4899151881)) (node (lf 15637815461) (lf 8264961083723387158552) (lf 15637815461) (lf 15637815461)) (node (lf 125908377247941) (lf 7527172402059630149686) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908967) (lf 675614713043927048) (lf 1908967) (lf 1908967))) (node (node (lf 1225005487863463944) (lf 963856087936163868) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 8781505959783715651750) (lf 810733703289798684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 1130504670667014152) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980549875) (lf 6493929531958414721038) (lf 16980549875) (lf 16980549875))) (node (node (lf 6715326495144419672198) (lf 819754099167117364) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 7822284265248361283614) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553853078) (lf 738675561106538518) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3350935) (lf 129752305074196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3408201) (lf 16375513120) (lf 1335443)) (node (lf 303139) (lf 138546921832515) (lf 303139) (lf 303139)) (node (lf 9298023808193998979228) (lf 864786794422992942) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990891) (lf 114362363183131) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 135255500439656) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 7896125281440327368728) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 8265042170506912530496) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315497005) (lf 101164197019656) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801155093) (lf 819741998096760862) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 900805695837372444) (lf 106114751783085) (lf 106114751783085)) (node (lf 1504262754990080014) (lf 792710508485935116) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16577880247) (lf 1071934784021987342) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338296188937) (lf 107214464335924) (lf 31338296188937) (lf 31338296188937)) (node (lf 106115288719541) (lf 8265096195010743402526) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 101165472088096) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 91269531746326) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 108862791794726) (lf 13221568645)) (node (lf 15369412773) (lf 7895918115857467949080) (lf 15369412773) (lf 15369412773)) (node (lf 12819292319) (lf 7379517383576880857140) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 1130531063107223622) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453707914) (lf 878307490654584856) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130303739125901) (lf 7084261378811794538524) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 1135012667670364224) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 675616912067182604) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 1134996726899245086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 6715389548831227346974) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879364) (lf 78073580224526) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1024123) (lf 8781532962685419290638) (lf 1024123) (lf 1024123))) (node (node (lf 221195) (lf 954868685058244672) (lf 221195) (lf 221195)) (node (lf 12953526425) (lf 7379508371979579588652) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 134150821412896) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 882795691481792544) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 130853695766576) (lf 9597689991)) (node (lf 100617059360903) (lf 7379481339386699038744) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 7822338320538517733428) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1130534363923857512) (lf 7986798631) (lf 7986798631))) (node (node (lf 86871016292486) (lf 878288799225069596) (lf 86871016292486) (lf 86871016292486)) (node (lf 25841409253391) (lf 8264916049926136627228) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 1135019264740130892) (lf 42336231399437) (lf 42336231399437)) (node (lf 909361) (lf 96766418878476) (lf 909361) (lf 909361))) (node (node (lf 87421443301523) (lf 1008913530458210348) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424645268) (lf 783713205037154334) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1071941932995690510) (lf 1761367) (lf 1761367)) (node (lf 115457101795695841518534718) (lf 792714901499150356) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990895282651873420) (lf 1135017068199903304) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 8265042159511796252716) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 1130531060959739942) (lf 1826911) (lf 1826911)) (node (lf 3506479) (lf 1098969576328445984) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1044943972181000224) (lf 1106053)) (node (lf 4362346527) (lf 116561319805012) (lf 4362346527) (lf 4362346527)) (node (lf 8389107757) (lf 9297969756748374245422) (lf 8389107757) (lf 8389107757)) (node (lf 15101313232) (lf 1071953476592713776) (lf 15101313232) (lf 15101313232))) (node (node (lf 13490004103) (lf 3219847) (lf 130855172161606) (lf 13490004103)) (node (lf 12416589961) (lf 7527136356769936703512) (lf 12416589961) (lf 12416589961)) (node (lf 8412634141899923931268) (lf 900819989488533558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908937) (lf 82472499068936) (lf 1908937) (lf 1908937))) (node (node (lf 1543675923) (lf 1134996726765027356) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 819740902544556060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 16845438984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980549813) (lf 8707538820807587446798) (lf 16980549813) (lf 16980549813))) (node (node (lf 7896026205551489900678) (lf 900818886352986164) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 864777998329970718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 16845553686) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 747680004065984534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3440973) (lf 1099008059235991584) (lf 872488965)) (node (lf 1400995) (lf 6420169582758764707864) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 900815591442022446) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 13154607172) (lf 1990819) (lf 1990819))) (node (node (lf 5167620109) (lf 702645109250031640) (lf 5167620109) (lf 5167620109)) (node (lf 1417261) (lf 9298113859841822457880) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7896125303430559924288) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 127552476479496) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108257235091) (lf 900809546275553310) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 9298077833243826683932) (lf 1466419) (lf 1466419)) (node (lf 15034097868) (lf 114359612309516) (lf 15034097868) (lf 15034097868)) (node (lf 1112522164304265398) (lf 6789149494732342476814) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330428900450345582600) (lf 900827140072210486) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953526455) (lf 963857190132301854) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 138001863180320) (lf 2056415) (lf 2056415)) (node (lf 3440925) (lf 101165136543766) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 130853024677926) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 6420241640352802766872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592313) (lf 7379562419573154644020) (lf 4362592313) (lf 4362592313)) (node (lf 15906676933) (lf 1704091) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080497675) (lf 918817891968114712) (lf 2080497675) (lf 2080497675)) (node (lf 103915460010125) (lf 7895918118056491204636) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747652) (lf 9298113886230101524552) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8523735087) (lf 747674506507845644) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957683957892) (lf 86869874860062) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 7822194193255813709854) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726246480931749908) (lf 1130494775464869902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 1071971070053826574) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 1008911876090232867) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 810742499382820908) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 792723704772952100) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 1062939679260966944) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 108863999754296) (lf 10134610055)) (node (lf 11879637157) (lf 9297942723055982067736) (lf 11879637157) (lf 11879637157)) (node (lf 1614019) (lf 954862085505450036) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1130537662727225452) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 819744752848519196) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957943850287122169894) (lf 7084333436405832597532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124496039062568972) (lf 1135023662786642004) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 860209) (lf 13959790604) (lf 860209) (lf 860209))) (node (node (lf 100615985504407) (lf 810743601377476654) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508519) (lf 8264952079822667284510) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617996332616565440534) (lf 698140415546802196) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1040481) (lf 9932374036) (lf 1040481) (lf 1040481))) (node (node (lf 86441664234464075638292494) (lf 109964250038344) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564827) (lf 7896125292435443646508) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1130537658029604902) (lf 6510338079) (lf 6510338079)) (node (lf 3424565) (lf 114361020842016) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1703968) (lf 1597573)) (node (lf 35736342732825) (lf 117660831432790) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559197) (lf 9297978763947629002798) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 16845832248) (lf 1925349) (lf 1925349))) (node (node (lf 13490135177) (lf 3441021) (lf 15973613678) (lf 13490135177)) (node (lf 828759099600830600) (lf 9298023787849274884120) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5839069255) (lf 9298113876334496874550) (lf 5839069255) (lf 5839069255)) (node (lf 15906726059) (lf 9127067656) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 85770363232284) (lf 14161191059) (lf 14161191059)) (node (lf 3288719405) (lf 7896071240443822080028) (lf 3288719405) (lf 3288719405)) (node (lf 7449698375) (lf 1071941932593037320) (lf 7449698375) (lf 7449698375)) (node (lf 139104664461493) (lf 792711602964267022) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13745439023113) (lf 963869287243235380) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 8265042151815214858270) (lf 1515577) (lf 1515577)) (node (lf 1007711) (lf 1130538756467507222) (lf 1007711) (lf 1007711)) (node (lf 3293449) (lf 891795194289324054) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 13959987236) (lf 2483134469)) (node (lf 55528894341157) (lf 7526974227183351070744) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341879) (lf 8265096203806836424750) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 1130533261996294212) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 774708756306296856) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416805) (lf 963853891597418520) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 8265096213702441074752) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 5460875833932270125068) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339658901) (lf 918821190502998046) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 9298113862040845713436) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1062934733606715404) (lf 5839167571) (lf 5839167571)) (node (lf 16443580601) (lf 936845489046159374) (lf 16443580601) (lf 16443580601))) (node (node (lf 84122707067016) (lf 1135007169977540662) (lf 84122707067016) (lf 84122707067016)) (node (lf 1515703) (lf 6715398563727063498796) (lf 1515703) (lf 1515703)) (node (lf 2056395) (lf 262171) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 127553416003606) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 8707691961886615994416) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 7379472332187444281368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 96716463925156082222497824) (lf 8265006135112823734324) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15369543845) (lf 15570526312) (lf 15369543845) (lf 15369543845))) (node (node (lf 122887) (lf 1134996726496591896) (lf 122887) (lf 122887)) (node (lf 8707655931444491223180) (lf 6420241642551826022428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249731208) (lf 9298167929425630068808) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040935598) (lf 114358604791820) (lf 16040935598) (lf 16040935598))) (node (node (lf 30238650343447) (lf 864785697394393132) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573461) (lf 6641611579735509680158) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206597) (lf 1130511268139532302) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852565098911132447113276) (lf 135249460641806) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127537679366701088780) (lf 1135012670153392192) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516139) (lf 819749698637578284) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 792724797103849499) (lf 16980386013) (lf 16980386013)) (node (lf 3391789) (lf 828753594659684384) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 130854232637496) (lf 13355901063)) (node (lf 12416589991) (lf 7379508360984463310872) (lf 12416589991) (lf 12416589991)) (node (lf 1613893) (lf 1008905281033994292) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 8707493781512778776584) (lf 16040911015) (lf 16040911015))) (node (node (lf 2214715401) (lf 878307490923020316) (lf 2214715401) (lf 2214715401)) (node (lf 131403519221931) (lf 9297942725255005323292) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724082829) (lf 1135030259856408672) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662547) (lf 127552744914956) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782161559) (lf 918829992434565166) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633258007) (lf 7379517371482252951582) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 1130494775867523092) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024065) (lf 6789194534027151147028) (lf 1024065) (lf 1024065))) (node (node (lf 855771350710796430) (lf 1008918473160097859) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1400987) (lf 8265096202707324796972) (lf 1400987) (lf 1400987)) (node (lf 1040479) (lf 1130511270421233712) (lf 1040479) (lf 1040479)) (node (lf 3424567) (lf 882806686598234144) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 134154378182688) (lf 1597575)) (node (lf 53330676293661) (lf 123156242088032) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980091061) (lf 7822284274044454305838) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 1071957876786708536) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3359103) (lf 1071984268622545000) (lf 11476770955)) (node (lf 1044936280432230536) (lf 8265042148516679974936) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 127008023060679) (lf 9298167919530025418806) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742765) (lf 7305658325498614562824) (lf 7315742765) (lf 7315742765))) (node (node (lf 7748434236364146507923) (lf 878297595452440606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 7822320292945868685340) (lf 4362477613) (lf 4362477613)) (node (lf 1504262754990112838) (lf 1130484879725854732) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 69826975031351) (lf 114358739009550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759301641) (lf 1135006073083625524) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 8265060166213724373022) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608356753915930) (lf 96760244731931) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490065) (lf 1071939182068498454) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 135250937036836) (lf 4630814725)) (node (lf 12148121765) (lf 6420178589958019465240) (lf 12148121765) (lf 12148121765)) (node (lf 12953575607) (lf 9298167915131978907694) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 114362498113606) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552966797) (lf 819744752580083736) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421184014633310388236) (lf 6346391615862070296604) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 110514274869385) (lf 9298122889031309770816) (lf 110514274869385) (lf 110514274869385)) (node (lf 1067481769849749676) (lf 8707502790911056789516) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136316053) (lf 963857187447791646) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 9298167905236374257692) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 1130538755796418572) (lf 14430134419) (lf 14430134419)) (node (lf 135256306679992) (lf 101164599672846) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1269787) (lf 900827140743299136) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 7895990184446622285868) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 138004279394336) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 135249997512726) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 13960085552) (lf 2617368583)) (node (lf 11745419399) (lf 9297933715856727310360) (lf 11745419399) (lf 11745419399)) (node (lf 106115624304824) (lf 7896107282434980642868) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 16846274670) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154370575) (lf 83571339976728) (lf 3154370575) (lf 3154370575)) (node (lf 1433647) (lf 7379472334386467536924) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 954875279644983372) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 1071933684510359564) (lf 909421) (lf 909421))) (node (node (lf 47832447049751) (lf 954857689941966892) (lf 47832447049751) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 7822203200455068467230) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 16845488142) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1139548161054572732) (lf 6789077440436839301140) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386137229) (lf 105561572532288) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558540946620442) (lf 8265006130714777223212) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 891803996086911014) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 11140382752) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1677795335) (lf 3285391) (lf 127556503011396) (lf 1677795335)) (node (lf 15637880999) (lf 810731504266543128) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 7896071254737473241142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 8781289765007005958152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288440841) (lf 918841536836894748) (lf 3288440841) (lf 3288440841)) (node (lf 131403519221903) (lf 7527082315773431414812) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 85221278220296) (lf 130306155323589) (lf 130306155323589)) (node (lf 16309182643) (lf 666610812324053006) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488007) (lf 1008913530592428078) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957911) (lf 9297978755151535980574) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 1130531059751780372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 108861583835156) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 112158642372675) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 9298167914032467279916) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 138002669371440) (lf 15101321375) (lf 15101321375)) (node (lf 3277113) (lf 1044936275599491104) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286727) (lf 3506491) (lf 1062957271447273504) (lf 286727)) (node (lf 2214846489) (lf 1135023662652096579) (lf 2214846489) (lf 2214846489)) (node (lf 4094074909) (lf 7527082325669036064814) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095056) (lf 1130533260654116912) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9740205143286557491204) (lf 3342711) (lf 13960265798) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 9297978751853001097240) (lf 12416491657) (lf 12416491657)) (node (lf 117111747289221) (lf 7896107283534492270646) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257865) (lf 6124994647185017716744) (lf 15638257865) (lf 15638257865))) (node (node (lf 1225005489071439884) (lf 1008892084880695324) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 8781442908838841073806) (lf 7084369465202851627036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 1130511267736879112) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662517) (lf 6789077437138304417806) (lf 16443662517) (lf 16443662517))) (node (node (lf 7895918115861830975622) (lf 864790095440904244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 7896071241543333707806) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1130494776001740822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 130851816718356) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3457353) (lf 16509747232) (lf 1597587)) (node (lf 319523) (lf 138551552360572) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 7896107279136445759534) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 114362363895876) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3506559) (lf 130857722298476) (lf 1155085)) (node (lf 11745452171) (lf 9298077831044803428376) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 9298059838636526469184) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792429613) (lf 107761266884616) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46732801187861) (lf 864780749256523806) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 7822338307344378200092) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556937) (lf 882790748511567884) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781975) (lf 1098956382188863502) (lf 16577781975) (lf 16577781975))) (node (node (lf 84626873552489231146975240) (lf 864791194952532022) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416639157) (lf 9298113863140357341214) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 101163324604448) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 936845489583030294) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 13960003622) (lf 10000375941)) (node (lf 99517413499013) (lf 8264852997332330070040) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 8264961099116549947444) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 1130534361642156102) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 900809545872900120) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 7379409283991684235292) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 8265060189303468556360) (lf 114912455598217) (lf 114912455598217)) (node (lf 1040495) (lf 82472767504396) (lf 1040495) (lf 1040495))) (node (node (lf 7822122132367603810436) (lf 1134993975838007326) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200348022960848916) (lf 137998239006734) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1040507) (lf 108861181181966) (lf 1040507) (lf 1040507))) (node (node (lf 1286299) (lf 954868679756505152) (lf 1286299) (lf 1286299)) (node (lf 1581241) (lf 7822230229749414133804) (lf 1581241) (lf 1581241)) (node (lf 8389369941) (lf 138005084799008) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 891802890870751264) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 134152230699056) (lf 10134560903)) (node (lf 127005875364007) (lf 7527055291976643887128) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 8265060178308352278580) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1130537662458789992) (lf 6912794663) (lf 6912794663))) (node (node (lf 95667109314694) (lf 774708756574732316) (lf 95667109314694) (lf 95667109314694)) (node (lf 61026049810471) (lf 9297933718055750565916) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 963886876946251860) (lf 59928551661581) (lf 59928551661581)) (node (lf 893033) (lf 8781478918390379118604) (lf 893033) (lf 893033))) (node (node (lf 100615582834835) (lf 1135001675037114412) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 7084360459103108497438) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 1071934784895041550) (lf 65426781003799) (lf 65426781003799)) (node (lf 1040509) (lf 828743699054985236) (lf 1040509) (lf 1040509))) (node (node (lf 8117414155484147122316) (lf 1135017070347386952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 9298059827641410191404) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 1130533259983028262) (lf 6510338135) (lf 6510338135)) (node (lf 3522863) (lf 828759092217905184) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1062958370958917664) (lf 1138821)) (node (lf 6509830175) (lf 1135024762163740739) (lf 6509830175) (lf 6509830175)) (node (lf 8389107741) (lf 810743598894448686) (lf 8389107741) (lf 8389107741)) (node (lf 15101296848) (lf 1130511270958104632) (lf 15101296848) (lf 15101296848))) (node (node (lf 10268778629) (lf 3375485) (lf 134153707094086) (lf 10268778629)) (node (lf 15637881009) (lf 7822284261949826400280) (lf 15637881009) (lf 15637881009)) (node (lf 8412670170696942895236) (lf 7896125297933001785398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 738665108095631368) (lf 7449976939) (lf 7449976939))) (node (node (lf 82814444134824463330082835) (lf 1134992876326379548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 7379562406379015110684) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 1044920334828765192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547861) (lf 8781325797102559870990) (lf 16443547861) (lf 16443547861))) (node (node (lf 7896026205551422750854) (lf 918833290969448500) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 7527172388865490616350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 1130531059885998102) (lf 1007709) (lf 1007709)) (node (lf 3178761) (lf 792716001010778134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 96768029491236) (lf 1409359877)) (node (lf 1466531) (lf 6715317487938654404632) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 8265060175009817395246) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 16845930564) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167751181) (lf 734173610880778264) (lf 5167751181) (lf 5167751181)) (node (lf 24741897609229) (lf 954846692342661144) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 8265060184905422045248) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900154029) (lf 129751499767816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626131) (lf 900806791725080606) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 918820094346887196) (lf 3691421747) (lf 3691421747)) (node (lf 15034097864) (lf 1044920335097200652) (lf 15034097864) (lf 15034097864)) (node (lf 16577896681) (lf 91268994875406) (lf 16577896681) (lf 16577896681))) (node (node (lf 84122774184073) (lf 918834384642531382) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 9298167906335885885470) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 108862053597216) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 107762206408726) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 936849889374437424) (lf 13221666949)) (node (lf 1368103) (lf 6641602569237720039448) (lf 1368103) (lf 1368103)) (node (lf 35737953509409) (lf 7527136372163099492404) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906676901) (lf 2056400) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154239499) (lf 954852741401444376) (lf 3154239499) (lf 3154239499)) (node (lf 130303739076749) (lf 8264852999531353325596) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 954873080621727816) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040935654) (lf 792710503452639244) (lf 16040935654) (lf 16040935654))) (node (node (lf 7822230220957885309060) (lf 107212987940894) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 8264916051025648255006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509764628) (lf 792718756098211854) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2072701) (lf 127552879132686) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1008911880586788928) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 7379517379178834346028) (lf 499755) (lf 499755)) (node (lf 8389369885) (lf 882795697320525860) (lf 8389369885) (lf 8389369885)) (node (lf 3309863) (lf 1071946878649925664) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 13960151096) (lf 11208351879)) (node (lf 12416508069) (lf 783709906502271000) (lf 12416508069) (lf 12416508069)) (node (lf 1630403) (lf 9298122882434240004148) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739465) (lf 819740898585133084) (lf 1006739465) (lf 1006739465)) (node (lf 91277957943850287122169870) (lf 7379481341585722294300) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153036) (lf 9298167937122211463254) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657385143260479536) (lf 1062963870664851468) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 118208171548823) (lf 864786796906020910) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508503) (lf 9297969747952281223198) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 1130485979774369812) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040449) (lf 1062930883167911956) (lf 1040449) (lf 1040449))) (node (node (lf 86441664369572614550798358) (lf 954875282128011340) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2056383) (lf 8265060173910305767468) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 1130538757541249062) (lf 778327) (lf 778327)) (node (lf 3473717) (lf 11811553312) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 127557308317728) (lf 1138823)) (node (lf 53328528777241) (lf 1135030262339436640) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980123837) (lf 819750798149206062) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 1044936276874952760) (lf 1990885) (lf 1990885))) (node (node (lf 900803497552822404) (lf 3473789) (lf 16376266868) (lf 900803497552822404)) (node (lf 1044936280432230564) (lf 864774699795087384) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6912811079) (lf 954863185017077814) (lf 6912811079) (lf 6912811079)) (node (lf 16040943819) (lf 1062924286098145288) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 107212853723164) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 8265006121918684200988) (lf 4362477615) (lf 4362477615)) (node (lf 5033746447) (lf 1130534357481406472) (lf 5033746447) (lf 5033746447)) (node (lf 139104664330421) (lf 828740400520101902) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759301653) (lf 1008905283517022260) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558581) (lf 9298059819944828796958) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 90170355646496) (lf 778267) (lf 778267)) (node (lf 3375377) (lf 10066591766) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 127554355527716) (lf 4630618117)) (node (lf 10773348927599370608674) (lf 8264843990133075312664) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4228243487) (lf 954858786970566702) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 1071964473856475204) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 783715955561054232) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 9298167903037351002136) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477220814650114056) (lf 9298113881832055013440) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 139104127393965) (lf 639588115048153100) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525703317) (lf 954852741804097566) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308936883) (lf 954848891365916700) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1130533258238197772) (lf 14430150867) (lf 14430150867)) (node (lf 16510779624) (lf 96766553096206) (lf 16510779624) (lf 16510779624))) (node (node (lf 101165338640532) (lf 100066497904694) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639129) (lf 7084333445201925619756) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 1269792) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 129752439291926) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 107763951239216) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 7822194189957278826520) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115557171377) (lf 9298023803242437673012) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 16846225512) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 1134990677303123992) (lf 3154370575) (lf 3154370575)) (node (lf 8707709976289488486540) (lf 6641602571436743295004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 630859) (lf 1008916276150272072) (lf 630859) (lf 630859)) (node (lf 16040902830) (lf 9395503116) (lf 16040902830) (lf 16040902830))) (node (node (lf 47830836387863) (lf 900814494413422636) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025301) (lf 6715398556030482104350) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 891797947900542990) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664527037) (lf 8781695092272004923406) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 1135012667535679552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1007679) (lf 7379562415175108132908) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 1130500274633703462) (lf 15101304989) (lf 15101304989)) (node (lf 3440941) (lf 882796790993436704) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13356032135) (lf 3260777) (lf 108864805060676) (lf 13356032135)) (node (lf 11879637129) (lf 7527082313574408159256) (lf 11879637129) (lf 11879637129)) (node (lf 46734412161093) (lf 1135006070600597556) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 8781280757807751200776) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288457225) (lf 900805692213452828) (lf 3288457225) (lf 3288457225)) (node (lf 97318524477583) (lf 783712105525526556) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871749) (lf 137999849668635) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 129751768203276) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 954858784151855150) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 7527091324072197799966) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 792714906532446228) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389402689) (lf 96766955749396) (lf 8389402689) (lf 8389402689))) (node (node (lf 999886538786652302) (lf 1135019264605519939) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056363) (lf 954857687458938924) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 891809493645049904) (lf 778271) (lf 778271)) (node (lf 3506487) (lf 891813885987192864) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 15570108448) (lf 1204363)) (node (lf 4362346521) (lf 123153758814275) (lf 4362346521) (lf 4362346521)) (node (lf 12684992669) (lf 7896071250339426730030) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 1130534360702631992) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3383707) (lf 1071986467645800556) (lf 13624254603)) (node (lf 1044936280432214152) (lf 9298059816646293913624) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 127007083520135) (lf 1008906380545622070) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693613) (lf 936845488643506184) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 810737553727979550) (lf 1220629) (lf 1220629)) (node (lf 401453) (lf 7896107269240841109532) (lf 401453) (lf 401453)) (node (lf 1504253957554880526) (lf 85221546655756) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 13798732086116386390070) (lf 9529720846) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 18143619751945) (lf 1135006070465912884) (lf 18143619751945) (lf 18143619751945)) (node (lf 1405154423445291032) (lf 9298077834343338311710) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827037) (lf 96767425511456) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 1107967979624333334) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 96768163708966) (lf 9463472261)) (node (lf 11611185285) (lf 7084261376612771282968) (lf 11611185285) (lf 11611185285)) (node (lf 12953575599) (lf 1008901982499110958) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 13288128539) (lf 7852564549) (lf 7852564549))) (node (node (lf 774704907278172292) (lf 819738699561877528) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90673421238059478307651596) (lf 6420178592157042720796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 963875881829974080) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930401964) (lf 8781289767206029213708) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516339626117) (lf 1008895937332641822) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 1008892086894460956) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 698139315632504846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16510681272) (lf 8707691943194918322190) (lf 16510681272) (lf 16510681272))) (node (node (lf 237595) (lf 918839888039215168) (lf 237595) (lf 237595)) (node (lf 12416622745) (lf 8264925065921484406828) (lf 12416622745) (lf 12416622745)) (node (lf 6510321741) (lf 138004547862560) (lf 6510321741) (lf 6510321741)) (node (lf 3522847) (lf 747687700647411744) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 1071971072335527984) (lf 2617434119)) (node (lf 15503581351) (lf 774702707247513624) (lf 15503581351) (lf 15503581351)) (node (lf 106115624304816) (lf 8265042163909842763828) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047274535) (lf 16375513115) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 107212585287704) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189316623) (lf 7527046286976412385308) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 9298122895628379537484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976881) (lf 1098955282677235724) (lf 7449976881) (lf 7449976881))) (node (node (lf 84023517546408279848181778) (lf 963864889196724268) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9002857885867424759972) (lf 7895990176750040891422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 1130531059349127182) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1139548160517701820) (lf 82473304375316) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 846763051944411276) (lf 107215269642304) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 9298023798844391161900) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1130512369261789222) (lf 16980353229) (lf 16980353229)) (node (lf 3359023) (lf 1044926379994693664) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4899020807) (lf 3375473) (lf 129755526299716) (lf 4899020807)) (node (lf 15637733513) (lf 7084369463003828371480) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115943859833552900) (lf 8265006136212335362102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 666607513789169672) (lf 1908841) (lf 1908841))) (node (node (lf 3288604685) (lf 954852741669879836) (lf 3288604685) (lf 3288604685)) (node (lf 96218744414351) (lf 7896017197248293535772) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 1130494775062216712) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056519836713138) (lf 81373390077966) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532423) (lf 1135002774548742190) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 819742002056183838) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 1071941933398343700) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3219847) (lf 8781541973183208931348) (lf 3219847) (lf 3219847))) (node (node (lf 18144022470681) (lf 112163273293900) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362575925) (lf 1008900882987483180) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 11812429872) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 1062950674377408544) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p32739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2224422488b8c5e1d2c37c85b88ef7002c3e0888b0ef545de232847aa2eb222c40f5169844a08e28abc067012d446e07d81011dc53d760cf8199034a3d72884c3030da5437e3a586f50b7100e61a38639007208ea809c22700be0dac12a87f9873e1f2444587f89fbf3b540798f1c8e2f1c5c3ae4fdb8222051a064c16f0bfe07f2062c0c5001e03227ebc20f020d3f2622290de9f1f1764240850a9e530704219815503dd13c60e0843701ba07c20fcc1c903f113b6276858d09e13c663a485db0e161d823fec56f0f0e1ee23e3c76717611f0e110821b041e28a23d3cab70ece2ae23c0c77d19861dfe3b38cc08efb1dbc3afc77519e91a5e34b8a3704322a4a34bc213043e2c5a231c5df0ebd053e3a4875d0ebe1bcc325862e82930524008814e88c3118c1ef84608cb3013c24545558f22002c3bf877c89eb1a5c26f44ab813e13d4061407f80ea01fa1bfc325221103ae44487a680ff11bc2bd8677095501f63238488800f015c02c805b00aa01fc03e80fb01fa3f5c0758f1b1f2a3fac7ec82f706fe195c00342758c7208e2003c279201a001c000826d04ea3f1c3e18ff686ff014c13c900d0456001c000827504d63fdc13683871f8e404c31c865b0f0103ae07e80fb00ae016402a805308de0dfc6c18f031f1a3e3c17b867b01d612ac89785ff088a07e21bfc46f01fa03ec02c805500a60dfc2aa8fed1e3a3f6c32c867b223644ba2aac37f01fa03ec03f805900aa014c2aa86591fba014c33d8279225e45d41c38f211e4a3ca432d914f0da612e43488f1922ae3c8a32cc6591e260bf47f1465985f20bdc79245559e2a3f4c7f8830122e90dfe7eb80fd01f601f403f805900aa014c00380010aaa3fb478e8fdb05ee09e4897901706fe09b432c8ff91f921f0e31c87818d0221d443b877f0f021f0c3fe823907420ab4225832a8aab03ec02c805500a645a42aa8fdf0f8e09e48ba8f209fbf45647ef47c785ee09e47904555a2d203ec03f805900aa1f1c7ee80530cf615548bad12f0cf611bc88dc0eb030212aa3e3d16901f601fc02c80551fba0bdc33d80530aab453c25c8f190f8e09b478845518aa215542dc40098012000488d517386760fea8b8c333071545be027814aa2db456c3fd516b803e061a8b1c88b10e5454e0e39152a00721f43fe4fd79fae0d9c07e80fb00fe016402d805500a6001c00090091e363fac7ec82f7045609ac309861d0cae19d4337826d202240347e386390f8e1a0480188750efe1f0c11c82ad056e458c8074fd79fae016407d8fdc9faf0d9c07e80fb00aa014c8978fd71fda0bdc78e4fd780a60d9c897867b01fa03ec02c805522d63f5c25c914ea2d70d9c029912f01f601fc02a916905f20bdc13c826d1e4a3c843e38f10a2d303f407d8feea2cf11b411480510051459629b85b8a2c713f435e516189fa14aa8afd15f0d0135966b48d650b71457e8ad8874a2bb1954028848c9037218440d515b911a1f0a8acc4bf224f19b48a7487b82260fea3e3c6590c6e001c00091270d0202bc43d82390f0b1e143e340a5839a029288dc6370d02446c23e515789ce44728aac0a301c9454e2dc83e703cd454623784a4a29f11bc253514d8cf60c128a1c46f2285452e11f8028a2730f8c18447b5a2721ed28a4c51f228f1e243dd4fe98d221b3a7ebcf191fd20bdc7eb5145906a223a8a1c67b094d400e801912f1fad4506115826aa27f04440c2513d8a4e181a85cc5d7217144ee20f81e2a273227c4314141828204c4014413b825a04ec01441e38bba078a89bc5d90ab944d633b913388de12aa898c46f0cf612aa894c1c7225144be115867b04d544b620a845ea257105c22f51278cb24472429c1c7224d20d644f88348fe3174c285478d8f1a1fc2427c7490ebd206644688189097227c425483b8f3a21923c4c78910751f5644987d48f0f1e1c42747f790a621ac3fb5117838e445a894c5e1224f10540f25125903621843e251238d1a135285dc5e1217544863f688890f59445e2f19116a23f0f1c346873ea23b0024000863708f61a0488dc819111a21d288cc1c9039a039288bc42303c944561528304a2270a9435a824105a5444630f86250d9d443e30986150d9d22663d88898a21b10ec5ba48818f122202885c201173144262098458a20f0f1422c5105845a08bc1fd5103881602ac85b81070b1a1e7c291878d107d440615282d6a1ff032c18650fd8f92222c40b50fb8e92108435b8760a1f31e243cd81068f57203c3cec8930f551e2e3c5879ca1ef08f420c82d0a1eb04640fc50f3901e1fae44987eaa1e311c423985b8a1df0cbc1a750ed8d460afa875c33321d30a9420c83faa1cf06fc2e781d6a1cb106c09a90b0a1c7087c10c8a32a1c307940f0841b0295437e0e4816d03f14376328848ea1b71f0436bc88b0f911b5636a861d0dad43663658f2481d303a400b80ea8fcf1e343f350d78766435604490d382e206e2868c2ef114a1f8e44187e28fbf227c3ef50cf822200a2866c1c903f5432e29b855e9123224c44850c980ca0392863c80d218b227c3da50c3914e1ef643587bc913b227c44e50c187c20e2a85fc3b9217b104422c50bb838e02f485cc41f03c91ec63c587b0a16f06fc05581d9216b041c859c7ab11261e620f1c1c7026e078a858c1c703c542be0e085ed085a07ba856c0950375) (ReplayFast.packedGroup 6 0x17f486650e18bae078285bc5a90abd227e1008b20912719b42544889a1e248a23c7c0590f1d221625991f09107071c870487d881642da23dc46508f521c632f923090d70164910486180a2459a42fc40d21d92176236923e8e430db4390466388ce198a42dc063243509d61128274831b06940c647178e921c5a0ebc1bf03ad07ae0e081ea83e307040f847558e8a1d5211bc225046d08ee112823a83b306fc0ec41db837e076a0e9c1bf03a507560df81d488ff119423f41f3838207ca0f7c1c103dd07b60e081ec84b3089c12c4251844e094224dc46709350956113825484a7089c12947658e8e1d9240ac32322251efe40a87be8f6720543d9479f902a1e7a41ec86b107920c6435883080172184005482f910620ba413c883104d1e6e441879a821f222408747ed91121fb2401c89310051e0e44987829057224c4154805913e20123f9c89f0fe5216643e88848c2321c4308459d90be167242bc85b0b39201e42e859c900b215c2ce480390b216721eec80707b9200640183dc8f4320141ee478390020f72087c7a1021d002e3c1800aa42b071c90a52418ce6128a8fec06323f90d962378364a39f08a48e742398c7a08e2064c1c9019113d623884f488c71d2423150b98bee13c232cc46d0cb10dfe21f837e80fb11b403e50af838e42e208ec1cb02391bfe3a586fe855708b415544df88e2137a108c211215d077e0e381de83c3071c0f041e7838e079a126c2290499122e236848a892311b424846998e9a1a623aec7490eb91d6e3a4875a8eb31d243ac44a988de12a219ec22f067914fe239853e83ef07240fb41fd839207f20fac1c903e91d863a48760891b11b4246448988da1222911c6772445028611680a0a25f01dc897515d88da457287dc5df21f548fe27f848ca47b0fc41f5838aa4770594014522f8de61cb216dc63704af197c113922f04ad0b5616a83e305b548e60359132894b11bc2b284a4a46f051491ac01f017d458e339914ea1d71a4435c47c98cba1f248b191d28ae719342b9481f888643aa405c6750d9d1f4640587d08f93089c23387c9103e095c24d83670aca062a23dc037015e11ea8c5c2fb231548ce22583a2a4630584917d17b0d011b0e2f086c2a45b2194421c893108548ae115829aa453437c2dc81190a7d44c603b9130a39b04542dc45578aae473223ec46508f9489e1138256a423089c32f921081431a54050426b80e608ac1c3826a8b0b089c2c2522580e244ca161c5790585488e23780750af612a28f4c05f23d1129e237806b094d1c8602c86650e4148861b687f902c1487e00f80ec8fff227c3ff83dca3f7089c8fd521d8c8a482290dc36b23f948660208096a42f1a3404b488788de19b426184a68e4305843788721110e1f422b1c72b071d15862b085a10ac5123e236848ea42b17740f0521387c60c0a908c36b04ad15ce236804b0ae5462e17983fa82c3089c8c5410d821a0582907c53d0b0148363108623005145ae16e80e6911b45ac07245738a0e1232161c5730b71028617982c301420aaa443c80b110d21be446886f0c21482e1138059231719948c552098d221af2903c465006611f2902c79d0f6d480e15483faa40307740a651ff844e19941bb8256a3fb089c3338256a3f70b7c12a51f98c661a028fbc6710e5a189436c51f5a2ea21ca2c2c2e104a9160e2c185a90b09450e03b9142a3e714dc2c050dd88da4372001c05702c2000c04346638cc615a424d51f1a3a6016c43c8795810e0e464308794871f0e3c1f483908073089401c51ef85ba1b528f6c011001a06128f5c00d030d1e3e11382550f1e021a251c46f094547a6113810d032e0dac12b81610f9a1e8e43e87a286cb01c4253436386ca0f841b151e78ba247962fd8606a3c705bc2ff8580a3c304dc2ee855ea3bf3fec0c6c1a31ed906260c68019031147767b68ffb032e3e5a8edc111028947662e886068d87007c05a90e08d7f1b0c30a86bea3af225c3ecc8830fb11f7640a87dca3ab2cfc3b38b3ca3a7197434051d185460bba8e7c655049947362a985b8a3971a4436851c9813602fa0fdc3e507be17f40fd51c788860e228e2c111030d470e1cb8a92a38320ac4498836a37f083c8dec76d149546ee06d86cb1e99425684a90910db6424a8dcc44108b946de0578b2a8473089401a82b704713cd6088814a9dc73b8c75c80ff1e6946d604d80e6a367026c07151b18136030a8d7c223044246b63b68a96a357296c1038b4ea33b11048ce50f5839243d42dc51a1826246828d4c22b04d719e413551a3865222a61e384608f871dcc54a460f8f86468a306c60f0b3e1832404c8a907ba205440451a78a7a17fc2be51a586f6228c3fac8890fe9468e8d18a370402291a8d1c20704262b3a8d0c5dd2161459e236865522ce04c4248519fa33e4684111820f147d46868cf8a47041a2a4a8cfc2070442087c5c441e5838e07928cec3c708b1466e21f86d08d2f1a5c8ccc223232f088410d8a30a32b17f43035193a326087c10682191451464e8c98a31040228fa8c9c20704262b12771c0f901e23b8a8c8c09b0181463e0e681c70181463604d80e4a3170db412b5189887e11628c3c2dd0da5461600d862ea307119c031849aa3030ccc1fd517f845619d4317478f8dae1e3a8bec28705a145ee36b8872a2f3006400f80e4908b)) (q (ReplayFast.packedGroup 6 0x33643b98cd68fcf0bbc3f38522a5ef104422e50c382ba1d9486181f294ab2e3c1038a5495374d641774a65877a117252ad2f7171e4bd497c841525c62a042198a550bae4b2454d85f302ba0f1c230830f064e299455080d705461b249ad82eea5ef4bdc5c7535f8d960bba97bc20725ed4d763a3874519b14d6e0f993598f7a1f929abc41525c54d562088fa2a66f17449644b8f971e4cc69988b96971f4bd45a48b8f08162b1c2028b690bc64cdc5c0841725a54d26329864f0ec12e3e5c78b98a5c30f249294b95878e11725c7cb8f0eda2e525c7cb8f266e2e0420b84630bbe1d7434d92f516922e649aa8b5b25c20a8c36692e325921c345ba8b9316d217c438e8809269206fc4508ac70faa44a4053934aa6ab2e049a9c417267710fc193845e971f2e3c99d92fb17294d265ad92e10d9a1d9299dd33b0bc6086c563533ba5ea2d2499b8b81082e16fc5cc874725c62dd421a822114820f2422e843f16b60a8c9a4884f0eba1a6c386933b16d21f4c3ed832f0ffe4d46418859b09dd4d3e2ed8417259d4d362df86a526794d2e1518315057d4d2605380b1222e2b1a99dc46108ba0c3c21f933b057d4d1e35485cb0ea94d16211884ea687108c0f153418ca61cf299fc11f0a8d4cf626b84eea6770a8c5ad53398c96482299bc76f17314cd62c88548a66721142a452fd84ca471a97ad2f517321dbc97a92fd158e4ccc10d8b94a6674bd45cc92fd158e2e042099333172e1754966884f16b64b8436486b7171e17342ea875d0e021d1c0df870d25c64b243858b6916ea2e4c5c884070be214d438e81270eca22843ce88431006076c272854ca6674bd4998c76717314bf697a8b8125ea4c24520822125fa2e52997c41326264bfa996c23d06b94bd610692f4a6171fdc1bd52f5a5ea4c2a994d329194d4cae21093278baa1d72985d30b083e4c9a985d32126524c2c65353298ece32a2993c201161d04f609e855ea647175c99153258d4213a2991d0af2162011c059812900514c861078ca48feb1fd43dc531f8bae42c298ec53902394c6e3d98848a5df17dc9775319878a02240dc531788264c561e4845c913f083c44f5313a22e178c165884ea5e31db49785311826a0d82987c23d06bd4b36209832525994c3629b857ea5eb4c2497a530b8baa213c35b92faa6130f24983c32908c14c162ea92c8a607135c2915301827a0d8297fc3c908c14bf685d92fb8a56183297ac413040e22a4100820f14662a7495b85d705962a8442792f4a5f3083c54e52f7840228ca97ac767153d4bce2eb85d50ece2c8a978c76719a94bbe06e81f2a5db451c29152598ce24962975c43d25d30ec422c52e78bfa3f22404c7470e3a0cbc40452e3887a4b8a972c43d082e4b8e1d8845ca5c310e421d8b5aa5bf19dc251456781ba17dc3a386cd0a4620dc41f878910061efc45281f30ace1d9296ec5f702ba12548a481f2a5b704840eb52d98a6e156a96bc59309dd050e0a190b0a5ab0ef423052d38e1a1d72968c8450a894b3e385875c901320243b252cd887e117a965c5d724854b262fd8608a58f4b0427552c5824e076a961c5d10c111f9e3f3883ea58320bc3d752bf8cee129a95ec4df0b71444e0279112a17b10f41d290bca5770ec423052b984b60c0a95bc5d710a54ad62eb81e49faf01d48a84fa3887a0ebc22e4e9d815e035c18981f11fae3a2e3cd87ba9d0f3e8c745806300c23a1a745cfa31d3a017c7454fa380ae016402d8fa2a56706bc8e2516da5060d248b650cf80da433a958c66704a94abe089833c8ceb01bc33a521f80da487c0c752ad800e021a955c7e105dd1e8617787e30f414aa602380c2a54f1014197843105461e0c3f0831505dd18fe2a1863ea54b00cc44252a38f12201a950c7e9069d4a7e1c88879253b197c34051efa3de095294dc56509454a663ff87d3057d493625a924ca51f195494752978bfe433237bc6f7067948060239200a52b21342b552938096122a27ac65500a2124204fc09f09e94a460198086a51f0144247447d8c6e11f2946c647098a217290dc04f24352176025885c88fb11f48bb85c50a6a4a2e2779289905e201a2c2c6610b094a0e1a49282a50f01d489352858c8645da941c64104754a0626d8698a4ff0ccc1c6516da2da0e7a159c035056645a293ec03b068e08ea93dc05f06d6489a93cc84510ad49de1998443071949d62cf8580a4e7184c8a746078b52181a01cc347007245b41d1515f807218e48af488780d6221a938c36b05b549be09a841b24db1784858524b85fa039a289c2fd2369143628685a30a2545ae36b914123fa007c92551418cce018c36b916b04a919d61808675228140f681e8fa0a4d71c143175269858a027634a809ca4cf10f422d52658fb21e82931c80310c94986199835ca4bf0aa4317525d8ab21242155c61d0d71027604e82aaa4b71c4c2ad5259a2221cb292bc5d50eb149561be818aa423017c9085253887e1172928c6732265493e2e8855ca49b18dc340524b86ce062a924c6350d0118fe31f847c990f49245c98155190d49260ac815716e9491e02286470919491622381f4a4871054858523f888207d281ec569207948c62f081e0a45316ac30352218bfa07da90dc55921b947c6035915089bb1374052516780161f3a860d0c108b51bce3a086f30e7d444e326848ca1db) (ReplayFast.packedGroup 6 0x356c07b8dfe88fb44640de86e31a9d06f62db85af0b4e16cc88c8d64821b33ec28c81bd021a00ac01993cf1cb1043672c81c7039a04340608d27017e1e4415682cf103a11f481a479189c22082086ce59001a011c3c8881b09c2043440c8821a29a4f323c8c049008e0034156810d22b609d40808d96821b04340e581c90f22208404380f7020206446d7865d0936159488c81871a7e06546a0410d839a072402d805900aa37740868d569037071c06241bd9bee016c72c81c7039a4e9c72c81bd27a111f63c28274837b197467c80a7037a071c0258049276237cc6e68e0b018a0ab413a87c10f8a45d440d849b22ee135c2f7847c9c1739642818dfa8a3333ec72c91631bee382c02d93d1005614629e8cd271bf5146632e8cf9014e39640de81c7009601246f98dcd1bf6140c06282ad04ea1f043e291751036126c28c851508f9458e72c85b70b5e169c2d980f70dc6359472991631a4d4f3e8c793cd8a06141c71353a7805600cc0188df31b9a141c8e5c2cf018d458e0069118a29b18dc8bb4e2d8c26482270ec4fd22b936de1d583c3031135461658503018934d670e851b1aa134be6ac851b1ca534b60e381c91a5a24ac10c88e49a5b080410688f49a4f140c8c74d238d9e0c3268fc1cb039a08ac03b80289a370bf40744d0f8bf207c2680c4b51c5933f633991ca89cb13944024cfb99fa0f9467d8d2301f603c468080651a9d33ee08080ff01f233ec0328d1a99fb0f946cf8d1f01e603f46a1806519f90f966878d27012a37fc1f281c707da07246978459232634b468f4d2f9a1e349c04a81c703920f1c8c98db69a4f37fc69380ff1bfe349c696c0f31a5744646a14d279a3e37fc0e483751a4e4e9c07c8d1a9a4f34d46878d2d275e0fd41f68d2b06120c148a68d269a5734d46878d2d275e0fd41f6911922c60c0c693c27f1a4e34bc2578d2aa77b38b472a84af1c81374e22889bc9a93374c28d8d48a75f193402284c7275d36ce1fa83ed277934b66968dff01fe36ca9e5d11906054f1638286fea7831c143ae4d4b8a36352a9dec305274d345601680331a4d343e6ff93c11a1e34543728dfe9a1f34d434893c5277a37fc69780fd1a1d4e460269390a79319cc36753c78d224f1633486cea78738b42588e40a29b0fd41f681cd039203b48a683649aa7146c6a953c1820203f468f53bf809e476a9dec6ed1bfd4eee0e581c7009a051a8bfc69122fd4ee6114822b052d4ede45a80ab11554ed632693aea767187435e53b18c6e18e46f980511b994ebe27e848ca41b072c0e6920c9ac318743604d359bfe1bac69a80f3223235829d6d0db04714eae27384b522ed4ea60e681c9021b0c04076405780ae065408653a7839a0724076510987ea0fb488453a58c4618a436753a382ae07b21b9c2a30e8e0afc94c87d3113a1f7c3b2837305d91c5e2ed841d0e2d4dee111937aa74302c40ec539f84b60ecc14e539d88e611bc2bf539b8b7e02c40ec92c1271d4e662ff872b030216029cbc22d04560c0a9cac5c325b54e4e88b804725e905fe0bc817f00514e461ad935ea71f16fc99e538d888a17fc0c081f8a717179c2f58cbea7131354267866d22654e1e2e1821b26fd4e16222816d03e94e0e2ff816f03ed4e0628f878910a121b62ff816f03f10b063cf886c857b0b041e782bca6ff102c05581d8a6f7086c1078ac4a6431774385937a9853175c3044b8f8a6a15221bac375171e30a41069320a68b178c9a252f58bc64bd29bec5e326f7108c3ae5379826a0d8a9afc65304990c2e2f1935e860f0c2c1f58306a6e704dc90a52f988364be2614c375171e4dcc61453298a6a2012614d329185218329bbc767194d4dd612d838ea6e708345c753718eea33629b7c5d725914dae2eb90e4a6bf04d497ac4232161442e3b78c8c985330a497d8cd58846335488b50d18d8e1d9266ac50308c5317e36682ee988b20bc3dd4c29840208345874be58baa213a52ac6cd21a21d9244fc703069d0dd652a8b8f25ea0dd444f84152216083c5f28cd5063e31142f190b1026a317c20292e11852335c21b82a301ae1b2417787e10faa4d2c34d9364a2170f2444f8415041e2f94622910b24a630a2885c31f081a1a8c663c4370546035c9a587d30fbe4d7a622c0a7015e44a46634be38ba614aa1bad2f5171e29545f1837522162c9420a85d7256e4c5430692fb087e140c36a80e9185a4d9406b86cb19b21a8c7ac4375971e29541ba876726da31149b5536d882e3e8a9b5c2011645311621e92f286eb2e3c21d92f514aa2f8c1ba8201063e2c2420a85d7256e42c40538135188a10143b38c8b26ca1a6c98a843f18220a8c3648c2781ae4d2c17787df0fa50dd63638b8f06ea03646135369887e4d9e20b9314a6cb105c4275363861e4bfa613c201184d4d8621f92f3882a4c52613cc270bf64bcc3044c27a186309c58f935b882a4cea1bacb8f0bf210ec3a392f514aa2f8c0e0831505464d6c9b090c305de1f843f287e304021ef44528b1f03e61d9420a85d721620dd409a8783080a31729b0c0d7171d4d6e151831501ae17ec2fc843b05de1f943f187bd114a07cc3b281510e3618242d0858097c7080456e84150bae2fa47d19315179e10fc5dc80d70d92430c9648be2a18717e421d871d21854cce20883bb08b922569998894a5f304d40ef52f1a5e2))) (q (q (ReplayFast.packedGroup 6 0x500e2d0857ea803019403681b4a7ff096c1c553fd8d1a1d029fdd0c524a94fe61179394a7ef0fa41ae53f58b764392124c41904921c441af4371838243143ef83710ffd4ac62fc92b0a7e72ffc8a68b3ea47705ac91d42f18fc60bc2989c0bd26254fc656780d715e543e687c87baa7df041c9f6c78b0fb54fa63dd87b90f121e1c9f453eb8d361d529f4d3e1092a16642b853e7969e453456753e5977e453457953e382ca4c729f0c4950a3d4f7e0748f14a1d3072c19a90e8a7bb19fc37753a981c24ea29edc24702720d8a9ecc29700d20a7a8e7c0d7086e473a9ebc7d90f5d4f565798cfb185d4f4e8d9800d23614f46866809b25094f3e097813f00514f362fb8f28a797172c3549246a78f008c07253bb885610b45b0417f82fe07e29dac36106be4eec1fd43f587e20f8c1fa925ea7630fc41f1835ea753037c01453a789a613f426853a38b8e1d5237fc3370dfd4e864b089650c5d4e6e3518beea72b0cd40145381a17210dc54d483186260a8c20685cb0d5202bc90687db10624cf21b8c2eb06e207aa9a3c82f26794c8e4158798a62717840f352a9a1624aa40f2525fa20a497c1fd5311885a4c3e06c8d56a5bb10b42148b7aa5b70c5c18d8bbea57301c426852b383ca42c402391b09fbf3f7c7f652b181ae07c266dcb3319f6336a956c0db01b22d82942c1f9219a01b407350c7a18e115293ec04b09214976281852ca473135491c84cca4ab03642fb81f09b5f17746d75247815e4cf2906c6a9223147ee0578106a39f17cc0f851cb883e02f416b518f81ae05540f541438836050a8c2c15d22c717cc0f751598ac633c28a6c5cf26fd099e317912504ce0e2a892c7250e5218ba88cc0af057d443603d810aa213106c85850fd88664b7274ec4371d393fa6205939a8d87003c3614e53842e4e52726c5f3274538f620d93109c6f10849894e31880e4b6a713c02d2559382e20c930e9c07045c92a4dff80ba47ea087c1c3021d37ee2058dce9a5f10746974d1f881e347a6fbc03d250918fe03192b0807700ec31f4df380ce4aca331c40d268d050e2ee814280c301843314de9888243b240dc41503c51416327850486ab0d5440d47958ca21e525f2c41717c9378626492469bbb01448e74dd1888221b26e7c5cd274137362fe86089b7745742b982d09b6707949c980c29b5f42c40f2809b028136ae2e38123081e075a6cfc25b238d35fe08f81d29acb100418d84549ab717249bf4cfb8b9a33ea6acc41f26451ff63fe81ee9aaf07c474581089aa717cc0ab81ee9a9f0c7c43e4d4b886a44326a4c4432571350626b85c50b3904f62cf85a90e2604f269ac16d088a0e22697c70d0eb5349e20b84412629347e2e781d89a2b041c3cb8799218a20ac96b81f09a0317840f24cfd8d6e118a67dc0ad03b133e62148311054611541ee882186d20baa282c049059e093227bc4f70a0a16e240ec5ef0a6a4e042b6481b82261bda3cac04f24b91e460338111035e062a253c69127910f96006914e86030dac12b40c7818e342c25383e5103639643ca8301095a463c28381cd038e02fc15684e11a4e389c2d99034894f0234180ccfb1036396469387950ae6129c906806b00d240d43c893bd0cd20c023c8c1cd038e02fc156918f09c216cc71344a79cb2206c2b987951a4e129c40e80970f2211bc68f83cb052d1e468c78e59039a071c05f82ad09c21e549de87911ba238c42d9c6430b65207640d918f1cb207340e380bf0d5e349c035806900ca2072253c81b1cb2349c13f84a7278e0c0240ed1090601206e006803f07c91e560e381cd059e02fa3c8c1c7039a030427080bf055a389c31b90350b6700f43ca451998b211f63b38c568603394c1fa83ed060a1462086c03d0c8645a2063ce5908fa031c180810d278619bc7264519839203a46ac851b1c790c0667d847d0f22396407b8d271ab201c488c40c788fa031c28c8cfa818f031c71e8301223216cc3c843018f2201c42d940c799f63964086847d0602206c01890351cb2043423e8301103600cc249807b038e07340e482cf018e141c40e8daa903700c401981c7039a19bc68a8dcf0a06472a180c47d1cb233ec693830119f61e4440d8d2f039201bc8c6481d899e0dd240dc3f507da072418280e90b650c0667d87911cb20434322869110361ae435d8503059e40d472c85030cd21a4436982dd103a0c042d9481d9cb2140c270805b1bc24f3495890fd2509206e72c8cfb08fa071c0e680c10d6e02fa3e2c01d23091e568bb912522d11e466fd8e5908fa349c67d466f898a4ed223ecdff001a0f94024804b0056043423e87910cde206c40e827d1042016c69a87c519f21e546a44cf99aa638da3e2c00d07ca011c6bf851b1a7d1e560de81a30f2a1f12410c0f71aad207600683e50392463240dc00d07ca012c9e1466f821a1e443378fe91cb11e463c8847d1cb204349e3800d1bba37a46d98d4a8f2300340868e59049e4f1c6d980f71ab511f6086800d22b239320dec64324f9043672c8cfb021a12b42b98d011ca904360868e03020236ea086c10d19f639640de800d00e2349c3c841bd88fa04340de8e5907ea0fb49e58cfc837b06f46ff45199a4e39620dec0f70dc606f223ec10d08fa01dc88c8d4f01ea367a23ec51900ee03dc23e451980ee4ea428c47919bf616ce07b8d588a33) (ReplayFast.packedGroup 6 0x1f9a674c40d057e475c3aa477b8ef64ac223cc4790f012cce96d949318412a6e67a866319c511e60408479146f1c349be490785464e0243fc11f25e9208606b88208f8f172c350875488f3020420d91b908f21e9e3e38bae88f31e9c19a8081083651bc9f9847908b9208654d92b088f3035c8dc93e705460c4c21e84790f761f8c177943523724f9c21e847901ae0a8c18981c103221d14206944702aa208478b8f9100da46cc89f81de8f4f11843d38081083604d499983e906ba0a0c0dd477b8f7a0f72377c0a72251166671e83e9266511e6958918f193d043e1518662813b02741fd40d39d16040a040c3351c1633a420e948101022bcc57283130eba177c0628b2b015e526a067c041028d0206a408ce91c1610743ae85df16560cd457280af018a16ec3ad869b0e2e2ccc57983130e922cfc21c86c9292e2b3c2208d27146e4ed419680811dce1a4471686d081030cd457280af06261c5c59984390d92242c483833f291e1e5c3e9882910fe041c08582bd09de13b437780d3019e02040ce81a30b3211e4451810f0ef5523e19a8ae505460c4ca475351857e4a649a887daa76b0d7c9da82450d2a1af2a49c31706262f72a40d493293233a420e8e0b066a1c5c3ad875d0d36177c062948117ba2fbc96d80ad29370cac7675499866a524c18c8ce9083a382c38b875b0eba1a6c2dd85df29022fbc5ff80ad066a1c5c5fa84390d92525c5a78d2714b6048ca3387a90f5e227441788810ddd525e06b8d14a92b031476d5493866a2efc0558ce9083a382c38b875b0eba30d434d85bb0bbe356ca0f8c2ea903102c055831305465204a48d3d7057d4756a3e8b3c99d347543be8ce8a91f1f7ca45547b87361152674c33519d2523aa1fc06d0309369e6d387fe99d34fcc2088e0b066a0c64674833306be0d84118811f28fa2ff49ec840b287d504615182b899d34fcc18c84111c165244151947b193a10c4674874719e933a6055840b037e33a408f81d30f521ebc3ff87d9065a504415c5491866a4fcca3e8bfca87f0a8ca1f81d2a91f3304610947b17b9382e3868e0aa887510c549548da36600348e44e0b9c161e02a45c43901b6317aa44c43918bd521e22090cca8f702ac151831928f51dee3bd823a8cc7103433191d7241952162ff818103f9382e3868e0aa90710c421c8c9ea7031b2c9c0436986d21ffa1b8d0c506e24ac464f54818816356c66d547fa55a041a705c4112372382a9f2c7b1114d382e38083351c164f92a3cc797020d15562aa80869c170cd418c93e71c1651e4a3ed46f063251f43b38b3ea8fb0a8c055947ba29a1ebc3ec885ea8f32ebc9ec80d7020d51be5fe94598ece2ffaa1fd3d7057120863db87bb0f061f8c41053e5987a2bcc5df93e50b9e103c351942f8f6651629f9d44918794f9e21b843917614f665fe80ab16794ec659f80ab17fd382e3cb90c51c1650bc67a4e0b8f321e743cb90c527ce4ac49f946ff8f5e1f6415e43358dfe0cd4a37937c8ebf02cc16593d9005119e61ab92f4866b1bfc38b86ff27621ab4359946f0ebe0f0411e8e0b06c608bc19b8335287e051c31780410d0a0a6c33c8738a7631bfca37875f08321d842ed83c1047a1064705836327620cd416c8047028d1ff629a85f30ff951de3d7879b28e7036c0835469854a0c8c169475fa8d21d7c58b83bf047a1bfc38690fb06c632bc08f85cd015a519c3d7882f28e61a6c99e5475a166042aa38c5c928e151ce69786fea8e3048c0eb546f8e1a1bfa97ec17125f951a61de9468a8db048c5c7546b8c42189c367543f802a009c0a346ef8e1a34bc34d86ef09de19fc2c9943f0e711c5620c87150d661d6aa34c4610dfe106422e83e908321c3469782c906bd519e05681d4a8cb16ac05980a4a8c7103c67d46ff8dfe1e02a30c40f21cd1bfe1de93068a7714ec39187070dfd517e33c873ea8bb49543dd879b01b20422a2dc47720f1516644d8754a8af07e403690cc9fa73f4c78a82e91fe151568da81f4a8a7019c0c25451807e025aa27c00f01c5513636e8754a8971c6c39d54498ece30faa23c767193d0d4e1a983faa88b1a3414d5443810a3292a20c067031550fe38d876485e3035c95886c905e21eeaa1ed06520c21b6c831543b895a1a02a1cc74b0c5d50de14f829700d246a2a1ac6c919e950ce05b82d0a8631cac0c0838ca84705541bd481f8bf23ca2124c3330492207c3a59422a85f4ac45d75427823e509aa16c33502220d7254dc6c9153550ae20e92d2a8532d3c6ad8ba4a84f029c0e954258cee18baa11c333103e110c3a68266a84305bc0db4ce9815606fca1082b904620d741b1832d0e261ffc67487a91ab550860df87d30fb61ffc3d8832d1ab60d843898ce88ebf1dbc3af54078ce21cb29bcc71b0d8a1d923afc75f26f20c2c3868bff167e02ac20e8d2f0eba1a6c2dd85df280e338ca0fd3470f5d4de63af841d0e1a0f0ca0f81350bc64de40f382cf0ec1507e3af8b3f0e1a43ec671840319f61ebc41780ad07861c5c6978ceb0d3613b423b93fd19ad507619190f6a8371a6c15f5419a4aa036487c4d158b8a34521b8d0c501ae0dc42ca81f0a82f481467d5415a1e2053aa09d20524a95046118835ea81f14b47fc54078bbe176ca03540d815a42d2a05c0d91d6d502612d8d34a80f100c66d8cfb1ab62fbaa02c40319f5)) (q (ReplayFast.packedGroup 6 0x47ca25d483052206eaa0dc3b52836367a9f9c0ab0102512c3b793f2a8971dbca2553bb868a02ac617832d01024eec63a83b51986288450e947f15720e74716547f876a096ca3f4e2d9c5a2ae29ddc345185e0cb404093bb28871dbc62a53bb876a0c3c9dd85df04b602aca46876f139e51fc9f9c0ab08162a4c09081d30f5e1eb43cd87d90fda042ca73807b28861a3414d823106a20af438093f2a91b0ed49dd825b01021dbc4e7944b28ff05b469a941ba6ea0f849f8c7291b414eee3b789d2a4d7194c024824ca4031f54a0d4cc18b9a4cf2617c32d26a60d161968345177e33045a780d7063248045728c2f06564f7a900c08117922b9420391b717de42d467d4c2f882e02045e485df0eba42e43db879d29ae1c2c5fa4b33882e1d721a2c345185e33045b08c21085a2bcc0558b3328313b9e35887090eb10d166178cc116660cac1a293f127bd36862ef84630eba1aac358926a868b2ccc6d08d9d054602040558ecf291a3c5406b8b6d17124eec1a2880f1aca3b9c900545997621dbc5c44c2f99820c7ca2c8cc1010230bc5b68c0b054631d4410c43710413496130838e985f349466080ab08160cb420b94ed07aa30bc15f87db0f1651faa76cb6129d702aca0c54c988765062955c66d0c5d349666092ad27ce1b2c9554cc19a4a3304a45cbdd0ede2ffaa42c3cb1fcd520e3858740a7af1c2c3ac52ab85464f5c955544b952638b60908e2ca7e71a6c3ac53d781561e741a2858f26fd4806055840b037e4dfc0e9858f2401349666080811a4a35de62a876f18e934966608b33065a34949328d77015610149f981d302420f2c9eb53f3a8fa0a8c1ca87a90f3a1f7c4078d652916330a9ecc445290934966929265967e3dd63b78b169a4b34946bbcc210ede30fa692c0ab037e0cac59982a328fa520c2ef93f31eea35dc6928ee71dc13dd6a3e82a3015606fc2028d5b26fe074c2c4858f068a228440793d91eea48061a3834324ca0ae27bad47d1aca330c36487650e16512a6bbc0ab037e101404087af0f3a1f6440782bf05721a6c3ac870b240235dc09383471aca32d26bbcf751aee3b9a900c047246a4802a41d47d054602ac0df8405018a34947708ee719f632bc3b78ce29dcf1014773547d885610e466153f3854602ac2028b330bbe118c3ae869b057e1f6c3d88d5b0e164f66675876f19694f5ea648a92955704840938aaa99830f1c6604dcfa6964f5c6e74cc18882330419648018fda2002595c69b0d4a118c5955379a906304c21a8c3e985f1a6c3528463185d330620b845c868b102c0df879d0faa1e0c0e9834505710cb69f98bfd065a2ebc9ec831f26f23304a3cc42d28314de69f9832d175e4f6467a8bfd063e51e461e9379292632728b3c06322ce18fa9bcc43b0bf20c9c21f825b075a51f43de88a708b60f841f1838b26f20c12a3cc31f01ae51e48628d0f19e95366346829ca8fb0eb4193843b0bf2343c0f780cb02a248de91b8d48a8b32b3c57993f1120d4fcea3e878129c24fca91bc3f11b3d475e8eb87aca3ab0e641ce8c7e9c5b3b447b38047246d369e19c8d9e865b1e048ea8b3d27b20cb464e83c71b4e537c61e4da797fa02046398407037e0a8c6d38dd119de33d4218c4310d9217c44044da788622ff41518c73065e101c0df8ab7073204840e98da70f510cb659e93d9078e2ff4a6f8c3d1c5a0cb2773c7a90f5e1ffc3ec94e6865b0a8c67a808118e6101c0df84410d920cb43d4947903a6032c0909385156d0cb621c8747113a1f7c3ff82ed065a093c77394d9071547561e394df28b24752a74c04326bd539e1ec834105715166a2c914d0f5e1f6405593f306265396151885ea9c74f743a051d5a3aa2bcaa70c3271151537e1938460a9bb10ec92a54dba40a343aa6cc71b19de17c43b2505585ae0a843c14f33a55a03a47995053a0aa1b9c82954d7880e172409381d6a9ab01040a2518588664612879c66b0e591fd60ae85f306f61fd40f7434d88aa43cc1a654d380ca039aa17c0ad285d53463b38c74a85f173c207942f1a3d52fe260857e866b008400980c081030204a5f9117066a50ac2ef91b7299f14b476a54cd97ba02ac58b54cb8ede327aa64c76f1571531ea0f8dfaa98b2e24549815518fd530ea5294c19712524c63f54bf810228dc0408335286a0312a5ec43f297152ee36e8edca97310745325429a92650a45675409877e5022a5bc00d028d3d2e7a58eed01de3aaaa5ac361009a0d7aa59c017001a030aa58c5c910f952be0118015017d52b62fc843b03dd343e21d8d0e81030f040408780a95744fc85840818102104492954a9854e02d426e54a788521152a52c321063e2f72a51c6a319d144de2409136a0b3125482c424b8c961aea09fc13f04960d8a9cbc0e5272d5286032918ca93f193c35d549d84be0c1aa4cc71d0ec91c4619987110e0e099a901c74d2405525e2ec84810ab5524e06c90f9291d05f60be8177005150261999408a91f10cc92a5481808e01241b154358bbe50aa8b2c5d922c950c600680e681030f0404051b7a36e2b940568bee8cf319e49be51b7815646da9dad0c50fbe07ac1758151049e0e2296dc7b923af03ac0d5518f815e3452773c445286138f65b08c3f14d6207c6094e2d97fa0c4c61e447986ba194c1b04081810228dc23c4e0b8872036c36685f509ae) (q (ReplayFast.packedGroup 6 0x103404094d10e8a0c7c3d381c10d464d5ca23832f0dde4a62933d10f21d549963c08b95882a11045ca522f8d424e6a90bc52d1fd9470ea0b9254a34b10849e05159872e431a890c02100364e5a88ac6c5220d413e21083fa9eeb096c1d98d349dc30b44348864f0d712aae010801b01c5216600f801901cd1f9e03d81088e3f1cfc14881b889ef216438f437b87320dea253c2ef0fce1f842cb87828697448471840c981920d2c2538ee10f02330c0408c75167e2aac3d490c509ee327c15c8397209d13de6618323143a2884152825b1a920ed427b80cb176210b47ba4aab8842020463a840729ae33ec6758aab19c5413e0408c75080e1e74407832108a913de0e484210e920a9422383fb0646352427b833905a208fc9d44f7583e207ac2f9815122b12aae35b8f18894f03241a58ee1094e2aaa6bbd1d52385336e19d838a9557020466d83cb0f02108461781491aee3dd41e58aab1ed933f65c490c31975336e19182a501021e046bb842119fa30bc66d80cb1a92413ca07839719e1336e3b78b171712536c66d51078646096c2219114a1cf130404b5055886a1dfc38e81592349407639f922f0e81129e0648ee1094e10843c04f33a42e0a526b2c4470392480ca1c83fa894f0d2c77084a7019113de0e484470e92441415283fb0646096c1da8d49067244546b2823f007e0a52253cf7509ee111c0e48323054a02043c08749185e33f41fd91051e66407488082d11aee413c66d87a9113a129a80ec78119fa30bc27b80811aee336c3d7882f20393cce31580270679129e11f86b30d5a10d42238323054a3ccc88a83030d8a129c36793a90efe19c408b85830ede32ea799c25f04e609bc31787051e6540760e48447054a1d241fd8cfd014e407434d9055067a416600f801101814156382875d0b76414e3b7933d195d413e3b78c7ea03b33f4a34875b047e1bdc7b2c01f01813cce37d873889ef111c0e48323054a096c1da8d49222a037c3c0874919fa0fec882833909ee08fc6b2d46b275113de16887ab05290d2e27b80c901020d2c6b28b3f187e31d45d8840701ae3f0467180ad19f61ebc3cd8d7e9dc3468c0644d7f8632041a6b2c0c91aca468c7ba4d6581920d2c27b80811aca2db4605843725621edc3ce8081084233f46338cfb079e208618c88209acb03241a584f71aca2d8421d9413080e10849ea94d70d6e3c6461a4d6588424f9c6b292b10f6e1e7467e8c2f19b535968d1945899b7101ca6b8cda8eff17c4a4c434b8efa13dc064877f198633d459f8c3f17624f9c18c94130652020463a8745078e104c61f93e7176249543db834b1e651dfe06491a30efd0d2e44884070b9e439c6bf834b27d5058e36490c282bf0ed4209832924cd00160b1800502bd0d361978397069913de27b80c91aca3d9459f8c3f1f823b846714fc1884233f2770ccc3062e100c7704f6589ee3d943b78c209ecb03246b2842119fa13dc18c876f01022c5c62a8caf080e3b86056947719f535fe0df84090f3a347c87380a7068641526b2c4f70f0130be2ed92ce817708fc05d82d48f5700fc06044f7865a03221a2c441220d0cb619484410826117a064c0c9185e522a15cc429085e327a064cc2f24ca3d9415c8c2f1aca032405594a5065a4b7480e93bb072e5214935432d8156530a064cd65065a0ae4617834501921eac1e594a501560204a6584f728860e5c7f344f798ea0e5c770904f0a5e140c34690528193111c3d58cc3294a07246bf85ff019213dc06594b1196935fea5283cb19763f04385873b27fa14bc96f905919491eaea5284470f55359619682b9185e35fc055840b061e530496e901d27760e5c6b2880f0f3a074c08f942924d60f2ca2553bb8102524c5b6526b8156102c1cb8d65101a203c862879d291e074c0908a46a03b50645bd4d7f868a0cb415c8c2f088e0c3c055840b01021eac43683cb203a327c63a8cc308520e5c6b28ff9101e14bc3ce8d7f215940761e5808128863f04385948327fa0a142978ff9203a0d2481a47ab8156102c040926b193e31d46618ab9072e10a40908d650f56074a935c76f0102510c63f8a93086a17d4363812103a61ea43d7889d0f361d94083871d01964a5c65d44f78bbe1d2438585370eb213dc2ad4ee78bbe3b9a7e0c76f18fe32ec65a84350e3a17c43638d5b27ca1d9215cc2b91ecb031405594ce857330bc19682b9010235dc05583b5010252947f38ecf28fe3d941a583471fe649ac7e04e4d852e53a414e42b9815630bc040830f27760ae462a947916d90ae69f993bb068a30bc15c832c9c5b50646a7810707aa16343cb8799106a1f5429186dd057d33c606c8b88889b036472642b9861e02ac20583b51c5a539c22687b70f3a1f546ad81d3023e0d1ca2582b9174a0f54a0c444d9986288450e8bb1089a506c0a8817503de17cc67854e799860e7455c4e2d876a0c3c0408ed11c5a51fc7b3812728962e94a3c8cb4a91b1c2c39d547fa95e0ed42ef8047017e007c010814d0e16520c3ac868b0e761aac8924e2d810238b29f9cc2f0102510c61793bb068a0cb412d85df061e0ed49f980ab081651fc3b78b8913a6273c21d85f9283605440f787b70f3a356c0e98cb506960d1c3859483050a3f42a3fc3b50156102c76894af0ede2e244e7843b0bf2506c0a881ef0f6e1e746ad81d3196a) (ReplayFast.packedGroup 6 0x2043b38ab704262cf268ac17300ca06e20bfc5ff02fd30d620f931297eb10ec95883d981ae0f623f3c0ad28ea33ea3eece370fcd1df621a877e8ea7035c6ab43d99d1635fa1a6c43925610bd68a393028573029c88b41138e56061a064c41725d50206089844b019202046ea8c751442287415c839529ce0e5c64f877d26fa4d143848705069a1ab417a434d88464df43848321143a28842258081069a0cac9328da1242d0d365ff8423185e33ac9a2869b26fa1c241908a1d1442071c12d844305e21af467186910552480c057830d0672032c71e8bb1085a345215cc1131baa0c840408c7507fe287451080c90ea6108c9be93450e021c2438283d917ea30fc3ee82a50d5a18bc342825f22320ae464f8455069a2044118879b05a20a64053910c8fbb108c9a2937d0e020c840408c7507fe287451087dd0e0a1c243a48e5124ca36825fac3d9268a4df438287090e020c840408c7507fe2874510844b28fa115440787d50fd630d4356862f22322fd464f51198d0a0ed4892873e986b4d1434d937d0e121c0421185e3143a288463a8bff2696029c05781e719c6047c6d0834f24ca0cbc64f43d9a6fa1c04190808118ea0ffc1ec87dd857230d464f43d981020c841ec832317fe4d1434d8c7507fe2874510919d07aa463c96e883319c61f7488c519d81020c841ec8c7507fe1154407882b231f0c8c5ff8423185e33ac9a2869b143a288496e8ce30b8a491a1ecc44b07b12fd61978bf4a2cf02e40f050ff86722002728c44304b60ed49328e4d07ea48741824e3da7264ea26eac76f0225368e165832a986b0cbc22a880f0fd62fd643f834e97df012c8d84bc9a9665142445c67711152efe0928b8e94b70a8c1898e0a939b10cc21d8c9e92870a8c20287828fcf10548ce4371865e0e64a11416b8d9a4c0a08bc4090ea9044e0648753022e0dc45c489cf13a6330c9a2937d0c9602043828113079605ac3f386ad064618bc342825f052e141488b47e799862e2421d8113268a4df4325870502d61f9c5ee94a5128632bc05794c092870f2c4e789d3268a020488b92f527261414094893e8fdf4e4414d47e78796108c6178cb526fa2e244e789d3268a192c12d844305e21f9c35682a5064644946a4937500da463488b47e7995e1a6c5ee94a50d7a463c34882a921fd0bc61e592ce82d70f2c21d89cf13a6308418c80d710424ac417882a30f76093c5ee879b0d5a1f9c317868502d5044e2118c2f010231549be8a93222e4bd43f480a70032044408987ef100253148ea8f910e6a3e6437694c090030ed46cf47efa22e2e2461091b30632035c78a83d99c6e0caa1b8c0c923460dc215fd3ed057d0dc69a2869b26fa108c040933b078e30bc5f793791002445c23080a7061e0f645ff8c75187e2ec420282a326960dc43e943d9a22e029c9bc8bc907b21fbca0c8b60927f108c05a8a5a8fdf2f243a392f502524e4c88b8423185e4d1434d937d0c961b2449f86bd139a4f4c3488f2501ae1fba49fc081268a14149be87050c96108c35580b5127e208417882a3049e25944b093a100521a14044829a927f24fc4a18a5b9b4200a4131c6850112098c14d4801a6f21c04040880117fe31d461f8bb1193e2ae4675831f080a0a8c1978399024a0dc495048018e022f241ec880118262efc61a8a6b1c7a101409283990f6e1fac1a7480197920f643a39379078e1c0452d8b4f174a291c5bd8405054604941cc834f1b46200252dc82125620f3c15187b717ea296c5e887eb024a36761cc834e9817003c00f814a87b30f641978b7b1042304a5f7c42325c52f260408bc916da48bc60547ef969e1fbc5d249cd97de48bc5ce47ef880a0a8c2e280af26a11e9e36a867c822f03243a98081022e1e9c3afd3450d5a02744e789d326fa192c21185e30e92071c8d2862f0d0a1d7c3f78447054a0fec1aa90b08ebf0f2c88b92f527261414094875e8fdf330c61086c90632274c9a2937d0c961ab44e785e3234a18bc2118c2f18aa31fc1978a931aee415465d87271c6e1fbc24e86730a5e417a3f7d1a70fd34bd49c9814a8f4f03243a9809d022e4d149be864b0bc61ab44e789d3234a0ed417ad12524d618ba0b5c29d05920a6a08bc0c90ea602744e789d319864d149be864b27361e9c22386c7022e4bd49c9812927524e5c0fa94a902d600a208bc0c9013a273c3a481c7268a4df43258423185e1b1c2fa844705ba020462a8c7f065e10d465a8bdd080a52943a389d313a2273434d8701152635dc0929055069e4e5c65d87e90fde36842ff88350fb2097c3428727022e0fec15082f50ffe0afc2cd81c3038a375405491670a39045e37b8117241d0bd615082f50ffe394433e849d0a5d1e9e0408c5518fe0cbc661843517ba1014a5287470d36308419582a3222e36743d3539b813a330c4e7934526fa192c36389d325ba4e5e35e852d0d22406a96ec3b5259f108c6d093f124d71a1439f5265876a1a14130829d052e010c126409da68a4df42118749038e11048dc911725ea117c1d68355064e0ca404e4753819249943a987808f4f029c94c4753878e4c1c064841526761e9ca37875319ea30f4917c2a310411d4e0648415267651bc18f80810e8a5124a68840d05464f9c935922f0ece4d5c54d8ce3288e1d4c057832f26a149ae0648415267651249f3946f0546))))) (q (q (q (ReplayFast.packedGroup 6 0x171c178837305464d8461f42f187920bc21b9ccf515361bbc67442f1903633ac38087030b3231d2177c10501022ae41038bb1172a0ac60828081167e08041098bb11572110498b810501022cfc1098ab919ea2ffc9d8831f05620bb61e494de85632ffc35185cf081e30fc9a582a30fb633a43d8870103b6047c1e481bb08c20a443a0416b8bea036c0b541058ede04120b6c2ff088e38f41aa81f507f60a9c91d410582da0bbc0829345222e0b140e384210e924df497a82ed06aa0fec3078c7f0166273c4e99393056204a401486ad0c96178c8d2862f06e6111c3638cf119fa05cc17843738c1e0bbc0b68105268a4df488b82c5038e10843a492f505da0d541fd82b106161d7c22442f189421c9c2c142ed82da041417791170166183c4e789d327264bd4158812900524d14356937d0c96178c134c171076e4694892862f04d20e3a158c60f0102467c0b682ef020a4d1488b82c508424df4158870d0ebd0ac60e38749088a0fec19c833302ef30bc3f441058c1e0bbc0b68fc1195e10843a380810d2e2adc58b81bf015a17340bb8c7f086a0414223886d0bea1b1c26b8cbb0efe2284415880309de14d434d8f1919690416307808105de05b434b8ab7162e308418c86c908423f0465780ad0b9a05dc63f8435139e274c6178cb5020a0aa462a871507861c34697875d0d361ab42d0859f05621dfc65d816f0a7615fca1285808563229444094e28553101c3ac4105886a1ea43d7889d0f361dfc65d816f2706032c082807b079606e20bbd3851f92032c2cf85e5109e1a6c363933d23824c0a0b6c60f05de2f740b6842312ca020488b80a7294a4bd408f817718fe0bb4094937d056230841aa9391268a192c9c989cf13a60f2c49f91b10d7a187415486911aca1b1c678859685db0204177860f294a2f740b6937d0846259497a811f222e029c0bb8c7f05620d549a2864b0bc6071c3a4919f152629ac22392030d8e1af4617870d09f21fa462a90f51aee0cbc2ff905519750ac621a870105da1c3462a417785de05b488b80a70c1e2f742118965272605dc1858c55080a0ac44e789d308864d149be864b05e2096c8d886bd05521a4418642ffa5ea04a471e938485632f74a528c21065651f4151934b12c21f4c5c487df01ae317a0bbc2ef010205b430789cf13a6467c222911726fa178c21181c70e9230bc38687e9003e00640bb83391b6651540fa83fb27e20bfc1c9416d8c1e2f74a5282ef01021a5c55b8b17299a06fc2058373088e21b42fa86c7197605b463f84350efe2284452879d0fd622043f7841d18aa20241978759196a0f2c15893dd29051d662e492c48563102c34d86a5056232bc2ef87590e021c2c1a8812719691fbe3078081156e1a5c1b9844710da32ec17794cd0d8e05b463f84350efe2284415879d17ba2c5c2058965185e32d42e481db20a6049c2ef92d318a905b60b683e11ee905b67e4859f139e274c3ae87ef02da0ecca04825b26ea1cbc72647efa70a05b417b83b3167a0e3c9d4872f011e1fbc0d943738c1e2f7458b840b037e53340408ab70d2e52941778c21065651f4151896118fe0dcc4b283df10da32ec20e918f18a90dce15186c906e64d2c2f887d319761f7c9c180cb18bd259634d86a508c632ba4b0cc210d9251f40b69385271a3f240658cbb0bca317c36a87e51f56295441e85690a49183e307930905de183c9b4860f0792020417784170c1e3e8c523830b268a1a6c88b80a7013a4de4230830f14f24bd4094811f27264df49af870112f2258417682a31336265c49f8e0b18cd258636492f502524e4c185937d26be4d14325911712ca25845a7893f01ae46c435e86910b2d25e61778a4726fa183c1859345222e027497a812927264d7c325897d12f224fc8d886bd0d221b1c95685978a5a3d32176c405065e1d1c36482a326962e743e987d70b2e22743ef87ed0eca0bb41b6834e94f32f446098c4716f61b241518405184d291e04082ef0c1e291c9b48acf082e29e45428fa3161610d43a38af30d920c641518b9d16020eec99983e914f22a14595870d0eba0d7c9fe85df048a14c48db80c50d7a1a447784b9d85460cbc20287a101e24a62567c1bf03822b3a595ca7908c634bc8db80c5160234cc5d74a858d362cac352846304022e7253ccae504022d3a523c2ef1a4e183e04082ef078e105c3a3846108ba0c3c2138441087a10fc886860f150a4df49a28e3725ea445c380869b2356047c0538a470e1a29e2523c2a3065e101494c934b03821f5c52387ed1b392ff62ed855a975f1014197929885df0bbc3c04b6d8c961c625b0c5e10266459a59ec1671b4d2ade55b8219041a2b3a55bcb1704022e22535cc21043e29aa177c08105de2cf43b3832d07922ada59ed30705dd1c7e389930085df37541e48c731baa0204230830f0ece2ff45d78201087617e459e841508ba10fc61e86c90546035c17787e50fc61ef445281f30eca054438d871e96172c2c1008b7a96032db41008b0095e72d841008af298e737541e491191baa11049998dd108ba11841fe84150ece2ff46398b3d193a33bc0df918f064e30f28c7c2a3086144666ea83af02da3e8c23083e11a6a09dc0dc4dd5810237543b38ab694f32db41038a78956f2adc1038baea21b2d841038a6a950b2dec1038a849ca30ee497b4dd5972a) (ReplayFast.packedGroup 6 0x11bc3c8868d0b5a16c4237858707e60fbc1c489ad13c627b438e8e231bde0dac6ca47919a1a390c2588e2e889f1d343a585ad0cd61cb49ce862e83a309c4141828703a212b48e98791089e4afc1f983ef07121d2c2d685b10afe1cb43388964889f474c0e882831b92113a3c8c1d1095a1e449118dc988de474c143828305161d343a582290e7a194c317867312cb38043718e5c8f230a0c0e8844f23a51166393857c889f113c70086e91c9d113e72184af1c5d07461458e0703a2116472241d19c0e0a2c6eb86d7050e38641388de5050638142278d8f22ea018c333863f23fa427c2c28dff05ba0d9c0e8856523ee399222cc28b04e20a0c1438e071c0a11bc6eb86d71c3237942278d8f0e9a16d41fc85ad0b4a08a422c8e650cc20b84129879106da222c73447919cca381432786df1cc5116603f920e889f1d3402f927b06d6161432b8251230e39920e8c367050e38546eb86d70b0a45d4143828307ce16b41f785a502c235ac737920f08b23724724844f213e15943c8921f1b0242c44b28095161e4f440e88d3c92cb45d484f856512c9485e6d880631b35483e143846f05161d343a582290ce64d043174e07850637f63768e009baf0a0c138828b10e6483c7028dd70cbe1a048fc86371c0e37d49d78dfca41f0a2c3768e56a3ab1d343a5822908da195431751d38516395a8dbc65d0cbe377a727ce5b275e393a8d9ce451c6612c468851aba51e149c27a51a7856a45a28cfc6511b9d46760a393330299462631b84af23a5460e20a81dea2d7048c8eb9470a2cf086467d490781ba241a88dc41d0baa4b4a88cc5fd088207e2886c1551e520e6496d45798af24b7a3fcc7f923f943d686d885aa1df1b5c8fe50cb80ca025a84fc6672305426e375905ca0a700f4941504d8d8e42327efd2fb0a613f262e992c89f574b8c3964f598bf64c32797c411187a116a78cc019296d3b8e2088c3d08b93a7e2e892d89ca717447294e9383aa39ce41d86029ca7156c2d486088eb7105c3ad4e3d8b7a179c5c78dd5a45a180a0bfc44102fd373e2e890ca9b4f518490281ee9aef0ccc1d493009acb19b42514d6181ba4bb2699c0dd2701075e20381d699fb10ec0f94cf98b9a519a2ccc3bb0b3133d61e593fc99e33b8c7ef46c3838e1b0a639c20918e509a621082688fdf10cc3f74b3d87662cf2675c4152371338e09693e2998717446e64cbb880e394a65ac7e519f11f2603187c892cb01b48b545678876159a4b0c9611e5e3d4c1708f3692c325944b0903e995f102c0ec4c9f884e0fea64ec3df071931fe2f585ed0bce2eb263ac651092131ce2168d5298cf047c0d9444988920fea62fc0750951315600b800d017d2ec6025848c93a7141c4e94baf975e3a9c5d88eac988f0c4c5f04c3f862e0c6c5e14c3d87d20f7c1af4c27803e00440614115822a051a5e8c22917a130862f18760982752048c84bff882246225eec4b520f12ebe5d7907d096242225e8c22d05a52ec62578ea8975f12cc25a9076973b16fc2de8caa9713178c88b809b1b652dee323848e969f17042de8cb6967f2c6c0568cb29657170c2df85bd164d0e4e21b8c1681fb0e4c07e8fec962f106c9fc836106be08a49e74b0b845248aa53cc22914f12c060568abc95e71234009862e959f0c6c18b8950956f184c6b04a9b8b82170c2df8b2c9527003c00680e2950b17042e185bd166929e6115829494d7421c84884b31d5529567e182b71ffd291e326848893a7193493e49cd8f6a07ba4cdc0af01562b2207eced501fa3a4a4bec16f0afd25e620d81c7220a4e541fd496585c60b7c826496185d2419249fc601233d22868288ea103463dda440c5e70ad5202615193508fff535c90291848feb0064006814c85cb10dc0e082e48fdf17cc0ae81f28fb7176c9eb46ff81621a9437f8dfa8faf02c43528dce8fa74df499c934485cb43143f987ff03d60b941bc47c58d963cea3bfc41525d11d7e79087598dc23c92177caab05de18ba38ac065289e025a37dc3b504b648f46a446ef80da061a34bd09f0dc2426a307cddd049a193c284459785e250fa2cacf570dce3d6227cc23f2865128605b813303bd0e4e88d8e7301fe3a7a1b9c00f28610d3e007800d01c90bc600f801901c50bbe3e2802301c50ac601080e484d31acc384875a82db1bec19e410588661fd2040c081020a288450e82b105de108c2f1937d268a4e4c97a91170e02192c34d811f014e05b47e086ad0166338c1788ab90616078c0948c7519d600a42e2834f19860ffc99e8453105a09a43f690ef193d0d3e17782b1010204140b682f1265e2ae2178c21f040e330c3ee8bb082db0ac404082ef25ea4e4c9be8423038e1d240828a1d14420bc455c812906e6330c1068bb102da2ffc1858c75080a445c05393450d3630fc9a587d70fda330c5ff830b18ea101497a812926fa4e4408f8701222e4e4c50e8a2108a60f2c49f834f23620cbc9c28c9e86e704145ff82b105de020418f82f115720c2c63a8405222e029c97a811f268a1a6c9be870108463e8c04e8c9f17620cbc0e089cd25c230fc151934b01ae4a643e987d70b2a43143ef87ed03e60bac1b5834e85e3087c1038cc3013a2ec2177c2b1020a020459f8201042608645d88ab91a4e330a158c78105624c2417742b18562041467a8bff063e1a8c177881b19d6)) (q (ReplayFast.packedGroup 6 0x395a015c685045219240028285005e00ac0e8874d0e96475431780330f2200b46fc4033806612c43a4868d13ce1d9c4f640339bea0f9c1f7868d08b61e446e9402f800600ac0e882291a220a14324868523aa00143a6874b0c5e1e44681802d87ce0fbc346845b1ba500163a6874b08de4aaa001c3f3005a074433f829d0056000c0a88743000a119c32e805b096600bc01986372312221443a887310f2069440c86d722ea481c8bb849b0b8a14d426b85ef0076215c3c3856f2416366a01dc1c3038a33dc113800a805f12cc32e8ddb007638ec01784b300b6197443988790dae45d41c88255244e126c16e83670aca47dc71c851b1aaa01b48da8d291b5a0694713403ba41645ec01d4005805a0014717403b8cbe00be8fc83011c69001601580030c6e12d40178005103221d4340929d236e01fc6f74005896a18dc002839110f24a746f140058056001425a805100aa37b401d8d7480ab01642c3839e80a318dc25a92070a82000c015802f045201340888de300b20e7c0c881a5029609146d8874d0b6a0fe42d685a508de222c730402f896a18dc32d868110e61b5c9058de2800b12d431b80330e9a1d2c3a48653005e196c340887510e621e440c86d70722481c8bb920b0a82138438c8243047a0d6c3608d751bce068c00280871a4201548d88d4c805f194c25a86370e9a16d43a583f90b5a16943a482291c8611bc317888b0cae1a0443a887910320e44903802f0a820d6c38c402f9bde360402c81a3073d00b601581d10cfe0a7403083f300a2000c01781111bc6090401686330c6a0c04736402d805a12cc44281910f9203bc0368d5c80a300bc2ac8050848300ac0e8867f053a0fcc1638241034a36e2163d1d50e9218cc31a8d3b1cda0b1c2838ab6848300ac0e8867f053a01841f98de30966016c24991d50cae000c438929d10e61b5c12a82dd01b6090433884a505920b1c69b86db1a71129694e88772006377419f84a4848319f469e8d6b00da144a017cde30b0e475432b8241005e35ea120c4b3110a1e3c31986cb05ba1b541808e6a80a312cc02d849323aa195c32a80510cfe07443a5874909224a3c38c84d3067e08f41ad84ff0482378c2bd8587834635ea2bdc0870f1e1e4c16e9003094b48cc1954241805a00bc68e406183a219fc14e830108ea161c36d8e5a805707440158e0f23aa0184708866d0ce60a741208e1880c300ac70791d500c21a1470c40618056383c8ea81d11a0a376402c867f09660a7432b83011c361b6c70f91f910e61b5c8f7402b83a200ac14e8e1906021b9c70d402b83a234140158e11096237641fb83ef04520a143248df100c21a1c33483051c3e0b84227c6c7185901866f88dd90e9a0fdc3a583ef0c5e51ac1828e1f05c21b1c4c1402b8e9a1d2c114846f0056386432492aa80573764114800303a2341402c802b1c4611bc33f829d00c219cc120ce1f0db60c0470d40618c6e19940e88d0508ca0164113874d0e9608a4317864f0ca6386c710924d0de221d4439886f0dae1a3c12a91871c3d00ae237874d0b6a1d2c1fc85ad0b4a488c2bd8677111612b439686310d160d9c12b8e188007000c70a4005805a18cc9d54003889e0a140e8874d0e9608a4001871b07e600ac6f28d8f00b20db4332920b033a1f343e787a3072201847198033010e12b48d9846f10d60cfc25285b10482001431745b1a6be0934733861325361c82252c00d009a35f425291e880c30a146f2920b0f9e0e443e687a3033a0db438d91d5000a377419f886a800b0a1416383231a62389c25680ef1abe1e9c074807103d245442b280048057113c001802b0602018436d8de680c30c041f9805924161f3c1c886db1b220674435833f00c20e7c71a4061860237741638d3701f636fa015c003089e0fcc32d83010056379c6c38deb0c662594340887322ea01842d84965896616c62d88dde80570c0432d805902c21b5c439802b1b2636448fc84b30b62362a180c74d0e920c02015c05902c21b5c43987cf0722196c0ce886b067e259443880871c4e47e4318802b049a0b241638d3692cb067402c81610f9e0e441cf84b30b0d16c63a693c88b0f390c7178e5d0ce647521f9c1d11a190c06164949e8007113c14281d1000634346f183010cee39821cfc4b525210c06237874d0e9608a48ea862f0c620e7c72b8059060236321cfce57096a38ba001c44f050a0fcc1f7838903a20e7c8ea87911d0e16c40018d1119fe49c468340038b62000c2c345b18e96363c6ca8d8b1b1246dc3968565093647d48c4400386d60674001885b24223912001c74b0f9a1f3c3d183910006021c2b280330e5a38ea2c3cde51b0e377c6ed819d0c6e4a921cfcde30cae0744743844f050a0e7c3388e691a32365472484b3242206743e786d7072221cc7138087249234f40178e71058e4e446c0439f83a23a1c227828507e60fbc1c4839f06d616c21cfc657244e1b5c43987cd2006184c14281d10e9a1d244f185b10b0e0b7419186bb073e26b46888d170db6344a1cfc65703a20e7c68891f91a250e7e3098657033a1e3c4b2839e93c739143708e46935b07440ce84b3073e46cc19f8ddc92cb0cfc015824c8b63363c3708d928b0f1d242c386cb1cb9161e60a8767182d113e0e8829d0d0a08a41f983ef0712074414e8649089e1d343a591d50c5e) (q (ReplayFast.packedGroup 6 0x244410c80ad1db61b9c76c45018c4e11b423786210d9e17543a484d100f6031c00e80230c1217942fe80e508a61dbc363892b08e703647a9445393be114c4a783212621114e4ef847108e634b410685b90bfa253a180c76f13d9031e1e386190c56031c2fe84410c1211742ea85d10822144a063c0c7003a005401185010baa175c06080e5060225244fc8911015a03641008eb68603161406385010bae18341808015004603043b3891708a627fa2c2c5010bae1d9c48b8201129d144e38c87408a0318241e385fb0c4218ac28084170a2514060118609003a0f1c06380e528d617ec31386190d72114428086210c561d0439f87011f5610543b389ff129e245c100942e8a03188431585010826144e7d5873e88a3289c4a486c701b21652063c60d0ba6149c30484510bfa031a280c6a10d46256a228c02f1bd224c41ba845088a702b43508eda88a30364790946b0eb106c60d8905a874717ec2bf43a188824a5a180c6270c321404289425581b63cea11bc3bb17fd06f606c891c818f00749e3406389c211fa02ec5fd185100be23680c720f211b402e80c7005e16c4149906f051640d4148905d046e424c228827f208e00f432186270c32009c00a8063055a0c5435d863f06021f2c3e6915b200606f4941823b1f02425c19f872f029642640c8836d0741018e3338063021a1f0436b831904a908de02e80c7005e11b42d882912135031e02e802f08da031c319828b04fe0a4c229823720d6410483990310c6a018c3e086d70b0a18ea11bc4530dd6114c228805d0746018c11b802f0c66031c256801d002a1cbc855816106da1f3480183a10322025a1d1c453005e18cc13f80c7074508de229802f0c6609fc063823707471bac825423788a600bc31980c7046e1f2c1d1423785260a2c236915b0cb6193c3298641056a18d411b834920d5196e37590388ca741fc82990728747017422980630b0a00bc3198293074618eea3590748747017422980630b0a00bc319828b018e12b400e801508da114442d8097074651ac81d43a3832218ec1d187fb22b6193c3209283046e00f415a907e8c9f420c31a90a88c770d1c1a48f89035e3eea229c02f0c660a4c13f828b0522031c02e9051205e40fc83180630c761f0436b816120d23fbc23084530e5e419c3a8834913b234bc4c5463b88da00bc319829120ae0a2c817803d018e418c31d829320a212b430c801d002a18ac08681bd04724a0c11d82ad1eee3b94833833f012e52bc9a281370e3118d615a810c8c6718cc31a946b214518d631980c70dba4282319c05d095e11b4319946b210118ce063846d00ba12bc36d907e818f12b406385031fbd18c62cf90b0818f18cc2da85010d36031c01784ad003a11c423980230c6a16e4318946b21463be4148906501e63d4c07285fd0a5d18c623885b50a0211cc34d80c7005e18cc31a86310b7119262b48ec68c6312b4318852e8c6b189c30c874907ce0fdc0018e570d760a44168463180ba00bc00e80230bfa039431a8649052218c2324cee51fde03c479b4635804600742fe80e50c6a3b5c07c8eba8c6b008c00e85fd01ca017428d80ff1e3d18ce02e84af08da51ac37090808c63146c7a745b5895a3f7a063c02f08de11b49de8291018d0176017846f00ba411413b905b04fe1bb4844405d88de421c237802f00ba4224148905b0dca51ac846405d88de007401186ed20b6017492586e12119017600a84ad003a00bc23786ed20b6025c146906d08da41dc2da90330c8600f430c862b0046017431887cb22b609d411d9283037a0ab419f908f1efa52bc06181370a064d1438c4631832211bc2da9033005e48447d881af20163df4174c453007101762378f4700ba197c2da90330c4e188431887cb04aa0b7417486d1211918c62378eeb08da41dc321803d0c4e186401380151032456c13a823b047206f4156833f21163df435d86bd222e13840a6854108fd16d6237802f0516422414186ed20b516c683c84af212113de27b87cc806300c494145878eda237a2bdc7570d750c0638583008adf129450d8767144112963b68773144d126e2819116860311b42398bfc805f00bc256852f06010fe63bc876d13bd0e4605689fe858f140c16580c2805f11b42378791058e0c041fc8391005e12b424d84a525f5144e2ea86b8894b11bc28180fb1dd5126e313862108de422c36786dd211900be2368015004612c401785d30bae030407d8ee8805f12c423686270c4211c423985b90bf61b3c8408495005d0fe6237846d07e7401480584b11d290e462378ea9060212b424a86270c4214ac2e992c9142a1b3c3638eb086033aac237846d20f212c484342c788de11b49e18d0a8503436c941427382463db212cc33308324cb2122c44703f1090e05692c6848311bc236868d012a13420e8c11f28c107163d98d4083873ac4754851b1cf106c683485691f51040630993b2810f06c4a20406180c2021c74a80f71e3d021e08080f91cf1018679b8ea101ea3fba02dc4151b5d015631e91a680a31754599403b897a47c2019c2210c0500be3638a14805b089c37883770c221f4412c400383a200b400182731a2209b4681874d0dc6202c68b402d800609b470081011b7100aea35917e800700ac00182811bf900ae001828903a20a046888e05020236f2001c02b0006) (ReplayFast.packedGroup 6 0x186c1588d471a8a350c7938f230f061aec213875722090ac600d82b0941b006c11480211419279e1148a148153029c11492f9222e279c054899d142b0d247e540a9814e4dcc97c8395045608bc69a8191015202bc00d822900420d9c8b689ff13f2283674780ef01ca3c424ffc98f0e0627ba4fcc22b045e178491881e5035e27b61ef838893cf029c97c861b0c5a445c9b987190c5208a47e882b70d7640b24f2c43d13c7105488249df814e4edc89488ca86f70cbc1bd49d98cda4892184c0af015a2ba2015c30900560c0a060c017001a03023acc4410bfa515c88c8de903921d2420b8be5225611740508758939b4b0c38c46b78d6e472a4e1c7450b8e200a4dec44721d918ee31d8cfa935b17bc24a8524934b04448584015888e00524c5c43f064e42fa280c1c10a0125f620a85d7256a25f485849838a7a05e42c0497da23225246f44979815652449c3439f971e0e7c6a949738abe4efc2ad4965814e42ba000c87510e6456c36b91690002489a00ac5fd21da00540fc495b841210b44acd2db03dd1c5638a8f0a929f358485c47218b92049c390439f908a1ee2048c091011600a202cc63700b24a7c1cf49498136011c00a42678c3a0eac199861f0c26099a498c5d50bfa108c85892b5272643b40fc809b002924ae21091a504d2213c3568618829f19c44278691029d24760389150922f437c2a8871891cb52ec76d48b38a6a179c2b64885a16e4b0a438c5ed139a180a3b0c04b13a612443288760802b0054867405b802a016a0bfc01502fd21be00a8af28ff7005458b4753802a25e20bec01502f91c4600a923a8cf300546d042ff802a0bfa327c0150e2118be00a93a88c57005492f43f5802a0fd2124c0150491189e00a8d5884cf00541334621802a449209dc0150275050600a8140829f00540a74619802a18ba014c0150051161e20886788ae7453c30e84de8adf0eac8b8451ba1c62a2c1098b0e8a1b0114245450989fa444a273c6a313c9129606c8b4288df000c1fb83e705a215cc47240638a82018a227c6cb0d8e30ea1fcc6cb089d0e460208067035e025a16bc12303a9090600a82d705a6026c8a541bd837a3e4474881951ecd06f67ae8e8103263a22071c01123d5009e8498eed09ce41e2011c56920150076422882c802b193c1fc80e3002a020400e80230ff6189c31086190c560904177852d037a3c72011c023003a009c00a8081094a161c3ee934f1f821d4c459879d10ca17a401940e3804e3f042b74023803a005404082210b0d00762848241002a0204071801d002a0204437801501022214011876d129d008e18c80150102009c21b80d703e21eec3cd8107094a245c3b68fc107210076284801d002a02043b6850c803b51ac0138023003a039400a846f217614b478e901b0a36402224dc43d09351e461d2917084834b34013c0150102009c48b824110e2170c3b68790922f1db448b48718ade34bc438942a8d9f102ca38449b874a49fa013c6270c3215bc2f186cf0ade178c9b28027093615ba3bdc43b1aa51d6670183fa8a5f402c28d8f1e8a170f847d145099a4e15ba238cedd1f9e0adc815446d9da63f1c15b900e8483090401380150a5d00be0e0874708761dea013c02f123a009c3ac850a804f00bc313861908e211b42cf85090d76142c20b80152676009a34bc21728e100be34b801501021db401746978d1a189c30c86bd28d61a5c34686e728d61b7484e491d8e9215be00a856e91cb0fdc47241bd81b606f2488c44503f123f60a581e691bf431c6394791922e237c4d285e90f2121c6313861910e21af247ac6b928d1239600182d2918b4a748bd8252916702043b689ff122e283446f888b824633e23ebc40b0fad22162f585ed129d21e687c81f090ef1a947f4402f805e27b2286c20f129d142e313861908e211b4a57850b0a1a21c62ef86ba90df086c10788e48347068c7af486b8b861e42405c83b0c6505de21181768ff7083c11088b28fa305743fe47c9a4c6180a3dac421109d1e4610b87908f4f170c10d887c8f27049488647918c0620ec65d478f8f6a180a3acc1c70bc243c20d5c12103551d4e2e185bf11f9009e040802701c71db44c14027804e02749a291170a06188431386d1003a008c07191ba8e9b10dc3a94027a68a189c30c86bd1c6e4bfc0134679a7ee116a013d3450c4e186435e8e370846009c230867902ed1d0e1da82968e43535c98d85488d9f1af49b246538822194a347c42303cd1976208865c8d0f1c341b0c41d06c119a622093328ccf17fc4be465d86660e941b0465b887a0e22329c44114c9193e00a80808c774c0c41a87a88c6b085c0918e928c67086c30140c78b5e182200ac0c70d1a00522d8c5b11cee03d475f45b181f603c473e45958d8e159e06c8f24818f183406385d5005e14ac7e08959063e16142b389ec8b0b37341ba4567803a008c3b789bd082e4cec07389731bd2241c498450189ae159a229c0f101ea39d2228ce7b01f63af2180c6eb1d9d031e00a802f018e1a344f640c7802a00bc3b3868d13cd005601780c7002a0c044de4015818e11bc23684d1099a149c28086270c321ae403d8621003a008c00a85d70c121b3c2d685e50bfa0394229876708a1005631386190d72005401180c10b0a270c4ec88f50d4202b476d8213012a23122c2c77513f2)))) (q (q (ReplayFast.packedGroup 6 0x4114822b052a0a6c11783670d1a077419584431b3e0e2c9118ffb1fba402c11491fd0f96456c7e580311d290776009802125c610540ee4009876a08ac1148009087a110c12983b50472002421e8443045609d41c7872f04ad09d613a80130036025c0c8836700020ed4004844508860f7c311822f045206bc0ba835d095208441578ed11d823b4c76583470ff10abe0098021017e49b40614211955608ac1148fd51f7e3c4c1088f6284eb002421e8443076a1a3412bc32b2771094e195829484230d1c12540098472000400980210012077605f8ed6801308ac1da822f07120e2c000861b002608b400d862d00420d9c0e3872f27722c2c18782530ea60fec21187190bba07740f080c3001200d41084009845608a480f80091fb9084603d822b045e0e240a880130036025c69a901509fe042c2ae87970b5243143048211124e52b44ed421184a2252c1088a1c8013197c2a084ad0902095c00482da84af3fd47e2915f1ed107760ee8ed684a708ac009801b045200842d283e71b32366c6de90b1255218e432f81af09c2025c2568257223a485c25e8dac84730ed40008013045a006c117822900423b7c6e290011b8e3f4405f80350ff6094c7f9823907f607747b9834712a60c6c4c3423984563f942228443155608e47934253802600840008edf017e371c01a8dc504a6108c158910484a7008400983b50036000476f80bf0ff6371c01a9001065608a47e88dc71b8a18a430d822d045e110c1fd86bb03ba40b47b9834712a61a8c4ce424b923e035c4b64239959e0b7c4b740a992a622d409088e6806b071c4f24001806a000405580af0152029c11c81e91556092c1ef825301ae0ed478b425392ea3404474424b806a08e40f48aab000202ac05780a9014e004c00d83b51e2e3fe407780d71d2225d4474824b13f2025a125c0ab015e25d44748527038e029c88b827504a616944f14239806a000405580af0152029c00d80210472039c125928521da167c13a88e9076a036c78b4275814e445c429825384a6276c4e7876913a9094e1288a230eee2872128c7710ed6285a125c8e11266252c88b9129128a1dac493423987be11144708d01126500d622186290c4608ac116801b004200d40728d22806b110c00080a9039200d4314861b04521aec1da8a54806b02ac0538749222e441448984170ede23c2000c3b50001001e1879120800302a400389510002111448c8aab01ae3c5a000c00712a208ac0548fd504523f0c6d28da90c52186c117836707160e2488280350f821b5c8fe8ff724460c647f3832b082e1aec0004035806a45a413a86411ffa1cbc8004007845202a47e1803504563f546d28da90c52188c30d862d045e0d9c16e84431b3e18ac1c580070f96456c11c91691ffe19042bd9000800f47f412982511fee197c00392231ffa130c74840a9849602a4314861b055e255497184170d750d061c4811382260e2a125c0a9072a08ac11783411a6a24641a1838b087a110c4aa895115562b3c06b824a86870e54115834104520d0c236c09528890d0e054822b0e56257c311801b12ae12a41a184951fb10d0e1ca80a9068208ac1178d35123203641ca822f01520d9c11583411a6a006c311872b09520d0c6cf815112ae24644af85f30e364fa40f64343923208a44a88aab01ae3c8c78d8f11275a47f21a0c0a90026006c45a8341012e255c0428e94868302a415b83410003254425686290c4608ac11483670d1a25ac36886c920563f3c7f190290c7a197c000868086830e54193868d27710ade4aa82af8ede25aa054c395045608bc05482af07160e243c1822908f60d040558013045a006c117834307f61d5c236809720420adc74786a7010a139a353c6a311a911b61168343045e08a423d846d07f511ee6cb82b71cb111b625680ab015e029c115801b045200843ab88cb1206106c20a88f9090201fc2368909056e3efc7888fc52282279c353881708f5279e46a899d073a2752484c22b003608a40108fcd1e463f848039141102e37da481c90d0d4640642938773121123e600980250bc2220a465c8f91196106c20a898f073a26fa3c1c0a9072a0abc1a080ab0c52186c00d83430d761d5c6959104868302ac1a086290c3608b4117834307f61d5c35d822920420adc7e54757883a108c20b88eb276e0e7447843438c52186c11487491b321aec15b8dbe868307240e380d911c10abe053822b0026006c114843d088a110c555832b052a4ee467884cb012d092e1958f14815302ac1ca822b045e34d405488e104960abc8e38913245e23a2157c22b045e08a4157835d06be06bc53c829b06821cbc1c54341887a0ac6221832a855f02ac20e8411121a23c43b58912849702a40558395045608bc69a88e1045223ac12582af02a206bc0ba89030be61d5c1c5871b0682244c47081c1045608b43a3843b03de1edc3de88a70eca1b144a188e905620c321a0c34306823d823abc2af02a2101447081c1084e110c0f78913155623a43db874701ae0a8c3c183431df90abe20288e1072a08ac1178229238e2aac474891301ae0a8c7888341005d092e1ca81b9015202ac47589e704560e54202822f1a6a23843148013004a05440ba89030be6283415b82af06820d1c3ab8e9b1d2e39fc125870b02991d5e47080ef03da1edc47081c10c52) (ReplayFast.packedGroup 6 0x92c12b89c48497108c2ea92c90456006c01080e51b664e9471b830725fe092c12bc22b274a0c1c10682570ede260212bc3171fa5092e4e489db137e09444b7421180124c8401287e881db07042fb824a805f02140d64009805e004c0128009028a095c0768211055e233c09081ff04063b0405580ad12ba3f044f742af824e0abc0ff8f6c855f080c09381e90e92006c010820129ae1ea486280e5055e036421093b71d690abe116822f01b2495469f8c9e81db1754385855f01da181a108c0091156095c0128013028a00bc103821111fe09d60928f6c84af175413a8dcd11c103b612b80ec84eb00940098009028a00bc2ea86090bfa22bc4a58121274a1b1c7c342578fb61c2c27e85608407004c01080bf1f820cd2076c6290c3630bc3ed84210d7900262ea8dcd00121d24116822f0c1216bc15a8203076e4db412b80ed088609d41fd8421000103b64ed86290c46006c010896f0db203b436680dd1e81095e15a820d0baa37340048203076e3fea101c5d52592373415783c9040627243b78a10840717549648dcd055e0f24311862d0e5a009400d818f056a44cc1018257204e15a47cb42039f62402c0ae89a7040623b215bd03d20650ad62ea8dcd005e002496482b511c2004c01283df185e24dc0a68127056e0edc7bc42b787960aba004c395005e08ac00980250012238415a83df185e24dc0a68127056e249c1cb89230886040c49d891b129618a4311801b215a24b425486d9092a1b347bf42b78baa10f496482ae856b4d9c158c9270ede252a004c395001209d42ea8749045a08bc96486090b5e0fec2108001055f188c009801b004a18b40c7872d036e52340a64275a6ce095a004c3950026006c01283df185e0534982860d036e06ec0c7838525c61cfc26592fb1f82002412bc20d040223c2004c3df0baa1d74380800884a31714280410382ea158a017c103072a175400992c90c1a268401787db0e16394c3378740805f175430485fd123e07043a3860d0bca26544c98535005e108c9a281e50d36029c281898f0b8a092e26b928a805f092c009801b004a05340db818f26da00ba125c91f0026006c01288b9030e052c3f491dd03fe23aa081c01b004a040c45c81dd123e4c144ca818702ae08443f488eb03fe3e5a108c5d5002600943859321028a22120eec5d51b99040e2ea81031b9a247a081c5d50c46006c012862d03d24b244ca810313420edc1e489850e5a063c4c3871d02ba08347cf4103932a07a400d802503ba040c0c741dd9f5a05744c28103a6da095a017c76f130d001e0178103000e261c47588b9042a07740128013028a006c4d08f670246264c8ee82110315001e081802f11d622e40ee802500260514003822d003608bc12583fb0882061448f815503fe3e42125c8b90b5a35e409189931b52085c9618996805f0774017824b04a209d4478845d00360094220818511c205547c84275849609d2128c24b04a223c413ac76f12250946125802f08ba110410388e0849700bc109802f024200940098103028a07747b3402f805e236a108cc2f266e0942017c02f0ede2302017c8ab080e0cbc0ee8025003608442138441087e061446d88af0bf222dc1158aab040200bc27880d70f7a3cb478388a705ce0ddc3b24211800e44143a4823883bb00940818007003607740c28211088244143a48275049622e40d08db884eb009400981451af5092e1cc8238842308441cc83971181084645c839b130d0776012801302060514003822b045a08bc0ee824b07f6084445c88eb0736261c220891f02aa07fc7ad4211804a004c0a28399072e22ac4608441115e08441008f5a84230e641cb88c1088222bc21f836b04020842125cd7506d635ba0eec10303ba065c45588b9024e0e5c467824b118107760ee8399072e22ac4608127119e092e9a7823991b61d9c46a41dd820622e40d08f96800f004c00d80250392071c0818145000e06140ee82391172247c475815503fe360a11cc0250036072400381851c2608ac1148239068e36141b58dca847335cc1b58d6c83bb00940e480070026071c0818145117a248c476898503fe04846b8400787da0724003410380260094117822906be0d7438981468063149c30640078456006c012822f06810006314861b0456004c00d822f045200841b38001076a0024380803104720e24003835f0ff60d8c20e8411017e06bc7658ecd012e190425686bb1db60adc15a8ecf05220cac76c82dd0cbe2312003c3b504720774018807b0002254c00381c9049609d44b6831302061e643ea895312da0a8c009802110be26743a48253220a02fc20b949a84eb0ed40ee8239045e08ac000803100f6254c0038d350026006c04b831f04ea4ee42658fec84eb0c9c12bc9870ede2682125c22b045a032c06d896d274a0c32003c91f0496001c06c80d31a1e2682125c91f045e25b412582a3086e0c4c08193b50f2d08e60ee803100f6002438083b5000208a421e8445088630f44c389a1123e092c4b689530636034c1a641dd876a002411c81dc84a7071c3a48423220908e638093fc83bb00c41da822b0026006c1178021012e34d407283b5045e08ac00480310026006c04b8d3503ba08b41158443060600c414883b500121c043a041dd84522aac0ee80db01b2246a0eecf1706923c42018c009076a)) (q (ReplayFast.packedGroup 6 0x4ee000813a828300040a042578002189a116c0010c3100a600080288457017c8ff40078b3e07e2000c00704ae0f1c12b800108c108a6151948880430ffc1574013840a1f5a000c00704ae08a40038001142e1db451140018452001c314861b00260ca435d8021000211044a28207040223541bd890c804307241154001800e08a41938013144625fc31486230c3618b436486d100020bbc4a280d7040235a44f1890c8003194c00040138452001c0098415064e288c314862312fe1b4436482e10459004e11480070c52188c30d80130042243419383290d76259c05f80ab0da62392114c22905bd08be3b98080845308a4208877300020202115c1c705b63962114c0070c52188c30d862d045e08a43b387730102198c22e8427087a110421f89b712960d2417781c101ae00041af87010e2628242e383290e8a18a430d822b0d7625ac20686a305461d5479f8f3106d2223a331c3bd0001197e223836a8cb7067474a464f882e19e214bc0e101be00a40be90fe80870a7402182968c83309c3f446318c6207e231ec6250d7918ae2d585a91f1e509c89b45a58b92049c2a4457b8b96135c2ce452f8d4203b2280c4231841062e008800d0315114e1d5845285af172416b44e7862a241a1fac5ed07e9040e1db8102898717fc4c1425384a624c2256c43d0f2112ae2019166890317e467e438587d60e1223dc749282911c64098cb488af10148c744538886193a228c5ef27c10fde206920c84930eac12443f5841e3a721f6c43d0efd0f9e1e1871e86e310cc1b8438587ee0fd21bdd36b00010dae3a4904e85c3001c12b82e1000e110421f834906f60dac4a2437b8ece252c1b5caab01ae3c921a4c97f0ece2602170c2df0c52188c8cd42df800e095a157c42d22b24612101c70d21f5001e10180070691080e16f8080800f0b7c1018253010210fc1bd836b05be001c1018253010210fc55586290c461b4488b80a704560abc00d80d70f763c4c792879b05c2041a1b5c2df000e020410782ae8407538416f8081000e080c157c76d1295080e003837b0c52188c368836b1556006c06b87b71e4a1e74157938704063adc056876d13f63f044b5437b8eda26021b5c21b041e23821b1c31301b61e9a1a4c7790eda276a1a0c40719f50cd6a06940485bf446c000400783921d2400342d98036035c87c42af91d21b24489422d845a08bc6e08dc307f5031e2d380c684eb14d4390424b8bda3ca211cc31108a9067e0a8856c81cb178c34740258d9a0374861401b8bda083c2784009840a535a003c441082e4412000c0010692186c316800901ca1c6400d80071172235446787030b8e0f1c53c830f064e0ca445b88b505461a9c33189df19d1006e009801b078e4ff404b4007801200041a480070c3618b40728719002600940a583c708c21d04148818d831a3a940d08e82831b06340cf8f788387070c0cc819f1ebd070e74181931d19044e1e393fc81cb0d2400086230c5a4b0c99b85fd01ca0f1c88f81130e590396000802506924b0c2fe85a90c1a174400380090c52188c30d80130c5a070c0a2855d10ba21bc27e80130036025c00d802101ca0f1c16f832905b60d020e1c0010026006c04b800706924b0c2fe802101ca4cdc3119133004a061c2d785ad001218a4116822f082a0fec21f86d9078e08e40e180a9834a06647d64007804a00040098349000e10540a282d9001218a430d862d015217f44e692c30c12174c3608275049622e445588cf024e0d8a125c24b132623fc090836281530d2400080a90762044a054c2d9002600841a48007082a02fc0128001028a006c11481850152115c8ee88b9276e3b2c76083471da102a64548348800f0d240008013045a006c012822f25c60abc0a280a90b4a169c1fd8441030a0f1c8ee800681530b640098021055e02fc0128001028a18a430d80090d76188c00d8229259218242fe80e522664e942978f7108e202a2157c3490c1a4b8c16c80010c46004c00d80250042175c95b82af25924aa427f85fd031600c40729133274a025c29783f31f3a321c46342d986920b642eb92c9055e17f400d8623226618a496686d9155614bc81142d98692104c004822d0452183416c832917a2140c16842d98c52186c1168229066a1ae416c43639ede3dcc38189ff0d5225721aec6c71ee109d6004899d0002235413a8a048693002412b42af8bae4b240e380010026009431692c30c16052c441853f21620f9c20f84ab0b71092e1258f6c84af095c3ba82ae868708047924001801200041578775000100d6216820d24a90006004825707960024311861b0c5a4bfc984803505221d0439f87191036330c99b872d00020d0c100890d0ece244a1a1c9450ece252a16dc2db04022514351891885b7243435188e6806b0f2c314861b00124c2435d92ff064e188c009801b004a00840dc81bb05b6373430492c90da203942d6818f006a000405f85b10dba0d06229845085b7004c01285d10bae0532089c22b00360094117843d02260b6a003c00711790b9e06c8106820b1c7408242df8456004c00d82291e664ee216dc22b045e196a15ac71d06f50ac6346873c855f1dbc511425793aa1d9c4ed424b8246049447542118be6055c4ad40098baa006c010800908464d1499082111b9a18340f2850301ca36cc71b92ff0562) (q (ReplayFast.packedGroup 6 0x4b0c48046d98eb2198c3a9846b08ce1b6449c88e30286105440d892125c622c44928159086a0ad43fb856c8db307cc38f86d90bae105440d92f325c6201c4f046d98cc624049a786d88e3f1d6433187530e3d1e462e584868e3f119c23486c70a3a1d9c38f88d1269e235a38fc71f10711d6633186c1120a28049908767141d1d4e36085f10bf224141b4893c8cc71d4c465875903e61e444f089390cc617549b3936d100f10fc40346638eb2198a3c8d34f0cc7198c3b389468cc710ec10086628eb317f43a386c12586373450085d30be2217c4f84753919606fc3a386c111aa280446885f10ea624e488c875902a21e4424347538be210ec3a988c491ab06fc3a386c108d6119c234934f258617942fe88d5127a251c2e78803106e213428e87630ad5235621d820111aa173c45b48d5837e1d1c36081f308ca11ac233846911aa24f449788b10be202144018825096d23563a3846b08d217e440187b729b9232e12188cb138d233e48889a891971b0412189cb0be2119c2348cc3125210ec3b389d70e161b1c28e883f0f121efc45288c50efa1d9446189a90e360edc39d48c78ece275a462c1ff1aa523063a385f1090d00762e284eb003a151a44bc46508d202b42e684ea90bf173442f46d98db2243a42fc46508d611a40df80ad0ead1b46373900e8d8317ec61482430da227742fd8fc90da21b044fe891510be1f04512485f837e119423584690e8a1a8420784e9105220bc99b8805112e282c2fb87c7129a1c0c32989a28da317ec36086d1037e1d9c30485d5121d1b4636385f50e8e119c234862d106e1472243c46b08ce1b4209dc13b0052121c2ae424390be090c3b789fd116b174c6e6485f8ede22d4106894c904f209c42f48bd89464544309800d091922e62468e9e916f198c4a348b5929a10b43314015883e42bc05990b1016e0052457c48b0912003493948aba3c615fc393836490df18b494a485f88ca119c04284b690af49e42a342438ede090a40bc045102701ac04b42438eea289412187fba6fa4d14380869b26421fec505480788d226c44bb80dd21fa4b2450047fb88ca11ac23485c509d200742a247f98ede2452121c76f04862452276d33f216107ce0f985fd09da1f062ea860889db13b43b784ed0eea28920f9c1f3129a1dbc27647918b9e172450346d18c5a21342b646a9929a0da448a466f8bea119c234864f8d8e1472276c4ed0c19162e2ea860a89db07cc293858b0baa19bc5f2869b03ba24d44a687470bea13b40df86d089db1aa42fa846508ce11a442980a70d8e193c27646a983e63734471466f83e6119c23489dd138224a43a385f50d8e147441b866f0b9a0174479466f90561194234862d09d606fc053911711e5162e232846708d2162c4eb89dd0cde27022c5c46b08ce11a42c5893513ee27f41b487450bea1b1c47d851d037e173c951458b88ca119c23486a91bd2162c06585cd015a13ac4148833106a1ecc28f85ef0bea284c5128dd128c6084c46e46a988ca119c2348947129a19be2e586a10d8e17d4274864fa38214722c5c3690b161b1c48a458b88ca119c23483691bd2243c06585cb0d4214848e084e883e71834293858b03e619bc2ea81c108ca193c4ee89fd0bee0f5c5f286a90d3620dc368882b122a13b405388528487119423484ab0b9a090a337c42d0c9f193c331c46708d217dc06c914924a9193e0f9864f041a2772327c58b0baa07cc2fb874f006218244fe85fb0d5220dc41f82070402036441587bf0cdd07ce33185f90876162c2ea874f08ce11a4306852701b2147c41f87bf1a1e07cc964864e8f07119c234851e8cc717e43a3858b0baa0704233846901b2147c41b883f105618b43df85cd0b8a343c103820d0efe4b24331477f9186271c9a188f28eaf4a2427546d188d611a42e680ad2515162e2c586d08e2317cc0e0846b08d2270c388475588d6119c38e85708da31b4423384690bee036428f883f0f7e343c51246d1840e1b423a9c7b90e3f1e1c3404711909a1a0236cc76712291b46368858b806217dc2c5874503821b5e232846b08d2172c402882926491b4e2e9913c8da3235c51286d10c1a149c4fb85cd0b8a243c503881b0ede275a368c7470bee1aea353c8070f121a9a360c5bb0c111aee0e0846b08d2201c3c486a988ce11a4353c0d90a3d1a3e96888568d0311ac23381570ad919e638080508cdf198c507890f11ae1fbc20a8fa31369198e2328be5082e1a6c27680a7256e241445687ef1f4623ba327c9f713e61fbc0ab820d135e23349b689c08b171d9c4fe454f882246022a5c54b0b16153a0fec2df03f90f6605683d909e10d8619983608c5f13cc8e6916e8c5b11a423588028c531aac116414796321d9c58d4047808e3d940a34627864635220bec5fd02fa07e2311c4fd148d18862f585ed17510fde05782a306264fbc1fb461b88462e2230cc41f03c911ee23d86191466049c54c46198242049458e447b95f629d40918c5a868f0d1c80940018002193a14bc001052d114e000894881230004048414f8002053a1bdc00112550056000801484cf00041334369800225f2120c0010481016e000805a82ff00040bf4005800200120bec00102f90d26000871085ff000433c42ef80020bfa170c00108a50b7e000862e8493000412442db800211ea157c0010c41) (ReplayFast.packedGroup 6 0x392c71f84b91c551c7e23290dd1c551c464a38a070e221aee35d89d68e232d842de85e108ca11ac2338469090f490c429811f016a151c1a48841247e20d4065851e87af193c2438a07041e16f40e085e70e220f5c30193fb10c51c462de85e708d611a43e444878382179c2f087450b82121c0ae926f0e8a1ddc38884151f46490c4d8811f03e51c464e3868f13111b669b983e1016a338c1a4802907be50040fa46c1888e0b7c0fa468f8e8a119423584690b8e1c0c347452980b6067c04085e70a521de4316c76d13b914a69a2846510364bd488b8cd5023e141c7128e2903e61aa225bcd27127107ce232846b08d216f442b405b80b6067c469876d11b9016e02d85290eda245202dc5290c5a07cc02d8779096d1aa63b68a0a896f271c4ee9321096d1a9e276893880b705440ab805a800f1104003405b88ce1b0422081f5013a088433c805b00e2402a33cca070ed2282a316c52903e619e435386a90d82027435386d70ed2281c40181430c5a267a36bc77314491b0649c934f0ee6251a354c1f30a521a9c11084650d524bd43bc937d138e156480246a98d521aee3bb877114491aa62f389d70e8a17046da84868d4f2404353877911e51a9e48a934f0ed2243a340c5c10d0119e6233846b0bce15b442a87bf0cf11a069a7890e8cf3082c06c81ec8a5307cc0cf890b140614a450f466f8e8a1e42331c77513a119760a092148a5317c40cf852912821a0421d88550f7e081c6a94529833e14a450c819f269e1dbc4e8462d8be210d438e81590eaa0e64197930a8a53067c32e85290bba214c92180b5028218b442887890cdd18b62f8819f08d6119c2b6856b02a2056438d923f136601bc1d8838e8a53067c2ee846508d227d42e585290ed6274442980a709d620a4715871e8a53067c4fa85cb0be21774232846b08ce11a43b589d110a6029c275882910961c7c2b68db51c9638fc0cc862d0a5119763b589d08c9b108c2f1876101ca013c3ca84910c9a14020f9c1f30c9f067c040462d897a34221b0c3ab06c107ce3b681f289db11040039242896f1da44eb4451a22e1da44a341f383e6067c1108a1e83e724540cf81f3144a090e3b98a1e83e7119423585e3084607cc2f385bd1baa13b20f9ca1f033f12dc228819f0486198c0f9846708d227ac48a86a9082a036487e881d1372055c7d188dc803b11942358469003912de0cf86d888a3067c3608a13033e11442f984b70c5a055c46e462d8486067c22885f3096e05744dc843d02a2198c2e481bf075e3e8c9b683e1144a1a9c1c644b78cc617240df824308ca11ac233856d090e21343a28843144a19e42a2449b97c61822228c19f129a090c331846708d237a43ac9118833f090c331846508d61d1c3a985f1033e06fc2e4871f1082114446088070a8e15140a8871d023e049c3809119124a197449044518ea617c43a38663033e17240df862d0f6e1c7c3d4824303e607a421d88c508a20dd4464918529ae26ac9aa898c88a3067c21d87530be21d1c33185c9037e18b43db88c50e3e210441181cf048611942358467096e2304403854700f605440ae871b023e126c1e481b2833f1d4c2f887470c9e1b5c35d81f311ee090c23488e3033e37a442880cb0f12114236bc6d70ba6193c3a985f10486198c0f9846508d60da4921811f0e2224bc3fb85471162209c423471184861b5c2e99243023e193c3a9866308ca11ac0e0871f1082151a36bc64f0ea617c41218663104a217c36b88fb0bae0da43fb89350e22233236bc64f0ea617c4121866308ca11ac36b81c110de20a4416884b108a067c2eb933f2485067e121846b08ce238c0cf911890df119423493248daf1d4c2f887470dad217e121846508d227dc48792b706d2029c4a384eb03821c7c41448258ea6090c028870117ca1a6c2f8866308ca11ac23384690a8a2104423884b0e3e20bc2b681c109d2054488c89348c9f1d4c2f8846708d2209442088350c9d20963a985f108ce11a441288510f12193a412c6630b8e16ec3a985f10486119423584670ad61c74401841700a21c042a5811f24864b8c4774803921e4d5c4da47538e8e090c33186c1100624143a988250b8a171c4f98a0f1073335430648258d82090c1b486bb1279200e3a3866308ce11a40df85c90bea18b441b864e8fef090c331846508d6119c9218415023e3e8c2a3884110961c7c2b581c10e3a249224dc2430cc622b445f8127093622ea353c7450e36201a121c24313ba1b044e586a711861fdc49492e7135211ac23385f10e3a15ac3c388a30efa21443c484690a3e1b3406589bd12e11fde12186a71186070436089cb13ba17c43a3866303e626ec232846b08ce11a430688391006230438f88250fed20e633182430b8a17242e389c111e633544eb47f782a2057442084b71352151c03d83b718cd1d660a880cb10391c7e23584690e8e17c440246a7848607cc4dd87590d82090c4e589dd0be211ac23386810ada24a40a881590bfa233a331c6a70486198c4ee46a78cc61c7c3fb8915037e1744235846708d24b0c9a78dcd0bca28944a687450b9e1a9a403c46b08ce21ba3fbc66314151c7e331871f1416206c2eb81cf03e6182435488dd13d617943408759904e214238fc6630db31b0450946638cc6090c36c89c711e6090c99088c68db3198c36c85fd06d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c1968ab309d203a436a81092376149c66846a789d20cb42398ab306d21a9a196c473065a1b5e65e86c38ede33ca2c3c23d0b0d0cb6274847315661aec196830f11510cb62398cdf065a2eac3618c3919e64d6c59c80ad29911b0e679834d0f761e240b5432d88e6337c27483691bd22ce406585cd065a4b3443e8bf8865b11cc66f84e906d22ce461c832d0fae2fe235dc213040e2ce41b48baa88e71dd423946b78e9645ca308c76f175900b6217842d175900562eb8014800f001c0164555800e15522b3c0070c21002e003800a88e711cc2b346a9815a08042ce45678ece2ad2239c56708e618b22ccd235030d11ce274868108e61aa4331821301b21662354c2131bd2032c2ccd2cd0b9e1d9c6a78bfa88e71664340847309d10426042810888e7084c35380e90daa113c23986628d4f174c2fe8de92232194c03692c30c16039c36a844f0292149c0078f71012e11ec0428e988b331a042cc86938ece3382347c5c70e06045a340c767167519e621981550246369a33bd0b51a3d166610985cf28c602b4350941e8acf166431684e9256e029c20a8567087e198c22f830f25c6081c3b394931935159e331820701d21b54227856687db0ca41f6466fa1f2343a331c7671759193e2668677247118b63b38cbe8b3b035c08387970f32431441592d709e1166602e84e88a8b173c718452985be52a2285c76d197d13b63b68bfa89d311ac04044b78eda2ad2243c76d19e5120e1078221148911ae3b6877319e511a63b68bac88cf111c4de81f902ca0b7a232d2f508a6445a1ebc5f707ad114695b83db859622a21ebc6cb01ba0bd485c43d18bd6135c85c80dd0d9a4bb21d0c49f09a1087615283230d6d078e19283bd17fd016e2419388800f193c3b680070c9e016c10b821d040a27744a688dd1a4e1b5a02dc64f0eda193c36b83a1000e193c2e18417269e016c3d787ad0f6620bc42283d114160f5c4fe85df28561d744d1870103c50f5e44b800687a3001c32785c3037e11ac23487470bd6167202dc3a1269e193c35483a1000e193c2e1846508d2535c1e889a31a5e50ac34d85df13fa13a4416882b108a2194003864f0b86180c02d85ed0246253469388dc87a31db432743a1874218b4327433b86764f121d0c7790c9d0dbe393873a84871c9c391822c83e70b6c2dc81e78d26213a0f1c00708ca11ac093854c83bf0f0c39d419f82e202d205cc4ff0c9902d605a80b9005105fe04d81b5280200fc014405b88ca11ac2de8546800f193c3b68006803b17fc1d08441222e4bd422981f8800f001c00e805b144a067c121405b8ff6108c0cf846508d64df46178701143e27f45098a0b0b7a1514421886503be27740bf894d0bda016a0bfcdd10d864e4c0bf41df833e1de450f405b841e180a00ec915033e1db44854007800e077c471801d11e6067c485805b122a1da4693890e83bf001c00e88f303be067c48585e700b6070448a87471182201c1e4815102ba1c6c477843d0a160e320efc00703be1fe447941df800e067c48585bd0d02240200ec7f9000f016c0f18007003a077c9a183d683bf067c4fa846b08ce077c41a884b0bde1e0c2b680cb01b2036c0a88941248a25ea0efc5e308ca11a4414884103be079c27541df833e1194235811f026e151c501401d80b6078c003801d25ea179c003846508d6119c08f813707ae27c42a388411086212c432856d02a2180c111820f138224d43ee861b247d007602d81e30bce001c0c8846508d216fc97a811f026e445c05384eb003a20ac43286030446083c25b877e800f001c0ef845103be001c0cf866283cf067c05380af03ce107c4b141df83be001c243819f08ca11a48c180a703e627d4275819f1036280c232846b105a21142a287010e0616644cc41f383be460c40d8007090e1d140f984870e8a0dbc2f3846b08d20f44294893487a3490c2cf846708d213b4220875921990dbe2f39183014e1d14232846b08ce11a42758829105a212c4028845116607042a281510e021c0c2768599124107ce2f380a708ca11ac233846913e213ac414884b100a15b40e081510d4d077e003811f026e04d433781df014e1a3c33c868f0bce1054243874508ca11ac233854703e621041e883db109622044598465090e11ac2a388490f1a3e8c00e89af13220dbc44f468f833e280c00e89f48cdf067c33184518eee1da44ee41df800e067c0ef89f50ed227f20efc19f0102214c2cf84870e8a11ac23485e703be1144294c1c1041e1f22228c4511299077e0cf844103f20544337852d1c95001e0cf846508d6119c4fb8a190bce16fc0ef811f026e281c2a3801d1082210c05380af109621944b4856d0c06107c0a88223041e07944eb8007128d077e0cf8a190b7e179c23284690a52460c4eb82230c06219441584eb015e25a420f81de8a53067c50c85bf0bce1194235846708d2029c27588291056212c432856d0c060544111820f13ae13b44a34487833e17042e589f487af067c1eb8a030b8a27d21ebc5bd0b7e27c20f1c05b0a52193c3b981e303d20f5c40d864f13ae083c21688b683c70f5c40d864f0d760f5c40d864f03c61ddc49441e3826e078c5b086d887af193c33c864f0bce0f5c38885c10bce1784232846b08ce11a49378b610eee1a3c4c4848712411a3e2f3868f0e06397c23284670e3e) (ReplayFast.packedGroup 6 0xb6a420c537273117062e085c3163120b665c8c5929ae2c6a413cc7719da535c5a0482599462c3ca6b8c4c904705bc2ff88aa8cbf0a9432f4803808a013c0da46898e321cf2267c4cf09a61a24248406d80da44fa0b9c41f216105a60b98169100520763c687e8900f0a6c27a84d090071aec88b47fb8bc61c9c1bd47f98b4249d234cc69904591ad635a86af04590b46152832305a10d4e00183528f8f1f1c544839714f91fde2d0853d11f91f263418689045907f622381fc8f8f0e6c1ce8c4a89f30a9419184f88f430104072479f829600a405980e48f230ed414a478d803e14f495e44f9883e13e23acccb30c021d6465446bb81661aea3c1c5bd0f050dae19c836a8f0b01ac87341798bfe111c86681f902f20b7a3c1c5bf19b90eee1dd94b90e1a34bc97f82c918791aa60b993188c331864354821b041e1dfe3b68ad28d531aa496686190446083c3b0c76d17191d66298945a8d5318643548221237d1aa630c86a9041e4cbc3aac76d0e3f1dcc5d946a98c32083c85d822316b218043b98319171638dc35446198c32374438f801d04421d2e3b68773157518668d7874b0e3d130e250938302de160c26191e300e21684014809b0c311d4e03880288e9712849c1816f0bfe0f2ca1081b91a2a04a404a8029013618642d0857f257e16022b3c7850acd1c7e38f822304361c8e3b68b1a8e3f374437cc21b04421b663b68a3a8d5314b482e4663805a4b3424181090cc61a9c63f84691f8218b41ec86a88cc700b408486118882198a241c483021200b49be870525fe38dc2f1885321ca4d9428284171f46098c080872d0c2218f63068631a23e14aa308c611010218c4107846884c70f2497a81290bc6214c0008263016918c6308802d090604249b3843f010211a497f830f0bc6214c05386f88a030fec1aa92af0a02185c31e4483821200b451b934f0fd2178c9b288530db2309c28180a70c224d6c31884830c1a0202241c48308d21be616c86a88db300b408483db8bc6214c1ed93648daf097c14c46c3803200340a546b38eda339a354c76d1875198e194912a8c23042404e802d805a1aa43088663162a08045c34611805a1aa4359820d0c211ace35981090d521b0c5c3911727264df43849345197e20e490491b101b21b1c7a946b3805a042488b92f50d521b0c85d80b30dae083410f86b314891b5e0168109222e02cc85d86c325ea1aa45c3820715221ace9a18257025219342ea837b25f602441d0c683074119f63ce82a888e73bc43b18ef2857b036443c42b98e6219f20b5c7db291a1aac157402d857205ac08482bd0d523f0401683210d6611cc055876f28322eb2354c10903ba1b0a239c76f17f50af636b82b9997e0ae458a816b0d8604247e0847317b602ac0ee94c9170d0ae60b586c3021232fc02e8fc1170e11cc21d82b882d70424361816b0db21aa415e81dd00590af688d82bd0ede2cec8e181dd17591b660b586d782121b0c02e802d06421dbc5d682b9857250621a1c421185d094e223825282d732b40b58b87197e0bd606c85f729ba1b1c17a416b82d632b43618109088e094c58a85cd015a175488d8c5306821ebc417933d0d361a94427842117b505ae60f8343195a1b0c65f86c90bea296c06d816b1c162f6c41f83cf0f3e18eca39896516291b0e19680808d7702dc01442bd88060ffc57f42358d3e08d415e46b38ede2cea354c76f19c11a4e36591d08a7f1be408c853e8d030eac93b462d8eda3382285c6b30d5a08b2196c7790a15043e36593028213043c084832c88e70c7c2394109821e0c3c08492ff0c59198e10c820d159918b608783210c5918c618c831f1779182e22382a5083e128424386c105be0d24a3290cc890f0594094863088e70c845ed434386320c8460f410f8686043c2438bf9021211cc59c860b197a33cc33182ed1871198e20581bf0546198c5d582011041198e364843905461d1c2208de925ce032c64c87a1065e4ccc637460b821e1b0a239c10f0686121c5fc810926d631bc2398369082a33cc5d5860b25c230e2305c43b03821d1c20282a30d92035c3d0832f1f463262243c109261211ce08786d683b3101c0ec4343821e121c677410f8db21a0408741db80ce063a087c10f03b61b54074860b089e0d0c33141db845e22d40ed434588260ca41a241db8db208bc08781db0ece173c61d8ce1175a1a8435441db82120f24306840f0b9e073c32991b91986104c23986930d76076c08f90ad0a551aee3d9889b0ece1aec3e3410f8db2043c340c2ed0211043e117810f116a1b54074860b089e3d4a087c22f02121b64087868110364dac61485e50c161a4c22787670d7631c42049303228a1f1a087c5fd06d211045788b29262a4b0c999841316622bfc0878ae28e2308048e146d98eea18b235dcc710e06339a250c41f094108de19282368d4f1db459d459b8b361e82305c0d901b62d7a274d205270d043e381810e88e711cc05780ad15c511ce5f680ab165104262398109065b0c8418f8319197a2fe49668c38821311cc36b84e908e62acc35d86a7065a04245d58cf3087617e40188cd1010a4c3a084cab30d76174c2fe83691bd22ce4065860b259a149c5fc8cd11a9e04242c685890f2e20d429186c719e51aee10f86bb19791a9e23986c308e632f43538bab187233cc1a687bb0f36)) (q (ReplayFast.packedGroup 6 0x1db41e88ad31752180c431886505af1e7442182d685c316fc10581570c0621c44318865079a10ec21990c50f3a0b84641835303c60e4a170c421185e057c65c94711635092e63f832d05c2057c3018863218a0fdc125846887ef1db464d42c18c021c9416084150eaa05ec2358157041616fc438843708764cec1fb48eb88224b8a160c17b08d631fc3aa81570416180439285bf0c0621c4432843b0f3a18d46fd876d0ee60b021a9c20b10e210ec1a9484782b2055c5b945ff8bfe211a43fd37d0e0221fc71e48d78e062efa160c5bf17662d040ab82c08d031ef4453877c86a70f44301887106a610cc58643939e520e4c6a945478e261d02160c20b10e221ac21b843b08660b0465043ab879a33ea16bc1bf0a6a51c416b81230755139615388d688f308f416843d389f20a5c31343618e1a0d821d5c54707a613921d2c1251c790d4e432879d1c620e945b842c198ee31041608c0085c3085c1058acc84cf1c747de4183a7263cd497a417b8ef2007447588b6827f1cac22181c708360eac13383330a761a040c19203045a05ec1708479027e00a41af82a706a520163bc91ac8eef1db452f42db844216fc3b682da8ee31dc45f0877718011dc63b8876917bd14ce299880491df2194415934c85b70c2457482db17ed0076477801d0eda1d2c3bc9353152d23be11081690c0223ac39288ed015e231406294ce918b108c2f1911727264bd461788c491db1db43bc8be091d7538400e481d8eda2072474c6010eda23a2472c25b0535235e221918091a71db464147618ef21d82466c8cd163522b63b68b408e3f082c2f687928df3218c43290c50f3a3ca446b43d1842e082c56943a590c62194862879d1e5238c462542c1874a234a00ec3d10df21c7c160801d0e950b0638f91bf05811c7e11082c08df31be416046358ee62d022ffc82f271d17a641d845885830b042f4876d186517a616083d10b7e17a49a7876d14de30dc0b48bc309de02bc352831f15ee21a4083801d113517a616085db8eda0fde3b98c4085830b041e883f7269e1db43c144ef815a0b6e091863505ae164c2c887af0f5a20bc42284ef11ca1522160c76d02d20b045f983f707a20a8c189857b17420074597937f0c661eb43ce869b108a21949b2875b0c06176c380859119ba0b6c2a442c187a21db41fb82c1269e05a452f8bf70af62d4c00e8ae9061217a431a42c18bd20b021fbc76d11ce05a43b683d10c0222b438f85ff11d21f5c1fb8b95168123a61178c00915b0fd43b98c0087ef22b41fb48e58d362392473c77319c91d8e3b1902691c7238c54d48e58e021d6a471d34f165523860578b0091bb1a843528a5c91b71a843528b5091af2c346fd8bd491ab2d4c6fd8ad2915b032ca4348678fae2d4a42fc6c70d9629ba428c6c716c915ee1078850866b086419a405f8e8a15ea003c05f000d205e1908866831b063442f4759883e22b21acc4070eb10d4e1ac83528f030f2c8564229862a08a22a7c43d0a9d05f6222817c8cb7066c32d42b5886a0ad2392c1df0f01198e0b4866286771c9419d44bd897a205a313c2a50c4d234e1928bfe84cf110c13348bf8ca2245a238c40108e1001e332800685b3083c16c42b582b20ad2442c5d1110918ce205897888b3170c319442f885610bc2168b6487a31de44658779116e22fc22c83d107ae32ca466cdfb17c111663b0877908b10b0630182c11199234634d87da919f29346fd8a2c919b02bc189947291771dcc611445983be22ec45b845911971db461244598e4622fc22c87d70eda2f8222cc8bf08b123263b68cb888b31b2c2108c2f0bd216fc301886310ca1e7422c876d1059116629d942b0a16168441a84d70bd217fc28e849308b1231e0918c50917f088c45f48c5a856230e613814a91831dcc5c548bf83be465c45dd1170846178ca158c2f02d21902434c5bf0f321e6c415886909de164c30148b78eda32ca459c6a11801219e18c831f176d204e6238c2481cb1e844094049849a013402480e48f4300fc3d04059896a01623d2c7a501d6210c43393350c050b4e8ae8dbb05a522c63b6889a8fef160c2be91ed0a6e1fda31ac5c30c6922b68d086ba915714dc45688ab012d22b602280410ab922ae033806b2619225e8f680c1112d228e27f82d49137036406d8b64910321bc2c0416982d2220444d8460913f1804978489b878e05a244bcf6503092206194816890f706ec3ca84d0899b1334269804518e921be943857c80df01bc032829c90bf477c74a42ab8c260aaa2a1cf6d204a150c8024857839621ea42ac0c128a1214e1e3926a90a317b43c7c78f0035144e3798512903b1dcc650480b9eee41440cb8fa884cb090c39f418384ca060c2b147fb94de28f417a8a668eb30cbc0908d9c8d2f32c43b48cb28c33170c405869682d305a47e081df8ef221420b4c77902d20d0c42841698ef221440b4853b0e1a142c9be872703be2e743b68cb9167e2c6c54b85e90c6905a63bc8b9d0c3205a43b6882d098717a473941698ef2180429688510c321fec2f1864d06f6130c3b68cb9171a036440e81690b0612743ac481da5ea445c78e86c32319130e42893450d5a178c3fd81c70e9217fc261881c90a31db43b98cc4909b036406d8b588d0f1c3434394b51fb5142e2858d2e90931db45d042db99ba048c55441e783ce) (ReplayFast.packedGroup 6 0x18d40e281170d5a2aa208bc57d038a045c98287671bd2032c1b48a390d8e135c2fa80ad0a4620dc99b86530f3a2ab41548a7a822f0da498293372592194c51d8abb155e16ec53e80ad0d42045a2bec57d038a17c42fd87670f8218c22f8c7fb0afb4dbc0e2447381b6036451e41c588e607145538767155207160e28473021215f42f88767198618c22f8c473021207142be876706d2215a2bec57d19861fea2bed2b7082a15f40538abb0b961a849718a8901b24cf462287ee838b11cc34888990ece194c1b481090be21d1c5568a3914f614d40df80ad038a0aa244cc4730d222264462c7670c61226623986910ece215e20a92e302122924543882b8d8e0364861469188e61a441b486531576172c3508aaf147620ac53e469182121a443fd482b815a045e38181170f0722641544709945205745174691a56e15f40538abb155e1d14340c5cb0d421a02318ca49040228e2239c1dd08e6290c1008a35269e4b2c9c981dd14862a9402884170e1a231497187e91e6a38dc9668a8305e2299c0ae80d706323c12239d1a303ba105c971870900a21c143fd8be50c96040435e80c50f061cb4348863108e51fee51d820114951c261ed88c48d5b4c143b38aa68d0314d40764247848e00a231ac08101621a0435686348d9317bc9944635a32642bc05386c9151a28fc54b85f901b21d9c363863526064c849a28837151e1a6c41585c526791b2610688dc8d03020434086ad8d5a077454a876f15751a0634086ad8e9e1522340c0b10c6a23148c94635952a0834524457d86d2292a21ac4350bea14743be8765092600b438d857c8c23110c12d83b5055e336a2aac5d10abd1146340918480bf1efc02f43d987c60a9c954434d869e432a082c32f02090c762e686a50c2102c604083d9063a114405892cd22364d3c2aa8a67155228d453b8aa329ae1ea4862834d03ba290a2aac45101624b345f2869b03ba18d42aa8a3a8c6b077405892cd01d21fec36485ff81b61b54792455594961734056863488a32f9422880b197ca014432586bd0d22446c9a79353118a05240588a67155228d453b8aa30d92049c7b840b1a2364d3c0a480c50f0602c45268a5f1456293c52b86c9024e3b0a058c0b1062a1f5c1518d3303ba28a218ec3d90d5a0c742aa8a53151a298c3eb8a3100ba17fa2aac8f10aaa1dbc52f40b18d4a28b405888ce8aab155418e86f90fae1dbc51d4555863a017437c83d711b90c7618e8a8d14a61a9405785550e1228c22aac31d151a094c51f82f5152d056e0ad8554863b23c418e876f14be1a943b7878314761c262e694c6863b4d14080937d0e121c141c284232642094c88d85d50e924bd496487e910ae110c3b788dd14be29f455a8a89063a0082058c7af0b9a02c49a348f18ede2aa2477d1790f3d237651f876f14950dae152844306d51ab61ec85d50d5a182436a85fd01d21be436588d581b63c92356c3d9084217548d2884f0d5a4bec3e483231fde1bb480f48cd8d0a09eca2f486b94622a3c0938a728df3298c3b78a6e8d670c641908a628bff0f5c51f43d9810215241ec86f90a921acc35f83d90d421d9c43585d7082a0da452592c925c62ad40c485ff151121ae0628edb0f0702bc0568a2a8d671acc1ec86f98ece2aa2359c3d90b961a843b386b3256e0da405392cd0c6a292a359c6b3259a292c5378a3b1bd20c6405680cb0ced1ace35085cb259a18d40568a3a8c6b29bc2cec3190b390f6655d8aa707b21afc52e88dd015e18d417a8a488c6b0da4a4a43d995762a9c9668a6d07b229241b48de90ca628e40658a7b015a35fc859834087b30c642fc80d707b219bc51c80a7256d18466fd80b1283d17fe0ae8f9a8a9311e454b84ef8eea2aea23cc7670ede2a521fbc41908f10f363bc8cac87271de434b437d965a1a8c56f42e187320b84718435382b2055c5bb42db984e52cc0c342c185822bf40928b26858304840918c64847300cc3b682390ef232ca11cc22102f600cc3b68ce10472324c0ac88e7269e0b042f18a3724864e4c79a8f9685831db4019817b19c208e464988e705822e849a78cdd02b22cbc16d865318d10b6e203839922d50b069a7878302b210cc438423980661db497288e680671de40194217873a0ffc22a41f5880210ac11c41ab873a06aa019c17b0066085c0fa85e308464df4196942b185e1c0411082c085af14d42ff854885831db41e64217806605ec10b91990eda16fc9c58e731199085e0fa803302f61db4160821716350b0658d84210b7e4e2c1968603185e218c43282d7197107d60ef80338416072422082c10e92105c0198ceb0fba4d149be92f5222e4e4c32591b10d7a07d434a83fb06fa0d52019c22102f60b042df8353269e1db41c983090bce00cc47782da872716fc35384ef0d650d4e160861104150b061058b95041605ec23585e70eda1dcc31a886b0ca631da125c7731979082e0bd82c10496178c211937d0e02120c3b683530ec2082c617942b07990d4e110817b0582120c9be8701084631fc2df860310c621948628843146e4d3c1c985bf1aa610dc99d835287a304941cf43cd99720e9462c439396e22efc5d44353986e2efc607424b82f60b0463f824b0b7e1db41e8860310ca1e7446688d5082e4b8c37c424b82f6092c16042e18242475a125cc7f0b7e092c1708761269e))) (q (q (ReplayFast.packedGroup 6 0xbfa409c86b118e1f5e090812516250b860ac82e08f8708e48de436f86de4dca3d2c8fb0d2d19e68c28a70893b535c66e41c5838a26b2102c205093904ae1d4812a83ff07fc33c478d8b7a180a10ac1c31ed906ae10a81aa8e1f17dc4a746ef987e204a0f3c5ab03cd185e2e4946c8c23185c308444d840e113232fc5c711ad18be190833482cf10b40b3436b83960daa19ec1c90cbd004e19f80128237046c19e4239832208e227dc4fb0c5d1b8e2de87a483cf168c0f346df83961e32360c6cb15ed024604890d300511a56887824c84cb105c0008ee708c61aac341826485df0f2420b8049222e4bcc9a292e3087e274c17746878eda2e62316c04f03751776821907d24223eba1c9c393037516962c885a48b830f240dc45a7a5c22baa2a7c6a319c914a61d988e48a0313fc2ae44f58d9621420b3c43b086e3092096c1670259121e0a681cb23990dbe09b85dd23c215743878bb085df0254346829b225e13420b2c53706dd04761778b61023a05942948348823b111c36081f90252121c2d4811c85df111c0e4874925ea4e4c88b82ef0846030c15385008447086c1118b1a89d350ac2d394351a5e1c343a4873b0e821a2c08086bd0c4a1a542a7872c89cb4fd4542449d89d2473a235c8b317e50d861e1841d0e9204ac1b0445991c2266c5a5412b86664bf409581cd839a139202cc46b08b20cfc02c92cd100911ae11c88fb08b20cfc966805888d310ec2198a8888b3116419f80591316077a22cc33f00b21c34a5e943526fa08e43bc8a8d14a621dc5184453885a10cc53f43e9a2f21bba1a2c34508b10f36350933c86173acc74685691d510b2624e93a684db3ecc2b49086840750f410186df0dc64282101d0a70dd2428a09ad0850ad23eba02fc05f1129016600986690066080c09a874b237a114c02c41178eda2a2202cd34f1a5e28dc38683bd082252e423083e9087a30f434382c9050a13d414181171f3209b47428f8d00b23e4a125c6170c261cb209ac20308224b8c0198669002604d42b281890eaa035c0ab86d501d21b2c78741a383463a32101c0130cd200cc101824a84171a3414f4203900a082c10182388417004c33480330416092e1e6830b049610dc0ab877904961704438430b86160f363bc87c28617092c0a1877902ae10dc5a7887084971de4460420b8cd228dca1a82390ef228c454687d714a5045e0ae870915061f5c5284013803a00cc234820f0cc619a40198013003a11a408b820b08d60c2c3b68bfb0eda1f5c59d420b89c2112c10583f514b1045e00e846b286a18b200ec0330496045c107801d0eda086c569401d89c20f3400e4117849619a408b816910920fd4474484989c20074185876d06120c6416c4117849619a4019875509c200741e681170eda219c56943cd86161d52125c24b041e0f34125866902d2212445d889910d122ee18588ad8eda239a44cc5ed09e21edc3ce93870eda2fca434c76d165d21260b485ed24de50d427888e90f6e1e749c387698ee622b21e6c3cd04951bf63b9876d19d9114ea1a874a879b19a41078169079a139c47443cda86a05ea125c033049621221c9c4530371092ea1a8754802719a401987790026092c5c38a37286a2c541e6820507ad004e37e876100260e4c10783d6802705ec3b687790e1a045c9be8be1116e004c58d46fda86a1de446087690df920ee365905e8ed324fc937937a8dfb05a4a1a877309ce2f7a334c6fd006619a42ed8a370ed119a63348033107622643b6886907763102434c86911331d3c2ed486990d222c42e1876d1a9e2f0a434c8690eda2bda434ca370eda310241dc77911951da6107821b157d19a637e86930bb604d6a1a823880671de409a80330cd2301469387688cd319a446547698ee63032019c1350ef21bf43b4865300651da6329943511751bf63b68c0e8d271db4537434590764e1a019ca630066306a18ac3150d2508be3bc8696826b1da411781350ef20d1434b433d8dfa0cf2117c1350c021da41178fc1047221a23b4c779026a1a5c3b4809d0eda226247cc72b1a4921a63b68a7c845f1db41178c7690630dcc8654769826a1de434b83c7026a1de434b813519d61da41b187718eda2c123b4cbcb0ed22f3234bc76d18b104d647c866911f21de409a81cf0eda086c18c81df11e634bc2ef869b116e2cfc4349472826b19a439183c3061649bc09a86970ee223f44188cc491fb0c2c3b8926f14b61a5a47dc1df0bbe23ca47cc8f90ca650ac2ef88de91f3194c0ef43e786260f9a47bc085021506ce20c81b291e750ac0ef48f187821cf246fc23910090c4620083112821233e01f91c887cf0a8c31941b387861c4c1f38d770e821cec19b90f2826b04d497c9109016e02cc2cf834903ee534c0d94899979a0d8c5824209885a082244ac43725dd17660dd93910e8104ee2ec813a90af102438185c710ae14d444a42098412237a42bc703274504761f0811c90470044006818e8ff7013c24646ad80ea061a348c18b23b518d6006814486730f844f6412d867204b498e4631876e06e22f8c53712e515f6308822c8a770edc0b5cee702d5142e06e86cb0fde0fc69ac91d08093108c2f1934900910dbe411938285530fa41f88337005507168a387ee827317dc06e810e825704ac09c8028822f14ec38683c306de142a058c0b10102) (ReplayFast.packedGroup 6 0x16ec01787a5116e28dc39180ad041e01641e18d2f0e1a107429688771daa23b460982cb04d20b3c154835e8037070402f40138036004c04e9435003a194c3e1401d8026006c1dd801b1316004c00d83bd00120074274409d8026006c6979435041e016404e8237077a0d84208843f08b60c3c51b869b0eda042c574859b165d042e08580ad041e0c74a498bd482172fcc06c87a6813b006c10780590026002400e83bb077a13a2009c01b0026194c3aa40138036004c107805902d206cc272800903c600be2bd86688027006c474898b0036083c02c8009002619a410283f50ed249bc456401b805e006c04e8009082e4cec019409d80121db45b8401b801217b4017820f00363f043318239013a042c2de857b0c0619a4431843f064a431497980c90cf1042e00488e30af64b34334409d805e4d3c004876d18d9006e0178417267600bc00d80090cd20c6488b80a705b1006e004866900361edc3ce80090ee24e1c3b68bcc805f1dcc004c6010012077c01788ed02d23f041a1832d11be179c3bc876d116e2e74464809d16364df49a287010d36042c10792f5222e38dc3b0811f014e182c29682d70daa0c6441d410b8012077c3bc876d005e23b40b4832d0bce0d0c464809d10fe2c6a04ec21b0bd2535a017c00903be027446f88050ef21db411081131636108c9be9345185e0bfc38088c9074a049401686e30d0a042c08b88d3073200bc0d68ca900f60b2208bc3b5030223e2089c009013a201411085c3098632ea085c00903be237c21182ff185e201419f87610e3e060c46983b504c21ca41c7409d855a00240ef8601067e02743b087790eda0c7c0859345023a0cac61291170daa497441d410b8eda1de400487230446170c2619386813b00240ef87790216108c9be93450c961a6c04e859b116d027600483cb03be30bc464820f0d560bfc342809d11a610cc39f871b0e4e1f44196410b80121de43b6831f041e17b40ef833f0e4602ac9c387a90f5e43143cd810b00f60f2c0dc815102ea07bc19683d510a22344319409d8d0a235a004c11302f608c400482391f820274472800902264d3c11882391f821e342de84170e3e4cec972857b17690026118817b0226002413187770b7a05a47e087dd096e17ac3e18265041e1a4c301837f10c60ec48629185022d08c6089817b26fa1c049a7823104720884000809d25ca0aec3b68b7f17520e6409283a50dc6120c0178727223e1a1a15dc113046208e497280010d0a105c99d83c7269e1db415d85bd0e3e15ec60b42bb863e1db40e0878f192e006c21b83f1065e0e643db86e11c2e250a132c5bd0af61f0a118c0090226105c99d8693062605ec04e876d14961b2c1f8417ba34608c4276817b02264d3c8d182310f1a105c11c85df0eba1c0411084070e42164430c42318226105c0bd82390bbe1d7438084630d3600049a7823104420f1c99d82bb05d60d043bf84410eda0e9437186a70e4e0994434802f010a0e640d48b0d02a20e321a0c113269e105c99d817b0472118c34d82bb0bbe1d743808221078e118418780ab270e0f9c13a87af11c21e6c47b42eb82264d3c0bd823104420f1c19f800902924b947b3839905d61db458642eb8bda0d1215dc34107ce1e3a0bdc113082e4cec00491a30db2098c3bb821b0d260f9c34d875b08c61c040bd8275096d098e089934f001221c2118c121024a0d02089c0090e9608e41108113078e33ac3aa85ed046223a461a83ed023e443440e423182260f1c6758755082a4cec2ed84370626006c3dd87e301ae0a8c175824f07e210143db87d50bda00243a582210e9a01ec042889f0d1a0a6c11886dd0575044e8d188e9063e00243a58769044232ec3d7879b234623a405588f7113e1a3413185db064e0f1c085807b053e22849c8811284c71da48d1836280130cfc30086fd082e002440d85e3268a445c2828d2726ce4bfc21f8e3705de098c29887d3256622c47a68f1d041e13d2004c6fd0012083c10d8d270efd13b63b68ae880131bf49b480090eda1bf49a783410b7a349c57b857b15a50d063b68b3680131bf49a78d2709da16941a0876d29ae1e7443285c300122d4c0b48c7f0c050026a6b87a9218a170c00d8bc30012198a1a0c6210f1e214c1a087a9218a13c43b68ba890a71db466e45a58eda170c44d8d4e89db1bf49a784171f8200042318ee70bbe1aac3ae87010b4a1e3413a84ed0487090c42948e58eda2d4a3c6c76d17ed169637e84170bbe1d7438084630d364d3c1f393870f5a1e7442288650f1e16943c648e18eda30b41328c3a8f1f1db461b46fd87921e3c40d92f319d61bf421f87550bb617b4107801b218a218c3c6478fa5fe0c9c3b483c90bb61e3c8dc841306c70d8c474478f8eaa17b42e1821b0f1e176a404c40510110b5e16b8c1c90130c4c4044895a91e00d464145eb8bce17ac55a4397872e225246bc3b7055e1cfa465c32b102e3c52463c68d09a10fc600d80d7086e0fc2460c0d91177041c74581ec916742d40ec489987320f1c7c845bf80ce061a004c5e71ce600222cdc31f041e16fc057933d26460b9a253c0db05460c4c2cd84a6912b0ffca5348718eda2aba434c76d1649219e34d8fe911d905d60a8817503de10cc46947738ee61db463b48519636170c2f38e73105921261f08c9c871b0e341c783e104c2)) (q (ReplayFast.packedGroup 6 0x6e004801b26d6020200dc01b26c2008402c80731072027428c40738042022c039809d8eea02463b78c76811701642eb801b2686022c1ec8117013a4bea045d34304ae4bec045811280e7008400d8059189e146462c874704a64d0c88b8b6718a24d1405385350239008600d936100b2175c0488dcd185218342d4807321763354095802101d904ae2eb81370a024dca076c0ed0ece32044158b8a81db320c5f08b8d1972331435180d901da1a3a010c76f0eea0082039c05925f601cc09b878080e7016404892fb003615940394117a5f6006c2b2934300e70f2c03941138bae0dec32683a081db223c86287ee8043300418d8020814b17f423340738f0202543468133025206e4039818f05be26f2039c07300ea201a010cca11766058c010409180b230a42d48091026e02943c0836e8123016404880310c1a33545b090bb185216ac1db801b08864b9c2eb8565167a096c86a80ed0052454487092b5054e137408f83e1100237cc08982fd022e14a4345848f0a221a6c095876f26e20fcc3ba8163841a2eca095c12b0ece329c24a904c8257331442b8cb8822f0a142ec4113860a1a5414a409180b20edc00d92fb01220edc12d809508da1a342ec409d8036159488b861b29660272048c257215e12840598019012103b659e812a813b0edc221825b012a1a341869251100d006e04e805926d6006c0898369082a206c5aa8c09181e07042f9853501da303498a843d1806057438e80d90902058c861411380b24dac04e801b180a1dbc60740ed80b2077404e805926d6006c9a18c090a6a445c0538c0f0e8e2d549a288390d3603b4603401b83021d9c02c811325fe0c3c61485e5082a4c5421e92b7014e206c1b4818126d602745b88c6d1896226c29a815d0fde006c3db8c690faa42eca728bcc822701642eb8dcd022e060402c936b013a044c0d6819f0ed6009462141ad876e016486a8256833f1dac5b3411780b2175c9b5809d18b2373402c809d26d6045c5b8418180b24dac04e818106d2105498a843d00be31dc5b780251891017e9b5883900bd060602c85d71b9a01642eb936b013a067c089841f215e06b485881b316de060462b41b3883e175c0e38749234a4d14934810a8227067c40b832b0ede044a0d6c3b70bae4dac12b90af02e2029c0dc8069071e1ca41bd8b6f18ae035c10683170cdd067e02c936b013a2dc408b8c588303016485780a7062e10ac2f980d7041a21e204ec09d02f7017402c4175a17614aa087c6d504a9029609b90e1076e043a04ec09d0eea0292095d0d50169043e096819f036d029604e80a5021e1d9c5b2410f814a0164095810e82c71edc3dc89c30f0e14542b8412b82564b2c08f881b013a1d9c0b141698e36447a0b1cc3717861a8c42b412b813a4adc85d80a710361d9c3a28c370d0230ca087c0a5013a1d9c61240a5814a043c9848415013a10243a293151f46109c365876716a62dfc19784a6821f029404e87671719029602c809d01ae029420a881b256e4b2c053811f25fe0c3c7d18329086e1d9c0878bf70a16325a087c7030b8e043c2f981c117aa1b2c3f781c50f6e0cbc44888430fd6102429a87030b8e270c347854d06a2138c2d9410f8546528a052c059013a043c195881701ae0292087d13b0ece32e42e38535215e029c85d87450a5e32ca04ec09d021e04ac3b78c40825702743b7810f1766027408bc20d01ae1b5407490d8821f027408780590ede045a08ec69b01db17140764117885e108c95a80a716ca0c841069418821f02743b7809d00b2043c21192b508960c5c9a28da30daa03a444d84f51e75043e21192b50896035c18b820d268a368c9ef409d821e105404e811700b220e4095809d021e045c02c8839217610547d180e90daa1b3408e8b5100262df46b18456823b1b3436a843901b2430c5e991bb062a149c3f28c8b107a26b208bc10f082a027402c8117023a04ae5b18fa31056305208ec09d021e016408b92b7014e206c20a8747087204745cf8ba70b8a3e8c5be832f26122d4446d8808823b02740878059022e206c20a80d71f46047436690c304a2324208ec1631929045e19f805f9036017a087c09d021e42ec40b832b022703a436a86c70225043e04e8059021e2e2c6118cb101ae0c6408b913b26e61afc19593d317be1a9479c41179962094465b4113909a3cea087d11725ea04a49a292691b464df49c984230e920cfc0e3870525f61b5408580e9109a0edc04880b3102e1b1c79d410ba55e112204ec09d0216105485d810f18022ecc620843706263e8c2858ca0821f20e402c410b813a42ec3778b8d184a035c19580a581d21b543e2409d8216029404e810a80bf4cbc02f409da65e0272052c81b01d217bc5d98c4119ca0294676410b998a4d0c07485ef171a309465c8cb3014b226c36a81c10d9614d42e284d7021e359c951409d90360cfc02c805f85de4bea02cc009010100ce39593fe805f0c9c1d69236805710641d481cd02560ccc93092fd048d007606d8abe8027036c5b140098012004c0ef801d146e08ba00ec7790012007400987610066111c0ef87490d2e1e94479870d1a5e237c2cf85a3078600bc134833d054a43a49ed833703fa0b7c015834905960292017c0130e4600243d288b70436077c34b88671a5d00763bc800900261a5c30081df11e6) (q (ReplayFast.packedGroup 6 0x175492b884f0e0a0f8c34c40d185522c9c0558bea819b083421681e908960c843ba8209001201cc0d68403095618bc3f387a90f3a032c06880d7019a1dbc862880f00b20c4c2ea942b13d230b46318397041e096c313810317d200b437f823302b6458a104c2090eea336410682f484130164190844b0baa446c3b78c6307fe0e7410492c900590c562958264862733243888b96819305440aa80c9041d06b60d683131646175418a8dcd158d0c560d68313164617549648b1f065a07a418a8375164a1dbc3638b0f08a24db4107432d8e161f6c4428e530a12183218aca33035a0c4c59185d525922c7c88d8afb163a0c540948b0e862b0c4c59181ad2236052451985d525924b940ee82d686271d9c592420f841e0c4c1ba88b5221631e41898375172a2c241098a8108824c5c8858c79041e0c4c1ba8b95161207746458c850d4202b435f80c50a563bba189c3151612442c63c820f0626322c5f2869b065a3f049668c8503ba30442e680ad0b3a2dd2196c31516122f3c055820f0626322c646831f03ba2dd46a59418862b442c63c820f191a2e5495b8b751a96029c18a8bcf063e506218ac20f221631e495b80a7172a2dd464692cd17ea3042189c76719190bbe246919f0915073e0e7847b28c231820fdc5d721c242c4a28806503f50bae1a5835885bf135c27542d9859a00220e1c1c306a6323a16bc18908f60dd46438f5a859f1a941be42cd82920632118c2ad04610b2616488b88597204c3eb8af885933a7c0278dce857f087c109814685773ec4836819d1d510aa605680af00490a7665580ad162509a6358862884b30e9c12c42658bf6162a131c419066e1c1c1af42618d96310212bd42b16d1095683a819b1f7108562d0860683870d4c0aa8b9a832b070c10a8e95032a3e5a128c76f0eea2eca123c5a12591090e36386cb186508e636386cb184907be2d1922881930ec439580c903de158a11bc7131109084629b853d029507be13c873e83a31c4c6e7416389fa058a0e2d2c3029106de88d9321029506a610085f3239e1d343db807b0f3a07440dd402595d206dc0128abd0ece077457340a181420fea012c025038a2b6a012cae9035228ac0db876715ce175497f92c926da2b8c56c8025023906a60db81a90bf62ba43e0821083532b8c0ab8ae90bf210ec0e28adb040e07bc3db87b9108603ac0d482118ece2b9a0d4c1b700a24d3c88d870115c22b5c0928bbf0352152c2e2807b010a11d456f8add0a4e448a0e2c76f15d104a61ce81250421047602c80b584720c9c05a811d03ba04a495b8abf01561b5427a8ef88253183408e8be50652140c1218d50823b047405a832716c60ca411c88b5172a08dc61886bf018a1a9477b40b5823a0ca4193830f038a310405a8c3105ea08041038af514da006c9b78108816b091c100820715ea29b495b92cb003604a408486a90169091e620843b048e4adc0539418848f310421d8237283108fe4218616838b0714194823e8487309c02fc05122361c2c02f87e8847f105c9718be500a2192c35e862502021754964872d0c7907161938417047e4b8c1008207038a2bdc02f8a6e838b175496481e9038a1b1c2398a61218629a20e2c5d52592105c41c80310b4e2bc457786c701b20712120cbe50d560144325841704860bfa11fc32703d203a436a8be500a2105c3a48239061e08fc12081c7256e4b2c053926925c60d541fd8427283109062ca8af6847f2f9434d840b0156506417383d5057d08e608e8329064e0c3c5e0841717ca2f0c36a86c70bea07745a184a501d210ec11c8f4d1776149c8b0850317723d1495b82ff15aa1a141008f57096a355a11ccbc305ea08041038ad500be293208ec327065204743b38bc2823b1d9c3518327047e11047288b9515ee303c6618239023a30da11fc7670e9e0c9c187823f16ca226c57b80ab040219da11fc415256e175c97180a716ca305c96494930212081c00d8a6e847302ac57b423795ea02ac5e041a383463eb2118c30901562cba117c46b0d4a153a111c8db16961a8c5cf4221815a1734459421b899614aa058c4c9008a123a004c0090161083e0048c88840b00245d241fd801232920efc009156107360048ab88383002454e41b780122b920d6c0091641067e0048cd682fb17442fd91e70a6e373c2ae846f09e622fa06fcb19015a32c2037c065257100ce8838323035a037c0cf83e10646189c12d83b50d1a01bc14e8043012a0a5c01940df81be14ac80a40df835a441c191819f0826037c34692fb0e49037e191825b0e8605f43139107035a0c8c0cf8413083e0f842da81b70a3614b411f80de82fb06b4191905d01fe3bb206fc1c101be05f20e0c3e104b607041da829c83830234143803384b6471c2218033111906de7ba939f012a0dd20d9cad304322e320d6c1ad07a60ed4191862704b6463403294d90a560fb43068724835b189c191825b035a0b343c8809b0f5506b619191070c4e096c152809b018241648c887ab048208fc87586450531067e1528ee1220106061038201152a01cc58c41638c8a43aa09bc767171504ce3b38cbc825717541bd411d8f061a3a08bc68d0a55044e2eb910881db318c66787ff191902e63ba876f1681008e0119026813b134c05c84d0811713fc94940819d562f7484840738036120c010d36f00b1) (ReplayFast.packedGroup 6 0x6ec0c68008837b06f40e781a283333ee40cc8eb083a713d40ab844e8103020426a8048839f065c0ce8e828383406480b86e91fd906b62ea8058833f1254024418b83220b2a0a1c12102462f1a094c18b22ad03b62698a6b009103365d78048819311dc02440b581461d4a015d0e9005501260cf80b51952067c05a8767194e067c05a81fd065a032405a819f00922e040ee81fc8193067c05a9376809302d40cf8049035a08040f481fd0ece329c88d88250f52431410440b5809206b40a180b5019202d40a180cd0012174c2c240cd816a012407640c98426070205ac0590192077405a8143009206b43298cc3039e04a4a6b94611999032602c8143009203340f580c9082e17549a7814925c64b2416b40c9819a032463080cd0ece318a064c1eb016a01240d684070a8a04840e980c901562f9a064c1eb016a01240d685451c62163406484130452083c9758cd9064a1b1c3878c2a845301240d680b503d604847188589221a03220f5c0cd028629d45508143009206b405a94d71532050c3b3934f153d033606681e3a2360162066c0cd0192078c3b38143154203240668049035a02d40f18dab199d078e6668cd9016a01240d68143153e51c41e786cf17ce078c4108c2a819b23ac02c9337009206b405a80cd023e518438b820f0192336466886c708a1033611b8058819302d402c8143009206b452080c9172e1514a308dab16d2047c11b8b90819301642ea8257016a01240d694d7269e2e4205ac05903d602d406481dd019a2da2064c059016a1754a1580b503d61ea4862814314ea318ca56877b01923172066c059223602d60f587a9218a050c05a8a750286194c13a40b580b207ac3d688450f5e1f643d490c5009206b41148565019a08fc6308b69081e110488c8cc302a2316c8b58617072a1d4422e846108262f1402481ad054202d211fc7a9218a08a42b280cd0ca62e5c3d688450ca608fc1de898b16b60ad45a48329047a3cba15ac049035a103c3d787d90d460a86055934a847f01240d687010e260a82114c109047e0ef4114820f049f1cac85e873f04f212b211fc1eb18c61d9c63042298ca60c4c3d441eb8f5243140f5824f045208fc08480cd8ef6033211fc1e9047d08a602c81430452002445a8a40845307ac17280cd049e016466181eb021201240d68121067e050c0a48de901961ea43f987df056a083c95d92e308260cdc3b38be7045230aa19bc0591bd20bf41ae42e5849e07ac5cb87670199093e0f587ad108a1ea48628059028601240d6805103ba4d3c380824f14822e4c150c6171721093e02c80cd03ba52b412792e5190d093e02c81dd047f050c13a41eb847e083c02c8049035a0cfc3d687ed02860b84004812107320d64380805103d64cc46618149078e3d9a0f5c0590f5a1fb402481ad06b21c04028935d080e0e6419787a90fe643143d881bf02aa10cc1b8881f05ca0de41ee81eb0e3630b412782a101961cdc39d843f051e0c0a189d0c5279a4cc2170cfc900b109d652094dd154108fe02c8049067e050c1d8872b0e7e4b2499b92bb0ba60a4416c423387621cac440873e835702b46604143828601643068be30b09050e0d4805925fe02d419385d31b9a0fe436a80e911a9012602c860d00924d5c0d485e125922e541ba80cd041e120c38e9027082a42ec95b8cd50a0649640a1933b07f1050e1ba845120562d243518b968093067c0fe805d033e32a42fa8b81041210ec3de88a700921c6c8684049833e32a40248483170210ec10485f503561eec3c480d906ea07f40398a8b0a4616343b38ca726fa4c840a1870107a2328a0d5c19f19520dd43b14049833e06a402481aa8413067c1ba94dd17010126156819f03fa17ec65485f500e606a42f086c7063e1d9c653842304ca446c02e884f0b0a0bfc0248b810a061c9ca6e80d909ce10ec3dd8c191aae1e2403d852504be1a14249829b076a1fda0d5d0bb17ad06a697d8058833f1dbc9b880590baa1dbc96480cc8287446c3b78c4c8253047c965847a819b06ac0d68129019a050c63140cd833e06ac0d680cd00ba2e62066c1ab035a04a49908cd9041203345508cd302ae07a40d581ad03524d5c1078189113108263ba8ca88253334c0668aa1035206ac0d68ccf041232a409493708413334c0668aa1035206ac0d6812919b2171c0cf85d7172a490c9ab8b99023e083c64385f3086644343fe8959073e318c38d83950e024b5439c81f5850a3b8a094c19f00ba446c5cc8c630be604a43c98ca926ae083a0d5c1a9019a2a84669819f041233642ea911b18c6101c1198ccf0b9251c413a82e10f5a1e74380820f01d6203c028932b0eba32a45f483e1073a06ac0fa8151100230b2119c32d033d08260d480cd1542334c3ba8ca90466318c3298209173108ce0cf85450f521eb486288450cbe333c661844d173108260ab85f3033e262c61691cf0f6e1e741048cd900a21c5c380823f199d08264c58c2d086e0ee48a68da717d2047c194858683530dd40668aa1043e32a45ca80ed842606b2066c0ed019a32a40cf81dd26e103360768ca919a62e641ba801b035a10b419080cd28321dd40558cd91f822fa2076ccd3033e08241ba8b9925fe0f2400d81ad035233649b6934f223603b20d4c30f033e06a405a4209833e18340adcbe31b9903360668cca8207))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c214810f0196236400490bb1062217c36a8a5f065647447068ea3080238247f887e10fca129c07d8083254e1f5441e833126960c44192869f0d3a08ec1a9856682bb0734004852701ba2a5c537831710be1b5482f832b217628ec10c901a821f037454b8009021e297c85d8a3b0432031c52581cd137a29bc42f85fe821f037454b831b055a031c52581cd137a29bc195885f021d052e52f80dd152e00247e084ee818f031c55d814581ba1dd454b40c783d2031c0e640dd828a292c06e814b14bd03760a28a4b06524b3436a8a6f01ba07a442f80e906323cea0a5c1cd00a228ec205820101b202ac18f867728320b9c55d83d50f3248045f24145839a22d400440bb801242ec8c94043876a189c1a2825b052e02ec02186850d690416830905706b2416a063c26d05ba00247e0800102fe3b9c0f1815d019645e41a7824d054650fc982802d0bde031c1fe84232326051446e84530612355c862807b101a04141ca814b05ee44c4105819f1fd5052e1ca829b052a1a344ec8d1b033e3dac8088fd91f8e3e543308346820b114c22a8a9714e6041453f40c7800200240ae9179069e4c1401681e304da0a8c2f78ee71f820934065817f0bbe1d24617932705fe052c37b868504be42c48c988dd08a6355c03d829905e60bec06383fa85470ed412d844305464c141f442a387120e3c1f0872905fd057613680091f8200040bf8ee70bbe0a9c17f83e108464c140ae83450afa0ed412d91c704d2136c07182a30fb61444018848e82bb00b48c9818911ba114c06c94191e061c240ae80ab14a10a9e153800100121a1418183931072464a1c9c8dd01b21d7a181c6850ce219cc18143858da24032181c00100121cfc1da828d01da4c1466a802d03120ad68c98022854f09b40048001054e0c0c34286710ce61bec982802d03120ad21bac3df24250c0e004826d054e44440008ee705fe0e141ef8423060635248c9825d260a494401681890e5a008a153c30704be0bfc1ef913884db00247e0800102fe0cac37c86d508e603a43e240018012078c5f28001269e105c0ee83c726761a1445486d500a2112c08e80e908e605243658f011eae3d0401c8f4d1e56354414185b11e49098e04a8cf507961cfc0dc807f10f508f629c855e839317d406c92ed29b905fe190831f14a5045e042811682f309b484c41659eaa3c2c2b48f4682b71a6c0d5411781923a9a05fcf431e8e0d647a740b5833e00b2052cf4300920d747a791271e8d028e77a808f9dd20d64775401b8036120a025c04b09fe4642026c2a7054a02fa014c05900e601341879363102e00a4047802c805317f40e4886d02de4e0c1b9885907be0fac1f78029077e028c0a681b502fe45f2051c5d10a6e4c3405a85b8805321b41f783eb270605bc2fe8d15284206e40148179012a028c87b837502ca121a047c565009a4d8c40b8059061e4b9c0ee83cb014a3734306823d04c6174c04790f3286d037e06f8767167d03f618c8aec814b37342e9860d19864b9c1e580a50496045c28940a5879637342e9860d011f045c39f404d80b2029404789bd061e0f2c0dd8393009a03f4105815a874b149c02c4179813646340bc80e6874717ec8b243a183c6313a1cfcb7f0ece2df2099c39f0ede04ca1cfccf30eea32fa151c0e318aa1662102c15901b62d5a02fcba907422e1402f8767174e105c99d8b5d0daa03a48dd405f873e0e845c283c7040a118408e8329169a0a8c0f1805f260a4b945b58acb17462de420281bf0861017e5f283c7256e017c28184610652309a1d0c76f17510e7e3b38ba68057110c01543999f6a3ebc0248e8c84130314104438d893601621bcc379203d0df60cf900a86f3402c1ac900486eb16843fc92bf07450dc61d5925486df17ec30686090982500a165c21905950da6165820d1591091e2fd824686c7183402c4247848e15fa09ac13520ed012625a80488107020c0244361896601221aec4b100910d66257804886ab12640244353892e01221a8c5f711810c26a6e889485ab0b5484441fd861207f20ccc1992045062e0c5886a8697172c1e64349879611b20f3c5b703cd0d163128610868315dc29f40b18c8e02c202dc00d00b50cf632387fa8033006431a433781c6476a009c0d900250c9629285930a410c4e8f9853710dd0b9685d832a85af00b49b2810885972e0c1008b10856b0b2c15a82d59f6a15a485242cba1120ad637681b08047008c7cb42a18ba60b548d5850e84eb072c2e985b90bfa45e211bc21f0471069675481a520d90616088868d030a06bc1e3823f29aa151c0674185846e061412bc4d101da149c3ca4185822201fc03a873f07920ec41de823f030a330c0a442378e820f241d883bd046e08fe5ca936f26ae062211bc1490d2217442f842318b6208a627a820101431b1c3604085810a0122028d2b7001218342818be500a208a45ca85d70d8e1d9c52492c901b2430c241405184520d9c5ca8a4b08d2002485d8a5f0bae105496581c704621d245f2805119aa47941aa848303120c7c06c815d0a163e9c7848a6f05f60282118c0092176297c55d86a3256e10345ca935b063e292c0538cc714dd08a61149357151108a69ab8767001220e4543420f935a0122104c6bf08b2088c76d40778cf601dc2fd913283fb08c45f941eba2a23f5c0dc8f18839f) (ReplayFast.packedGroup 6 0x9d613a805885430a8402c41d183a20162185c7f100b10c1e2aa805885df4c9c02c42d585de0162164c2c900b10b4e1968058838b071402c41fb83f60162081c10300b107be0f78058842b085402c424184820162089c11300b105f60be805883bb077402c42bb9852016215bd1d900b10ac63e08058855f1b4c02c427da4ae0162138cdcd00b100c6018805884cb26f402c425fa596016212ed11900b109467298058847b37a402c421d99860162108cbe500b107969958058839b4ad402c41b7a56e01620ccd2c900b105de961805882eb4b9c02c4141a442016209ad0e100b104c68ca8058825717ec02c40e58ba20162059c5fd00b1027e3048058811b181402c406f8bae0162036c5d300b101868f3805880bb1b1c02e40258c26123a00ac2130049000e02c90af00b2000c12f825b004201843968625049604ac20f80bd002a09c447a401580b201cc05e800904ba1aec00a825b0312097c20f85d701a609bc13e873128d20d4c4e9813104790186030835f00b217ec001825d04b601cc20f80150bae1aec29e94ab0b01018602c806d002a000c12d80730312097419192cd083e0a9404f90bb001206f403780610d1a023204fc05900da000c12f812b04ba107c13f82710e7a0b44a34864b016602f435c8625036e2db2046c893026901be1698795056101b6001825d083e09ec137827d05a251a43ac89d300c344c4066403381523a52001c059083e175c85880590c1a016403992cd00660c8c04680e5083e00542eb81750d1a149c14c8009000607940598061235621842a984b900de01b47ac802d016e008c80f8079a4b21b840cc406f80b201cc00a85d7038e01e41838189013e0502030c059011a0c8c346841f0bae079400a806f00c105062fd85b880df01bc8c6408d8646023205bc207026d023602c8211002a107c2eb81e529420c1c10e90bb01ca499ca34828700b2107c2eb81e5016e02cc03990bb21620844019817701ca4b34046809702821a340e6408d811a00b492c852b02f10876035925084230164019817700e6175c2fd821d008208442bf878523c9087602c841f263d05de02c8073083e00542eb89a528a50396039817704a2039410e425180b204ac339932100e6005424f84f911de0cc210ec05902ee04ac10e93210c9a19b4295808082ef0164095861d043a4c8432685d7234a4cac039800900664b3400a8177019a1cd433587c9026a0c540c441358b060aec016830b06ba04d20bbc059002a09440958177066109463d0932100e60194477417780b2175c00a841f00e64b34019821d264219343d0817702561a1430e86570e920ab40a7873f0a560a1c046879f04a217ec36f4251805a062416a82b70c7250ec43a915b021a04d20bbc05902561a149958265099a00b40c490cb0662053c0bc403380e600cc1b58176826f094409b40cd89a20332019c3b5038e0a94221841f0d6e00cc1918815017a440435786b5055e49aa069c0a901a50d7e857805886a70d4c25480cc86a744cc26843479d2a402c1ae9004868b067c7d8432f8e561cfa17fc32f20a906de32e803f0eb2030a0cec0ad1d89061e0ac839e81a70bfc7464051a6ae06dc010810900b201cc02892b7014e0c3c0ce8b9503120c9c08e80d3078e1b5427a818681a7035c10380d3239d067602c819d00e601420ced36f172a10540ce845f087e03a403d8060833b4d5c03d8415267606441878b95031206dc95b80a70daa30a40cc85e509ea074c1038013117502a60548ffb033a3e5a199c20709e906de02c807307b64bd49c991170c1a335461381b682cb008c0d880f902c90cc6191949c864b034c687431b810a081c6ab43198ece32da18bccb10ede3392188cfa308c209dc19c42cb85960da2142c3b108221c4c19990bd0e820a141af401380261d9c44d42638d1a098a181d2cd0da90bfe32d8ea4828b0d640a242fb8eea328212ac19f2111061e12a90228183030482c818685e741fc8508359211505860b0836d0cca1bc427b42e7a31a455428842cf86ea494a15ed0791d560d7484342a7970e055463e42a38ff6155c0b5c61302d6005c8a742978d8e2e3214ac075238a0632136c07f22620e2a09bc1371719094e850908b06c23aba10cceaf041741fc02490a083bf3abc83f835d211507368879111280e1a220b5c615090a137a012c2cf0049048659a812102bb31ac0918b028287050c012414b810a3a520a2cfaf033641aa07dc19f0a3d000600080fb03bd000607d8001021103ee2f7800901f6043e45a805881f7016402880dd00ba00043b388c514722974524831f015610ec15e40dd80123f0485d805d01ba4b3436a80e908e623143638f2481bb01740048fc108f1031e27985568107067c1c2405d839a037454b80c7149617f40878083088a052c041810f019607340638a4b01ba2a5c0048145157601747e08a3b076a297c190887d0b9205ac55740438646010a041c0c71496043c041844701ba2a5c0e685fd01f6052e10c81f91476119427740fb818e292c04180dd152e073407d8a3b04a613ba07dc0dd152e13bc06e8a9708060c84544842901f611540f187c681f7037454b810f0642032c00488110f36041c0558fc114bd020e544810f0196037454b8a6f010628ec0a58219037e0c5c0558d4f020e163c3c584708107057406e8a9714de)) (q (ReplayFast.packedGroup 6 0x53e0a78ce50a5617e421d80390012081c36392550f7a229c0b48764829f00e4004820700421d9c17c8b2f029e31a40b88c9301b2057c6a78bf282e3081c2a287a9218a4f320a7c5f7029d05961de824e829f0ef459780390012081c0a78285217a33746d587a9218a13c408e414f8012081c0f48c93086607fc0aa8da719ba047c0e8871303121d042b08de1034504f635f80c5044611647644021862e05ec039800900a2105411f93570042117c0e1843f0daa004c12180e91e1d04ee09e806f00e6002409d809e827b031405286bf1db61b7476e8301027a082468d940a827b031405286bf1db61b7476e8365060104ee0c880b302560c5c09d805104be06dc20a94b308be471421e843f03861b541218f9c827704ac08480b3018a08240ab80a50d7e3b6c3758350825b06bc02b4089822206ca02bc05701120496059824481130254044838523e200e41be802c811306a4044838523e200e40398057075a01b401c802d00e6067c1d3908d029e49641f083b71b3d044601c8180811302241488110811300e41c291f1005a008c0d880ff02ca02248c682d482230a3439f40f18a1a0de202bc38500ae022404a8039005a01cc08882710daa0e9c0d9915101d2067c0788f48822304941b1405780ae01b413880e900723c7c44d80f18ede213202bc095035100e61b1803903ba015c1e2841708ba10fc07492ff07da006c1088d51275e0a4404a91f101e100e602b8095007102961e6876703f900e6295806d04e204f401c83ed00ae47c497f817105da029409e83c506d50136394873e807304b41f68057027a14ac8f8806d25fe006c01c827102e203c405f803f04ee063c3388013087e01341864039a5fe015c022848f0222043c97f813d064e4bfc0b8854107da006c1e2844b03221b540e787410ab204ec01c82291e3d04ee36a8f2104523d5a096c13d0a5601b402b83ed25fe0f141388171203a027c47581f50b52144c096831100ce06bc09d832d10ba13720fac3eb07c64c520c7c3c50e7d05c619380e8827b4bfc148805681e302fc1bc80f10145049603680950a55029600980be80af0f24052805707da0b0a088c655251e04f4194824c814b0f241f34057a5fe029402b83af087a4c541f08279071502961f7805707924bfc39d81bb0372061490d834706520c9c10d83c9037206ec08883ed0036043c36a818f243e31541184057a5fe0fb400d8057024a10f40ba83af26da06ec0dc811102e21cbc0c28251233a0c9c5498013014a39e2092c05707da006c1e4872f04a206ec0dc811103ea0c9c3fa814d024a063a02bc3ed06c6006c94684c50792015c08e8327021e03a436a82310d96408a1f7c3ef097e0d8a1f7c66d07da317c2e043ed870a0f2417081b903760d8c0c2852a84370d8c295821b07cf06ec0c281b8879f0f3c80f413d81ca04f404f412183c6052200ac6bf1dee00540908ec087cb10f486041fb83f601041c890cb02810f361e682a901562cb21e6c2a917e101268c98048875701bc8a943a987721432076c081079a03b21bbcced0eea32e21b9ceb10dc23ab21b2c6d505fa099219ec42928f50cc62fb8bb285f3173c2e58b2e85ab3bec3248eea85931a6c1b742c38e7e1d0496f83ab01990a8e1b6833107220332061c173018604d211bccd50a9108ae11b805c8433464c66a80b70a9104ce0a1813284170be48e341df82ae05643ba8b7c82bb07dc0fc844706e5050e2a48157026d048609086a3028504961b9823c8243057419f81250241073e009934f01b2017a0c3c157030d05ae10382131599003e8778872800b0014129800503be003c32381770752027a007c0052116167c095800e81172c143b78af880af0cf40e7402580021522007c19f05ad0016007800508ea0862007c39f1ac9001601290a120fe003c01280051cb23594893800d01162dea007c025000a3964007852b20f5003e45e812b00ae0b54007800d229e15cc30984890aa20b22002ce631c6a191c002408b862a13cc03040259d5e0094105405785461962012d093004a22f448e84ff1ea203bc77b4025a126396c72c812b004a039429b85b909e605ac246800f001a15ca012c8af2286412c0458ef70256159472d8e5900da13cc2dc82c30aea42ac7db837704561f343d1805701de3e147a8804f004a0d92105c67f04150f76382827c87b706840cd83d59efa37cc7d8429f85320a7c1da867485c70f541ed83dd06c23d3c17190a287bb39e41718eb087b742341718f4680933a5480f804920090f663508cb287ab4184750836120b50f4e071915687470e8c83643d19f623ebc1ac8fb4843f084c10f8aec879f3a541b0900a879b0efc03088bc877f01f4244850d0916184c1f280ec8777032483c43b98256039445543ad8366060609b87670ede0602058cb7b016218b21d5d21b03750ea60368488874f1b1c0d943a3a0e20d64835439f86e20d8a1c9d0f5047500e681d907500723e1a0d9c1b3041a080458d438980da027a1c2c363012a0dc60cc806d0a550c5e1b8831686eb3df47bd83591f050dc63ba876719650dbe0d58829106643143d9837086db14dc196436b8ca21d021b4d079210e0d6484840598b1601621a9c36f00b1091e123805886633d6402c432da49e016218ac3a300b101de03b8058830b061402c425784ae016211fc23f00b1) (q (ReplayFast.packedGroup 6 0x10849be80d08017131403e40058212077c0b4400186c60f2c0058049001a001401b803f00020f3c1329192808702e40a34001806e0034002800b076208f4066852b00da13f40cc821100020b5c0c48187068900fe00680050016033401f81b709fe06a201fc00d000a002c02180cd0a56012c032812b002d00de006800500160334024803f008a14ac066804300960d3c0668043006e012e0598064806f03342798043006e45e40258315002d012e06684ff00de220a022c1b7259a13fc5f7403f801a001400580cd0096010c01b8049078e0f041da852b09fa00fc022804f07c60f7c27e84f3076a0f041e3873104fa1094150806b062a09bc92c8304809f033429584fd09e601b402580370e6e194490d804f1f820a8445f817d0166005a027cddd084a1b5c14f8102808b0f8c1e083c7001a001417b832305fa10949408ee707ba09f415c822c807f00dc021852b019a13cc022918b007d011608d82750dee05b439b403f819a012c01f82d1053e080c27e8623185e1afa01fce1d22023772005c049001a00141e5828d078e0f041da804f007e432c02291ed048e002a01fc005001a01241e5828d078e0f04027803f008a025c0338247002d00fe1e5828d000a00340058105017e00fc04b8067048d00fe01f80f30145013e13281fb01c2432c90c804506ea002c08282a30642062a024c0490a5601b413880e880930124027852b01020f2c0068005079e1b5417183c705ca464a040c04f07960034002823d079e08ac36a8eb1211a0d84851404f80920a3413d86d512c10126024804f07960a341e386b30daa217c832404f8092003400280cd0796002427e84ff0daa217c1298ef9009e03bc7a94049878e00340028049050e0a341da8081010a4ebc044806b102e418437390628113064402283a9091a19441258736810b003400281990015020603780e500da087c078406b89fa228a024c00d000a0f3c0c8821f02f608640d4400d8796012425e83c700d60014251924122a24b7c309800d0e6e123c38580850a91012603583c7076a0f2c0408005123a3f5c8f8852b0282012466a85490212061c1cc4085810a0dca040c0050112020403580bb2482247484a85071e9502ee00280ed011347c4035c12b078e0f2c1b880bb011212f41dc806b042a51441858eed243201641d5814f015a0eec59b8b350ed60a7205dc37103dd02d66418155171902660a7811700d10226095800507120172034c3770ede0c6202ec52b01d900161e58004802300e40444005873e0a3c1da8289078e0a4c39a8733005a359404c8189056a06c402e937d0dd61b94008800502f23ee40b1806881330a4c6b280b3071a0adc04682bd00da0efa047c3890011021e01c82410011020e01680558072000201ec03d00160a4c1488460807b002c145829107a600b401e805500bb002415a81b102fe1acc20f80bd05a1015601e800b0d0a0154148872d01ba44440bf805d20c90156005827f05260a441e9838f06721cbc17792eb0a9200f61e9800b04fe0a2c149802d00aa0e3c19c803d0e5e0bbc0a1403d86ce0e3c7d88faf1f5a3e847d2872f007a47f41408fba80ab00b4005827f05160a4c148818901063ec47d78fa91f423e941aa803d0c863ecc04387cb22b60154159810d1f6e3b1c15685031791021e31f8dff05ba1c52041c02d108e0044817905120b6415c81f8643073a00f41c940699f623a341ae8fae80cb071c27f81cd026a106c06384fa80c701743638053840e084c569404f9d621b6c75640439cae34341b08e42806f395472083611a1500a6005801700520114027880303760ecc41140298016437424787410e6e0edc1254017805a002c0d484fd002e00a48c9808280534d14012401786fa464c9a280b68017002c1bc401182ae05641908b72801700440058017005200040bf80090d66010c05d4029801605d407c80ff006e02fc04d80a2802f0044066800b002e015c01481db003e00de06680f9219202fa014c00b019a00440148017800205fc09486b3024a02ea008c017019a06440c083a306ea064c1e88067012e00440438181076a0e8a00bc0cd001604b490c8065017e03e41bc400b86d204140668145005a0a341d180b505060334096921900d20e4414683a3031e005c00592110bba0d6482240179f620d647d7400b819a0a341d18391031e04b490c80170082002c04782c70dce0bca005c7cb22b620643e780cd025a486403280bf00d2014c04c819f20ee41148198637006e089c11d800b067e054c36180630011063e066812d2432019405f806900a640dc844907d1f6a41241128643007a216c3e587cf1032456c086823b055a0cfc361854108fe13840048bc902a6028c04c800a816b05140168255031e068405a81a320660ba41bc41a3819a0a0c08240b5828a02d20c7c0cd020a0a340c783a283433dec1ac8f7c828b0334082803900020a341d18145031f0de40c0c1a106e9051608280cd00720a341d18001072209741bc819b1f6a05141ed417182ae05645a280ab158505a642382a6829f0d8c010c021062d04ee131852a8043008401c8009029e14ac0b4821302e233945cf825d0ca60874363813b030a0b041818f7082e300e400481690426053c010876705f22e84329821d027631a466e84130e064b8c1758c9282d3008459787671659) (ReplayFast.packedGroup 6 0x173c20780b3036600b42d487b70f761e74448878928c220b408f8021060e083c380944c8057008c00b8fc1198a0014152812b00362c6c05981b30b5a00ac18487b70f3a347c053941c80470364059812b000a006c00b81b3085a00d419087b70f764314a0c879d0f1220340538023054a5074059812b000a006c0d980370c5e00ec7e0840306421dd40168091104e0e5c0108ca1222a083a01dc14f03c60d0c24e8c68806f0c84059812b000a006c0d985e500863f040f18b2f01164c0c1cb86c5220e2c32011c42d016604ac002801b002e06cc190945d00f600d4862880d28321dd401681fd0046010c0f1808b072e2c3412d8033033e00fc8054033825616ac2cf83a500b6183c1a44023806a431440687b70f3a0c8421680231802078c5e6839729ae2f5429d8bf6805304ac002801b163602cc0d9859f1f821ed41648cb280470c7ca754021874a18aa00bc017003f036421d92550f761e2400f800505ea1dbc0188036803f04ac01686c7041d006602b81b8802f04ac002801b005a02cc2cf85a9074e0364106820121862c1c088836306760edc86b800f05a600fc0cf81a9005202c4342826905ce3d1a007c03104c500360a880570c61002e11c8f24800b04ac059800500160ed40c4400b8016003400280010b3e16a41b184b90ab6003400b812b01661c2c05b8044800b003c006800b00ee005c09580b30b3e16a400c91f100761304327855b0aba1c2c6f9838f025602cc0024019801e00340058017025602cc14a874101661c2c05480b71d29003e006800b002e04ac2cf85a90cda221c6b284bb2266156c03a873501a50036005800f001a0084007800d0046002c00b812b003206340f58f19226644d4341873c803302cc007800d0046002c00b812b000236dc00c8f19226644d400f40238016005c09580b3022604bc35680210782034a010c12b23e2221c01d84c10c9e23c2006c00f03c6002c03b8017025602cc0068113025e0d5c35680d323e2221c01d84c10c9e0e3c002c0051f65003600781e3001601dc00b812b0166464c00680e3031201d4356807f1fae36dc7ed856f226606341ef861d0d061304a1682590506527c0e0400d801a06541ab8032801f002c00b812b0042052400780b3001604ac0c4807500fe3f5c8998683076a1cfa010c0170b3e00840b981e1008206340ca802300010106005800d82560032010c021001601dc09586c3181644cc8a8861f0c261a0c38c93452726445c1b182c70a0a130414c4021801604ac01080410d8644cc89a801f22a1010600580170256167c0b981e1001e002c0958fd7004700c403240218016005c0958149003201d403f8fd72266007e3418736803304ac007c195001b47c426083628017005c095802d01660104005800f06c600640f1801f26fa09f40f28149032a47749d780010a860e9402f800d018a055c762401f8032078c020812b005a002c011800f002e1cc48ee814902560104016800b06c6008c39780170e624774059800f0052095c1d2801903c6445c03586408033002c095804101660112007c3630016010400b812b016600840548e95001e078c022400f802e002c020802123ba012400c94d52432007c9fe83a50f561c2c0074049808204ac00580b3264201160998f9680430104095802d0016008c00b859f0b52000439887330ab6407c26383b500f1003e09580b300860084099819c8017010409580b3031201140058363076a02cc00b812b0b3e16a400783371be61c4c92d8741098a052a007c12b016616a4196818d098e0f4a005c363008a04ac05980e31fb6062400b804b025602cc07181890082013c005836709960ed4805873f070e40147ee901f001e4622022c041008a013c03e8081074a0122040c041202901f60208045009e04ac059818901c601f41b1800b874a002c63a873707021d0203ec041008a231c0274065825602cc16d404f825602cc07183d3068e2dec1e74045825602cc02283d3002e01040a54045816604ac2d480451be644dc0244045816604ac0c48017008a012e1da818c808b04ac0598189076a1a3412b93fc8083005c0599193008202dc0f1932103050106020804506c60e940599193002e012c03280d306be02dc990937d0e6a0272025d393009d01060599193002e012c02080170166464c1b18045074a012c2658065016e01ae20f835f016616bc2d6859f03c64d141bd91a51c6e141400182c5119a1d0c0854065802e02cc8c9804b009e078c88b93211185013e05980b6809702cc97a80b6809304ac059859f01c637cc2df801f01850116000812b005a01140cf906c808b02cc0008017025600b40cd804507a60d12022c12b005a067c0d240178166002400b9193046e0d8a00bc009025602cc1b183a5007e005c01e8346802f0d8c09580b300120e9401f801709fa0114397827d0a910116004836309fa04ac05983a5007e005c323802d0046038c24787db0a9100fe000812b0af2359439f4037829e06b401f8131170632cc03980371622078c62786c701b253740e487b70b1a1e746a794d717b20d0c655403f8a560644022803f0105011609582b1029d00fe039814f006e2c4465986c7008a31ec0ba803f1706047ca6e81c90f6e16343ce81d707410116039814f006e11440ee8b82807f02541d981ba806f0774165400d85de)))) (q (q (ReplayFast.packedGroup 6 0x1cfc12e86f3000a00341bf8329280e03a4405801501e6009a006c00100160974011801d055e001415d901d001a0404108401b8002008c39f8741003a0abc0058005057600e40c281491e32011c12e835b131646a4a1b829b023a0ca404980cf022a0bc4000818504ba006c15782bb00520424017802b029d00be000825d0576035c102813c80571afc75d8171079a1a84786402980020abca5f8013014a3ae2013cf0b1dfe065c79e40238d1a0072010c001056100760d4801780020e22005c0010072023a002c00100720014395873f0e761a2c0058009010e0abc0b2823306261bd438c400b80020014395873f223e0c4c00580050e561cfc148827f07c9002e0008039057600140b282cc800b000402a800b000a005c157806d011a00e4010834d23e200bc01e86d5275e084400e402180aa002c00281bd0036118419386d501d200760098f5303a63c2a00bc01700020aec0af80c4802f057c00b401b80020aec01c934f0241005e000800b000a015415d82b10019005677a86e11df1003608486bf014a3bdc11181571d8d002e0008055087a0aec01c823d021e08740ee865308ba0b640e28413119e001e0528014800b0154003818d0002002c00682af00720fa4003807b0b7e131c265815f223e005c9fe81cb023201341c3832d000a0c3c00d8749035a105c0f388888037000415d803907d2015435f86d5029e004c7a98f51066613d411782a90649002e000800d055e0adc0058067223e1a349fe91350999002e0008059056e0034157803901c6133c0058075055644ca005c00100b20aec01c80c101c6002c2488027029d003601c83d30019005e193825b059d003602a80070319002e21e868b0e821cfc328838304da0332003c0010072038c15d8337050a3f6a002c15f217a3932000c005000201444544005802e0014095800100aa084c103800d0166001c074801d1ea5001e095800100aa02cc00280530426081c21f800b082e001a005c12b00020154059800500a6005c109820700164b8c532845d15862b041ca82fe802f0014095800100aa00e40598333087e018c00b8000801b000436a843f001a005e028912c801b1b540008039025602cc00680170036496497188eb07624aec1f083370415006e000812b00aa02cc00280530426081c005803900360624561815904cd006e0008039025602cc97188eb07620cdc424400d8256000402a8005032602cc0298213040e002c01c800d031249641338ac2801b00040958055000a02cc0298213040e003200bc0b300020014095805500a6084c1038017001a496200bc0050256000402a82130166014c103800b1f161c74561800da5ca001a005c0050256000402a80b3090605aa003c76715a1001600083c708c2047419380db000202cc07486d51e4a1b2c08e4001800a02cc00581370256006c2cf80010ede06cc5698007174212ac18e87af16a620bc0ad87b4800f02cc005812b000a006c000876f15a604dc2cf85a91f822d4c055800700be1c2c3ed855b0a0e13f4776400780021dbc059800b000a04dc7e08b530796003406a81e316e204ac00d8ad3113606cc190802d0bca14d46ad87a90f3a212c407839716fe096c00b803f033e1c842b5906d02c24112000c00d000a02cc005813703c604ac00d802d158a2d9c00380f5004200c401f8001033e0b4c00c805f02a2049c1ea8ea88043007c0024007801604ac002801b01662b1409b81e316ce101c0df8b8d0e8e00b40038b830b9a135c18e8cfb168e1ea41a186c900bd001e059800b171a1b1c095800500362b1409b802d000e1724010805f0f1214ec452877d16e5001e005812b000a006c0598ac5026e3f045a380ab063e06fc00680db171a1b1c3a381e316ce213401685e5195e1ea43d7889d10961f643be823516e614ec02f85350d92136428b825b002e00fc2b687210ad6001c8224021801604ac01680b30bca16a42c685c90a3a017c0cf870b292d003600580b300460a5c01186e5001a0014059800b026e04ac00d802d0bca1dbc569862f08062e847e08b53015621f4083858d0b921e5c3cc805f106a1e7401080fa8047003400280b3001604dc0f1812b00361794011876f06422b4c5b8822117423f048818b528047078c005812b000a006c05985e5158a2d9c203863b17063f045a3831f2205003600280b3001604dc095801b005a06cc1d3876f158a003400fc00f035100360f18b6700623f0410782d3168e20dc02f80ab0cf9002e0958005003602cc00680e90daa002c1d3820d0402036407e8f3b00220cac0078fc10351002e00f80b3001a226c0958005003606cc36a80e900160284792400b801a008c059889b0256001400d81b30daa03a400540238052008c059812b000a006c0d9800d02ce179444d81f10f761e243db879d095600ec059889b0daa03a4095802d0eea0984620820f074a46ea014c023016604ac002801b036600340b385e5113607c43db879d00523f04255803a804702cc0958005003606cc006889b01d2232a00bc09500650036059812b000a006c00b81b30bca03640118b1b001a2f8418f80ab081638b2006c12b000a006c00b8023163602cc0d9859f001a32cc1b7869b0d421ed4662400d80460364059812b000a006c00b81b30bca3f04662802b006e07b40068308806f04ac002801b1636) (ReplayFast.packedGroup 4 0xc6c3dd90c5014e00c43cd8789101a053c8fd8139042e300462083f718ed004e002802d06420044003817b00860b840a78013066a032c06c813702f64f6492280430052054405685cd09560e6c3d787ad0f3a20bc075880f05be00cc23a80f7034e047c091836d00d1004e002802d0642053c008800709560cd43ce80cb0026203c9ec80330051005600282e10059004600280110a91002e00582f5003500460028363005a0664036813a800f0014016819900da01bc2d082bf001200440b78015000e199a019c403067900460398021002100ae0158c24805f01a4004814f01be026406488551dd100ae3b38c2280531dbc17d40278a560182011c68d076a0cba00eccfb258206aa000c001086900660e3801880370f646624007800207e41ef81f700e20914073809b039a21640ae8007078605dc0a640198492000a00ac16f00310036000809e801708041b7400780ae06d2002c3c7000205dca6f800100461cfc0068005003a01fc1a082af007209ac0038807019608f4a29818903961c9c0098749035a105c0f940078002003400d801d055e002c00282bb0072005422081dd0ca611849e88329000d005644b85970daa3d4c0508243015a3aea006c00d003a002c00d835303790036000801d055e0aec006930701890036005801b0046)) (q (ReplayFast.packedGroup 3 0x6c00e81ab081e20a46628c810d8e000200dc537029e173426b80050dba1a8400d8c8100021ea40ea81d9023e074423e4001800a227441a800080330014001817b0086053c2e684d701be06fc034888b0f521ebc44e8835105e008c1a5933d198a320436e87470bea14cc000400b802a001401680070022004c001817b032214ac01383bf005d000e1708005026e17dc06c814f00160f5c17a80430056000c18f86e517c24c0c00c883f0f7e0c22001c005198a04dc06c802900062f848fd9323279500a60028137027e02d41a880a7015e0fdc5f040138022001c002876f06421dd40098137066210b401a80d910f2) (q (ReplayFast.packedGroup 2 0xb7c3a38745106633143d984aa800700040d680170aca000c003801f0049001e0d6800501ca01a40378043057e09ca001c007025a000a003c01700ba003c001c017035a053c002806f008602b40728009008e0afc76b40018042001401680070022004c001817b008600540a780df09ae002c00c85371082) (ReplayFast.packedGroup 1 0xd035a00140728069002e053c2dd806f0086000429a85ef000e03243468002800f135c05681bf0eae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32739 : (runProg 6 (evenMask 217) (s32739,get4 s32739 0) p32739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  intro h8 h39 h44 h56 h64 h72 h80 h84 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R Z7441 u80 80),(R u1 Z3 1)⟩,⟨(R u8 Z779 8),Z4651,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u29 Z1502 29),(R Z5508 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z6468 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z152 8),Z3829,(R (R Z7750 u44 44) u108 108),(R u8 Z152 8)⟩,⟨(R u84 Z1026 84),Z4992,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1749,Z5661,Z1749,Z1749⟩,⟨(R (R Z2652 u20 20) u60 60),Z6753,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z370 8),Z4163,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1193,Z5122,Z1193,Z1193⟩,⟨Z1964,Z5982,Z1964,Z1964⟩,⟨Z2946,Z7049,Z2946,Z2946⟩⟩,⟨⟨Z557,(R Z4418 u127 127),Z557,Z557⟩,⟨Z1396,Z5258,Z1396,Z1396⟩,⟨(R Z2238 u108 108),Z6228,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3324,(R (R (R Z7265 u40 40) u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R (R (R Z7469 u44 44) u80 80) u108 108),(R u65 Z29 65)⟩,⟨(R u8 Z795 8),(R Z4708 u127 127),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u93 Z1535 93),Z5537,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),Z6524,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R (R Z7818 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1042,(R Z5020 u127 127),Z1042,Z1042⟩,⟨Z1811,(R Z5707 u127 127),Z1811,Z1811⟩,⟨(R u56 Z2748 56),(R (R Z6822 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z471,Z4203,Z471,Z471⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5152,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R (R u39 Z2000 39) u40 40),Z6052,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R Z3023 u60 60),(R Z7076 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z577,(R Z4466 u127 127),Z577,Z577⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5284 u127 127),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),(R Z6303 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3405,(R (R Z7313 u44 44) u108 108),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R (R Z7581 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z922 84),Z4927,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1582 93),(R Z5586 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),(R (R Z6574 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z295 u72 72),Z4078,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1121,Z5060,Z1121,Z1121⟩,⟨Z1851,Z5745,Z1851,Z1851⟩,⟨Z2785,(R Z6902 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z503,Z4235,Z503,Z503⟩,⟨Z1309,(R Z5192 u127 127),Z1309,Z1309⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7124,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4519,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5429,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2332 45),(R Z6334 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3488,(R Z7399 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R (R Z7667 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u84 Z971 84),Z4967,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5615,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2588 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z4122,Z343,Z343⟩,⟨Z1155,Z5095,Z1155,Z1155⟩,⟨Z1924,(R Z5806 u127 127),Z1924,Z1924⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6971,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z536,Z4350,Z536,Z536⟩,⟨Z1356,Z5230,Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6150,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3209,(R Z7188 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z719 u80 80),Z4563,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5463 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),(R Z6418 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3538,(R Z7418 u80 80),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R (R Z7453 u40 40) u80 80),(R u1 Z11 1)⟩,⟨Z783,(R Z4670 u127 127),Z783,Z783⟩,⟨(R u29 Z1507 29),Z5514,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6477,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z175 84),Z3861,(R (R Z7776 u44 44) u108 108),(R u84 Z175 84)⟩,⟨(R u84 Z1030 84),(R Z5001 u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1759,Z5667,Z1759,Z1759⟩,⟨(R u124 Z2668 124),Z6768,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R u8 Z378 8) u40 40),Z4170,(R (R u8 Z378 8) u40 40),(R (R u8 Z378 8) u40 40)⟩,⟨Z1198,Z5128,Z1198,Z1198⟩,⟨Z1971,(R (R Z6001 u44 44) u108 108),Z1971,Z1971⟩,⟨(R u124 Z2983 124),(R Z7060 u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z561,Z4427,Z561,Z561⟩,⟨Z1407,Z5263,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6256,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,(R (R Z7275 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R Z7475 u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4904,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5546,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R Z6539 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3886,(R (R Z7824 u44 44) u108 108),(R u8 Z259 8)⟩,⟨(R u93 Z1083 93),(R Z5028 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,(R Z5716 u127 127),Z1815,Z1815⟩,⟨Z2754,(R (R Z6849 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z486,Z4211,Z486,Z486⟩,⟨(R u84 Z1238 84),Z5159,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6064,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u124 Z3034 124),(R Z7080 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z587 u44 44),Z4471,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1442,(R Z5297 u127 127),Z1442,Z1442⟩,⟨(R u109 Z2318 109),(R Z6308 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3451,(R (R Z7336 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R (R Z7612 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z927,Z4935,Z927,Z927⟩,⟨(R Z1604 u127 127),Z5596,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2552 113),Z6596,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4083,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1134,Z5064,Z1134,Z1134⟩,⟨Z1860,Z5759,Z1860,Z1860⟩,⟨(R u56 Z2796 56),Z6927,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z508,Z4248,Z508,Z508⟩,⟨Z1322,Z5212,Z1322,Z1322⟩,⟨(R Z2159 u44 44),Z6114,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7141,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4530,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1458 124),Z5438,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2336 45),(R Z6344 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,(R (R Z7403 u40 40) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R (R Z7671 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z982,Z4973,Z982,Z982⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5624 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z6668,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4134,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1167,(R Z5101 u127 127),Z1167,Z1167⟩,⟨(R Z1945 u40 40),Z5845,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 Z2853 56),(R (R Z6994 u44 44) u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z542,Z4363,Z542,Z542⟩,⟨Z1362,Z5237,Z1362,Z1362⟩,⟨Z2209,Z6156,Z2209,Z2209⟩,⟨(R u64 Z3267 64),(R Z7192 u80 80),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z724,(R Z4585 u127 127),Z724,Z724⟩,⟨(R u93 Z1489 93),(R Z5472 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6434,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3563,(R Z7424 u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7457 u80 80),(R u65 Z21 65)⟩,⟨Z787,(R Z4690 u127 127),Z787,Z787⟩,⟨(R u93 Z1527 93),Z5522,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6500,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3874,(R (R (R Z7797 u40 40) u44 44) u108 108),Z182⟩,⟨(R u84 Z1034 84),Z5006,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1763,Z5678,Z1763,Z1763⟩,⟨(R u113 Z2708 113),(R Z6782 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1203,Z5139,Z1203,Z1203⟩,⟨Z1975,Z6008,Z1975,Z1975⟩,⟨(R u124 Z2987 124),(R Z7068 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z565,Z4435,Z565,Z565⟩,⟨Z1411,Z5270,Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6276,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R Z7296 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R (R Z7515 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z883,Z4910,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5557,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z6546,Z2522,Z2522⟩⟩,⟨⟨Z267,Z4055,Z267,Z267⟩,⟨Z1102,Z5042,Z1102,Z1102⟩,⟨Z1822,Z5723,Z1822,Z1822⟩,⟨Z2777,(R (R Z6865 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z492,Z4216,Z492,Z492⟩,⟨(R u29 Z1267 29),Z5172,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6080,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3082 124),Z7102,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z599,Z4487,Z599,Z599⟩,⟨(R u124 Z1446 124),(R Z5306 u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2323 109),(R Z6316 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,(R (R Z7363 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R (R Z7636 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R Z957 u20 20),Z4954,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u64 Z1624 64),Z5601,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2556 113),(R Z6613 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z305 8),Z4095,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1142,Z5071,Z1142,Z1142⟩,⟨(R Z1868 u108 108),Z5777,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6935 u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z512,Z4314,Z512,Z512⟩,⟨Z1332,Z5220,Z1332,Z1332⟩,⟨Z2170,Z6126,Z2170,Z2170⟩,⟨(R u64 Z3169 64),(R (R Z7153 u44 44) u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z682,Z4535,Z682,Z682⟩,⟨(R u29 Z1471 29),Z5449,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),Z6378,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3506,(R Z7408 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R (R Z7712 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u84 Z1018 84),Z4979,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5642 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),Z6704,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z355 8),Z4146,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1173,Z5109,Z1173,Z1173⟩,⟨(R Z1950 u40 40),(R Z5856 u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2895 49),(R Z7012 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z546,Z4379,Z546,Z546⟩,⟨Z1374,(R Z5246 u127 127),Z1374,Z1374⟩,⟨Z2215,(R Z6174 u80 80),Z2215,Z2215⟩,⟨(R u64 Z3274 64),(R Z7198 u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z748,Z4595,Z748,Z748⟩,⟨(R u93 Z1493 93),Z5479,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6452,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3570,(R Z7430 u80 80),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R (R Z7463 u40 40) u80 80),(R u65 Z25 65)⟩,⟨(R u8 Z791 8),Z4703,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u93 Z1531 93),Z5532,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6512,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R (R (R Z7801 u40 40) u44 44) u108 108),(R u1 Z195 1)⟩,⟨(R u84 Z1038 84),Z5014,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1773,Z5696,Z1773,Z1773⟩,⟨Z2731,(R Z6789 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),Z4194,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5146,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u39 Z1994 39),Z6024,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2997,(R Z7072 u80 80),Z2997,Z2997⟩⟩,⟨⟨Z570,Z4451,Z570,Z570⟩,⟨Z1416,(R Z5276 u127 127),Z1416,Z1416⟩,⟨(R u45 Z2306 45),(R Z6296 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3393,(R Z7301 u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R (R Z7547 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z906 u20 20),Z4919,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1568 29),Z5575,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),Z6556,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z291,Z4070,Z291,Z291⟩,⟨Z1116,(R Z5050 u127 127),Z1116,Z1116⟩,⟨Z1845,(R Z5737 u127 127),Z1845,Z1845⟩,⟨(R Z2781 u120 120),(R Z6893 u40 40),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z499,Z4227,Z499,Z499⟩,⟨(R u93 Z1292 93),Z5181,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z6088,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7113,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4511 u127 127),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u84 Z1450 84),Z5421,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2328 109),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,(R (R Z7379 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R Z7652 u40 40),(R u1 Z91 1)⟩,⟨Z962,Z4960,Z962,Z962⟩,⟨(R Z1653 u80 80),(R Z5607 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2576 49),(R (R Z6634 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z4117 u127 127),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1146,Z5090,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5788 u127 127),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6940 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z522,Z4332,Z522,Z522⟩,⟨Z1350,Z5224,Z1350,Z1350⟩,⟨Z2182,(R Z6138 u40 40),Z2182,Z2182⟩,⟨(R Z3205 u128 128),Z7163,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z695,Z4548,Z695,Z695⟩,⟨(R u29 Z1477 29),Z5455,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z6408,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3531,(R Z7414 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z139,Z3799,(R (R (R Z7741 u40 40) u44 44) u108 108),Z139⟩,⟨(R u84 Z1022 84),Z4986,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1729,Z5653,Z1729,Z1729⟩,⟨(R u113 Z2616 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z361 8),Z4154,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1181,Z5116,Z1181,Z1181⟩,⟨Z1960,Z5907,Z1960,Z1960⟩,⟨(R u113 Z2933 113),(R (R Z7018 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,Z4402,Z551,Z551⟩,⟨Z1381,Z5251,Z1381,Z1381⟩,⟨Z2232,Z6192,Z2232,Z2232⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (R Z7241 u44 44) u108 108),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4616,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1498 93),Z5497,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),Z6460,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3581,(R (R Z7436 u40 40) u80 80),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R Z7444 u80 80),(R u1 Z5 1)⟩,⟨Z780,Z4655,Z780,Z780⟩,⟨(R u29 Z1503 29),Z5509,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2457 u40 40) u44 44),Z6470,(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩⟩,⟨⟨(R u8 Z154 8),Z3830,(R (R Z7751 u44 44) u108 108),(R u8 Z154 8)⟩,⟨(R u84 Z1027 84),Z4993,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1751,(R Z5662 u127 127),Z1751,Z1751⟩,⟨(R u124 Z2662 124),(R (R Z6757 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z374 8),Z4166,(R u8 Z374 8),(R u8 Z374 8)⟩,⟨Z1195,Z5125,Z1195,Z1195⟩,⟨Z1966,Z5984,Z1966,Z1966⟩,⟨Z2965,(R Z7053 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z558,(R Z4420 u127 127),Z558,Z558⟩,⟨Z1402,Z5259,Z1402,Z1402⟩,⟨(R Z2239 u108 108),(R Z6234 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3325,(R (R Z7272 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,(R (R (R Z7470 u44 44) u80 80) u108 108),(R u65 Z30 65)⟩,⟨(R u8 Z797 8),(R Z4730 u127 127),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1536 93),Z5540,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2514 113),Z6528,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R (R Z7819 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),Z5022,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1812 u103 103),Z5710,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2749 56),Z6825,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z472,Z4206,Z472,Z472⟩,⟨(R u84 Z1228 84),Z5155,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R u39 Z2001 39) u40 40),Z6054,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u124 Z3028 124),(R Z7077 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z579,(R Z4467 u127 127),Z579,Z579⟩,⟨(R (R Z1439 u20 20) u60 60),Z5292,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R Z6305 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3427,Z7323,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R (R Z7590 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z923 84),Z4928,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1590 93),Z5587,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4079,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1125,Z5061,Z1125,Z1125⟩,⟨Z1854,(R Z5746 u127 127),Z1854,Z1854⟩,⟨(R Z2786 u120 120),Z6913,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z504,Z4236,Z504,Z504⟩,⟨Z1310,Z5208,Z1310,Z1310⟩,⟨Z2156,(R Z6110 u80 80),Z2156,Z2156⟩,⟨Z3105,(R (R Z7130 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4520,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1455 124),(R Z5430 u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2333 45),(R Z6336 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3489,(R Z7400 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R (R Z7668 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z972 84),Z4968,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5616 u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2589 49),Z6656,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4123,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1158,Z5096,Z1158,Z1158⟩,⟨Z1930,(R Z5810 u127 127),Z1930,Z1930⟩,⟨(R u56 Z2847 56),(R Z6974 u40 40),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z537,Z4351,Z537,Z537⟩,⟨Z1357,Z5233,Z1357,Z1357⟩,⟨(R Z2188 u108 108),Z6153,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z3216 64),(R Z7189 u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4568,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),Z5467,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3540,(R Z7419 u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R (R (R Z7454 u44 44) u80 80) u108 108),(R u1 Z18 1)⟩,⟨Z784,(R Z4671 u127 127),Z784,Z784⟩,⟨(R u29 Z1508 29),Z5516,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6478,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z176,Z3866,(R (R Z7777 u44 44) u108 108),Z176⟩,⟨(R u84 Z1031 84),Z5002,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1760,Z5670,Z1760,Z1760⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6770,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R u8 Z379 8) u40 40),Z4171,(R (R u8 Z379 8) u40 40),(R (R u8 Z379 8) u40 40)⟩,⟨Z1199,Z5133,Z1199,Z1199⟩,⟨Z1972,(R (R Z6002 u44 44) u108 108),Z1972,Z1972⟩,⟨(R u124 Z2984 124),(R (R Z7061 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z562,Z4428,Z562,Z562⟩,⟨Z1408,Z5266,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6260,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,(R (R Z7276 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R Z7479 u80 80),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4906,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5549,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),(R (R Z6541 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4050,(R (R Z7825 u44 44) u108 108),(R u8 Z261 8)⟩,⟨Z1091,Z5037,Z1091,Z1091⟩,⟨(R Z1817 u103 103),Z5718,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2768,(R (R (R Z6856 u40 40) u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z488,Z4212,Z488,Z488⟩,⟨(R (R Z1251 u72 72) u120 120),Z5160,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6066,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3035 124),Z7091,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4475,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u124 Z1443 124),Z5301,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),(R Z6310 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3452,Z7339,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R (R Z7613 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z929,(R Z4936 u127 127),Z929,Z929⟩,⟨Z1606,(R Z5597 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2553 113),(R (R (R Z6601 u40 40) u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z4086,Z300,Z300⟩,⟨Z1137,Z5066,Z1137,Z1137⟩,⟨Z1863,(R Z5760 u127 127),Z1863,Z1863⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6932 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z509,(R Z4250 u127 127),Z509,Z509⟩,⟨Z1323,Z5213,Z1323,Z1323⟩,⟨(R Z2160 u44 44),Z6118,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7145 u40 40) u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4531,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5441,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2337 45),Z6350,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3500,(R (R (R Z7404 u44 44) u80 80) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R (R Z7690 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z988,Z4974,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5636,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z6676,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4138,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1169,Z5103,Z1169,Z1169⟩,⟨(R Z1946 u40 40),(R Z5846 u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (R Z7002 u44 44) u108 108),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z543,(R Z4366 u127 127),Z543,Z543⟩,⟨Z1368,Z5240,Z1368,Z1368⟩,⟨(R Z2210 u44 44),Z6164,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 Z3268 64),(R Z7193 u80 80),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z745,(R Z4587 u127 127),Z745,Z745⟩,⟨(R u93 Z1490 93),Z5474,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z6436,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3564,(R Z7425 u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7459 u80 80),(R u65 Z22 65)⟩,⟨(R u8 Z788 8),(R Z4691 u127 127),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u93 Z1528 93),Z5527,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R (R Z6506 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3875,(R (R (R Z7798 u40 40) u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z1035 84),Z5007,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1765,(R Z5679 u127 127),Z1765,Z1765⟩,⟨(R u113 Z2713 113),(R (R Z6785 u40 40) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4186 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1204 8),Z5141,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1976,Z6012,Z1976,Z1976⟩,⟨(R u124 Z2988 124),(R Z7069 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z566,Z4442,Z566,Z566⟩,⟨Z1412,Z5271,Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6280,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3355,(R Z7297 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,(R (R Z7532 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z900,Z4911,Z900,Z900⟩,⟨(R u29 Z1565 29),(R Z5558 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z6548,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z4056,Z281,Z281⟩,⟨Z1107,Z5045,Z1107,Z1107⟩,⟨Z1828,(R Z5724 u127 127),Z1828,Z1828⟩,⟨Z2778,(R (R Z6867 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z496,Z4218,Z496,Z496⟩,⟨(R u93 Z1281 93),Z5173,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z6081,Z2083,Z2083⟩,⟨(R u124 Z3087 124),Z7107,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4495,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u84 Z1447 84),(R Z5312 u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2324 109),(R (R Z6318 u40 40) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,(R (R (R Z7370 u40 40) u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z7637,Z88⟩,⟨(R Z958 u20 20),Z4955,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u64 Z1625 64),Z5602,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2557 113),(R Z6614 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z306 8),Z4103,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1143,(R Z5072 u127 127),Z1143,Z1143⟩,⟨(R Z1869 u108 108),(R Z5778 u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6937 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z516,Z4318,Z516,Z516⟩,⟨Z1341,(R Z5221 u127 127),Z1341,Z1341⟩,⟨Z2171,Z6130,Z2171,Z2171⟩,⟨(R u64 Z3170 64),(R (R Z7154 u44 44) u108 108),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z692,Z4536,Z692,Z692⟩,⟨(R u29 Z1472 29),Z5452,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),Z6386,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3527,(R Z7411 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R (R Z7713 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u84 Z1019 84),Z4980,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5645,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6723 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4147,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1177,Z5110,Z1177,Z1177⟩,⟨Z1951,(R Z5862 u127 127),Z1951,Z1951⟩,⟨(R u113 Z2921 113),(R Z7014 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z547,Z4384,Z547,Z547⟩,⟨Z1375,Z5247,Z1375,Z1375⟩,⟨Z2229,Z6182,Z2229,Z2229⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z7199 u80 80),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z750,Z4599,Z750,Z750⟩,⟨(R u93 Z1495 93),(R Z5480 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6454,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3572,(R Z7431 u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R (R Z7464 u40 40) u80 80),(R u65 Z26 65)⟩,⟨(R u8 Z792 8),Z4704,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u93 Z1532 93),Z5533,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6516,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R Z7803 u40 40),(R u65 Z221 65)⟩,⟨(R u84 Z1039 84),Z5015,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1789,(R Z5697 u127 127),Z1789,Z1789⟩,⟨Z2734,(R Z6790 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z452 65),Z4198,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u8 Z1215 8),(R Z5147 u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u39 Z1996 39),Z6030,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2999,(R Z7073 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z571,Z4452,Z571,Z571⟩,⟨Z1419,Z5279,Z1419,Z1419⟩,⟨(R u45 Z2310 45),(R Z6300 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3395,(R Z7302 u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R (R Z7548 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R Z907 u20 20),(R Z4920 u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1569 29),(R Z5576 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),Z6564,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z292,Z4071,Z292,Z292⟩,⟨Z1117,(R Z5056 u127 127),Z1117,Z1117⟩,⟨Z1847,Z5738,Z1847,Z1847⟩,⟨(R Z2782 u120 120),(R (R Z6894 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z500,Z4230,Z500,Z500⟩,⟨(R u93 Z1293 93),(R Z5182 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6092,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7114,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4515,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1451,Z5422,Z1451,Z1451⟩,⟨Z2329,(R Z6326 u80 80),Z2329,Z2329⟩,⟨Z3464,(R (R Z7380 u44 44) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R (R Z7653 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u84 Z967 84),Z4961,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1654 u128 128),Z5610,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2577 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R Z4118 u127 127),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1147,Z5091,Z1147,Z1147⟩,⟨(R u109 Z1905 109),Z5797,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2841 56),(R Z6941 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z525,Z4336,Z525,Z525⟩,⟨Z1353,Z5225,Z1353,Z1353⟩,⟨(R Z2183 u108 108),(R (R Z6142 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3206 u128 128),(R Z7173 u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z696,(R Z4550 u127 127),Z696,Z696⟩,⟨(R u29 Z1478 29),Z5458,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2361 109),Z6412,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3533,(R (R Z7415 u40 40) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z141,Z3800,(R Z7743 u40 40),Z141⟩,⟨(R u84 Z1023 84),Z4989,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1735,Z5654,Z1735,Z1735⟩,⟨(R u113 Z2617 113),Z6743,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z364 8),Z4155,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1182,Z5117,Z1182,Z1182⟩,⟨Z1961,Z5954,Z1961,Z1961⟩,⟨(R u113 Z2934 113),(R (R Z7020 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,Z4403,Z554,Z554⟩,⟨Z1383,Z5253,Z1383,Z1383⟩,⟨Z2235,(R (R Z6208 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3317,(R (R Z7250 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z774 u80 80),(R Z4618 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5498 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R Z6462 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3582,(R (R (R Z7437 u44 44) u80 80) u108 108),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R (R (R Z7446 u44 44) u80 80) u108 108),(R u1 Z9 1)⟩,⟨Z781,Z4666,Z781,Z781⟩,⟨(R u29 Z1505 29),Z5510,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6472,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z159 8),Z3855,(R (R Z7752 u44 44) u108 108),(R u8 Z159 8)⟩,⟨(R u84 Z1028 84),Z4997,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1755,Z5663,Z1755,Z1755⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6764 u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z4167,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1196,(R Z5126 u127 127),Z1196,Z1196⟩,⟨Z1967,Z5988,Z1967,Z1967⟩,⟨(R u124 Z2973 124),Z7056,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z559,Z4422,Z559,Z559⟩,⟨Z1405,Z5261,Z1405,Z1405⟩,⟨(R Z2240 u108 108),Z6238,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3328,(R (R Z7273 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R (R (R Z7471 u44 44) u80 80) u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4731 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1552,(R Z5541 u127 127),Z1552,Z1552⟩,⟨(R u113 Z2515 113),(R Z6537 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3884,(R (R Z7821 u44 44) u108 108),Z244⟩,⟨(R u93 Z1070 93),Z5023,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),Z5712,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2750 56),(R (R Z6832 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z475,Z4207,Z475,Z475⟩,⟨Z1229,(R Z5156 u127 127),Z1229,Z1229⟩,⟨(R (R u39 Z2002 39) u40 40),Z6055,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u124 Z3029 124),(R Z7078 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z582,(R Z4468 u127 127),Z582,Z582⟩,⟨Z1440,Z5293,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R Z6306 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,(R (R Z7325 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R (R Z7598 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z924 84),Z4931,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1591 93),Z5588,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),Z6580,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4080,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1131,Z5062,Z1131,Z1131⟩,⟨Z1856,(R Z5752 u127 127),Z1856,Z1856⟩,⟨Z2787,(R Z6917 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z506,Z4246,Z506,Z506⟩,⟨Z1315,Z5210,Z1315,Z1315⟩,⟨(R Z2157 u44 44),(R Z6111 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7133,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4526,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u84 Z1456 84),Z5433,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2334 45),(R Z6338 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3495,(R Z7401 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R (R Z7669 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z979,Z4969,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5618,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z6660,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4124,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1160,Z5097,Z1160,Z1160⟩,⟨Z1931,(R Z5816 u127 127),Z1931,Z1931⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (R Z6975 u44 44) u108 108),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z539,Z4352,Z539,Z539⟩,⟨Z1359,(R Z5234 u127 127),Z1359,Z1359⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,⟨Z3237,(R Z7190 u80 80),Z3237,Z3237⟩⟩,⟨⟨(R Z721 u80 80),Z4582,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),Z5468,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6428,Z2382,Z2382⟩,⟨Z3542,(R Z7420 u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7455 u80 80),(R u65 Z19 65)⟩,⟨(R u8 Z785 8),(R Z4672 u127 127),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u29 Z1509 29),Z5519,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6479,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z177 84),Z3868,(R (R Z7778 u44 44) u108 108),(R u84 Z177 84)⟩,⟨(R u84 Z1032 84),Z5003,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1761,(R Z5671 u127 127),Z1761,Z1761⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6772 u44 44) u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4182,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1200,(R Z5137 u127 127),Z1200,Z1200⟩,⟨Z1973,(R (R Z6004 u44 44) u108 108),Z1973,Z1973⟩,⟨(R u124 Z2985 124),Z7063,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z563,Z4431,Z563,Z563⟩,⟨Z1409,(R Z5267 u127 127),Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,(R Z7294 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,(R Z7480 u80 80),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4907,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5550 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4051,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1095,Z5040,Z1095,Z1095⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨Z2769,(R (R Z6863 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z489,Z4214,Z489,Z489⟩,⟨Z1254,Z5163,Z1254,Z1254⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6070 u40 40),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3051 u127 127),Z7096,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4476,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u84 Z1444 84),(R Z5302 u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2320 109),(R Z6312 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3454,(R (R Z7346 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R (R Z7614 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z934,Z4952,Z934,Z934⟩,⟨(R u64 Z1613 64),Z5598,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2554 113),(R (R (R Z6602 u40 40) u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4087,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1138,Z5067,Z1138,Z1138⟩,⟨(R Z1865 u108 108),Z5772,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u39 Z2807 39),(R Z6933 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z510,(R Z4251 u127 127),Z510,Z510⟩,⟨Z1329,Z5215,Z1329,Z1329⟩,⟨Z2161,Z6120,Z2161,Z2161⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7148 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4533,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5442 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z6354,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3503,(R Z7406 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R (R Z7698 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u84 Z1016 84),Z4977,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5637 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),Z6680,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4142,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1170,Z5104,Z1170,Z1170⟩,⟨(R Z1947 u40 40),(R Z5852 u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R (R Z7009 u40 40) u44 44) u108 108),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z544,Z4370,Z544,Z544⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨(R Z2211 u44 44),Z6170,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z746,(R Z4588 u127 127),Z746,Z746⟩,⟨(R u93 Z1491 93),Z5475,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6440,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3566,(R (R Z7426 u40 40) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R (R (R Z7461 u40 40) u44 44) u80 80) u108 108),(R u65 Z23 65)⟩,⟨Z789,(R Z4692 u127 127),Z789,Z789⟩,⟨(R u93 Z1529 93),Z5530,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3876,(R (R (R Z7799 u40 40) u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z1036 84),Z5010,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u39 Z1770 39),Z5691,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2714 113),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4187 u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 Z1205 56),Z5142,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1989 39),Z6014,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2990,(R Z7070 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z567,Z4446,Z567,Z567⟩,⟨Z1413,Z5272,Z1413,Z1413⟩,⟨(R u45 Z2304 45),Z6288,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3357,(R Z7298 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R (R (R Z7539 u40 40) u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z901,Z4912,Z901,Z901⟩,⟨(R u29 Z1566 29),Z5567,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),Z6552,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z282,Z4062,Z282,Z282⟩,⟨Z1108,(R Z5046 u127 127),Z1108,Z1108⟩,⟨Z1834,Z5733,Z1834,Z1834⟩,⟨Z2779,Z6884,Z2779,Z2779⟩⟩,⟨⟨Z497,Z4219,Z497,Z497⟩,⟨(R u93 Z1286 93),Z5176,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z6082,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3093 124),(R Z7110 u40 40),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4507,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5419,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2325 109),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R (R Z7377 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,Z7638,(R u1 Z89 1)⟩,⟨(R Z959 u20 20),Z4956,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1627,Z5603,Z1627,Z1627⟩,⟨(R u113 Z2558 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4114,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨Z1144,Z5088,Z1144,Z1144⟩,⟨(R Z1870 u108 108),Z5781,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6938 u40 40) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z518,Z4326,Z518,Z518⟩,⟨Z1343,Z5222,Z1343,Z1343⟩,⟨Z2179,Z6132,Z2179,Z2179⟩,⟨Z3183,(R (R Z7156 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z693,Z4546,Z693,Z693⟩,⟨(R u29 Z1474 29),(R Z5453 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),Z6401,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3528,(R Z7412 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R (R Z7714 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u84 Z1020 84),Z4981,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1712,(R Z5646 u127 127),Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z6726,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z358 8),Z4148,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1178,Z5113,Z1178,Z1178⟩,⟨Z1954,(R Z5868 u127 127),Z1954,Z1954⟩,⟨(R u113 Z2927 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z548,Z4386,Z548,Z548⟩,⟨Z1376,Z5248,Z1376,Z1376⟩,⟨Z2230,Z6184,Z2230,Z2230⟩,⟨(R u64 (R u56 Z3279 56) 64),Z7227,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4603,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1496 93),Z5489,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6456,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3575,(R Z7434 u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R (R Z7465 u40 40) u80 80),(R u65 Z27 65)⟩,⟨Z793,(R Z4706 u127 127),Z793,Z793⟩,⟨(R u93 Z1533 93),Z5535,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6518,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R Z7804 u40 40),(R u65 Z226 65)⟩,⟨(R u84 Z1040 84),Z5016,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1799,Z5700,Z1799,Z1799⟩,⟨(R u56 Z2738 56),Z6809,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z455,Z4200,Z455,Z455⟩,⟨(R u56 Z1216 56),Z5150,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R u39 Z1998 39) u40 40),Z6036,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z3018,(R (R Z7074 u40 40) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z573,Z4462,Z573,Z573⟩,⟨Z1425,Z5280,Z1425,Z1425⟩,⟨(R u45 Z2312 45),(R Z6301 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3397,(R Z7303 u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R (R Z7550 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z920 84),Z4923,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),Z5579,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R Z6570 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z293,Z4074,Z293,Z293⟩,⟨Z1118,Z5058,Z1118,Z1118⟩,⟨Z1848,Z5741,Z1848,Z1848⟩,⟨(R Z2783 u120 120),Z6896,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z501,Z4231,Z501,Z501⟩,⟨Z1304,Z5185,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z6096,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7121 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z618,Z4516,Z618,Z618⟩,⟨(R u124 Z1452 124),Z5425,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2330 45),(R Z6328 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3465,(R (R Z7381 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R (R (R Z7660 u40 40) u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u84 Z968 84),Z4964,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5611,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2578 49),(R (R Z6640 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4119 u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1148,Z5092,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R Z5801 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6942 u80 80),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z531,Z4342,Z531,Z531⟩,⟨Z1354,Z5228,Z1354,Z1354⟩,⟨(R Z2184 u108 108),(R (R Z6144 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3207 u128 128),Z7177,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z714,(R Z4551 u127 127),Z714,Z714⟩,⟨(R u29 Z1483 29),Z5459,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),Z6414,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3534,(R (R (R Z7416 u44 44) u80 80) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3823,(R (R Z7748 u44 44) u108 108),(R u8 Z146 8)⟩,⟨(R u84 Z1024 84),(R Z4990 u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1736,Z5657,Z1736,Z1736⟩,⟨Z2626,Z6744,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z365 8),Z4156,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1184,Z5118,Z1184,Z1184⟩,⟨Z1962,(R Z5970 u80 80),Z1962,Z1962⟩,⟨(R u113 Z2939 113),(R Z7038 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z555,Z4404,Z555,Z555⟩,⟨Z1389,Z5256,Z1389,Z1389⟩,⟨(R Z2236 u108 108),Z6212,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3319,(R (R Z7258 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z776,(R Z4619 u127 127),Z776,Z776⟩,⟨Z1500,Z5501,Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R Z6464 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3585,(R Z7438 u80 80),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3595,(R Z7448 u80 80),(R u1 Z10 1)⟩,⟨(R u8 Z782 8),Z4667,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u29 Z1506 29),Z5512,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6476,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3857,(R (R (R Z7769 u40 40) u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R u84 Z1029 84),Z5000,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1756,Z5666,Z1756,Z1756⟩,⟨(R u84 Z2664 84),Z6766,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),Z4169,(R (R u8 Z377 8) u40 40),(R (R u8 Z377 8) u40 40)⟩,⟨Z1197,Z5127,Z1197,Z1197⟩,⟨Z1969,Z5992,Z1969,Z1969⟩,⟨(R u124 Z2976 124),Z7057,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z560,Z4426,Z560,Z560⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨Z3333,(R (R Z7274 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R (R (R Z7472 u44 44) u80 80) u108 108),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4732 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5545,Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R Z6538 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3885,(R (R Z7823 u44 44) u108 108),Z247⟩,⟨(R u93 Z1082 93),Z5027,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1814 u103 103),Z5715,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2752,(R (R Z6841 u44 44) u108 108),Z2752,Z2752⟩⟩,⟨⟨Z478,Z4210,Z478,Z478⟩,⟨(R u84 Z1232 84),Z5158,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2067,Z6062,Z2067,Z2067⟩,⟨(R u124 Z3033 124),(R Z7079 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z586,Z4470,Z586,Z586⟩,⟨(R u84 Z1441 84),Z5296,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2317 109),(R Z6307 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,(R Z7335 u40 40),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R (R (R Z7605 u40 40) u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z926,Z4932,Z926,Z926⟩,⟨(R u93 Z1593 93),Z5593,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),Z6588,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z4082,Z298,Z298⟩,⟨Z1133,Z5063,Z1133,Z1133⟩,⟨Z1857,Z5756,Z1857,Z1857⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z6925 u44 44) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z507,Z4247,Z507,Z507⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨(R Z2158 u44 44),(R Z6112 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7138 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4527,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5436,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2335 45),(R Z6340 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3496,(R Z7402 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R (R Z7670 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z980,Z4970,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5620,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z6664,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4130,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1161,Z5100,Z1161,Z1161⟩,⟨Z1943,(R Z5842 u127 127),Z1943,Z1943⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6988,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z541,Z4362,Z541,Z541⟩,⟨Z1360,Z5236,Z1360,Z1360⟩,⟨Z2205,Z6155,Z2205,Z2205⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z7191 u80 80),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨Z722,Z4584,Z722,Z722⟩,⟨(R u93 Z1488 93),Z5471,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6432,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3543,(R Z7423 u80 80),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7456 u80 80),(R u65 Z20 65)⟩,⟨(R u8 Z786 8),Z4687,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u29 Z1510 29),(R Z5520 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6496,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z181 84),Z3873,(R (R Z7779 u44 44) u108 108),(R u84 Z181 84)⟩,⟨(R u84 Z1033 84),Z5005,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1762,Z5674,Z1762,Z1762⟩,⟨(R u49 Z2682 49),(R Z6779 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z429,Z4183,Z429,Z429⟩,⟨Z1201,Z5138,Z1201,Z1201⟩,⟨Z1974,Z6006,Z1974,Z1974⟩,⟨(R u124 Z2986 124),Z7064,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z564,Z4434,Z564,Z564⟩,⟨Z1410,Z5268,Z1410,Z1410⟩,⟨(R u45 Z2300 45),Z6272,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3351,(R Z7295 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R (R Z7505 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4909,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5554,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4054,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1101,(R Z5041 u127 127),Z1101,Z1101⟩,⟨Z1821,Z5720,Z1821,Z1821⟩,⟨Z2770,(R (R Z6864 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z491,Z4215,Z491,Z491⟩,⟨(R u29 Z1255 29),(R Z5164 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6078,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3080 124),(R (R Z7100 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z593,Z4479,Z593,Z593⟩,⟨Z1445,Z5305,Z1445,Z1445⟩,⟨(R u109 Z2321 109),(R Z6314 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,(R (R Z7355 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z7635 u40 40),(R u65 Z70 65)⟩,⟨Z936,Z4953,Z936,Z936⟩,⟨Z1623,Z5599,Z1623,Z1623⟩,⟨(R u113 Z2555 113),(R (R (R Z6604 u40 40) u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4094,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1140,Z5068,Z1140,Z1140⟩,⟨(R Z1866 u108 108),(R Z5773 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6934 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z511,(R Z4252 u127 127),Z511,Z511⟩,⟨Z1330,Z5217,Z1330,Z1330⟩,⟨(R Z2162 u44 44),Z6122,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3158,(R (R Z7152 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z671,Z4534,Z671,Z671⟩,⟨(R u29 Z1470 29),Z5444,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2339 45),Z6362,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3505,(R Z7407 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R (R (R Z7705 u40 40) u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u84 Z1017 84),(R Z4978 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5641,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4143,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1172,Z5105,Z1172,Z1172⟩,⟨(R Z1948 u40 40),Z5855,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 (R Z2863 u40 40) 56),(R Z7011 u40 40),(R u56 (R Z2863 u40 40) 56),(R u56 (R Z2863 u40 40) 56)⟩⟩,⟨⟨Z545,Z4378,Z545,Z545⟩,⟨Z1370,Z5245,Z1370,Z1370⟩,⟨(R Z2212 u44 44),Z6172,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7197 u80 80),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z747,Z4594,Z747,Z747⟩,⟨(R u93 Z1492 93),Z5476,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6444,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3568,(R (R (R Z7427 u44 44) u80 80) u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z7462 u40 40) u80 80),(R u65 Z24 65)⟩,⟨Z790,Z4702,Z790,Z790⟩,⟨(R u93 Z1530 93),(R Z5531 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),Z6511,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3877,(R (R (R Z7800 u40 40) u44 44) u108 108),(R Z189 u72 72)⟩,⟨(R u84 Z1037 84),(R Z5011 u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u39 Z1771 39),(R Z5692 u127 127),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2719 113),(R Z6788 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4188 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u8 Z1209 8),Z5143,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u39 Z1990 39),Z6016,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2991,(R Z7071 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z568,Z4450,Z568,Z568⟩,⟨Z1414,Z5275,Z1414,Z1414⟩,⟨(R u45 Z2305 45),(R Z6294 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3392,(R (R (R Z7300 u44 44) u80 80) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R (R Z7546 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R Z905 u20 20),Z4916,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1567 29),(R Z5571 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),Z6554,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,Z4066,Z290,Z290⟩,⟨Z1114,Z5049,Z1114,Z1114⟩,⟨(R (R Z1840 u40 40) u44 44),Z5736,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2780,(R Z6886 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z498,Z4226,Z498,Z498⟩,⟨(R u93 Z1287 93),(R Z5177 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6084,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z7111 u44 44) u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4510 u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),Z5420,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2326 109),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,(R (R Z7378 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R (R Z7645 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R Z960 u20 20),Z4959,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1643,Z5606,Z1643,Z1643⟩,⟨Z2575,(R (R Z6632 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z308 8),Z4115,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1145,Z5089,Z1145,Z1145⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5782 u127 127),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z6939 u44 44) u80 80) u108 108),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z519,Z4330,Z519,Z519⟩,⟨Z1349,Z5223,Z1349,Z1349⟩,⟨Z2180,Z6134,Z2180,Z2180⟩,⟨Z3202,Z7159,Z3202,Z3202⟩⟩,⟨⟨Z694,Z4547,Z694,Z694⟩,⟨(R u29 Z1476 29),Z5454,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),Z6404,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3530,(R Z7413 u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,(R (R Z7734 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u84 Z1021 84),Z4982,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1723,(R Z5652 u127 127),Z1723,Z1723⟩,⟨(R u113 Z2615 113),Z6727,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4151,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1180,(R Z5114 u127 127),Z1180,Z1180⟩,⟨Z1956,Z5902,Z1956,Z1956⟩,⟨(R u113 Z2928 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,Z4395,Z550,Z550⟩,⟨Z1380,Z5249,Z1380,Z1380⟩,⟨Z2231,Z6187,Z2231,Z2231⟩,⟨(R u64 Z3280 64),(R (R Z7231 u44 44) u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4615,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5493 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6458,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3578,(R Z7435 u80 80),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R (R (R Z7468 u44 44) u80 80) u108 108),(R u65 Z28 65)⟩,⟨(R u8 Z794 8),(R Z4707 u127 127),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u93 Z1534 93),Z5536,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),Z6520,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R Z7808 u40 40),(R u65 Z227 65)⟩,⟨(R u84 Z1041 84),Z5019,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1801,(R Z5701 u127 127),Z1801,Z1801⟩,⟨(R u56 Z2747 56),(R Z6821 u40 40),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z459,Z4202,Z459,Z459⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5151,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z6042 u80 80),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R Z3021 u60 60),(R (R (R Z7075 u44 44) u80 80) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z576,Z4463,Z576,Z576⟩,⟨(R (R Z1437 u20 20) u60 60),Z5283,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),(R Z6302 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3399,(R Z7305 u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R (R Z7571 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z921 84),Z4926,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),(R Z5580 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R (R Z6573 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4075,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1119,Z5059,Z1119,Z1119⟩,⟨Z1850,(R Z5742 u127 127),Z1850,Z1850⟩,⟨(R Z2784 u120 120),Z6897,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z502,Z4234,Z502,Z502⟩,⟨Z1307,(R Z5186 u127 127),Z1307,Z1307⟩,⟨Z2133,Z6102,Z2133,Z2133⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7123,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4518,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1453 84),Z5426,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2331 45),(R Z6332 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3467,(R Z7398 u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R Z7663 u40 40),(R u1 Z102 1)⟩,⟨(R u84 Z969 84),(R Z4965 u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5612,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2579 49),(R (R Z6641 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,(R Z4120 u127 127),Z340,Z340⟩,⟨Z1154,Z5093,Z1154,Z1154⟩,⟨(R Z1920 u103 103),Z5805,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2844 56),(R Z6943 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z535,Z4346,Z535,Z535⟩,⟨Z1355,Z5229,Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z6148,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3208 u128 128),(R (R Z7181 u44 44) u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4552 u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),Z5462,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6416,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3536,(R Z7417 u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3826,(R (R Z7749 u44 44) u108 108),(R u8 Z148 8)⟩,⟨(R u84 Z1025 84),Z4991,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1737,Z5658,Z1737,Z1737⟩,⟨Z2628,(R Z6749 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z367 8),Z4162,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1186,Z5121,Z1186,Z1186⟩,⟨Z1963,Z5980,Z1963,Z1963⟩,⟨Z2942,(R (R Z7046 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z556,Z4414,Z556,Z556⟩,⟨Z1394,(R Z5257 u127 127),Z1394,Z1394⟩,⟨(R Z2237 u108 108),Z6218,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3320,Z7261,Z3320,Z3320⟩⟩,⟨⟨Z778,(R Z4620 u127 127),Z778,Z778⟩,⟨(R u29 Z1501 29),(R Z5502 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R Z6466 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3589,(R Z7439 u80 80),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32739 ok32739)
