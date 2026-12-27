import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s34627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 130855037943876) (lf 57349)) (node (lf 101715094446217) (lf 810740302842593320) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 7379481342685233922078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443285653) (lf 13959913552) (lf 16443285653) (lf 16443285653))) (node (node (lf 13356032135) (lf 3391773) (lf 1153030367398641702) (lf 13356032135)) (node (lf 100617059377319) (lf 12885426211) (lf 100617059377319) (lf 100617059377319)) (node (lf 532541) (lf 7895990184446622285868) (lf 532541) (lf 532541)) (node (lf 794717) (lf 1130534361642156102) (lf 794717) (lf 794717))) (node (node (lf 918813498284261508) (lf 3293511) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11068532865973856059404) (lf 9297915697060171284496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15369609413) (lf 7379517383576880857140) (lf 15369609413) (lf 15369609413)) (node (lf 7852564549) (lf 8560181037701221892104) (lf 7852564549) (lf 7852564549))) (node (node (lf 3556941829) (lf 3441023) (lf 3556941829) (lf 3556941829)) (node (lf 8929043885775664726162) (lf 7084324427007554584600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388872717) (lf 138552156323916) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 1044913185855569934) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 1204363) (lf 210014103650366) (lf 15570108504) (lf 1204363)) (node (lf 1288081172555022350) (lf 918828892922937388) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 35737953542169) (lf 7896071241543333707806) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151174) (lf 891802896575283236) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 84122371432583) (lf 3326245) (lf 891820484265033796) (lf 84122371432583)) (node (lf 31338833158153) (lf 13690830883) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592303) (lf 7527136367765052981292) (lf 4362592303) (lf 4362592303)) (node (lf 778271) (lf 1108013062084804712) (lf 778271) (lf 778271))) (node (node (lf 9731956875) (lf 3391835) (lf 9731956875) (lf 9731956875)) (node (lf 25841409253391) (lf 9297942718657935556624) (lf 25841409253391) (lf 25841409253391)) (node (lf 8486466154191170060422) (lf 112162266251316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 78074720927756) (lf 7047274535) (lf 7047274535))) (node (node (lf 47830836371475) (lf 10939924496) (lf 47830836371475) (lf 47830836371475)) (node (lf 99517816152213) (lf 6715425574329711493144) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 85221278679048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 107762206408726) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 17181868148) (lf 4630814725)) (node (lf 1368227) (lf 963865983540641827) (lf 1368227) (lf 1368227)) (node (lf 106115288703145) (lf 7379472340983537303592) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348761) (lf 1044926383417786406) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7379454313395251101828) (lf 3277107) (lf 8707908146763358076998) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 15033172035) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 123156845821996) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 101164197019656) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 44531361898509) (lf 3309923) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040452239) (lf 9298023783451228373008) (lf 16040452239) (lf 16040452239)) (node (lf 48933166948361) (lf 112162400469046) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 738667310608580620) (lf 15503777959) (lf 15503777959))) (node (node (lf 118207768879239) (lf 900803493190197272) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 8265006119719660945432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071971074081079438) (lf 1044920335097200652) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443547829) (lf 107763145932836) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4764803079) (lf 3244303) (lf 8560181053094384680996) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 963870386754863158) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548467) (lf 8265006128515753967656) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 1071957876786708536) (lf 1810635) (lf 1810635))) (node (node (lf 3020005387) (lf 3408193) (lf 3020005387) (lf 3020005387)) (node (lf 90068884478223274941366282) (lf 83572547584016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 614467) (lf 8265006131814288850990) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1153011673687425032) (lf 1990887) (lf 1990887))) (node (node (lf 14026940553) (lf 3252619) (lf 14026940553) (lf 14026940553)) (node (lf 95669055717520) (lf 7379409281792660979736) (lf 95669055717520) (lf 95669055717520)) (node (lf 1044949476249747652) (lf 123158187999296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 101164599672846) (lf 16040960235) (lf 16040960235))) (node (node (lf 13745439023113) (lf 878300893987373086) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 6715371534432717832222) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027399313) (lf 1130534358286712852) (lf 14027399313) (lf 14027399313)) (node (lf 7986913385) (lf 135251071254566) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 548875) (lf 141304224719085) (lf 114362497499206) (lf 548875)) (node (lf 828746454143238280) (lf 963862690173468712) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515577) (lf 7084360459103108497438) (lf 1515577) (lf 1515577)) (node (lf 134154513055892) (lf 16846225512) (lf 134154513055892) (lf 134154513055892))) (node (node (lf 22541129293831) (lf 3522845) (lf 1153056755678101542) (lf 22541129293831)) (node (lf 6715398561535624495238) (lf 1135014321366990912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8389107765) (lf 7379508371979579588652) (lf 8389107765) (lf 8389107765)) (node (lf 1843421) (lf 1044949473161969744) (lf 1843421) (lf 1843421))) (node (node (lf 918828891648401540) (lf 3391821) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906218155) (lf 7084324422609508073488) (lf 15906218155) (lf 15906218155)) (node (lf 1630279) (lf 7527136372163099492404) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 8560226073697495678984) (lf 16443580645) (lf 16443580645))) (node (node (lf 12147925139) (lf 1335363) (lf 12147925139) (lf 12147925139)) (node (lf 29140480991253) (lf 8264916047727113371672) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827885064449117683724) (lf 138553498501216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 82473304375316) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1597587) (lf 17249042624) (lf 2097240) (lf 1597587)) (node (lf 122606218043535) (lf 1008900885470511148) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825639449) (lf 7896107270340352737310) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 1130531060825522212) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110512261111943) (lf 3260711) (lf 8560226106682844512324) (lf 110512261111943)) (node (lf 10920724715757726105608) (lf 1135019264605519939) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 4228309023) (lf 9298023798844391161900) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 1099009161364930670) (lf 1827031) (lf 1827031))) (node (node (lf 10671497359) (lf 3318163) (lf 10671497359) (lf 10671497359)) (node (lf 61026049777679) (lf 8264952072126085890064) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259987013) (lf 9298167918430513791028) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 101164465455116) (lf 7986798663) (lf 7986798663))) (node (node (lf 84022336846697872777953286) (lf 1135014318145765392) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702859493557) (lf 7896017195049270280216) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027415751) (lf 1130533257969762312) (lf 14027415751) (lf 14027415751)) (node (lf 7852679221) (lf 127553416003606) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 8560036937906308562980) (lf 13221568645)) (node (lf 29140078370853) (lf 1135014320159031342) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084382990303170461848) (lf 7084333443002902364200) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510288969) (lf 1130537658029604902) (lf 6510288969) (lf 6510288969))) (node (node (lf 1138699) (lf 3359031) (lf 1153049061915164752) (lf 1138699)) (node (lf 101716168319113) (lf 16913031292) (lf 101716168319113) (lf 101716168319113)) (node (lf 175926223028284) (lf 7084360467899201519662) (lf 175926223028284) (lf 175926223028284)) (node (lf 1153045214564942032) (lf 9127526408) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1225023080250851340) (lf 3309929) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11745468585) (lf 109960827043856) (lf 11745468585) (lf 11745468585)) (node (lf 57729796874249) (lf 9298167919530025418806) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 8560172032700990390284) (lf 7047028777) (lf 7047028777))) (node (node (lf 118209782145171) (lf 963853888912908312) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930791) (lf 7896107267041817853976) (lf 34638441930791) (lf 34638441930791)) (node (lf 1712209) (lf 738675560569667598) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 127554355527716) (lf 974903) (lf 974903)))) (node (node (node (lf 2617434119) (lf 3522833) (lf 1062939679261392932) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 12215148598) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564851) (lf 9298059825442386935848) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 140754334187576) (lf 1827019) (lf 1827019))) (node (node (lf 42334217707533) (lf 3522881) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452171) (lf 6715326490739862650896) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 7896107279136445759534) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1153012773199069192) (lf 1925315) (lf 1925315))) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (node (lf 1466419) (lf 86871619387416) (lf 1466419) (lf 1466419)) (node (lf 1044949476249731208) (lf 112163608428616) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 9530179598) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48929945346057) (lf 918823944785068062) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 9297915704756752678942) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556881) (lf 1130512368188047382) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986815033) (lf 114361557975096) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1138821) (lf 9445872513900345131228) (lf 135253218738246) (lf 1138821)) (node (lf 1269907) (lf 13087604776) (lf 1269907) (lf 1269907)) (node (lf 3825655861) (lf 98966650126366) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587207) (lf 16846340214) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 40133852274697) (lf 3473695) (lf 8707908139066776682552) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 13422362659) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559221) (lf 9297969755648862617644) (lf 12953559221) (lf 12953559221)) (node (lf 2072797) (lf 127553751547992) (lf 2072797) (lf 2072797))) (node (node (lf 25840603766799) (lf 3244369) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906218149) (lf 9297933711458680799248) (lf 15906218149) (lf 15906218149)) (node (lf 98531217821732469624815622) (lf 9298023803242437673012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1107960283043397640) (lf 15906676933) (lf 15906676933))) (node (node (lf 12147925125) (lf 774698303698001936) (lf 12147925125) (lf 12147925125)) (node (lf 64325255864357) (lf 6715398552731947221016) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323595) (lf 738675560167014408) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648378493627318318) (lf 9932832788) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1409359877) (lf 141304157438144) (lf 17181769832) (lf 1409359877)) (node (lf 999903581552459918) (lf 13087637548) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 3825541145) (lf 7896125284738862252062) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553951430) (lf 1130537657895387172) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 110511187370117) (lf 3424553) (lf 1153052359644790852) (lf 110511187370117)) (node (lf 101716168335525) (lf 14362632278) (lf 101716168335525) (lf 101716168335525)) (node (lf 516127) (lf 109962706092076) (lf 516127) (lf 516127)) (node (lf 53332555800657) (lf 76974940848136) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11745222795) (lf 3473761) (lf 11745222795) (lf 11745222795)) (node (lf 11745452199) (lf 8264961079325340647440) (lf 11745452199) (lf 11745452199)) (node (lf 44535120453641) (lf 8265006136212335362102) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 9395961868) (lf 16577798375) (lf 16577798375))) (node (node (lf 84023517546408279848181766) (lf 774708756306296856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103915996881045) (lf 7084369463003828371480) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027382927) (lf 1107970729612066824) (lf 14027382927) (lf 14027382927)) (node (lf 68727329300533) (lf 6789140491931134230550) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 8560118002699601379364) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 963869282075697204) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864792845495894168) (lf 7084360464600666636328) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12691792317210438467608) (lf 882806692436803640) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 9597722763) (lf 3359035) (lf 140753058463832) (lf 9597722763)) (node (lf 15637881001) (lf 6420151563962208682000) (lf 15637881001) (lf 15637881001)) (node (lf 17248559295) (lf 7084369475098456277038) (lf 17248559295) (lf 17248559295)) (node (lf 843843) (lf 134149546344456) (lf 843843) (lf 843843))) (node (node (lf 9731956877) (lf 3309933) (lf 9731956877) (lf 9731956877)) (node (lf 11745435793) (lf 8265105194513416765456) (lf 11745435793) (lf 11745435793)) (node (lf 110514274869385) (lf 8265042170506912530496) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542568) (lf 1044912086343942156) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 118209782145159) (lf 13087473688) (lf 118209782145159) (lf 118209782145159)) (node (lf 30239992635415) (lf 112160387203096) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750363153) (lf 1044920335231418382) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986667575) (lf 135250937036836) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10134560903) (lf 3162391) (lf 1153049058962374692) (lf 10134560903)) (node (lf 56628540153895) (lf 900825483422752832) (lf 56628540153895) (lf 56628540153895)) (node (lf 1466539) (lf 117659019165736) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 138001863344196) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 86871082516496) (lf 24741897609229) (lf 24741897609229)) (node (lf 11953832472922519257092) (lf 8265060175009817395246) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8929278100447367282850) (lf 1153022668803866632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 7717969971) (lf 7084306412609045069848) (lf 7717969971) (lf 7717969971)) (node (lf 15772262603) (lf 9298122893429356281928) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 17181032462) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48932092846089) (lf 963877533244899358) (lf 48932092846089) (lf 48932092846089)) (node (lf 100617327796375) (lf 7379472335485979164702) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990867) (lf 16845668388) (lf 1990867) (lf 1990867)) (node (lf 7852466233) (lf 134152767569976) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1138823) (lf 9335178535360133824700) (lf 129756331606096) (lf 1138823)) (node (lf 156136825651220) (lf 878300894926897196) (lf 156136825651220) (lf 156136825651220)) (node (lf 31339772715033) (lf 100066161770526) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106488855) (lf 1130494776941264932) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 79791760605864921497911300) (lf 3195173) (lf 1153051259327840312) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 1135017070347386952) (lf 57727112241189) (lf 57727112241189)) (node (lf 16980091061) (lf 8264961094718503436332) (lf 16980091061) (lf 16980091061)) (node (lf 794719) (lf 138005219033176) (lf 794719) (lf 794719))) (node (node (lf 9961448974183116652550) (lf 3490135) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130304812884133) (lf 7379481334988652527632) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512007) (lf 109963242962996) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 1153051256106614792) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650343447) (lf 963849490866397200) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 7895990173451506008088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 1130504670667014152) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986913395) (lf 17181081620) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 134156391448686) (lf 2483134469)) (node (lf 319523) (lf 819750793317302307) (lf 319523) (lf 319523)) (node (lf 101717107974297) (lf 9298122870339612098590) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 828753601303609382) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 110512261177481) (lf 3391789) (lf 8560226107782356140102) (lf 110512261177481)) (node (lf 11342766217) (lf 1135024762163740739) (lf 11342766217) (lf 11342766217)) (node (lf 12819292335) (lf 112161729380396) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 81372987424776) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11745353871) (lf 3162467) (lf 11745353871) (lf 11745353871)) (node (lf 11745419407) (lf 7527136352371890192400) (lf 11745419407) (lf 11745419407)) (node (lf 48933703852101) (lf 8265042165009354391606) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 134149814779916) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301511) (lf 810737553325326360) (lf 87421443301511) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 100065759117336) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14966907023) (lf 10403020812) (lf 14966907023) (lf 14966907023)) (node (lf 16443662517) (lf 1153049058022850582) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1105927) (lf 3244301) (lf 9076626836764408348708) (lf 1105927)) (node (lf 99517145063557) (lf 12080930868) (lf 99517145063557) (lf 99517145063557)) (node (lf 516147) (lf 100066832859176) (lf 516147) (lf 516147)) (node (lf 778315) (lf 138001058037816) (lf 778315) (lf 778315))) (node (node (lf 13624270987) (lf 3506491) (lf 9076897090125446414440) (lf 13624270987)) (node (lf 3020251147) (lf 7379382255796850196496) (lf 3020251147) (lf 3020251147)) (node (lf 17248559289) (lf 9297978763947629002798) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 6789140484234552836104) (lf 1990885) (lf 1990885))) (node (node (lf 14026940559) (lf 3285391) (lf 14026940559) (lf 14026940559)) (node (lf 12953428113) (lf 6198817661073102192664) (lf 12953428113) (lf 12953428113)) (node (lf 128107132035269) (lf 112163071557696) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108407095464) (lf 8559964868217642598414) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7896026202252887867526) (lf 774708756708950046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 9298122867041077215256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432137) (lf 1130517865612050452) (lf 14027432137) (lf 14027432137)) (node (lf 135805928259766) (lf 114360350015526) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 11208351879) (lf 3293463) (lf 8707691956389057855526) (lf 11208351879)) (node (lf 88859811120685952419553314) (lf 963875879145463872) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 2056347) (lf 6641611587432091074604) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 138001997561926) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112709673787525) (lf 3162439) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403915789) (lf 7379454313390888255504) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758963909) (lf 123156980039726) (lf 13758963909) (lf 13758963909)) (node (lf 7047258149) (lf 8560172030501967134728) (lf 7047258149) (lf 7047258149))) (node (node (lf 1677893651) (lf 3539325) (lf 1677893651) (lf 1677893651)) (node (lf 12148170899) (lf 92369177608216) (lf 12148170899) (lf 12148170899)) (node (lf 1679437) (lf 8265105227498765598796) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 828740402667782158) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330573028832560971784) (lf 1134993975838007326) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802505322663) (lf 94568603549726) (lf 135802505322663) (lf 135802505322663)) (node (lf 14161584277) (lf 16845832248) (lf 14161584277) (lf 14161584277)) (node (lf 1693417238545760312) (lf 114362363281476) (lf 1693417238545760312) (lf 1693417238545760312)))))) (node (node (node (node (node (lf 155655) (lf 1711436585662906428) (lf 134153572876356) (lf 155655)) (node (lf 828746454143238280) (lf 819747502097350696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 7527055295275178770462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134155184259268) (lf 1269848) (lf 134155184259268) (lf 134155184259268))) (node (node (lf 7305658333200028598407) (lf 3440925) (lf 8707908129171172032550) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 12886237248) (lf 100616656707719) (lf 100616656707719)) (node (lf 8389140541) (lf 95669054717996) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 1130537660177088582) (lf 8389369933) (lf 8389369933))) (node (node (lf 7527046280383705464964) (lf 3342663) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532865973856010252) (lf 6420241635954756255760) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13758931077) (lf 8264961099116549947444) (lf 13758931077) (lf 13758931077)) (node (lf 7852564517) (lf 8707754990291166740488) (lf 7852564517) (lf 7852564517))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 7379472332187444281368) (lf 1482805) (lf 1482805)) (node (lf 59928820162573) (lf 123159664394326) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 1107963581578280974) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 1335435) (lf 1720439936224313406) (lf 15972810840) (lf 1335435)) (node (lf 1288081174635470870) (lf 963864884028997667) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362543157) (lf 8265006123018195828766) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151126) (lf 1130512369127571492) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 110510650499207) (lf 3162407) (lf 8560181070686570725444) (lf 110510650499207)) (node (lf 57728185999397) (lf 13691543628) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592287) (lf 7896071249239915102252) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1130538761970434152) (lf 15101321431) (lf 15101321431))) (node (node (lf 87420906365063) (lf 3440987) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810471) (lf 6715425569931664982032) (lf 61026049810471) (lf 61026049810471)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 81373255860236) (lf 7986864231) (lf 7986864231))) (node (node (lf 30238650327047) (lf 9664225296) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702322573477) (lf 7084360455804573614104) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898132620) (lf 137997836812296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16309182643) (lf 108861718052886) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 17181884534) (lf 9463472261)) (node (lf 1400995) (lf 11677319203) (lf 1400995) (lf 1400995)) (node (lf 106115288703129) (lf 8264916056523206393896) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973401673) (lf 1130531060959739942) (lf 5973401673) (lf 5973401673))) (node (node (lf 7379454317793297612932) (lf 3375413) (lf 1153055658313941062) (lf 7379454317793297612932)) (node (lf 12416524453) (lf 15033983072) (lf 12416524453) (lf 12416524453)) (node (lf 1441187619047702584) (lf 9298167914032467279916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 107761266884616) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 44531361898505) (lf 3342691) (lf 44531361898505) (lf 44531361898505)) (node (lf 96218744414351) (lf 7527172381168909221904) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729259970569) (lf 8265105215404137693238) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 8560027917512914272268) (lf 1908841) (lf 1908841))) (node (node (lf 118209782161559) (lf 900827138058944536) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 105563317338136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1071978771065159822) (lf 1130484879860072462) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1135041812513980596) (lf 108862657576996) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1543626759) (lf 3293455) (lf 9002902910864219226148) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 963870381587324982) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548459) (lf 7896107275837910876200) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 1130534360702631992) (lf 2056413) (lf 2056413))) (node (node (lf 5167489035) (lf 3440961) (lf 5167489035) (lf 5167489035)) (node (lf 11745468587) (lf 9297843639466133225488) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 105564793733166) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 6789149491433807593480) (lf 1892547) (lf 1892547))) (node (node (lf 936828446616682632) (lf 3408249) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105564794618000) (lf 7526983234382605828120) (lf 105564794618000) (lf 105564794618000)) (node (lf 936859236700815496) (lf 9298167925027583557696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 107761669537806) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759301653) (lf 819741998096760862) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957911) (lf 7895963155152276619294) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206673) (lf 1130538756333289492) (lf 15101206673) (lf 15101206673)) (node (lf 7986913369) (lf 17181229094) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 548883) (lf 141304224653501) (lf 13288276038) (lf 548883)) (node (lf 101165338640520) (lf 1008898686447255592) (lf 101165338640520) (lf 101165338640520)) (node (lf 35737953558581) (lf 7379508364282998194206) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269451923604) (lf 15838961772) (lf 1098999269451923604) (lf 1098999269451923604))) (node (node (lf 40133315338247) (lf 3359007) (lf 1044936275599753272) (lf 40133315338247)) (node (lf 8486322024707362447522) (lf 918844280247222339) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 499757) (lf 7896017206044386557996) (lf 499757) (lf 499757)) (node (lf 15101305037) (lf 1130531063778312272) (lf 15101305037) (lf 15101305037))) (node (node (lf 1171471) (lf 3457357) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 7379472327789397770256) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736550504451858498) (lf 7896071253637961613364) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241477) (lf 1153035862943596552) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190661) (lf 878285499884830736) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987412517) (lf 94568200896536) (lf 64324987412517) (lf 64324987412517)) (node (lf 100344827939109294114947084) (lf 698140414741495816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999)))) (node (node (node (lf 7158066364012550996100) (lf 141304157438144) (lf 130857453863016) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 1008900880973979692) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35737953443865) (lf 8265042151815214858270) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116164759) (lf 1130533259848810532) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 84122371432581) (lf 3309863) (lf 1153035866970128452) (lf 84122371432581)) (node (lf 10920940896786378440712) (lf 1135019269370642508) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 516151) (lf 7527172396562072010796) (lf 516151) (lf 516151)) (node (lf 14967038111) (lf 1108016360619688046) (lf 14967038111) (lf 14967038111))) (node (node (lf 11745239183) (lf 3375457) (lf 11745239183) (lf 11745239183)) (node (lf 11142112669538808283150) (lf 98965710602256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 40136939708425) (lf 138550545711156) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 107761535320076) (lf 7986798631) (lf 7986798631))) (node (node (lf 84023517438318590189256710) (lf 711652308504789016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 8264952076524132401176) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027415695) (lf 1130534357481406472) (lf 14027415695) (lf 14027415695)) (node (lf 8389566565) (lf 130851950936086) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 1153012775078117412) (lf 10000375941)) (node (lf 29140078338053) (lf 878307492533633076) (lf 29140078338053) (lf 29140078338053)) (node (lf 864792845495992488) (lf 7527055300772736909352) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287234073) (lf 1130538757541249062) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1006739467) (lf 3408183) (lf 1062977062656868440) (lf 1006739467)) (node (lf 128105521160357) (lf 5829855753602429288464) (lf 128105521160357) (lf 128105521160357)) (node (lf 175926223028280) (lf 7896017207143898185774) (lf 175926223028280) (lf 175926223028280)) (node (lf 140752589668560) (lf 127552476479496) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1225023080250851336) (lf 3342697) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953444525) (lf 9298059812248247402512) (lf 12953444525) (lf 12953444525)) (node (lf 57730333745161) (lf 138550679928886) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282128667113555558440) (lf 891789697939456012) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615985488007) (lf 963877532842246168) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772698647) (lf 109961363914776) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395977) (lf 1130493675953225742) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 129753378816036) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764917767) (lf 3178773) (lf 8781695104366632828964) (lf 4764917767)) (node (lf 1368103) (lf 13087719478) (lf 1368103) (lf 1368103)) (node (lf 1564843) (lf 8265060171711282511912) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 1130512371275055172) (lf 2056415) (lf 2056415))) (node (node (lf 3020005381) (lf 3547567) (lf 3020005381) (lf 3020005381)) (node (lf 15772016811) (lf 7084261372214724771856) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 8560117987306438590472) (lf 1925283) (lf 1925283))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 9297870665461944008728) (lf 3691421747) (lf 3691421747)) (node (lf 1663051) (lf 9298077857433082495048) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 127552879132686) (lf 1941613) (lf 1941613))) (node (node (lf 31337759285257) (lf 918821190502998046) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 6641602572536254922782) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229187940496) (lf 137998776336406) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986683961) (lf 12348751928) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1204357) (lf 9445872513900345131196) (lf 17181491270) (lf 1204357)) (node (lf 1269899) (lf 1134999476013858856) (lf 1269899) (lf 1269899)) (node (lf 35737953558569) (lf 7084369466302363254814) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426915254355) (lf 2097307) (lf 65426915254355) (lf 65426915254355))) (node (node (lf 40134926016521) (lf 3490079) (lf 9003056044246666379320) (lf 40134926016521)) (node (lf 1384489) (lf 13422362691) (lf 1384489) (lf 1384489)) (node (lf 12953559213) (lf 7084369473998944649260) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 138004279394392) (lf 16980353229) (lf 16980353229))) (node (node (lf 25840603750411) (lf 3359063) (lf 25840603750411) (lf 25840603750411)) (node (lf 12684992653) (lf 6641611572038928285712) (lf 12684992653) (lf 12684992653)) (node (lf 12027736550504384708614) (lf 7527172400960118521908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 140746615881736) (lf 15906676901) (lf 15906676901))) (node (node (lf 810731505810817156) (lf 878296495001272336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864341) (lf 7084333434206809341976) (lf 64325255864341) (lf 64325255864341)) (node (lf 112713566560397) (lf 747682759421771784) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 127553281785876) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 130857722298476) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 1135001672419213347) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94298575369917379513745432) (lf 8265060166213724373022) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 999917328870719638) (lf 1130538757407031332) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 110512261111941) (lf 3457321) (lf 1153055658179723332) (lf 110512261111941)) (node (lf 92919941079177) (lf 14362001475) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575607) (lf 9298059827641410191404) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 5534662808028219293704) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938911367) (lf 3490145) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745452175) (lf 100065222246416) (lf 11745452175) (lf 11745452175)) (node (lf 57730333745223) (lf 105565330604086) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 127552744914956) (lf 15638257863) (lf 15638257863))) (node (node (lf 87421443301523) (lf 878296495538143256) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460773) (lf 7527091320773662916632) (lf 134702859460773) (lf 134702859460773)) (node (lf 16040730767) (lf 1130538755527983112) (lf 16040730767) (lf 16040730767)) (node (lf 13724936101522781798452) (lf 738672808166719510) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 8707691955289546227748) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 963877534721294388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864792845361676440) (lf 8264952085320225423400) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778333) (lf 1130512370469748792) (lf 778333) (lf 778333))) (node (node (lf 11476770955) (lf 3391803) (lf 1108019656671527000) (lf 11476770955)) (node (lf 15637749897) (lf 6641512492847125954576) (lf 15637749897) (lf 15637749897)) (node (lf 12953559225) (lf 7896026214343152943150) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 135249057988616) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114908697059469) (lf 3162479) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953444497) (lf 117657408552976) (lf 12953444497) (lf 12953444497)) (node (lf 128107132035271) (lf 109964048269376) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 81373390077966) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6715326495144419672198) (lf 1134996726496591896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633258023) (lf 9298077831044803428376) (lf 65424633258023) (lf 65424633258023)) (node (lf 12396644407632368042000) (lf 10403086356) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 135805995245751) (lf 17181212708) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11208302727) (lf 3211543) (lf 1153051257985663012) (lf 11208302727)) (node (lf 30239724199943) (lf 900827140743299136) (lf 30239724199943) (lf 30239724199943)) (node (lf 1466523) (lf 123156577386536) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1044942876092203076) (lf 1728667) (lf 1728667))) (node (node (lf 95117487743115) (lf 3260741) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 9297870661063897497616) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681079912863791333380) (lf 112161863598126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 7305793433487435923464) (lf 1876069) (lf 1876069))) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 7717937171) (lf 7379454317788934766616) (lf 7717937171) (lf 7717937171)) (node (lf 13758980235) (lf 123158724870216) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944845590604) (lf 6789140487533087719438) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10330428896601853558792) (lf 10603487262) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968418983) (lf 7527046288075924013086) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728659) (lf 11141341222) (lf 1728659) (lf 1728659)) (node (lf 7047159865) (lf 135252279214136) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1204359) (lf 210014640652382) (lf 130855843250256) (lf 1204359)) (node (lf 156136825651212) (lf 864785690750451747) (lf 156136825651212) (lf 156136825651212)) (node (lf 3825655849) (lf 9297978755151535980574) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254295) (lf 828752501791981604) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 79791760605869319544422404) (lf 3227941) (lf 9076897063737167347768) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 963882481382768716) (lf 31338833174537) (lf 31338833174537)) (node (lf 16980091053) (lf 100067101294636) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 17181925464) (lf 6510338079) (lf 6510338079))) (node (node (lf 9961448981879698046982) (lf 3211609) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130303739076749) (lf 7527055287578597376016) (lf 130303739076749) (lf 130303739076749)) (node (lf 118210990497927) (lf 9298059832039456702516) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 1153052355618258952) (lf 1892455) (lf 1892455))) (node (node (lf 47830836387863) (lf 963877532305375248) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 8264925054926368129048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121509793800333) (lf 1130511267736879112) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 1153051256911921172) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630618117) (lf 3227907) (lf 135255903092846) (lf 4630618117)) (node (lf 352291) (lf 819750800632234030) (lf 352291) (lf 352291)) (node (lf 106115288719529) (lf 123155906297886) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 1130504672680280102) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110512261243017) (lf 3457325) (lf 1044943972181147718) (lf 110512261243017)) (node (lf 15637749927) (lf 1135024766928781398) (lf 15637749927) (lf 15637749927)) (node (lf 12819292319) (lf 8265105209906579554348) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315920) (lf 82472499068936) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 6420178585566483398790) (lf 3195235) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16040452263) (lf 7896071233846752313360) (lf 16040452263) (lf 16040452263)) (node (lf 57729796874309) (lf 109963377180726) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 135249326424076) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985504407) (lf 878300893584719896) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 9297978751853001097240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040648847) (lf 16845471756) (lf 16040648847) (lf 16040648847)) (node (lf 16980549861) (lf 1153051257046138902) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1006706695) (lf 3293453) (lf 882795692824231972) (lf 1006706695)) (node (lf 125906229469349) (lf 13087703092) (lf 125906229469349) (lf 125906229469349)) (node (lf 417835) (lf 9297978760649094119464) (lf 417835) (lf 417835)) (node (lf 1558297154291384394) (lf 1044936279022436408) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 1153056760912593012) (lf 7453250302387237781643)) (node (lf 7181017131) (lf 7526956208386795044880) (lf 7181017131) (lf 7181017131)) (node (lf 1153027620231151800) (lf 7379562416274619760686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 738665111585325064) (lf 1876163) (lf 1876163))) (node (node (lf 9731940489) (lf 3309935) (lf 9731940489) (lf 9731940489)) (node (lf 12953395345) (lf 6420178589958019465240) (lf 12953395345) (lf 12953395345)) (node (lf 114912455598217) (lf 8265105220901695832128) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1153003977508569102) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900678) (lf 783715955963707422) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 123155503644696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206733) (lf 137998642118676) (lf 15101206733) (lf 15101206733)) (node (lf 135805928128694) (lf 11140792358) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 9076626837863919976486) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 1008911880586788928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9224227824150015983770) (lf 6715398563727063498796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 1044943975603830854) (lf 1810525) (lf 1810525))) (node (node (lf 112711552868493) (lf 3211591) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068316684945203691532) (lf 7895963147455695224848) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 112713432342661) (lf 9298167915131978907694) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 1153029265873731592) (lf 7852630117) (lf 7852630117))) (node (node (lf 3556941843) (lf 3359103) (lf 3556941843) (lf 3556941843)) (node (lf 16308936883) (lf 6420241640352802766872) (lf 16308936883) (lf 16308936883)) (node (lf 44535388921925) (lf 117661435084876) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590605) (lf 8560117990604973473806) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84122774184073) (lf 1135014319085289502) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968320663) (lf 9297933719155262193694) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443482309) (lf 13154607172) (lf 16443482309) (lf 16443482309)) (node (lf 2072827) (lf 13154058308) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 548871) (lf 1711436585126035516) (lf 135253084520516) (lf 548871)) (node (lf 84122707067016) (lf 864783498371137576) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653869361651826838) (lf 8264925058224903012382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960373522580) (lf 2056280) (lf 120960373522580) (lf 120960373522580))) (node (node (lf 1122313) (lf 3473693) (lf 1153049059096592422) (lf 1122313)) (node (lf 100617059360903) (lf 12885450816) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094074925) (lf 9297942734051098345516) (lf 4094074925) (lf 4094074925)) (node (lf 761933) (lf 1130538759688732742) (lf 761933) (lf 761933))) (node (node (lf 918828891648401546) (lf 3244363) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11611234469) (lf 6641602564839673528336) (lf 11611234469) (lf 11611234469)) (node (lf 15369543813) (lf 100067638165556) (lf 15369543813) (lf 15369543813)) (node (lf 6778560549) (lf 1153030365385375752) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 3506559) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579237) (lf 7527046284777389129752) (lf 31339638579237) (lf 31339638579237)) (node (lf 59928551661581) (lf 9298167937122211463254) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 140747018534926) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1597579) (lf 141304224555201) (lf 16375513176) (lf 1597579)) (node (lf 1288081174635470862) (lf 963864889196724268) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 31339638497305) (lf 105563719991326) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038389123694614) (lf 137999715860516) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 92919001325703) (lf 3211559) (lf 1153030369411907652) (lf 92919001325703)) (node (lf 57727112224777) (lf 13690830915) (lf 57727112224777) (lf 57727112224777)) (node (lf 532543) (lf 8265006130714777223212) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 140754334580840) (lf 1843423) (lf 1843423))) (node (node (lf 9731956871) (lf 3490139) (lf 9731956871) (lf 9731956871)) (node (lf 61026049810447) (lf 7084360451406527102992) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535120453701) (lf 117659824472116) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 90169349013516) (lf 7449927751) (lf 7449927751))) (node (node (lf 47830836371463) (lf 13087408144) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702322573461) (lf 7379508360984463310872) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854107422429315212) (lf 1044920334828765192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 114359276273686) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 1466531) (lf 11678277678) (lf 1466531) (lf 1466531)) (node (lf 101716973658265) (lf 94569274638376) (lf 101716973658265) (lf 101716973658265)) (node (lf 48934106505241) (lf 1130533259983028262) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7379454317793767399558) (lf 3391797) (lf 1044949469739286608) (lf 7379454317793767399558)) (node (lf 11342749833) (lf 16912769148) (lf 11342749833) (lf 11342749833)) (node (lf 1441187619047702584) (lf 138550008840236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958095056) (lf 108860778528776) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44531361882121) (lf 3178857) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 7896107262643771342864) (lf 131403384938639) (lf 131403384938639)) (node (lf 57730333810761) (lf 117659958689846) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274537) (lf 7305793435686459179020) (lf 7047274537) (lf 7047274537))) (node (node (lf 100615985488019) (lf 918823944382414872) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 9298023787849274884120) (lf 1499191) (lf 1499191)) (node (lf 1071978771065127054) (lf 10403037198) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023543) (lf 114360215797796) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3408145) (lf 9076689887159191650340) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 963877534855512118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548443) (lf 8265042157312772997160) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 1130537659237564472) (lf 1810587) (lf 1810587))) (node (node (lf 3020038157) (lf 3473729) (lf 3020038157) (lf 3020038157)) (node (lf 11611234443) (lf 6346391609265000529936) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 8560036922513145774088) (lf 1892515) (lf 1892515))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 105564794585232) (lf 7895918115857467949080) (lf 105564794585232) (lf 105564794585232)) (node (lf 1044945627757707400) (lf 138551351017536) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 108861181181966) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945346069) (lf 900806791725080606) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669491) (lf 8264898036627138740254) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556937) (lf 10403102742) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913337) (lf 107764488110136) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224522429) (lf 127556637229126) (lf 77978150488493595035746308)) (node (lf 101165338624136) (lf 1008913530189774888) (lf 101165338624136) (lf 101165338624136)) (node (lf 31339772813353) (lf 7896017198347805163550) (lf 31339772813353) (lf 31339772813353)) (node (lf 134155184144532) (lf 16375832692) (lf 134155184144532) (lf 134155184144532))) (node (node (lf 13745036271621) (lf 3408159) (lf 1098979471933505592) (lf 13745036271621)) (node (lf 8486285992611741450374) (lf 963880277192015939) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8389107757) (lf 8264952087519248678956) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1130537660848177232) (lf 16980386013) (lf 16980386013))) (node (node (lf 17043571204107) (lf 3178833) (lf 17043571204107) (lf 17043571204107)) (node (lf 12684992677) (lf 7527046280379342618640) (lf 12684992677) (lf 12684992677)) (node (lf 12027664485213765386246) (lf 8265006135112823734324) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241445) (lf 1044909887320686600) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268876933) (lf 711647910458277904) (lf 10268876933) (lf 10268876933)) (node (lf 64324987412501) (lf 9297933715856727310360) (lf 64324987412501) (lf 64324987412501)) (node (lf 100344827939109294114897932) (lf 10402988040) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960495) (lf 101165002326036) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 1089541) (lf 141304157438144) (lf 134155988795496) (lf 1089541)) (node (lf 999886538786652302) (lf 1008913530458210348) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362543145) (lf 109961766567966) (lf 4362543145) (lf 4362543145)) (node (lf 135804653068487) (lf 1071946881670430756) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 110510650499205) (lf 3326247) (lf 1044942872669519940) (lf 110510650499205)) (node (lf 10920940896786378424328) (lf 1008923977362178134) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 4228243487) (lf 7896107278036934131756) (lf 4228243487) (lf 4228243487)) (node (lf 1826975) (lf 1130538762775740532) (lf 1826975) (lf 1826975))) (node (node (lf 96217938911371) (lf 3408225) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328850567594852390) (lf 7084369458605781860368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933703852103) (lf 7527136373262611120182) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 108861046964236) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517546408279848181778) (lf 878288798956634136) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702591025317) (lf 98966247473176) (lf 134702591025317) (lf 134702591025317)) (node (lf 14966988999) (lf 1098963530357309448) (lf 14966988999) (lf 14966988999)) (node (lf 8389566517) (lf 135249997512726) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074117765) (lf 3178761) (lf 7305739405685070168100) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 918841538447507508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 864792845495992472) (lf 95668786282536) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288921) (lf 140748629696550) (lf 6510288921) (lf 6510288921))) (node (node (lf 2885787659) (lf 3424567) (lf 1099005860212703320) (lf 2885787659)) (node (lf 128104447385737) (lf 6198790635077291409424) (lf 128104447385737) (lf 128104447385737)) (node (lf 175926223011896) (lf 8264952088618760306734) (lf 175926223011896) (lf 175926223011896)) (node (lf 140752589652176) (lf 129751499767816) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1225023080250834952) (lf 3178861) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11745468561) (lf 112159850332176) (lf 11745468561) (lf 11745468561)) (node (lf 114912455614661) (lf 7527172407557188288576) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 8560181039900245147660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 118208171532423) (lf 1008913529116033048) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508519) (lf 9298059816646293913624) (lf 65424767508519) (lf 65424767508519)) (node (lf 44535388905489) (lf 828747553117241358) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986896983) (lf 130852890460196) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4765048839) (lf 3195157) (lf 9003056033251550101540) (lf 4765048839)) (node (lf 30239724216359) (lf 1135007172595253302) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564827) (lf 112161460944936) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 1130517868833275972) (lf 1826971) (lf 1826971))) (node (node (lf 5167489029) (lf 3178821) (lf 5167489029) (lf 5167489029)) (node (lf 8633859947400709554314) (lf 7379409277394614468624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1613893) (lf 9298059828740921819182) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 8707691939896383438856) (lf 1990851) (lf 1990851))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 6420223625954293252120) (lf 3557187603) (lf 3557187603)) (node (lf 12175328511995280900106) (lf 8265105225299742343240) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792478765) (lf 130851414065166) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 48929945329673) (lf 918841536971112478) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669479) (lf 6715389548831227346974) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 1044920335768289302) (lf 1728595) (lf 1728595)) (node (lf 7852597337) (lf 127555697705016) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1335429) (lf 9445872513900345000124) (lf 13959364688) (lf 1335429)) (node (lf 156134677839884) (lf 783720904101576748) (lf 156134677839884) (lf 156134677839884)) (node (lf 35737953558553) (lf 7896026205547059920926) (lf 35737953558553) (lf 35737953558553)) (node (lf 52232775721031) (lf 2097403) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 79790579942186610048679940) (lf 3522847) (lf 9076843020541638803512) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 13423370312) (lf 31338833174565) (lf 31338833174565)) (node (lf 16980123837) (lf 7527091331768779194412) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 130852286480472) (lf 1826911) (lf 1826911))) (node (node (lf 25840603750407) (lf 3408215) (lf 25840603750407) (lf 25840603750407)) (node (lf 15906349229) (lf 6715398548333900709904) (lf 15906349229) (lf 15906349229)) (node (lf 14430052551) (lf 7896107282434980642868) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845))) (node (node (lf 1237015) (lf 878300893047848976) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 7379481339386699038744) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323589) (lf 1130494775062216712) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 129752305074196) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 135255768875116) (lf 4630585349)) (node (lf 1335331) (lf 1135001675037114412) (lf 1335331) (lf 1335331)) (node (lf 106115288719541) (lf 112160789856286) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 140748495478820) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 92919001391241) (lf 3309867) (lf 1153056757691367492) (lf 92919001391241)) (node (lf 128104447402149) (lf 14362894422) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575599) (lf 7896125292435443646508) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 78074452492296) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10671480967) (lf 3514795) (lf 10671480967) (lf 10671480967)) (node (lf 16040452267) (lf 9297978747454954586128) (lf 16040452267) (lf 16040452267)) (node (lf 48933166964745) (lf 9298023804341949300790) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 129751768203276) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834835) (lf 783709901133471768) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460757) (lf 7896026202248525037592) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040681671) (lf 140754333794312) (lf 16040681671) (lf 16040681671)) (node (lf 16980549875) (lf 8560027923010472411158) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 8781478931584518651940) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 1008913530995081268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516157) (lf 98967321215016) (lf 516157) (lf 516157)) (node (lf 761939) (lf 1130517868027969592) (lf 761939) (lf 761939))) (node (node (lf 13624254603) (lf 3440955) (lf 1153051262549065832) (lf 13624254603)) (node (lf 1400875) (lf 6715299469142098378768) (lf 1400875) (lf 1400875)) (node (lf 141300197728441) (lf 8264961095818015064110) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 17180983304) (lf 1892581) (lf 1892581))) (node (node (lf 9731956873) (lf 3211631) (lf 9731956873) (lf 9731956873)) (node (lf 12953428137) (lf 123154966773776) (lf 12953428137) (lf 12953428137)) (node (lf 114912455614601) (lf 7896125303430559924288) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 82472901722126) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7895918115861830975622) (lf 1135014318682636312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633258007) (lf 8265105198911463276568) (lf 65424633258007) (lf 65424633258007)) (node (lf 1513254010118275088) (lf 828747553519894548) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 135805189939383) (lf 101166210285606) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13355786375) (lf 3227927) (lf 1153056755543883812) (lf 13355786375)) (node (lf 56628540203047) (lf 918839888039215168) (lf 56628540203047) (lf 56628540203047)) (node (lf 2056371) (lf 9298167911833444024360) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1130531062973005892) (lf 2056395) (lf 2056395))) (node (node (lf 112709673787531) (lf 3293509) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538124849165) (lf 6715371526736136437776) (lf 33538124849165) (lf 33538124849165)) (node (lf 11953940559313576148996) (lf 8265105211006091182126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 7674728314962298044424) (lf 7315726437) (lf 7315726437))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92487031301390908245950482) (lf 7895963151853741735960) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1925323) (lf 9298167929425630068808) (lf 1925323) (lf 1925323)) (node (lf 13429720636300764741676) (lf 738668410120208398) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330573028832560988180) (lf 10940039198) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135801968418967) (lf 7895981169550786134046) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430134419) (lf 16845684774) (lf 14430134419) (lf 14430134419)) (node (lf 1693418338862825528) (lf 17181376568) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1335431) (lf 210014640652350) (lf 135253889826896) (lf 1335431)) (node (lf 1279072875734794252) (lf 864785697394393132) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 3825655833) (lf 7379562407478526738462) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 1130504672546062372) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 79791760605869320014209030) (lf 3260709) (lf 1153056756886061112) (lf 79791760605869320014209030)) (node (lf 57728185999399) (lf 963882476215304259) (lf 57728185999399) (lf 57728185999399)) (node (lf 1564735) (lf 9297978762848117375020) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 1071984265065775208) (lf 778327) (lf 778327))) (node (node (lf 87420906365067) (lf 3277145) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 8264925050528321617936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 7896125296833490157620) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 1153055654153191432) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447000599) (lf 1008913528579162128) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 95667712540696) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886822541) (lf 1130512367248523272) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 90170020102166) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483200005) (lf 3260675) (lf 17181818990) (lf 2483200005)) (node (lf 417827) (lf 864786796906020910) (lf 417827) (lf 417827)) (node (lf 106115288719513) (lf 9298167906335885885470) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348809) (lf 1130512369261789222) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 6198790635083801870468) (lf 3359023) (lf 1062958370959065158) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 15033172003) (lf 101716168335497) (lf 101716168335497)) (node (lf 12819226783) (lf 117659287601196) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401323098192) (lf 90169080578056) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1187857) (lf 3228003) (lf 1187857) (lf 1187857)) (node (lf 12819226767) (lf 8265006115321614434320) (lf 12819226767) (lf 12819226767)) (node (lf 44535120437257) (lf 7896125297933001785398) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 17181016076) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171548823) (lf 819738699561877528) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 7527136356769936703512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978771065159878) (lf 828747552983023628) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104664461493) (lf 91270471270436) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1543577607) (lf 3162383) (lf 1153029267752779812) (lf 1543577607)) (node (lf 99517413499013) (lf 1135014320561684532) (lf 99517413499013) (lf 99517413499013)) (node (lf 1414164371881738282) (lf 7379562412976084877352) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827037) (lf 1130531062167699512) (lf 1827037) (lf 1827037))) (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (node (lf 3154468875) (lf 7895891089861657165840) (lf 3154468875) (lf 3154468875)) (node (lf 565315) (lf 7527136368864564609070) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 8560027915313891016712) (lf 1876131) (lf 1876131))) (node (node (lf 114908697043081) (lf 3482023) (lf 114908697043081) (lf 114908697043081)) (node (lf 864786797510852752) (lf 6641539518842936737816) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 128106595131529) (lf 117660629778496) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 90169483231246) (lf 7315742763) (lf 7315742763))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 9298167903037351002136) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432081) (lf 1130531059751780372) (lf 14027432081) (lf 14027432081)) (node (lf 1112522164304265398) (lf 127554489745446) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 1153022670817132582) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 1008911876090257472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575925) (lf 7084333445201925619756) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1130531063107223622) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552835717) (lf 3227975) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532865973856059428) (lf 8264898028930557345808) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15369576645) (lf 138550143057966) (lf 15369576645) (lf 15369576645)) (node (lf 7315693637) (lf 7674737322161552801800) (lf 7315693637) (lf 7315693637))) (node (node (lf 1677893637) (lf 3383707) (lf 1677893637) (lf 1677893637)) (node (lf 12282388627) (lf 6641602569237720039448) (lf 12282388627) (lf 12282388627)) (node (lf 51132727140421) (lf 123158993305676) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127590573) (lf 9076626824669780443150) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715094462613) (lf 774711505823563816) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 6641611579735509680158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832672917) (lf 16845930564) (lf 14832672917) (lf 14832672917)) (node (lf 2056435) (lf 127556503011396) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 155659) (lf 14020088509751603462204) (lf 17181474884) (lf 155659)) (node (lf 101165338640532) (lf 900812295390167080) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653868811560468630) (lf 95668115193886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134155184259220) (lf 15570526312) (lf 134155184259220) (lf 134155184259220))) (node (node (lf 13745036271623) (lf 3490077) (lf 1153051258119880742) (lf 13745036271623)) (node (lf 127005875364007) (lf 13087801408) (lf 127005875364007) (lf 127005875364007)) (node (lf 499765) (lf 7084360466799689891884) (lf 499765) (lf 499765)) (node (lf 1024093) (lf 138002668650576) (lf 1024093) (lf 1024093))) (node (node (lf 918828891447050372) (lf 3293515) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611234445) (lf 6715389541134645952528) (lf 11611234445) (lf 11611234445)) (node (lf 8412634141899923931268) (lf 7379562419573154644020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 936823495189987336) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268876947) (lf 3539327) (lf 10268876947) (lf 10268876947)) (node (lf 31339638579221) (lf 7895981166252251250712) (lf 31339638579221) (lf 31339638579221)) (node (lf 100344237589254090412032012) (lf 138552827412566) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 9076842997451894620174) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 1335443) (lf 17249042656) (lf 16509747288) (lf 1335443)) (node (lf 105014031999119) (lf 1008900880973791267) (lf 105014031999119) (lf 105014031999119)) (node (lf 3825639465) (lf 9298023791147809767454) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 1044925283906158628) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 110511187370119) (lf 3227943) (lf 936856480538820676) (lf 110511187370119)) (node (lf 57728185999369) (lf 13691805772) (lf 57728185999369) (lf 57728185999369)) (node (lf 4228309039) (lf 105564659515436) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 140754334613612) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938927759) (lf 3539291) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585063) (lf 7379508356586416799760) (lf 61027123585063) (lf 61027123585063)) (node (lf 48933166964805) (lf 123157382692916) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 91268860657676) (lf 7449927719) (lf 7449927719))) (node (node (lf 47832447049751) (lf 1134986279256350736) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 7527082313574408159256) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898083468) (lf 1130531058946473992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566579) (lf 10067050518) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 747687704002871332) (lf 11074084997)) (node (lf 1351717) (lf 13087653934) (lf 1351717) (lf 1351717)) (node (lf 106115288604825) (lf 9297933724652820332584) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973401625) (lf 1071947981182058534) (lf 5973401625) (lf 5973401625))) (node (node (lf 7379454317793767399556) (lf 3424565) (lf 140751447720016) (lf 7379454317793767399556)) (node (lf 15637749925) (lf 16912449603) (lf 15637749925) (lf 15637749925)) (node (lf 1441187619047702584) (lf 6715425586424339398702) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589668572) (lf 114358336749576) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1224988445433233416) (lf 3211625) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8781505959233624260750) (lf 8265042144118633463824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933703852041) (lf 123157516910646) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258185) (lf 882782498684698636) (lf 7047258185) (lf 7047258185))) (node (node (lf 118208171532435) (lf 918841536568459288) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796967) (lf 7527172385566955733016) (lf 31339772796967) (lf 31339772796967)) (node (lf 1071978770662473870) (lf 16845488142) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974935) (lf 11006574628) (lf 974935) (lf 974935)))) (node (node (node (lf 4764852231) (lf 3457297) (lf 1044925280483475492) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 1008913531129298998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 2056381) (lf 109962437656616) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 1130538758749208632) (lf 1827027) (lf 1827027))) (node (node (lf 5167521805) (lf 3506497) (lf 5167521805) (lf 5167521805)) (node (lf 15772000427) (lf 6641539514444890226704) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 7527172397661583638574) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 8707610875103090622472) (lf 1990891) (lf 1990891))) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 105564660367504) (lf 8264852997332330070040) (lf 105564660367504) (lf 105564660367504)) (node (lf 1044949476249747592) (lf 7896125307828606435400) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 114358739402766) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759301641) (lf 900827138461597726) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091751) (lf 92369580261406) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 738675561106538518) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986815065) (lf 108863999754296) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1106053) (lf 139104664527037) (lf 130855172161606) (lf 1106053)) (node (lf 1302683) (lf 11275624488) (lf 1302683) (lf 1302683)) (node (lf 31339772813337) (lf 8264952079822667284510) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 16510050422) (lf 1761367) (lf 1761367))) (node (node (lf 22541666230281) (lf 3440927) (lf 1107986671322464312) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 963880284506996808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1024061) (lf 98967589650476) (lf 1024061) (lf 1024061)) (node (lf 1810637) (lf 1130538760359821392) (lf 1810637) (lf 1810637))) (node (node (lf 17043571204103) (lf 3211601) (lf 17043571204103) (lf 17043571204103)) (node (lf 11611185293) (lf 94567664025616) (lf 11611185293) (lf 11611185293)) (node (lf 12027736542807803314182) (lf 105565196386356) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 1062924286098604040) (lf 16443613413) (lf 16443613413))) (node (node (lf 12147957909) (lf 878288798419763216) (lf 12147957909) (lf 12147957909)) (node (lf 31339638464533) (lf 6641611576436974796824) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082885) (lf 16845438984) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 114359142055956) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 872488965) (lf 17248813248) (lf 135255500439656) (lf 872488965)) (node (lf 999903581552459926) (lf 11544059948) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362543129) (lf 9298059819944828796958) (lf 4362543129) (lf 4362543129)) (node (lf 135804116066455) (lf 1130534359360454692) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 92919001325701) (lf 3375401) (lf 140750642413636) (lf 92919001325701)) (node (lf 11342766245) (lf 14362001443) (lf 11342766245) (lf 11342766245)) (node (lf 516143) (lf 8265042159511796252716) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 140754334695542) (lf 1843297) (lf 1843297))) (node (node (lf 10671480971) (lf 3440993) (lf 10671480971) (lf 10671480971)) (node (lf 11142328850567594852366) (lf 7527091316375616405520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874311) (lf 7896071254737473241142) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 114358605185036) (lf 16040927463) (lf 16040927463))) (node (node (lf 84023517546404981246148614) (lf 774702701744513048) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 9297969744653746339864) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040730823) (lf 1130537656016338952) (lf 16040730823) (lf 16040730823)) (node (lf 7852564533) (lf 17181098006) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 828752497295687716) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 963869287243235380) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 833265998702641304) (lf 9297942731852075089960) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973286937) (lf 140754334040102) (lf 5973286937) (lf 5973286937))) (node (node (lf 5033287691) (lf 3277113) (lf 1108013059601662040) (lf 5033287691)) (node (lf 12416524425) (lf 6346364587667236257808) (lf 12416524425) (lf 12416524425)) (node (lf 12953575609) (lf 98967723868206) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 130851011411976) (lf 843877) (lf 843877))) (node (node (lf 79724190736521) (lf 3244397) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953444521) (lf 9298077826646756917264) (lf 12953444521) (lf 12953444521)) (node (lf 128106595147973) (lf 7896107289032050409536) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 936825694213242892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782210711) (lf 10200834072) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508503) (lf 7896125281440327368728) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750395921) (lf 1130512367651176462) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986798679) (lf 134151425392676) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 9076843009546522525732) (lf 9597689991)) (node (lf 30239321546759) (lf 1135014320695902262) (lf 30239321546759) (lf 30239321546759)) (node (lf 2056383) (lf 8265105207707556298792) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 107762542116932) (lf 1728715) (lf 1728715))) (node (node (lf 5167751181) (lf 3195205) (lf 5167751181) (lf 5167751181)) (node (lf 1417261) (lf 7526983229984559317008) (lf 1417261) (lf 1417261)) (node (lf 11953940561512800755778) (lf 7896125293534955274286) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990819) (lf 9002839845076273135624) (lf 1990819) (lf 1990819))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 7717953587) (lf 6641584554839210524696) (lf 7717953587) (lf 7717953587)) (node (lf 1679563) (lf 117661166649416) (lf 1679563) (lf 1679563)) (node (lf 68726792429613) (lf 135249460641806) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 48932092846101) (lf 963857187447791646) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669463) (lf 7084324430306089467934) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761491) (lf 11007123492) (lf 1761491) (lf 1761491)) (node (lf 7852597305) (lf 129754720993336) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1597573) (lf 9445872513899808129212) (lf 127557308317776) (lf 1597573)) (node (lf 156136825323532) (lf 810742501865848876) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362543159) (lf 8264961087021922041886) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254343) (lf 747687708499165220) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 79791760533807327459983364) (lf 3178789) (lf 1153049060304551992) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 1135017065582231619) (lf 22542605918217) (lf 22542605918217)) (node (lf 12685058221) (lf 7896026213243641315372) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 138005084799064) (lf 6510338135) (lf 6510338135))) (node (node (lf 9961376916589078724614) (lf 3424599) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 15906218125) (lf 7084333429808762830864) (lf 15906218125) (lf 15906218125)) (node (lf 15503794375) (lf 8265042163909842763828) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1153049057083326472) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238247673875) (lf 864770297587589136) (lf 30238247673875) (lf 30238247673875)) (node (lf 93089501971846011145191444) (lf 7527055291976643887128) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724033677) (lf 828747552714588168) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 135249863294996) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 17181802604) (lf 1409392645)) (node (lf 303139) (lf 1135014320024813612) (lf 303139) (lf 303139)) (node (lf 101717107974313) (lf 117658348077086) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108003719927611542) (lf 140754334023716) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 110511187435657) (lf 3375405) (lf 936857580050448454) (lf 110511187435657)) (node (lf 12416524455) (lf 1135024764781297750) (lf 12416524455) (lf 12416524455)) (node (lf 12953575583) (lf 8265060173910305767468) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 1152999579059339272) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11745222791) (lf 3539297) (lf 11745222791) (lf 11745222791)) (node (lf 12819226791) (lf 7379562399781945344016) (lf 12819226791) (lf 12819226791)) (node (lf 57729259986953) (lf 7896107283534492270646) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 130851279847436) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879251) (lf 783709902542848024) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 8264961083723387158552) (lf 134702322458773) (lf 134702322458773)) (node (lf 13624729743) (lf 1130484879725854732) (lf 13624729743) (lf 13624729743)) (node (lf 139104664576181) (lf 1107967979624792086) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 9002839860469435924516) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 12080021539) (lf 99517413531813) (lf 99517413531813)) (node (lf 499755) (lf 8264961092519480180776) (lf 499755) (lf 499755)) (node (lf 761931) (lf 101165472350264) (lf 761931) (lf 761931))) (node (node (lf 11476787339) (lf 3473723) (lf 1153052362060709992) (lf 11476787339)) (node (lf 3154485291) (lf 7084234350616960499728) (lf 3154485291) (lf 3154485291)) (node (lf 17248559293) (lf 100067235512366) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 6125057697579801018376) (lf 1925349) (lf 1925349))) (node (node (lf 114908697059465) (lf 3244399) (lf 114908697059465) (lf 114908697059465)) (node (lf 11611218065) (lf 138548129792016) (lf 11611218065) (lf 11611218065)) (node (lf 128106595147913) (lf 8265060184905422045248) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541313192) (lf 6789077437138304417806) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7896026205551489900690) (lf 756694358199435294) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 117657945423896) (lf 65424633159703) (lf 65424633159703)) (node (lf 1513262256791027728) (lf 1130504671472320532) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 135805928259798) (lf 108862791794726) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 10134610055) (lf 3277079) (lf 8560118003799113007142) (lf 10134610055)) (node (lf 88858040197222780681601030) (lf 918839882200670272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 2056363) (lf 138549740404776) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1130517868967493702) (lf 1663131) (lf 1663131))) (node (node (lf 95117487743109) (lf 3342661) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477723173) (lf 7084306408210998558736) (lf 59927477723173) (lf 59927477723173)) (node (lf 11953940561512599404548) (lf 117659421818926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 882780299661443080) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 8264898033328603856920) (lf 12282405043) (lf 12282405043)) (node (lf 1663115) (lf 138551887888456) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 8560027918612425900046) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330573028832560988168) (lf 13087522846) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642742935) (lf 8264916051025648255006) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443400389) (lf 12349300792) (lf 16443400389) (lf 16443400389)) (node (lf 1693418338862694456) (lf 108864805060676) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1597575) (lf 210014640521278) (lf 17181573200) (lf 1597575)) (node (lf 1302559) (lf 900827139401121836) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 7527136360068471586846) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 1130511269615927332) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 79791760605869320014209028) (lf 3309861) (lf 7674737355146901635140) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 963882483530252364) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592311) (lf 7379562415175108132908) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1130537662458789992) (lf 6376054815) (lf 6376054815))) (node (node (lf 96216999387275) (lf 3359067) (lf 96216999387275) (lf 96216999387275)) (node (lf 1433647) (lf 95667175669776) (lf 1433647) (lf 1433647)) (node (lf 14430036103) (lf 8265060178308352278580) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 1153056753664835592) (lf 7047274567) (lf 7047274567))) (node (node (lf 30238650327059) (lf 9663963152) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973740181) (lf 9297942723055982067736) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 1130517864806744072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 101165136543766) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 135256305746036) (lf 4630683653)) (node (lf 1351843) (lf 918829992434565166) (lf 1351843) (lf 1351843)) (node (lf 101717107875993) (lf 138549069316126) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288983) (lf 137999850078246) (lf 6510288983) (lf 6510288983))) (node (node (lf 7379382255801213173892) (lf 3457327) (lf 1107994367903858758) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 15033720928) (lf 128105521160359) (lf 128105521160359)) (node (lf 864796144030826654) (lf 9298122878036193493036) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490641) (lf 91268592222216) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9346855575561) (lf 3260771) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040583343) (lf 105562780467216) (lf 16040583343) (lf 16040583343)) (node (lf 57730333745221) (lf 8265060179407863906358) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 6789140486433576091660) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615582834823) (lf 878307490654584856) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 7896071238244798824472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999913480043151502) (lf 1130512367516958732) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16980549813) (lf 101166076067876) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2617319431) (lf 3211535) (lf 891802892078989348) (lf 2617319431)) (node (lf 125906229502117) (lf 900819991971561526) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564861) (lf 7527136365566029725736) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 1130533261190987832) (lf 1810643) (lf 1810643))) (node (node (lf 1140957195) (lf 3375425) (lf 1140957195) (lf 1140957195)) (node (lf 7181033515) (lf 8264825971336519286800) (lf 7181033515) (lf 7181033515)) (node (lf 581699) (lf 7896071250339426730030) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 9002749773083725561864) (lf 1925351) (lf 1925351))) (node (node (lf 14026940557) (lf 3277173) (lf 14026940557) (lf 14026940557)) (node (lf 105564794618024) (lf 7084261376612771282968) (lf 105564794618024) (lf 105564794618024)) (node (lf 128107132035209) (lf 9298122889031309770816) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960523) (lf 91268994875406) (lf 7449960523) (lf 7449960523))) (node (node (lf 1253401) (lf 810734798842003486) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 138548666662936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206729) (lf 1130533258775068692) (lf 15101206729) (lf 15101206729)) (node (lf 135805122822326) (lf 130853024677926) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13355901063) (lf 3375389) (lf 1153029267886997542) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 1008913531800387648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575917) (lf 7527055302971760164908) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1130533262130511942) (lf 8389402717) (lf 8389402717))) (node (node (lf 774698310208405636) (lf 3260743) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532857727317475340) (lf 92368640737296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490495621) (lf 7084369478396991160372) (lf 13490495621) (lf 13490495621)) (node (lf 7315693605) (lf 891787498916200456) (lf 7315693605) (lf 7315693605))) (node (node (lf 3556974613) (lf 3408255) (lf 3556974613) (lf 3556974613)) (node (lf 16308953267) (lf 6715389545532692463640) (lf 16308953267) (lf 16308953267)) (node (lf 59928820162629) (lf 9298167931624653324364) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1153022669206519822) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 101715094462601) (lf 783718705078321192) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 7084333437505344225310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443482261) (lf 16845946950) (lf 16443482261) (lf 16443482261)) (node (lf 2056427) (lf 129755526299716) (lf 2056427) (lf 2056427)))))))
set_option maxRecDepth 524288 in
private def p34627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa428a8630a40b1a2435186c4a2af02048ab5203837a1aac31a52018d4a1b222f2c5e523cd32466488d11091a321a648c48308fa11fc64841db83b63e340f68fea83b707ac0f88f9083af076c00d81d6a3ff47fc9008fc905423fb2900c2a5054e3efa8ffcecb1d820a8c75e51fd847e013413051fb89461a6c7eb51f9886210b45d151f78ade16fa3c4c16b03251e1e3c486d70f0d47d634180e9230a1dc418089751177257445d40d98b8a16f406c813aa3e71c6413451f18bf219e28f7c0d101fd47b63ce87c2a3d71e7438a87c2a3d304bc01551e78d121b128f2c4b907f9478e0b581d4a3c31b548efc6d70f2d252e46e894a84a308dc01c82f904a14776068813aa3b71aa433c51d981a2040a3efc7fb10551f6e3ed86e10fbd448610791210cf10a4639f8290a3ab19748ea51d78d4a1b148eac6610b791b363449192845f1ab411746cb8d9a197436551d3930e236e22e88eb11b547461ed8981119b259c4664231897a08c28e7c6a70d8947360688100873f0e7c0c951cb84860b940154dad9b5a1f8c6d051a980c246a247cc3cd04f920d6426883511f2143a8e4c01d0de1471e396850f89be143a869c33f0f2d426e84d908f8fde1fb4847509ba1361fcc86951c58402114a8e1c4df00da14428e0c70304aa46fe3d9889d12bf25644af51bd86ee11ea845c7e50fc6422a8ddc2410e761bc28dcd105109946de2328678a36b1a942df51b380de463a8d8c099113322648d7c96b109d46b68828944a357468c48651a989be143c04c91a791f225a4426479f8de21ff43cf8678a34b1cbc3a8496f846e453c12a484592de211449686b692cb25cc3fb8847908e2592279c4dd09e5142e26f850aa34725a447c51a18cca19dc2d0519f846e09428cece0f1c061f9c703519b90b2226a8ccc56f0b41465e184847aa32b17dc33c51938d4a1b128c8c38f0df200f4129518f85c6035c09d518d8f7e2052084c1bd0d5608ca082c10500220422885c4bb22153f5e7eb86b6a3171a3c27c85a0a31312a40cc82229efb12847be51878f761ed43785185891a1dc440251798d723f5e2648657926624d4473458d841e08ba2c4c5890cae16327c1c62322a2223a40bc693102d0b263fd8815102e1e7438786f0818f08fc0238717075a0b2413340c5818e003c0624f7b80e2031241cc5b10c6520de0068839106d3d9635c8f55904221f6875892a8117259c43e408784820fac15f828e80b3017402f806100b601640438f651f463f5c19c824122fe4034045873f20221fa47f382b707d60a22045d17f201a09047c182911fce0fec3f4901081131be41284087828a017402d80871f4a16c47aa4087828a017c02d8059010e3d9c7ec83390e8245fc8af8f83202e0fec7f487e92039021e04480870116017c02d805922f21d047c18f7b0b6245fc8c28f6a9ef71d047c183391ef646167b487f31ec13e0e12091849ef709043a083391ed6154c15d8f7b1f05461615b83eb051d3dee7bd828ea30717bc31a51818bee17ec33c517f84821cd415d828c8687035c1a1813aa2fb1c243a8517b86fe11ea7c3c68f0b453e0e27385530e6614827c0c37707fd3df624184c89ef33de47c38f830fe63df27bdc1c316e53de67bd8f810fd23de27bdc7eb0fce3dea467c959119d45e62d88f5ea2ef17bc33c51758d1e19e2436c96b10d9254e4b489528b5b16a42d686290cf145ce38c80550a0d23d649488f4a2e325ac44c48a18f3a1f72421c843114145be01580db8426036a8b1c337066211ea48ec9591239212e44a86b9109624da445d163111545b63898784a2d71cfc147516984820a428b3c17103a545960b581d2a2c725f4495418d830e063401551618d1e1812118c6ad041e04e4118515f84821d04148515d8d1617942d0485992c22162437c95910dd253e4b0894ea2b71fec40b515992d623ba8abc741051d244e4be8912a2ab220449648b992e222e28a9d0f71259246649a8918a2a3211c48b514f91ea24a444f514d8d26169248dc8ef12d6246a8a5c8c712ce220a8a4c8ef12d6251a8a3c4a5095e336a8a2c7ad0912200a4bdc7610f05230e4bd897d1185450e398874ea2831b543ec47598eb21fb43f78fea8eb33fb43f890208eaf1d5c36a8758a27f3fc481287f3205944f64248976a2771cdc3ec51398322140c3065137a1d625b289ac97f226743dc893c487224d44c62038471068d44be121824508f544b60e182049147228c4b488eca2571fec24d877f103144a63f187e12041449e34387ad10054496470888192e22202891d113098944860b9822e918b25c4462511f89d213ac33c511d81fa097418e511b82ee1e94303511986ee445e171849708f544563438218a22743dc470511184ae0d92887c687100544360c7820ca217083c0dd822ea2130b441b25107912e44164b488a2a20743a42655101930e43fe26288e9909623a249cc83512721b4a45fc95d117d22f64be88bca1fb05ac01550fb841e08c287cc5ef0c0d43de4b8896ea1eb128c26490f3844a43c646f90ef92fa222a876c985112724d444950eb92fa25ea874c97b12fa237a873c4a121cb120426480e511ce086c424c849110d438e072821b10cb0524266c88112e22192265c4cd08aa132a870c6810902086286fc69b0946088a35ec0bb04191aee35e86530d75437620a849f0995) (ReplayFast.packedGroup 6 0xa3a4b8c06b243525ae11b91c092d3122c87149678e6e4aaa4b0c7252461257624691f48eb31d6489f495989ca4ba24a1c07925b9250603792ce927f1cbc946493d8e0e48da49ac151243924ce0369218925301b493c49278fc2422a044c237011124963fd918c92431a3c89c424f846e093a12ac23704a9093611b824c84a708dc12944ef89ba13ba278c4dd09e113de26e84f684ff08e413f4277847209da288c4df0a2109ee11c827a84f308e413c451389be144a475c53f259922564758894911323ac444486991d621a246bc93511ad237649a893290832374420485391ba214a469c92911a520fe494883e920324a44804879925221e2431c92910c5216e494885a9217257448548b392ba22ca433c95d10cd231e4b388c69163259c45848d592e2235241ec971107924264b8890891b325f446c48c992fa23221bac95906e915b64b0856c92232584488485792d6215a419c96910651b4e4a186d2923f25043694907927e1b4a482c93d0da5196e493865a91b3247c32d48d7924a196a46ac9210cb515b6482856c91a7241c2b6445d91b21172460c8d508b922d646b845c907b234c22e437591820dd2170c8b505c1003641e800c907720ec00648339066003241fc83f00192106420800ca4a7019c929523580da48d2202c4e70809494629a9250a3e708fc8f942518dfe09428e3c06d238d04261078108902f1fec40b5191854646421a1c079068505d6108817485db090c176428d84820a32145c241051509a611f826884cf08fc1334263847e098a132c23f04c90a2612082888ed31ffc3b448158ff62052409c7fb102520463fd88108a43139c2904381848a0e02130c23f04c108b6107822c8467083c119422b841e08aa40cc7fb1031443e247910e8a0f1394283516b80fa45aa317c73d0c5d021e03e80868667090c199525b80f2496a8afc08122bd45ce2729172a2571a4c89552e98b2e141a973c47108d60ffa972c02b0dc60a32971c0490ac14b862f786309ef70ae40aa8f7aa5bf06cc01552dd8572055406052db82b602f296cc11d00554b5e15e9156a5ab01cc12082b906720a32969c5770cf14b4633085c2a59f0b3c0aa80bca53314fc94c52cd807e4a62965c193004203fa964c65d258f19842df52578e22495a962c4b92231221e443845d126a2362961c073057a490a456c8dd11594b0626c8452a4d30a7493452bf87c211ea95ec56f0b454aee39b87d6a35b46b43a54f658d323d928b5c24107f645aa90fd21f0e954ae641b88faa56f19bc31d52b5863e0462959c24107da1cfc14552b18ade16f2147c241051e0a341f09162a487090492152af856e455a956d12509854a6e26f929aa5571b9c3eb51f18bfa47c2954c239065209ea27ac4dd09e909f611c827ca4d308e4390926886671d9419952a7856e0fac22852318472494c1949230a54b1c7c41a52a3827e0262148c07d04820fec14852a18e3e143a8abc24122ad4a7e01881ed01354a76098802aa5371864288529989ba1bdc27a49238c42245e32d891712ce248a8abc3eb22ad490e39f9242a52f1d8c33c494b90a6252c3a552959296214a949c8ef01354a260b281e5035d495610092888c5b18b492a52918b7219e2317c4e700fe18bc290528f8d1e181a946c2d30ea54a2e1698756800f001c08c45c58ade19e22e0c5c10cd2171242ec96910b9255e4b08956a5130114061528781920462468c97d11a211722d3c68f0b4d49163999244a50b1e743eb5283a4e6494a940d27b012d49fe383809ca4fb1b3c287527b90a62374481850d89be143293cc3cb246948b6036922d246949de12091568c1b07ec06146098c12197c306526580da4992916d22d115949d638491a4a4e7046443088fca4e31c24937c7310ea149b633786690c61492e39a82c10aba492a935c03f02ca13d40d788ed10e325a44385269879609f292bc4e5009e495a933c31f0f2149963949225013d498e030922fa45e026a930c56f0b85027e11c809ea4bf1d6c3ba525d8c1e1f6a117c22f23b9496e19c917ea4b31b8c372802aa433137c1eb9219246a48969128900a4af167428352458e16491292ac6270cf1494e392850e86670ccc18480d705d94946030872887f30fcc1fc847a87d30fa423d493b92d624ec36951978f021e144079196a49f0904147524d8e66153c925c70b0ea949264778096a48f48bc04b48f98472017c04fc72b11f102763b0878480030274000809ea48b153c3a7524387da0a3a920c72d235148f626e923ca35f220444648efa35e23ba91fc0350c7148f601a84f4a47708e439583d704f948e639a923785761d4291ac2390e5a09f2043c735010d48ce1e2860f0fb948c6480922504f548be429922d91ba240c8e3472989be1ca430b8510a4570cec8bf52298bde18ea189c313060e11ea913d15911f5489649488aaa4471cdc89d86e78dce1e5a910c3170b3a040a90fd1a31289487618991ee8c73137438084f48c6f18dc3338638a437137c28881ab10ee23fa90cc7290c3e14421cfc04b0042034c1cf847aa42f026c428c92910a1101639e80750a41100e2018469080948563848754a32308dc8c848a7914e21864b08860a427004c00781d2a423003c0ea487792b221da907c5e323250f0e12c8191077f0f0c23083bea41b1a64258920b903e48268768222a40f)) (q (ReplayFast.packedGroup 6 0x3f3e024855d01813f2e02084f49f871c8414f827a9f67213c4269171220a094c8cf827b04fa12141c482d7094e20f446583da9f3b1abc4174f7780be0a7c94f44f1807e13c25a8d1990ade19742de4345868a1cec8b4497182d64b648f1490f868a48c20d4c16503c606a2486c06b2535034e3b280d28bab00ec2c085d491631adc46a892c8bab1754487890d22b2468c93e48af86ee0ee2450c2eb0de1174e333866f0b8502a605488a125863f442e98fc70fc63f3c38492388ba7174c7e348a19f8614247df8fc70fe21fac82646158cda19dc2df4611a44e494a26ac6df0f010ea61d484d508a5034e06982ec8ba73f2497787e725863f422bec64d0c7e2f5a2bdc4b7238113be397904e81533d747de8fc7232e148c7e28fc3238e23ec8ac88a10aba02a40ad8fc11e4a00ec97440a98ba6465c2918fc3238e23ec8ac88a10aba155c0548f7720a615ec7e08f9d262215f47c586111fa21cc47e287510de61c1c277857f1f9518463f18fcf1fa60ebc960457d8e5a137c032823902ca07942be457ba32e15742ab87430a4602142bd8fc08ba73f1c8cb80b703be148c7e191c711f61cb426f8065047222842ae85570e8602a4042905703fe08047e0857b1f163e7498881650afb00fc41b810d12e115ee204857b0c7e3ecc458457b9f8a174c82a857d0af60ab44578b510c2a184446c4b51a1c62d4282bd1971142155c0549053a0a63efc3f8904ca0a71fac3f1905724ea17027e1d1971142155c7e148a191423f1a79fd3190ba922868298f3f232e13b42b08fc90fda1f9c7e888a11f9d41563668afca0a714247e487e70fda413682685c09e7f3f048cb855120c21f9c3f68f3f20c9174e8e391ab0ba5413e38387509eef01c47bb4b3b89b20d9257dc4d906cd22c657d8b3b055a22c447184caa09b3f449988fcea08f0f8c0ec4fb580d249a27d9c4d91fa53ec61d786029eef4bc405e4f7580864b6a7b9c8d910fd3d0e08681a881530b4c0544f418d12181279fd06326621702450c73d250902a68cb82930a460b3c05488a120924144991906120ce4b3c3f8873d250a41b2450c2cf1e7e02a48cb88a1059e411c8224933a43e143a450c2cf0526148c4508f411e864134499922d20b20f143ed4f43a09e4b3c3f6873d250a415a7a0c0630526148c1e587f31e86416a450c063059e0a4c29185511e824134827893312c248b482c9055078a1cdc3f688a120ad3d060319269115624048e387f320bd02a616780a91eee3cfe7ba8f729c53468c8e340a981523ed41678fb10fe63eca054d197260202a42b040b3a38e468c7a040a9a6023cfc1679197015202ec1498523016638a4713906120924144833806724ca471c4b09329245a41bc481906b078a1cdc45681d903ae09ec0b9831f25921ab433c87670f2d02ce16780a9017602e405982930a4641a482690450e3e471c91691a3078a25140ec802124424c0c8295069a08e02a405d80b901660a4c29193290fe6417c8e3922d23460f144a281d90042488483493038dea1d2a980cf3f232e02a405d80b9016615448fa802102d605cc302868f0201411e3f990469e871c8413e91051e83251497d4f3f859e465c05d82930a463f149808f3f0a460a4c05d8f430fe63d0279fd04d208a4c0c79f4f41a0be411c9818f409e8741848248f43260701940658141238e48b447e83c510c2075c10f8116a6030b3c8cb80a9017602e47e2855126024b1c7c58fbf03de3f1a980d30123ea05ac0b98fc10c0a1a3c9818adaa66706240ba53318f3a4aea997d14909dd20ee41d8118a65b0124995c70b0a0d4ca6390872d20c14c9e3988754a5eb01cc15c80c0a59b12dc1155197a5ea465c96693111add3dd63f98f74a64b12ec1155323879648b297bc5c30ade035606a8100a5eb01d489f92f4a32f3f148cb92f726463f12979c2c100e603028cbd1970e164bcc9865197a32e4bce7e28075227e4bca991cfc30a4a3f0297bc075227e4bda41dc86110754c86302931f8cde168298ec6690d894c6e15c8073246d4c6648888f0a62f141c38a8606a62b1a9c1165313819620da988cfc31f8e18647ce52ef9f921fcc7df52cfa59e4bba97ac40525e94c3e03a913ea61b24fc2e0530b8ae6036a710ce211c4619e2898c4b922614c26356822ca60f456427853058b0213ca93ed27d09e54bb63838752a59b01c4966913f25d94c0e2c08f24a5e3004c8fa52cda59a4bb69768049008a4bc2980cf5d02823c92978d2c925561812966d2ed002601c48fa862f03fe4b3497852ffa2b213d297ec63f0c9a2f2297dc6f70e954be639c8520a32f465c7e252f79f9214ec7e052eda5da01c497b80c303fe3efa97bc2cf1f7d4bd67e48fc70fce3f42979cfc90a8a3f1a978d04f25df41643f39050a44b489491a52ed80e24bb406181fb259a44fc2e092c925561cbc3a9870b0c094bb616992cca5d70ed430152e98b0213c296ec7110a0d4b3e3f587f320dd4b367e387f31f914b1e0b591f4a557199c33785bea4f31a9c87d48a78232229c13d5197a32e417c2979066a4d7464c35292d0a46f0cec918c73b0519487601f84f4a4371a948fb521990de00328fac1d503b212ec8e0c6ad21f5465e2a2852d20c146363a08520a27f1ccc2905139822620da871d1930d4a4b1a845c70f232d25f60f2926a873f084c1cf428f856e) (q (ReplayFast.packedGroup 6 0x520e0298788813b165404e451180c214428ddc761237552063028fb1842219943398fb1032551fe388947d8b2a141aa3dc8090c0551de03082a128ed51e614d947783e2026a92cc21104264962983c099260e213aa38d47104a151d602480450c0951ce33286730c0951c644f885126e951be27988ef013151b62ac85bca8d71a6c22b54698e6a0a32a33c4a3098d24963488499124951961d68262a8c703bc10d546189d6139c319545f8e221c3c301545d919a238a3b3c7ff0ece19e2a2dc681276107360e381cd0055516634c868111a9515e2f78604a8ab1a649fb887d0d6d514e047814ca8a312ec35581cf0b19513e25d81bb0455513635581bd0459512e35581bd0b19512625d81cb0455511e340943ca32b46542cf54458d0250f48aa86b6a8871a04a1e91550d7121a64348936a88319bc334863488af0894181c88b0d6d0bfe181845705fd50fe87590ef09625074112878b0216171a95bc6a9256e171a906c5ef0d52145490386330f8a0654906543d8916039410d543b91c21312a1cc47f28114eee2ee9198a30b19f49dd9184a86f1314a1ad0e9103d505e3469416a8671cfc14554318cfe45124aec2d712b950be2fa8174a85b0114060542b892a20949c154298bb61b12a13c49522b55096248844309b5508e03c8288a84303bc18053c38d1a4f0a196c2d704da0cb2a0fc5e32409507625886a11041506e2bb80daa8331c4c13253cb82ee4f2aa0bc82522b51b9e37086e6a3a71f241b591d3103d505634688252785504e3e3896592ca443a9d3c7f7274e207a86dc7ad21b5504603e8288a81f1c4c131539d8d124e72a06c7370f2d502e13187170e262062a04c2d70601501e3419184a80b15bc2cf46c98d461b229f8c57727e1500e14291e4a80320fc48f53d98d3a4f629ffc7a5221d4ff63e393fb894a207a9fcd0eb27ef1a649d053f381ee4fca9fac25707714fce079802aa7e3048406d53ef86ee0ef29f6d12310054fae3e2819508050a0e14183fca7d31a849d053e7898a4f968898804a7c720a436553e1832a08129efc36b27ab12249ea53dd8e2a141a9edc73b05154f663e3881ea7af25b48a253d58736231c4b98802a7a7123c343876b10094f4612b83baa79f17bc31953cd8a3a1bc29e5c7a507794f2613683d8a78f0dac3e4826d07b223344c093a0a78b1f2469b53c38bc648029e0c18f07794efe344920ea77b1a9436353bb92ee237435953b98d4e442a600c4af096230029cdc4bd27354ede31f86baa76b12c440f93b3a1da08929d8c17f04314ebe4bf93ada1ee45129d5d13710054ea63fb93a7908e26029d2c8d713094e8e3e8881ea74312ac3e4881ea73f0dac468539d8d461b1a9cad3950b0d4e6e0939278a7331a2436353978e6a0a2a9cac90b1109246648c8984a7271c5c131458b92ea242c2c55391910221ea9c7c6070c064e3602992dca71701441305389832a1f1420053878e1a098a9c2c26304c21b54007828ca70712cc21e84daa703017c29a872d0136469c288537f83f6478a9bec04704c94dee98785570386030a987c557261d43f603b90fca6f31cb413d416d82da0e021a2c079068922d637c8033109e21348b891050112094c7e1848505ae22d29bbc6ab0b194dd604d8059000122d6390805f1f8609f41b584a7065e22fc45a5293806a07c431cd2930c714dce3868750a53300c494f88ef25314dc609e91a8a66300d4998490f80f2243a89cc70d2349166e027859b0a0d13d601884f48da3013413241a9909a21c4882884f04724b6c1e581650da209dc89c81a8a6df134423d536d871e09329b5c89904a54d5602893549f971c147e553698d5643ea9b3c00f04cd13d62a084f4a6cb0a34962924ea6c7014438b83b704cd4d8601a809aa6870ce49a152a3805e016c951535f85860eb4133535d805e1c740a2894b929602629acc4d926b14d6e1948fc2a6b30adc1b349338e3a24ca4acc70b0ab225629abc05520dd25660278958a0df0ad483752918e164c622dbc5b725214d56165870d26a70eac133534d87224d329a8c7090e9d4d3e38284f2a66f1c9c017813f266d4d363818252a60b1c1498253498e4a4d229a5c5590ea54d26017814523514d1e2b88768a68b0ddc200534382b20d829a0c5230ead20d641a809aa67f1c9c13d533d9c52213290ac7330a9e485299dc081051d4ce6393805f02864cde1948099237209ea998d33101354cd60af8366a6634bfc4275329a6460a3c36a826704ca0e74182916308f60f9c1445323861a0e9c13053198a9e141a988c74105194c0e182847aa2130cf42679108a60300bc09f92f180b6494c8d38096a5df01cc061485590aa03c28a4c4f322921d2a974c03f071e094a96dc069079609f296cc71704cd4b3e1bb84b908014b0e386855725831ccc3aa52b9831e43e294dc1b702e94a1603881ff018549f6166804700e641ba934c70d04c9476e2f791daa463199c362522780821c1427a838f243f23dc4218252a35709348cbce29112d45a62f98174a1c71c148cf914f09e941be39a870d249e0a3413392c504c941b638c8266a0d71aac8c150698092156c06050678e320992832c07103fe02f2831c4df25722432830d2ff11f5417e0238260a0b721044818512a0b31aa4930505780e60ae405e50558d5218c2829c0750aae0302826c6ad0b19) (ReplayFast.packedGroup 6 0x220487b82192796443a97fc499031e1efc1de52e98502479295ac69d2745492634e84a50f8e50d48b552438ade176c2e152198d4243bc8758223079e207a739c6851ce5485e25e81390465485634c86b6a3931a5c8d6c6810d6d45ae21784caa2af073c992514f8d16176c3614f839f06088a7e1c0cb006e48627d8c69f0336088a7bac12902c53aae3568ea9825243ea750c6b71d3b21f440f4e95837612ec1fe4e918d0e086a744c56f0bb6168a40bc77f102d39ee42582249ce7039c10d445d8cfa1ae222cc49f05ae130c22e83c7878e0caa1efc047058a50621eec3df08b20f72737c3950305398602f8fc29cb71554a5c45c5a61e1aa42ab932d0d1e17bc2e24e578e16153c98c8081227e39463478e4d8ade476a160c73505821d4a723cdb9027e371271ac06d126538b670583110e2611942398dc9077a098a713c04125fd386e8d6827a9c2f17648fb4dd18e0a01046e8496180da25826f3c035260d0ad615a831a9bab007c8e44dd189e6453c8cf4dcd8ab251fa6e0cdb103d6485c44f4db18e0a4ba26d6c54d1b1716548b9431b809a0c6a003ce0b1b16001a6c9c8091b2313644144d8b9b16364c6e08e351b6219b46e687331b5a1e2c33b85bd1b2637046f282931b221d5c26c85df105d373638394869b830a4c38383112832365c026904f0dbe1e148d085d90ead36c6383829324dd36b614984ef1b26362c38382931c8e38b474a8eab05360c4473094650fc63aa26c9c2932901362e3838293292237946d68d8b1b26368438382930cda11b4239867324de18d42038db107ae186c6a24dad9bca0a4c6e08dad1b22372602894189b5b1c1c14982110cda19cc107926f03fa36b47d8800f03aa52d43184dad9bca0a4c3838dac9b833794383829328e636b69378db11b5a0a4c33b866d242a1d5c277946c9b2f0154a0c40079c16001c38982930622365ca32941900aa01443044007800e533a6ded4a900f236f26d2c079291d001e6f28e411b4a001c00780791b92373409e813f1c9a37026e6c2931b2e37947208dcd1bce36947488007010239ec30c85351c4e00cc0f4805d2501001e1498d971bca39046e68de71b4a389c0198e9103d20174336867324863a8431a8dd1000e213404b85230a6a463473d40078c3607a402e82932346217443892511cf64c4493b831f06720f146e48007035d37466f28e411b4a04f4a478dc9027e050c6e08e89062e16640824dcd842219b4339820f00fa45ac1f591570c6207726dec159291d36961528dee9b2f37946de8d97299653526cbcd97299a36926decde51c2e0a4ca0c831100a20134007802d00aa48dc70d93431b1a379470b82931b9a374402d8dbd1d22396c6e08e730a8207c4065813f012e4bc44268e7b10ba4ad49884dbd80b639bc1538dd51b7a394472b81ed11d604fc9244e1b9c2e0a4c007923729a1385e70d8da51b260a746cb4dd19cc20a9c74e4dcd9ba20a9c6e64d919c2e36446c982951b2d39361098f749c5b391c14b8e2c9c6b38d414b8e4ca9a319b433b94a90b85390672094d11b4937b602581629b9337441528dc89bcf37b41528de6a99f37946c64e399bee0a9c7034e1ba99e534a70bce1b05420a6c70b4e1b9c720a5c70d54d59cb60a9470d54cb854e532a720d4d51c820a5c71354d5853e0a9470b54d39cb60a7c71c54d19b260a646c854cf854e0a6c72054cd85460a9c6c854cb9b4a0a8471354c98386081aa49c73525d9523e109820f067204eaa3ec1fb01793dd618b80fe86371c4c18d82649bcb3dd46f28df3127b1cd449e4de59bca37dc149829528f946768ce82a3053a385a8cece1b053238e27bacde5052637dc70382a328f937961498f751bca490c8ce94818e0e52426f2cde503fe0a4c3368673292652043838557291e4c3aa49d48105261d5c149855f29253dd6149806f00e601d47ba94818526531ca3ed4811bdd3dd6336867709de171a6f2c29329023dd4108820f1bca01c40ea81d307de0fac6f7947d298d52060239418a8fb1d5c33686730aae18c2960c70725813dd67ba8045009251ca7bac195052619dc332947d29022504a6480c31eea02f492c94cb299a1684a4c8785069a1d441499259051a531c6f754998422084ca4c54cd8cda19cc2ae94970aa218cc12094c70151532e10882130dd21bac01554c980ea2504a3e8614a98f37cc14c8e06a9030a4ca0c547da8fa19943399480a8330c44a0c54c591de4a7a9afc71726bd530e476831f220a09eaa60c70d058e1d4aa5fc93f0b8d52f6883919e8a1f14ac28754bb809603faa5cc15d00860302a5bc21104260904040802aa36346c48cf54b58e661d42a54c33900f248dca5454b3852e0262a58d35f04ce52be1d58606914f0ca439388a6a95b1a8411254ab8dea0a7c3a554a98cee19b498885bca94f1204a52c68123f5528e343848f1009528687884c69cdf150c2a58e6ea6230204988535d8a921be4152935ca93f22ec472549d8d424fa48769188a69314c49a45219a432060aa4dc1e90c324e02a4cc6db0dba00aaa3ec7110092156ca3e54978422084c2728049005552565a180ef1615524e33b866d09de16f2a48c7350ea14ed635093b4a91f4c9c31a548d8e6a0afc3a8548b8426083c2f0813aa9131c1c3c286df0e9d466e8cd80f0a90f0a4c3a85485909e025204ec7110139)))) (q (q (ReplayFast.packedGroup 6 0x560e0ca858cab03024432781f8aaff1a848c4557d8d06160c402557ba55618caabcd43322be0a2403e8636a9b73b8414c8f16a22304f406f882d1c26385488892c506ca10dcabc80df1c2a384c96284a50906132446f90ef21d6536cabd511181be20b488883492aea11447fa5111894a55cc470882d1b1204f406f836504ae3f4c14990f705de0e0c9ff90410e06093c8b8894722220b4416782b720623b547f1872117b602443a5511189064442abdcb9b29de4f645b3945117a9559e0bb9566aaf3536c5ee5577808a0ee2abad5750856105462b5575976e104c5bb5573890213229c4d3891a9155c624188028fbf1f7c70a556f855e0d1aab6c13d06cd037eaaa80deaad711a41bc91e921f555a63488818aacf037410a5565a35e53baa98c82f1fe934fe2408d3e903b54c440e55638d524632a81c0852a05521e24b94870771558621c94c881bf037c6c4555f836647a2aaec4cb0992105c23f8c98a93f11141b25439a93e50e2aadc5150ac55566a8a8e72aaaf10e41bb92feaaab20bc492555384b20ee2aa8c259077d518e348849928c553ce24b94f2aa9b1efca6f554985aa0caaa79c31d10120efa9cbd4f3272e3d7aaa0c7bf225554f60c583b8aa6b120473954638f7e20629c4cc7504da33ea06fc0df08724e24a9a84090906129426388df21d643bc9ec8d4304621aa42f79463182d54d62048483094a131c46f90eb27d254161188c3aa713037c222916f827a0d927bfc2e908f5299e28a85c085c3170493b834681bf037caa48483094a0b841bb84c90972237c47090ef21d62204a89953f0d42218e98c938904450b8606f82e12a911d7632f866f0b490b8625284830992237c47090eb110254f495a954105c21a84aa7953e85c3129424184c911c2220446f90eb274254f2154c247077d046e21684ca82130914a8240df900220b470995492a9a55241a484a50906132446f8801105a552406f8ff50212104c6a3410998ae48645f240df8906129426488e1092e4c1c2418109043e129426488e121ee4ffca9588e511662204171849705de0c7c12283790d0e54d474888050eba037406f876b063a0b8412388630552299c09c811a8553037410f831f025a046c2098d3f242e15bc0dc916e82373dfc09f811b00ca0aa2084c4bd094a132446f90eb18ae4ad463781390211553e0de9216aa9b3854962554ba27a3a42aa4c13d06c604f424184a509922384888d0f727fe22048889114aa8f1ffc173847aa9df1a84a7752df83724b7aaa2c06f01815426a848cf8a22305dc8885543aa2a4452aa0d491197554fea488bf6aa7b524464c553b836645a28f4c13523d154e6106820700e20302a9bc0dd1f0d54d647088df260e54ce1b488d0aa63116c19183d8a53b12b41124137826e4a72a97c21106f2445aa96c17702671a1c2479521043104b6099812caa5709740c583beaa531064a915527822212b4a6a55259ec2508c7ea552384da3f52a90d13d221d547e45d8884aa3b063c1dc4d3f9ce634faa8dce7319e1546627c9456aa2f01f41465515a24a1322a89c1bb242d538634794e0aa2343c4264550f877e419c304550d8942128c602550b831e0efaa84c1111875444688883be825b04b401551218b1a44840ec4a2d87760ef40288264945328a451686f0aa0f2afc56186f0aa0b0de40154a6794ce104c50654938d1e13e4a498602aa07042c0a35501891a1a1ca48913d100953fe4708881292153f62f68622a9f71a3c2cf54f985d20d1a450d12f114211eaa7bc04d24d153d616a831ca9e73d747b582a505323ad4a718f5ea9e30dec23d54ef82220892a76c6d90daa1f72a75c37b078153a6a4383c09137253c44d54e79ce631aa981c497073a4c0aa72d10704a5538e0398288a9c313e42cf54df89f21822a6ec39d08f552d634794b4a9b710bc7fa54d98be2180aa6bc1770f4a1822a6ac69f0449534e47094d1910239caa67c5d9231553362ec92bca99723a426454b7897611eaa5ac4f9280952ae0d3869f044552a6474916aa92719bc2cf54918d0e50f2a47c42b0995521e238831ca8a71aa42e1532981d2514a0d4c0690351175629285d485630ac4994548180aa03fa2cac6930b2939be01e8e6e8583157c1604e358a5e38d2453c065114d51e639094aaa8ef017ca3c54718a6a51daa0bc03928e14a6629f9298a6771d0499d528380ce4a0a499c52f12654cde03293369caf505c72b450f80c2143a9d8c48727614dd60179374a7a3125c9e84f778a963dda9b6c03d26d94d2e385934aa6b7017c9ad530580724c12871c04121c5411e0b89046a443013c91052fd8c924bf21bac23d06e90b8611d82e08adb13842b648d389c2234a9e5c48b27954c663509318a56b12ac95a52438d4a490a8a7c6a5229d3a462478e909d131a2c7444e5b80ea396a9a7c041269d51fe15d9492a6f301b49bc54658e2e519291fc541247d4dfe038937ea6470b0c9914935809624d284dc4b724f1423684d87e10fd21f9c84652178d5a485aa0bc4e7296d419e02a9066a65b1254a0b51f38aba4cb28c6c081231946de02a91f28b2b1fec2ca858f236e456aa39c4b121de43aca31546d896e512aa31c6a12632088c3e281950c694f2e3429462a7471a9c36353438d0a131c8929462a64b1a04243864d0d6e4554a2d53198962207a983c48f0d0e) (ReplayFast.packedGroup 6 0x56d625d83feaad71ab4ab5558980fe0762141c4bb050552de1bb94b6945b0eec3898a2caa4b04449da42a9827a0d8a13ac275093255dc67c95890916039416b82a92b965492ac7c98511263ec2a8fd0eb26310c06a8f8300aaa309ac1ff553383165542a00c1cf2bb509d6189813d04ea470626083629dc722044708371894a132213ad57706260e0c13a8d6319c2329424780e505ae524415495b92a4a117c1b8810b022247046114275aaee0c4c2488cf91dc633e424895772b12039416b953306ee5492139c27504e650020e9c07703a53b8e6618ee309160b5ca9283690552563c66182d72b690aa6245887f116e085415482faaa4b122c1dd83bd048e05dca9255cb86d212bc468481d894e43ac464881d11a157060c483bcaa670b5c072848b292221fc44288bb05f6091c6a383bb094e54caa92d52504290aa60bb82a8ab7b01bc05e55bb809e47baadcc36906ee23442538d30ab6b129c4684a7d8d3a188a22cd11309910dc625782d710fe22144408849117a234443388bb11c20cbc195823d028e0c0417d878f0f1a017c14b86ff0066094c44b910504fa0dc422c8a7d127156c6889910eaaef1efcabb559d8afe4d3aaccc4b721f5563e1bb8d4883ef10c40fb55779b1255dcac4c313198155de3d29520aaeb1ab4885556590922612aa4c86b03053b9666084af1dca30eaa90d52129215496a8f82fa878f2234448883d117e0f1a403c889100d3b96ab294909dc703946614ed79dc63b5c1518ee4a9e703945fb54338ce2198c3024f59ab623b047ea829f1fd90c4e18995551eb1500e2f5901e9f071a7c7c153db899a05329c8d39103f148e68ee800f2399459e93b85c6a2bf20bc40b4eb3aaea305c6304e4785323f520dfc1bf28050c4e1aa83131eb21364492431386960c4c6394dbd896e136a189d5251eb21fec24b813d0626083c25b8dbd1c8e3acc1bb916708f656d47ea83052b763b02759cc171d82023c5ed4e47a09a55dc03884712ba202f412e804529e536f6ac48312982f106c2188bb6862754947ac87fb092e04f460b84d11d660ddc189959d247247fc182830f08f636f47238d8c86270ddc24b813d07fe576cabb915f1bee563c7608313027e3ca28afd5b32b7256c2759d5bd04d60a2ca1994230512538c39a807d1d65305e24b84db1eb2549423484b3182e457c9ed942329c6572c8ff83112b9a509aa95c73b0f2d54967ac813d2a4a12dcaa48a0d0ff6125c107912f2abe1efca955549aa92351c1bb91671d295526a2583c50fb61f2420d8ff2aa4b5494af784d11a8e552461d5547aa8e1e5aaa4c3771eb21fec24b813d096257b41358cf9022253bcacc889108f622fcaa45239ab8248e2af7d525092e4e0c6a355cb8e6a572aa92cc3b078a31cc67c811104da106ca9255ed8d4212c41bb83ff2bb6482e3e28195241556b639895ad0fb157ae0738216abd3123c739552d8f8a460a888c7a52a593d668888f591ac1579e8f49308abcb05dcaf1c48f2229577e28b85c09eb33d642678f590966351c1aa8c7309a2577aaf0c26d1fc53d668888f591ac1482625886a124125072aefc41b1fe93d661a58f58abbb1f1c6a155db86ee0ff2aecc0910c9e07daad0c0dd2b41201e4bc8806abaf023c6c655d58b1a01dc87d55d392da43ac95a422f841e08bc11555d1808602f2ae7d1e90455573632e86610b8d572e3a895c1892e5702ae4c07103a5570e3e493b4ab73097c937559b8a2a542635485bca72f20ac814516f808602fa7accf5922de0adc98892b32222125c09e950919c231849cb837708720fac5e0808f2b363b4c7628d8d1b1e3aec30f847b1ab65144611834302223ad2acdc13d19c2413461195c3022220ac7b85397856e3184670826b027a0a24a11807d0456308c0888dc72b324c0c9cb5509856e10d426c8289284601f411595091ee1536ea6d8ee8a2df3d64acd8437086a45baacdd59b18e63d6409e95b906c9570e037813b00222502adcc4d91fc656e467c55c184be1c241dd559f9cd23a941518e369c7338e46c6516786ee459cacf517f8e7e01e41465167841e0ddc24b81bb039655dc8bf91ff060a11ec6c78df9054e3822759cd472a123acca9283cf1edd305e09e916719aa305c5db8111011e10c47b08ec100de570c05e5167827a106cae08fd504da2e6c04781991d823e7c03891672aed571e39887d8ab8b01bc06095c3802204eaae0d58b180956f66a3813d2b7a2e6c602808f083206647cf8ec12b7f484c03880bcab7b56e47ea841917b556ee14b8fbeab7309b46a355b78d3e12c495a81a7241156d6ad9830508f6363c14d8df4ab6756cc150829b1f7956ce75f82951d7956c6ad8829d05363b2aad8cfdd054e3afaad7c4af27b11f7639887dd2b5b1b643a855ab811e10c476055a9874211eaad2c8c910fd3d66ad284971eaf209c26d4eb39d663d5c1538f58ab1709b4ac55577892e01c4abb80bcab4f06ecacf8e94ab4b566c8b7555f8d5a1634aaf90faab470a8c7de55a190923a42acfc4010e7e0a3403c822aab3b125c82b957784ba55daacdd11106aa3582acccda51b89565e3e49042ab2b1e5c81e559380e20762411c7c51045564625984daab1f37dc7b0847b00ee463aac6c073249d562e20d8fd4ab1312dc24b84da8507072c141511189824442ac3c893130a4fa2ac2c19907b5)) (q (ReplayFast.packedGroup 6 0x8be06f8d2728a210ec072848b045e33d49ec897f13062204433821502ee05fc5cd81bb289e540c101422f887612dc16b945101ca122c06f813d2c5a25fc117943d0ca6207c3e38d82845f21fc44288d111760da4a7982fb05063ca41c4822f037654f2b16c48b110222e441e82152aef0e2417d54ff850244c2657ccaf1b113b9670a8e131ca132be65794ff17ee037c646848f1dca128cb1354ff9dca533e24794fe9dcb32bca678ee519f20d3c6b04caf9b1232bc06f848f2aee3434a7f8c8caaef123cabb962b894a589e89988e12bbb108c26354bb9932102c652439f873e52eaa9ecf291f1a4b2e02592caa7ab123caee4caf995e3622443c8870429352643f888511a222eca794caf995e35249ea54f388b60e1417d53d581be3234343914512ee2124aba953c995f533c6a49627195d352606f94f31a4d32be06f8c8d19320dac34387ad08223524a368cbb0f9625949ea864302ee1af465751d189561f448e892b4ac5305ec0c0884090371e2c3e2881aac4f201c2048447087653cc6a4c0df193232345c484872a7a05fc1b587ad1a91589625184c8a99f533c62156238e1a099ab10d0ef1ead587e8938c0ea7232f6c5158d8302fe4ec43239390ac3b1a1c65b8bdaac33449c89b93d8ac235834337918aac0722244bc9126abef070caf6c6a9230532de65b9126abbb220487b91150726443aa9ec6872a79533e63a80df18a61eb4a675577a9e63292a9ed3b129222e22a8fc045032552ae25494aaa9e71eb4a9053af9ca2350a8a5c687275e4fa2836c88104313dfe02a906c9c8f1c243e14d49a2960e6a65bc97710924ec253dc013003602f2403c0df1a4d1ef6343848f100e3a42189c5550c6509d67238fec81bf037c189813d04ea10d421b836684eb09d453d834f105e1ef2513c7ef1c0d1ef6513849904ea037c1bb813d06261fec25c87bd1e7a0c4c13a80df14f60a0425c95ed046253ca5bbc4eb09ca180a53dc313144e037c1bb8a7b0d2628b63df8a2c94f7289c24c827501be12e409e83130ff60ddc3de8cb71b7208c48b196108f7b1ef407f953d04263dfa3dec04d00960ee23dbc13d020a3cf206fc2750462037a220c7c92bb9037e06f9555144d0b86a8f88de81bf037cabb84d90626289c24c88150d26110206fc2e104ea037c189834f16ee580c0728f2885c30c4c1708a27093204f408286932aee136440a46d18ac615a428b875085c355dc13a84b5069e037c5bb95f7144e12643fd8df7225e09d4189813d020a554c7bf91ef0d2611c41bd88190ef61664aff82e081bf1b443db80df06263294072882f1e791edeabb8443062609d41a7818f2a1d1b465138313027a041434986d101be308c698882f144e126440a915b0f6e1ef453d46d1944e126413a8313027a110c1a78d49042611cc3684d49888658646a4818b00860832b0cc13d062609d451387fb093212d4221834f1efe0dec89781050d26554cb0c88190ef657fab0cc313027a554c51382750f7a57fa6a4c13d144e0c4c07f801923de09d43fd8499096a110c1a78f7f06f611c489781050d260d1c92786d52aee20642cc8d489eff3dfc36842fd88fe0bf29e6c6ad223d29fe2e385150bd529ee1898a7b14fe09d409e95ff0f9256dc9da8d5b02161aa49e685990bd61e1428a87630b8d5846af68c3a945b12645168818ac0f0ef402883ba8da352ec368509d8fb64272aa9c025002e03faa9ed55301fe084c23d425984b254f290cc4ab243221faa72c6a10962088aa56c4b124314bd602192f49eaf12c4a564d49a3de03fc17080252bfd289e13a8231144d110609e8105196e1102661c5030322458261ec68f0b4a19bc3054a279eae539413a8cc309720ddc5138f571ac6037c5ee8c3d10c657c2661ca271eae358c06f8bdd187a128c1898cc308fe352420a961aaa7f572c02383b89eaf124413a84b52a7e10d47ab553f944e30f46a484a92c32110c5ee86a12afe1f24b034a27ac3a5394b0e8275144e12e41bb83132c222fdc611953f091a3b8ab08d61f10c65842b0fcca50906128c264886311bd58762488a27086a09d425c8f56a9cb09d418f8313070604f44168367056e0b4416782c305263f8c8188ed51fa6398437c803329c953fea7f8370944f351c61d949d144d586e26390f12afd586613a8491096a3d5a8b3d167068d585e14e8ee8ac2b1dc46be5613893e130a515cbdb011e31ca513c3130706351c61d84a90f921a849f493b512fe2614875810f1102224c111819f2c2228ac5138fc3891e44547e18e90ac2321fca48557b8d5255eab07c5ef2c1b13e48b0560b8e1e1e0ab04d1011041506e174941aac0f43b440f56058aea476a5bbcc1718ae10745bb55cb8772572c132560397122fdca4e8c98ac031c4c3c155ff8f261e5437855fd8bde1a3c27c8602abf71e2ca0e55f98396071401543d589561a8498c83d5044553c63fe94f0abef012c02683beaaa711c417480ff0096554aa67d52118e945de34791769d7f15bca674ebd9d963afc14c8ebc996f03940738cb68883136479e4275862604f41b1831304ea110409e8360a87350e4af9491992321882afac5f50cf157ce23f84c8abe3237c8b555ef911e022c0fa53cd8b8617042ba93cc8da3572c36883b8abb73fcca3687da90c71a8425890ef21d6218aae5c3b90e2e0ef2adcc7c50c75) (q (ReplayFast.packedGroup 6 0x37c09e94bb06ca0b8ca668817093606b47fa844b1fea0c7c70a81df1c260f1425c847b07c60f941f08faf20863f8c034872b04fe22a443b819708fa0b543e38002832f308c6ab84870726065a0d6c427035953360468d6119763622463c13d011a4b44403836505c652ec4634a2b8d1e5332463c13d06ca037c0d688c71fea112425c8d6117b628ac61d84cb02fe3b5446f8f990726011482b54bb811a04f4968823106c9231e20f84251781023604688072976205c6be84871ce621fc877834b19f212bca778c3b0d5a12dc88588c71a8d023696888072976205c1a5808d19f152ee403945d29760d2c67c54bb895e3624893896d21de43aca7795af187651b46c1545dac3a36229c8c4af29dd02366398427090e35f4739887f21de12bca778c3b110a219c073868517b628ac9c8808d2a06051a9eacc73049233029cfd393281e47f48db938b1879201e40392d1273d4ebe21e8ff490274e4ca078812a73f06b406f8cc101ca092479e91fd1fa54b4614981aca5971aa4a39520b839e485a678c48919e11e7e39e879ea2bf55fc44788cd22bd480e16b84851079457e3e4836b081e5612899c4b12b1e4f6253fc6a914fe514a88ac4b9050212c435092e924160ffa448c4b30876136a195c88d112220f445f83692aa20caa87fcd892c2a330240bc49b102d39361b5849f2c2651741ec4d79893611ea6adc4872c4d091e12394f49a87008c00e813a87b7103c1ed47a3894e4e7a141c17f090e0a0c1cb45f58f4617d41c0422f8816584a0d6cd43035a356c6bc8c6104622f94258822f0936037c629848709922384440915f29cd35e61a5822e9ab7037c6a18c53090e06b41178c75069658ac6304d43835a0d241174d3fac2633ee87493e899eb12c4b0d4cd586fe0ffa666c36b073130ce32e92d0980b1294b0448c98aaa02fa1cdc39b1041231eacb8887a8961f6a139c69122b506b60d68c72836311f465741ad845e06c424d80df035a3334243835519c2232465741ad836208bc25781ad06aa53bc44688810936037c41788171afa3584693847d1ce506b60d6822f0362126c06f8c0f090e09cc6118caf11c22204739915f186506c60d6822f01be06c46668cfb180a449c25886a112da43bc8758cf485bb1f14af641b181be12bc40381b108fa132446f88e121de43dc6c494ef2c3d06c66c484af06aa308ca779133111906b616e822f035a06c410780df118e349c1cf849b08fa221c66a840b2c262326470888122be546a443c47d0ff6221c264869311be43ac23e84232b5e2324678c36b0f6d23267268d42918f126c06f8ce11a1a34c4243836b08221edc43f8e7322be355a443c47d0992237c47088811a7e0dac20587b68363037c69381ad073e0b74463888719c106b616e882f1191000e0d880030359232616e822f01be232424d88171ab633346708cf1090e534c6574d5b85ba08bc46484af0936205c06f8d5b1a1a347c6b1c4812ab1356e257849b102e121c6ad84c911be238487588811ce656bca288d789ab7121c24d88171aae39cc43f90eb2b5e51446ad48c985ba037c4648ccd19c233ec65dc4812c55232644384af01be120426488df21d62324ad794511a4523262578887118f120426488e121ee449c6c4488781be34346b18487224e1a1c4b6897721d62124ad78e73222a4ec46ad8d5702ee2f042f7868f0c0e18148f592028737123c1cd47a988424ab49d8439b92fe261c16fd3d521fd0b76639827386aa08ba0cbc87f1ce502360bf8487157a2b046a38d7d06d61f2473980e710fe221444188871192219c46382dd05be0f6c1ec839b032e0c843d787a9028e02341394ca58086040240ec19d23a11ede3e4881c84d31a1c65b422f84d2310c117963304622fdc3508ca5094a037c64684870f6e3264a5d95b7098e32ec46f86a921de43ac1119319032a54b23dbc2810f6d3526b1088de995f1294aee47b785aa3292134d633105e09a21c9d0ef21d63d5ca0e810b2c6d09a6b19956d04d203943db4269995e09a4b19962f0ff6384c1c984a52aba237c47090eb110250f432993d927f61f249d74393984634c4adb8e511ab509a6b17822f0502122cb1980df04d2343460782d5894a1a8487a84c90216237c87790eb04464c64a0e81950f8a1e2c8984269ac6604f4b17822f09720a0407280df1e7a4b2ca9894f305aa0e4c1c7904104d23f4a16ac4b11e7a122c10a8f9910fe352402590eb05aa47bca0e96378f160d1aa79c42318454b2e21f92cb29e63e62134c717009a09a2b1ac79d0fb158ce117834f18e558c63b59426ac5f08c4117c22f198158b625195f2845f037c693822f19f1576e3d487af0da533d6111819526321f143e395ed19e954f639986f0845f0b5c11784af2a7a2234a778c3aaa7b0394b16422f845e0aa2a81c10b22ad35262428d48845f08bc6604bb78d22509a141c8c7118108be6398caf045e0a0c1cfc4af09563352141c0e5092a12dc3fd813d100e0a0c22384d9176e2e6c0bf8f3d073e3e625dbc0e509160b5c443cbdb1a8e05fc1b588868507039406f813d176e335414187c90822576a5dbc0e501be04f45db946d05ae58b44bf93d91b052ede16b848b176e53ce0bf8bda976f0854a9e887f085223441b58bb6845f10ec07280df027a08bca7984af199953ce257957505072e6c0bf84292a79) (ReplayFast.packedGroup 6 0x3a62a2fc49528bd0ace039804705660302b68c71521f15b3e5ab877116995b361639418ad971c34163831104c51dd63ad82f90ee94c7e98f860a9c371c8470d56c99d7a0a9414f8fbc9bdb01146f656c7a31a16a48ed56a3894a19fcb5156c589461a6c8bc56c38d3619fc73d5613882e584ab60c6a7096e16328bac56f22e913de38284f68c1b01c4022860cad7f0f148829234a9ef0b1ca7b54b3806652cab5ec30f20cd53de18794f6a51b183c18d51c38abe4a3218dc72d23850b36166831aad773efc7ea82971d815ae60208254ad6f54548705435894a1a74a1a96408b4b1a3c2d254f3a9e64fea9ead3d51a4d5ad63448602ad671a6c35c887d2631024e0498bcaad6319bc3308602ad5f1a8c9e75665acca2d242e58b4caccb17442e78d6892df1a64b3244f792de13dab56c64d0d755aae0cc84a90605517e4128814a1f31a2487c5297a8be1e043ff9296ad53578c8d7d1af044520761b5881cad4f177c8c956a59a92132ab51c483242a3a84496893721ee23a4ab887e5098d5a861bb843927815a7e23e842308194d1e3bb9346ad3b1dec3dd8818ad3712c49ec55dd88fa5772b4cc6970c7e1adab4bc48704315a5603c9468ad2712bc750565585160a2436a9366a49f0984131800f0daa493aaf5c6852bd555360c7954ca8e300cca38553b8902595297ac15b25e954ce2229532a91b061ca9d53a38d124e8aa2dc7092919506e243945a826304c4a0d569180663f127d9c03d1f6522d614f88b4a87f1a84a1f51d38956474a831c06b20c525c603b897092fb13744be568f89563342956c4812559312625284af18913d5634c8f550d6d5a3677b853b1e194eee32693baad17123440156898916086aab2d56521c15956245965498274ad460952e584824b92b43d3cb19254ab6956821aa537061494d53c982224f2289ed13d280d5a16402897711ba4852b41c4a31f615a0635485c6a53b044494e567f897e11eab3ec6a90c654ebe33393aeacf701fc29056798032003c07f488b91161ae2b3bc7410de158fe0278506959b2bdc2178acc968b58fc56c8641168959d640290f72ce71294a1d5645ac865912b38c699094a59be2409178ac8b3bdcb228f0cacdb3944082566b8cde1984303566984620d72b33c499103153cea798984accb3a7435c56638d324feab30c46908be0eeab2fc699094a45e2b2ec6bb2cb7195c26556598b0a3cbab1fc64b2c7d595e33586750b7957063f98e08aad7125cae083bb077e09140c8956aab83125c09a812f047e09748f481092b8159562478ca8aca7004c1bc81892b955946a2a8bec95d35154574564f8c92593a999c5f32665593e3268ad8ac9b150c85354b7841e52dab25c6990d715926240821aac87590c856852b2175591eb218ef72c8b14a477f56438a6e150c850564189060dc2b1fc63d15b958f623f8370978f173c2e8864d178d58ee384870d07753ede3e58fb6a9d30154a74534389164d0a750c6991d41167e349859eac731204a335637895a0c0ab19c0e514411af6222818f0d794a6e2f9929aac632b949e58aee84431a6c4258220ac5f19246a7562ba7962fbab13c0f900554cce1bc9332ac3f1c4c9be529b86f24a6ab0ec5fb0bee16dab0dc0490a0d546e1d5951aac2b063c102560999ba39cc58b427584ea3efa913cf8f1f8a3fe49138fe8abdf419c30283b70c0557b6008800f027535362e78d4cab2f23bca3b54dd91024f2a83bd0b7218a14dc78350519ec23fa40a08f289d6b3ad48248f2f027e3b1a453c0cb0532229a824c14102863ac2822c075008e0302445c88b04453ad67b38f21028a3ad2181c69b0606088a775c4a321e53b761d394dc9db3324ca228b2c9daf3b747758ed905320a9476b4eeb9dba0a9c14e8ed69db33b6414f90449dbb3b74775829505423b5a775d077052e3baa76ed05120920a6c76e558f831606148f455858c9a19245b954e9892e013c02994e88c4f189c2db555d837a18caaacc67f2ae155462f791db0b5218caa8dd1732a070eb430454f58ba235aaa79c8dd0d71116624184592ae1534e34d84a31cf55176a508224a79312b4a3553c7882e2fb29ddc63f170d115e34d84a308ad4ebe33785c6a24b10ac20a8af4a20304a4a26508b8252513a7c5c56f01f617747c34813a7964494af9440d894a44049ec439f89763aaa069c0d31a4d0b7625886a1081a0d4c9e38cf881a7534ca798ea901a60d641a9839f18e630ec6608cf91a8e1a84206836b2406223446594ab04464f246c1819505b9034e69394d301a6109c63942838cca58c400340d3a75e53cc1a9835909663aa4a698c3b27aa2f6c67c8cc1096205fc16b828306d251743fd849510263e2c6f7847b0d22509c40a80d30eca422c30093baa9e7000c5aa51dfa34a1cbc8ef54ef8c8e066caf78fb0a2bf12ac8af4ea98d5a12dc75454e78bde51caa69c00306b62d52a66c36b24051c5e38b87c29b8300d46e04dd586860fe20e9cd431baa1bc200dc01b03a505c61fa81708043011c05e401b8042006c09d54bb89de169a9ebc1451e794b4614a8fc49bab3754012813a82e305c46abc7a1070133c625b84db088e065a463c6910c05201e67893d687cb440495a43e1834e474216ac1c100de082a0d6c40d095e4f1a0cbc23106c1000e06f80031a4d02362528d628007231c968808d100e))))) (q (q (q (ReplayFast.packedGroup 6 0x394cb6a873f1c763ddc14f879e919f39a441ac7f31d491c6638c85db00021bec9b18ddb0fd23dfc1d68e592dae1c6c11991730ab615642a68da31d2639e473f8031054e018441a47198b463a6a37dc0010fd21bec38c88f90cc619c430346fb8fd21bec2ac88cf1d0a3972467c7e90df6156446787ef18b63a5a467cd9f1d3d1bee00087e91efe119c23a83bd031e45cc37d8da7119e5b4c0008433046624ec1538b7303e2258249dc7e92dae1cfc00082331b2a0a7463348cf8ff6233c73446fb80021fa47bf846708ea0ef40c78d8b08665b5c38d8233244a1cbc39887351b3a36647298e5f1cb2398c7338e3b09be1d6c928823911f6399437d87991275367623a846f0e621cd41ff8d371bbe319a69bc66b0ce218c46ca8db31b3a368c1e686171a6d377e39a8731053638fc3f58e4a9b4f3a7c72e8d9f8fe23a4a4a6c48f2246528a3f0c6af104d1e7e42696bf1bbd145e2e487e92dae145c9128d9e8a2f172433586630d8a1fa470d85172dae1fec4138deb0e6e3abc75245178fd217243f085170e3213943ff867508f219ac331823f0f3e15446d18e1b2daa369a28bc7e90b92386c00087e10a2e5b5c38c84e5047e2534912872f1bd5253604287ff0cea11e433586630ace3a043cf894d1d45145e2e48de90e8602142e487e92dae145c2b34e1b8fd21c6402a80010cc619c4a584deb8b92595a6f4c7e10fd1377632696a29b231fec6c84dd980e251f26e1c29f00be386a6d6d267262136ae2aa925c8bab019c0a085d49b53019c9504d9f8e5e595a6cdc03b2dcd365e3988dc298b71fb43f98e6497c3018401881eb0135253672187c508de11d472e83ff05360f3462c48f980a24d4a467c5db104d1fa633886630fd2180a454c29b11f11fa60009363286508ce119852300021d5a3a3c72f0ea508ce7048747046637fc29b8d8e8b471fec41342338e8e000402382332c463dfc2d196db1cf9168e3a3800104663dfc02396230b4614a470445a3adb639d2119c5a300de19ac3a38675046616fa3f0c94d22e508ce2918001046610ce0b080c48467168c037866b003e1d1c3ff86750ffa08fc11984331cfa1c343f086f08867168c03887471bd201cc71e800108de11d46cd8409053a0f2c1fe8c588467168c0ef838308de01bc3358071046601cc00087fb08ea365c2998d9b08120ff471f8deb07960a747da8c5b17c222a43f484b1119e4c6421989870906532a6cdc7470cc619c4b6f80c7295d365e70485a300de1d1c29186750cd61c34a5f47e18e5e171a2d1c001008e148c06087470a4619d433183df02c2056c2d191730fc2365c73c85251d0d365e29c85271ced1f867358e6d0a5a39c23a3c523000219d433187e10e8e411491783df02c2056c2d191732db9253600086750cc6365cb5e85a28fc31f84912927b1cea19ac273823f0cc61ffc33a84790e321e7c7518e811c8600047bf8e93129a1f8c74f494d870600049b183ad1bba39740f6829b2dc91f8693d854b1ce225343f096d91bb23a5a4a6c66b09ce08fc33187ff0cea11e438c879f1d311d1e9128da70e8e48946d3894d2a7a367a4a6cda924f6366cb6b866b09ce08fc33187ff0cea11e438c879f1b663a046ca85230e3648946d39481129a44143a480050f9209f26d4c23f24f6366c38c8e811b2a08e4b6b87391b5619ac27386630ffe19d423c879f1b661c6c2918055244a369ca9e8d9f1b5a52046d4894f0eb624143cc8daf26be1fa46cc553d8a8a368aa40d6d70e7236ac8b985790002419c1778dad24be36a293dd22f0a7e150c276852324f65b729adc8ad04fd49ee6d1800124bb0584822522f9c12489611f870d1b6d3a1673287ed1cb13a063ff87fd09ce59da71ad27b0135000615780009bc7213c161d1591bc1000616180009bc31bdc2a1923c9bb31ff43fd8dd89bbf21348d1925d063537661d687169b9f4cf494f4dc38ffa1f5c3ec860f078a36fa000c001058e38226dfd225063536de3ff87fd09ce54f22cbc15123b100060008df90ffa1fec3f987ef1d2e1c5c1db9432800337e40008dbf0b2e1fcc4b0c7ef1d2d165e30085970fe638fa2cbce7f0a6e018428496d70e860b1414985970ace48bc29b80311b6e376c6ec925724ca377c6f186f50e6e38d46f045979cfe14dcb6b80551b9e00c46db8ddb02be0c3c2cb926523b2378c6e1873712c2378273fc1f103d6376a6e7c53724c536de01780311b6d36fe6fc82c50fe6368a000c71909ca0b146fc87ff0cea11e43358663047e00046ce879f0fd236ca000c0011b7e580473f4dbf800237e438c84e50ffe19d423c866b0cc608fc3cf96010fd240d2000cdf9000219ac38c823f09ca198c3ff867508f21e7c3f496d51d3100061498df92dae38f43f48e850e6e3a04b75894512924414428935b1b9e39e42a581f126ea00046df813d061e0344a4056eba8f2152c73c56e9805e051404c56e78b0a13cab72c8f91152233c1e687fb086613044148ea4ac031ffc3fd83112c014d862a19360adc71f1c6694a658f8e2992b70d6e11b3614d473556e18a4e15046ce55c78ffa571ab6ed6dd1ce214ec74356df9cb214cc72956dd8a7e15147364eaf9cd21fa475756d3adaa5b4c72c56dbadb614a42998e70adb739e429f8e6aadb31fa43f38e58adaf1ffc3fe823f09ca1c6437856d58fe61f9c73356d38fd2) (ReplayFast.packedGroup 6 0x506a54cc1271b3929962c0857f1e6929367348ac88b4b13a427285a483f307e454c4a1f8942132250ccff92cb240624f6c7c914c9266e2588f54931f4d6c481490b8dd21b6c3c294631431167e37486e30f2e08c440d8ac30eaa1e2c27484e51216167c4f38e5d0962507434086931eca25fc2e48a4d1102168475180dd2d12287a2cfc6e30db6139c27285d90ac615844cd84e909ca263c4f6877f0b3d27b605c8ac8931f1ba436d84e909ca554c2d085a70d261e0a485c81b158639544858aa70dd21b8c3cb82310f161a0434c8f650d721154258892d131e53444f64aa7934a173c55349f793ee269292ac4a32ae544d63409134a4a35a0c878946696ef2ddc27384e51ff240242949016a45f02e44ea52258dd2009423d835905d946c634084812d89292605c8a48935302e44d44a4d934a174454a40a9849202a232bc657098d286652693cb143144f69d6892ca26b1ad48aa941aa24710d426d41f582fe07d2889d0ef2539272e326863f139544463fd8691223d441e10c88812ce5428e44088e1195d41560c7860a9fff209c81b4fb5a226519a743c4911d0d3e8e24c83bc8c17139427587bf0d22182a757c82f00050f861b5841107c13a963e3913526313a8e27484e50efe03ec8a6472b8922110c1ad942508d20d64ae5427f8e5609fa74fc48327d93a6e355955c9d27182474687c29d1f02dc1064e8d89ca13ac745c6910c093a1e1bb843507793a169e58e81a2aa1aea73fc4af1ea939f676a82971fc539e68128feb07223f1a73bc1950f8a18da73ad5b32d7539c62e786b89cdb21f4359481b90361b8c36d8a730e9d398e34585db232529ce2ef86cc94d709b4535481b8eaa398c7368a73094a139c274881b041e19b44f38481099250fc46f481b9ce21a343fd881a9ce31d5472e8e6d89ce1394735c5df0ac1398e73186cb0bbe39524fbc9f70222291a731c8250eaa139c2728e630ac23972731c8250eaa398a734caa70ee228c2731c5df1cbb02e454c4e558eaa2a52729c7e91f4d36ce3518632939b192432789cc955b12dc9b447558eaa36cc2998aad0a461b8c36d84e50e9e3ff26d9c4e5155a139c7fb4aad8eaa149c29f84e7155a40323aac7551b660b4c8108e530a5213947fd4e5389ce402a3aac4e72016148c37186db0eaa139481085291ff536ce27284e71b662ab4721d6430a6a152c2a090a29c77149c2998ef889ef010427b48c789ca13ac4634db38db61b8c2918db309ca139cb23874f1e1936ce36d86e30a46139c71d85271b6538ee27284e70a461b8c36d8ef31dee14cc3a78ef89c37139c27590549baf14fc7804db38a7e1d3c780488b8d3612a4445490b8db61b8c27384e51215367625e90fa817302e427384e5155a36747fb8ffd0a663fea6cec0b9155a367429385292041367605c8aad09ce403429f900a9b37441c9a64b7789ce13945bb8ff70a5e3ff25bbc5250a764032556c523153f1b8c36d874e94ab0ddc24b93f4941b44f49e549c78d2a1ae24cec5872bd1258e11d823d1079206e352911e817336cc0fc80b88ff312443dec377086a4c1a0fcca9503f2206c2ec87bc83f307e43fc892d110243dc748858529451fe63fc86872c95242e2f085631336158240dc7f91035161e073939483f31fe42728ff9152a07e42f0899c83f31fe40fc80b9152a1a1c74888851102242c49686b90cb2161c2ec86b90d2a258a4cec9a501ce2a542ec87f903f202e440dc81b0cba1a1c2728dd712c7139c27586bb0d724edc326869b153e271caae89ec9037206c0bb95e3111225e488787a516ed206e27284eb0c0907e640d8d9d09ca1afc3608dfd1bf6447a05cca9509ce13944ce85e10ac615846cd8085016e02e43a1887b12c627340fc8a0c933b1a1c40086db0dda13944ce8a5501be45143e189770c122124af2481b89ca3fe23fcc81b152907e621887f902ee578c0f981f9111206543238979155a443ca3087a50cba2dda3fcc4e709ca13ac30486050f4a19743fa87f90f8a191c3188aac9037206c2e484e509ce15842b188010dc61b6c01480170dda1d4405d80b91b66267406f87c30326182252ac99d01be29526f5c5831ffd206e27286991bae206a4cdc0b90ea1206e40d86870d6e172427384e50ac61ef431f864d153e272c2e780b7133537a62478ddf910243dcabe8e90903717242728d9b1035376e0e1913a903725fc27484eb240e206cacd4dd7925a366e44090f71b3536ce27284eb0d1236cc88886049b67139427596b49b4f03746cfd54b2945367627290068f7b13a427284eb0d1e180ca7d85a10f4a1dac06e87bc9b37443ca6b95e29b2b157c3ab43e787ce4afa6c5c6d50dbe1e1262dc07324a9258609f80948133016c0a18549013124ee0308033236123e60ff9592910f4ee444348cf8dfa366a41ac74917cd1fa63f48fa30c3640423f4c6190c2e3eb23cfd3170c091c662ae870b127d1bee2e485c08a2f31cc3a48d7284671a34a2f40018a2e08cc74387e92dae00047bf87191caa0eb474687ed0fc61bea38cc7eb0fe61bee74787311d1508ce00087e91efe1bec1d6871911f208cc2d18757119d08ce3f486fb0e3200047bf83ad26c65b5c119855b0ab215343cf87e90ab223e438c85a3106923e600082330fd23dfc37d9363075a1c642ed91730a9a15642ad96d72b821e7e6eb8e5d1b32)) (q (ReplayFast.packedGroup 6 0x36aa394d4c509e911de33f968488cf119c4e18e050fe637e2233ce092516119a237cd2b191e1dc469044679c12270c23b87571b46366400087fd08ce11bc3fd847505761ca46d78e4726a20ee439887330c020ffcb708d368e53368c3f88d9888ef38244e1875705760a4c00087291c4a11dc4f388991c6111de0008e191c3a11dc23784750a8e150429a8fc51c3e388c2d885af0e1627b46db8dcb068e38bc1ff8e3306520f3451d48998002386402f8e1d0cea19ac33186712526387c38588991c4249946cb8e329133000470c8e1d08de11d44f68db707fe38cc1e68a5e8e5338244e1875705760a4c01989e113ce1ca44f689f113f63a6473388991c9527ee019872913da27c423a846f07fe000423383bb13f6396471f8391079a34024fdc7eb1bf127c67328e971c923ab4a3b91b9115127b623784750c5e0ff4ae347299c0a37e401987291d0638f444cd34d113251da394c03300c251c4427884d22e2468c9a687291c92365c75649e79c12270c9a887311bf238143f58e1093c3278470285351bfd278670492451c0a15046fe49cd882a33d2477d30511de5ba24e5c2b925dd271e02f94b29387364470a49bf800237c24c9d32f0e95231e97d8e27128d206e168875682bb05748b7479d808a01c40fd80be8eab1b543eb46fb89461204340861faa2a086a2dec5ef0c0516967be90f12721167e28e92b689d7032c94142ff84920bfa273c01701ea589a272cded03250f8e1f18b7108462dba1f1c429085e31420fcc013242102e63ce8cd4804b08341f18204803f107c265401790362b0c05c85bd09ce1a6400f80250eaa279c4c9887f002e13940bb90e0802f007c40d8ac3002e063c3aa8e8d03f1009600f881b158602e42de8017004a279c4f886492d3e5a8c4f0905513f5009627593b5021600942cf881b0c7e2b0a2cfc81b158616f434c93fb130a23742cf84e70df61aea012c81b158616f400f84a5151e19240128ea089d71f1c55a43818c7e3a8200fc0250b7a206c56186991d46172435c892b21d6598c49b88e9003e1fac265401f9036007c1c044e98c3e402a05cce550b7a02e4240868109d6005c274892b126e43ac47489bf0b4a1ba4b318caf097606ec20487c5268a2972275c20f0b7a120405c863f09d61fec34888c71d1a447c3df81770d56294c85190e089d7005c27384eb1d362aea4dfc20f0ff61a449e649a98902584a371c127289d182e1bb88628b7b007c5434017802e3952014c8df28cd005e00f80170b7a24b44408029135226fc37490e10c161b8a4d4c6af003e506c4d49555149500a600f8017017248bc4d48a88802f005c326922e802f00a400b8e8d118e1efc0c949bb905e205a2dec68109d3167c27384e90b7926b632689a9885e1ba634086e88b7b1adc35d86950b9216f24c9d0ef21d6437c73b93fa8ddb1aac54c46e9acb64852371c6e3003e10bc2148a4a8dc7007c4df842313751b6e1508dc0870320bc814401f87020d6400f45c792565a6200fc01f004b206c3408ac2803f009440d8ac31326007c4e689cb0c9a270c90689ac803f206c561801f07025a4c1a58a46804b206c561801f1326167c27384e9041e1ab42e38139222248bc3408a490c9a5a4a00fc6e30dd226a437686db004a074c3e289930b3e139c014801f09d2271c2e386a913da07544fbc4b31dad00964c989a9004a1f1425b84e709d6271c4ea89ed0d5618c24eac4351f0127463268aa6938f206c56189d114b626ce34c932493530d2c1c0499387020d2c4c989a90dc6007c14686db0ea21f1450889b313da1f1470d49b3896610f42018f811eb207ec27249a986aa0e024c9c99307020d2c012c3810052007c00b802506aa4b924c9c99313521b8c376946d0fad26a61c0834b13261b8c37486ed0db6074c2cf84e709d25a043eb499387020d2c4c98a46932b3f8481d83291edd264e1c083551422264c7348a6b1fc1264e1c0834b0dd21b8c36d86ed03a627dc7b7498b8d3239c24b4c64d28a9242e73693f68b4b4fdc537438190362b0c54a85c9070216944b4890b0d02275449688812836262c4ca899309160864305c1770c15262e40d8ac30d022a542e48a3092d3167c27384e91366262c340943d12d22204085892d138e171a485c81b158626a42d2c81b15862a542e483810b4a1a044ea892d110228dc4d9941b0bba242a51bc81b15861a0454a85c90702275449688810b4a1a04245821902ee3a324eaca950b92206cb258ac28b4b1a0437486db0f0602e451b89d50b4a220449696ac8b4b4f2cb448aab01ba169276bc43526893a9e2588fb09d27536c14b82a5210939f673e8fd289cb1b6c37684e51d2539a621e81bb0805390679b8fcd05f240ca4d2c0e51e790e061c08a950b92206c4d28ac2949b18fca2249a9952a17243408a311351269634089a514631a6435c892d1102511c518438186b6007c0148017004a0d4c9728a9502c21b6c1328a4d0dc61d4450880290dda3b5c720843d08860e047344b7783fe18da54fc64d0d6d2a5654f8ea316ee2a5254fca9f1d47139475184e70ac13a8e27284e70ac61b6c37182d30ea13a0634c9444949b167c27396570eaa29342ec8a94949b1fec40d86e90db61e0c52688271d4d39a626784d306a6489272ed137280d395640d8ac29b3b129421792ac9593049c8ab4aa79d02) (q (ReplayFast.packedGroup 6 0x50ea154c4870f5100a609e8015004600a421d89c505520ed407f8f2905a61fbc79943b5938a04f41208245076a0ff48f284b306c50ed611f843b04822714154829300520f141dc8f251e4e3ca47588703072200cc1298897113e4414428923511523cb479d862f1e62148ca3b42a9876a12cc25c82a8876b00a409e80150046284c07f8db9048636ec21d89c5048a09041fe847b1e523c9c11f8f251e620ed4791838f03de26c410687f305a63cca4d8c9b913621efca9089d2876b0ed430087891e5607ec02087051d621504acb923c942704f400a8023005203fc79c4a01905e456a4e2c13d002a008c1e28029087610dc21f80ff04823c9c1498015004e064c79182d1059e3ccc758872100be09f445588511eee3cc221dc029027a090400a801d047e008c21d89fd138a03fc7928f27052e3ac473280bc938b28d44fe443b8052090c1228b51077236ec6dc89c5140a12cc23d8495092210ea4e2c029138a0ee47948db91b762d4409e86e50dba1bbc12284c106ba12e44508a010932533c5094d8f91c25902500c42314012d464e28029027a28d600a802301fe285e120823f1e4a3c9c14a8f28938b00a409e83b91b7636e473383668877280450986dd0dde1f0c3d68f38877304f400a802301fd09e609f8ed4805303940144277938a2a6c9248a7480b33bac265402987722d444fe8059086e10ec50b8a1d08fa09dc13c823113b200a41208243072509e61dc8b5113fa016421d8a1d086e285c23e8a150942130c46f90ef04f25144b4f8a2484f328549c889d884ef12ec25c89d9142a0444b524059877204f402c8a1504ee12ec4ec8d4302223d8213bc059077237dc6fc813d225e0d8c26b8ff480b308fc1dc8fbf007209047ea8df71bf22d444fe86eb0dca1b743778245078a0c7c25c92e911420ffc02c88a522e209448cf8fef0e063fc4407878280b348d413c82771fce1c8402c862f1fda155c76043b996a21bac37286dd0dde091411f840901ca27f41dc8a3509720d3c50e878308461fec50b849911420eec4048e12946b03942048241048a28d44ec945109760ffc37286ef0fad28d60728a15027a087c0888d43146a26c46c789b11b8a371c00a8027096644bc2488193142e05fc7a94a35847e039450a8111027a087c6a18f5d1b8a371c2048e591caa2894a93888d110239a450e84b3225e12542488a35142e0e3caf14e69827a470272cc13d043e350c50a81110482100c7b781c30f8e28921dcc409027a090412283b907fe12cc25c83628773039420483b90dca1bbc3eb8e558f8a09041228e9513b2070c8f2952514290ee607289b10812091411f8e550852285c24883b9077605dc3d2813328c628d272ac9b11b1f10bc50e4c519bde0be47054b5196a20394149813d002a00746288e591cca02f44d8808f1b1e36347338e551439399e25984d3225d399609e843d06cd3146149813d0482005400e8245047e3144b5d8e950179314625d94510dca0904377824518a206ec3eb840698a3083c149813d002a007405e89b1011e363c89784d32cd12d4607280e714420a4c09e8015003a08fc12095b3018203746288293027a005400e823f048256cc06080dd052a0a8c5a88fdc98a33ef414e8fc916a3414c7e7855f0b4e31445a84e598526037409e8241002a007411f802304ea5aec8298fcf01823f942af90511fd204ec2c0834116a258ca72ac4c1052655b2725c0e513f90f6e1b583da9c931efc95c4869ad9e2c3a0a5c14b10d21ae271fc0df168d2bf606f8afc9c7b38ec7794e3390fe57aa718c019001e040270bc6a90a2a385a717d4a10445389e34484f922ba19bc3024e2586ee10e41de4e238d0a039c9564e218942204a70fc4a32a224a72175c2eb268d38762ee92bc9c37066c32083029c3304a49844e09897a049c115445d8b9e1172702d57b0b8206543c592089bff19040cd84b1060537f615290309be321a40a54ded8c821ada6e5c6412391370688193d89b6f1a0490a4daf8d364a726d5c48327ca13226d1c6932d3a1fec10786ad22ea17c42b785c323ee368c55d85f71031368e2b785c323ee2aeca7d4d998a2a59f26cbc481220d364630394830c0534de87790de9a0317bc9034cf5910243dcaf1911b100533562528ea0995f14f4477431980660a5c02f94bd04f90c2e185831908f51e8639887a10de1314616984ee96e302c4053802a96df00d429e805f28dd005e068804b002d2b0e1df906718790b2639b915b0ec20b2255dc7610e721bc2017c05b005e2582266d01d1ede050c7694147828e133410d4ab58906589254ac6a115292aae43f896d15333a44a5180dd0ed63a2254ac4b121de43ac7ab882102161e2c9214a8f8d464b8239dc73b06760f9c1454a898dee1c742c2914882a7054c8ec4017802e43f2084c01702112a1e00b956a94df005cac74a6b802e57e252fc01725bd297600b95e694b7005caff4a53802e573a525c0172abd04de00b81369493005c8f4412d802e04b2450c0171141291e00b91ba839b005c0e6418d802e063251dc01727e525c600b8970946f005c8e54a31802e461a164c01705911bc600b86f08057005c0154a118a7a56722cbc3170b2d22d602f88b5138d27ee413800293e315bc8b949ed82ae55124f3c04900ea15442908e510a0d27860a191a8938701448374899858a) (ReplayFast.packedGroup 6 0xaf462d4d7985a636526a4c52f1b512dbe349969c956f1c14b5c4a3d800249f24c4c0011c55257e0008e36878f129c1e348bdabaa448244ec40b1c991ece25094388caf000498142b180020ac22cec0011db90966222825888b7177472886150426084428f84e70056140c8d043d38ade1774a2943d18ba2319a1b9c5ef1b310db69db832f92560c86875969a85eb195c35b42f18ff635e211ac2411fc608fc7e9823502020ca47b8815502a2056476a8f3d203e0a5c02f935d195e4d248189007248a404a11aceab13ea09047f1831f0dd61b943cb903d065235247be4101820240f426880cd1051040637586e521a5033637586e521a603341498a13156d03364dc903d003a0334767815b1e6e058480d823502aa3db4065823f1f9a00e4758836d1d7a0404400849d06420bc44049039065e0bd44688eeb0f360e2c8df432f80720f42178c23f1c8228ba11ac6eb0dba0cba066d03d047e3f344dc801d1d62040422f86e5002a008c06683731dae26e4758823f1f9a40f400e80cd052e0c8475e849d0469033611f8fcd00663ac414b903d06da26e400e81010dd61b747b6815902a2406c79b82f1019a0cbe2bc85830f0a40ca178cf6d067a3af445e89e9093a0cbc51e8235846a120446840cd85e203341e8d19b233d08d6758903d1d7a22f44dc801d093a117c22d82351eda0cbc19e8a44846b08fc7e6903d137204043728015004608d41b9cf37020e057c80d8033052e0db42bc86930b3a2dbc40c903320020dcc815854901324a54a3c4373a6a249142919241201d08d681e823f1f9a08d41b6c6ff0e060f4c819432185e20c844fe8351142908d6065823f1f9a00cc14b8065207a200437282351dd6225c44e889f07a2257c428902b25462624291883326a20db41b987b320713bae128825320660e2c1e9c80920710f463908065112e227c882885104fa4a8c1e983d10a4614dc81d8fab0c5e403a76bc9e9150516762bc815b0b3a3b3c800829716dd3af64dc903d003a27a424e88df1d7a27a4240848b14393af62648a829d631bac372824121a63f7a756c703063137be34292ac93d327a426886e513d21b746f782930ea212543fd82410486091411f847b09b246747034def986626e24f4c4950ff6090c12289e91c2611ea4f4c9b906a612cc5228a6913d209b4619c35b141d27a61208fe293732684080c101046226e46f789e90df627d24f4c9b91bde090c11f80dd01ce03946e08c3313d1370624084a30d3646c4264814121e526e64dc8a829867276424d8dc0820304046f789b918662a0c725c6812ce1040609e89b90202205c1b14101820226e44174def82021bac37286dd0dde541a6a1c49f102526e64dc87fb06960d3c09e8015004603fc24a84b5225e1b9436e8241047e37bc6dc8e4b0ea2531a4dcc9b913ea26e47568a45027a350c08884d11ee13ab64dc813d1a8612543fd912f0876371274dc4812d6d16d633785b50c613a5ea238a2e887710ec4fa4e65890e39ca551c42d26850406732882502021a34121823f1d2e00a424d831d0efe3a6c5514ea38946358a74dc08d15053a5e37286ef0fb23a5c7318aa29d2f1b9436e96a70e9e3a6c0738e969d37039c79d4e979e621f9c7994e658d4a1a3436349b9841e1fec4dc4e278902132447088812a6a2a8a080c13d002a008c73181009b831dfc18e4c338b9e2a8a02cc11100b1007622f8243047e0d5c00e831d02b61b9436e8751048208fc3f78a0e956f090411f8fdf1f9a0a64815401d803a0d5c2688ab70b92178c0b08dc1140a275c8d88a0a956f2adc37586e521a613446194df383fe18d2619cc33241e20ba013c4810d0a086200ec4bb062e2adc1ab86eb0dca434c00e81611b82283a00ed3090dca007401381630b8237cc0ec80b70a4137ce00a801d037a14540614ab786ae134424e8155021604a455b4dc18dca090411f8dc0956f2adc5414dc1a09e1fba55bc4810dca1b74120823f0ea213243f788df2c42275a54dc241048609146f98fe31bea4dba536c4d91fc5298631e91c8949f26a4512d3f911bd277625d940083ab27740ea4a098f4a39924eec4c11d2d26c636188e0880f0584365427791be2384468888105e25a220eaca61094a1bbc37287d70482091413b84090846100c1ff819503aa117c25d840713ba293c9ec90ed29c9101e122823f2a3909de25282771b822ada13bc4a50dde1b943eb848109821b741208015048a08fc3438a6d1cda365c95687a50f5a05dc06e8a4f077e0f0421c843708be125c5048407144a4d0c13b8e27250a26c2536c4a51b8129862408245047e129453084cb11be2384875888121ee4f6455b894d1cda578c74891270ed61e940bb80dd149e0f047448497153603bc5124a61882e29b45308e998f8e50d274bc82927393a5633f848308463ed48a24e8da2a65a62741d511044539de34d91889ce3539c46f4e6dab62131a734c69b0c9a399e33f86b69ccb05dc87c4e598d32208272ac0e504292d4633f845895331a04a2a49d393a628ba51ac29314271b9436e875093a72b143b88aa2938b29643d68ac4937312dc24a912e83ab090400e8027048a0754ada81d893631d4c3f7d6c91d7a3f7414b8fc88f5306548e843fd9fa63fd41c783fc8d87220487b8a98887726840888a4487fb0e4409943b98d4a177c36143b5907a)))) (q (q (ReplayFast.packedGroup 6 0x4a2483183c50192114422580b70706095417780e101fe3cea44ed0270d9e3f443a382c1202200bc81787f31fe60b3c39c88ff10ee23ec436904309b23e5c01e8049250a3eb43f4863702ca01ac0f292891a9e318c0c1829911391ce6017902f0e3e01244868fad250a41942ad8155203a35247b742c1a04e1b3c7e8802f205e01242a880751c1e38443f987ed1fe640fc16787150182141c4f3813d02aa056c16087391ede3cec7f088a720751d1e024802f205e148c29985452022407403a81611dd60302367c02f205e409c76e80c705ed0e3e8e38fe085ef1fb481f42c19ca2463203dc53113c100be03d8f6f0e163e5c7078e11204e00bc76985c500921574169893f202240ec26f80670e4a06a44ac82c102c23cec7f080c1006e032c11c80711f5a1fa40b2905a8353384470785c50e161574986402fa04e01ec7b78f97010a016c01881ed005e025414982d1058e0aec7f9820d1fa20e3c04e901d099a151c04b8083109e40448b8854f04a62b6437f891102c502767f08f6f00b6256479d8961109e21348b89105049a094c12882ef0d9e40d413d809d132902567b7870b012a25642ac8747249a3cec81d90110a6a4c0204acf6f010a4074266854701064934808408380b6025c42691a3238e4bc47f0922b207500be7cb902703da00c403d8f6f00b60214007802f1f5a01fc03e90111fc214d43968083012a133492340958e1625642ac87471e764c0481d40838a6a00c402d829305a20b1c94f89e11fe63f44427901d22e225646e6936d1e760be481a402f9f2e409c0f6803100f63dbc02d8085032a0814041829305a20aec7f98fe1035200bc04a8f3b12b21332041c085204e0bdc7e885931fc2020c14b87330a9e2dcc9a585472039164e7b7805b010a1cd4040934b20221fa4266853525010bde0078085204e3dbca7b8f3b027e0bdc04186370fd21cd456e934b02c50bdea7b94190e66153c948934b13e23e1a03dcf9705ee003c03b806f00f601e47d68ed320223f840f080310b263f4416392692c46409c76b8535123e469c18d42f7a04e384470782f71fa223048088d951fc201547cb83411da600c40f68535058e49a4b11933d123f017c7079477012e3fcc09e91090cad230602a854f227e394494842f79f2e0bdc92d8fe085ef0d047698297126640442a7913f0b7616c481d901d05ee054479d889b206a4b041688ff31182247a499c3411da600f449989350a6a409a49ac29724c524ce0f690268b371cb41a08ed3052e0bdc29893708b270d047698297006601dc03d8fad2022526c81342f785ee40bc1a08ed311820bdc817859305a23fcc1a08ed30066017c14b859b013621349228e292021247e1a08ed300660a5c02f859b0136213c8b8934d207e21348d18e0f1c22183c18d961d2021166e0f890268b270bdc81783411da60a5c01988c10b26153c808902729363eb42cd8f97123e183c6df9381078a077c8b286ab25c1247e17b902f06823b4c14b80330b26153c808902729363eb4460859b1f2e05ac02f8e0f1c22247c42696e901363cec0ef8ecf126a478c0ec84bb225d247e17b902f06823b4c2c9854f20222304714459b85ee40bc1a08ed3052e409c02f8dce8b270bdc81783411da60a5c460803300be1c2c7078e1115f2281c0a28f3b009e03442cd85070056164c2f986790d5244fc8088e29109a026c76790269183151c813434180de05541698fce85ef0d0479d82f71da623042a29026918301bc0a8804f05321c8437c874b128e25148b891051c5240442a880c1017e0b3c7f9919125b6247a17bc3411e7605440689221206a0a6439086f900be00cc2a494791b86251c4a2894922e24414428808904a609f404d82f705e60dac25388c1119a0f6c0f490268683042c1a08ed300be15240a288b5a6ba22d21a0c2990df201bc0aa80491e5a4044036893320760d046d690271676250476e4b3ba04e02ec3f98ff31676410a6d6c0491b593cb6024815500de15446d6c0c1059e1d0a48fcf9703f63eb2488d257206921c62d7901c90833f2c80243b38c0240fa1d1c293108221c481f946527260ecc1d18ff32a7e0a9c76948718e3a1bdc26e87a7123e08e46d68fe090834d8c9c5903f0756423a3a1cff30baf1fcc813456180e6011c15843a9a00a1bdc26e90270526148c7078e110fe61fb48218ff3207e13640638fd1046e010414c8fe11e5a3dbc2b0855525ae49dc99d901d1f5a0f141d4806303be08047cb8fcb12fa059447688f111ee18fc420887112223d0c2eb45618e8613647968f6f263640ec80290270a4640442b0925302c223ec9ac915922e20bbc4758ab71f2e0e0c8e24f2d82aa0ce41b24f239dd61fcc3f690431fe640fc26c80c706ce3f4417790e29dd70b3c76ec7f31fe53b5e03b807b0fd13b3e0f681e91f2e005c7d646698cd2199c8c595672c192046384870710213af621e87da8c7300d42a086389d6315049494e4d8026003c0ec43cf82ca0f3c0f181ae9137160c37f825111361dd2720d41b22aa372a1cdc4a50d320e6a71dca6b242d38de2408fd69c571e2c1e9489d88fa22722dac6690b690c2e000830a9bb31a649fe49c38002270a40ec5351c75103e207881c9b530004acf4d9580024d5a364c6890d910ee634483b88f4309143d04c5b808a37624eac4b313a916f634485bc857b) (ReplayFast.packedGroup 6 0x240c0d4c85300b901ae017838e80ab0154035884f013b456404e41438b6203268e39010813b006c42040879fc240ec4ca933e8107006c802934f0af200bc7f0805f006a23bc5088f3b206a012c93f859720764ce47b7406b805e3f8400d900500aa00d402ed477204d015600d9005007f1504813402f8576006c802802f1f2e0154769803f1fa2496c7b7805b00ba3fcc9a086da80bb00fc7e8805d00aa3b4c0178f97010e020ca2d8fad11e640fc0b2886f1cdd00fe01f80551da6496ca7b8f6f027e3cea01fc05d00aa3b4c00d9005005e3e5c01f873524b63dbc02d806b109e45648b880831fe602749b98fd0813b0a846d8406ba682025a02ec0551da600bc7cb81eb03c23fcc0438fac80ab006c802802f1f2e00fc7078a3d00e63f44a34831f00aa3cec92d8f6f019635e480e858102824c6c81d805d01e20be481a947f0a46155c275901080bb1604382885b10b225444788775260a40d4291947e80ab01cc02e925b00a901762af94b880ab3dbc80e805500ba40442ab92f480bb3eb4031801b200a383c51e8fd10e0a1cd4ac683c5005e3e5c2848525204e1fa44be40558086006c8028e0f147a3f4438287352b1a01cc0178f9726f64044292921d11da468c9298051a63640ea017c7350482006c7078e11005e183c03580511da601ccac68045261e409ca3484b90fd205ac0fd8c5b26fe0fc4015897121f60ba4333865d08f64bac272405180d6407400d90051c1e021401a853d00a23eb402e80551fa24d544e193631fe601e481f81e7099a1c0404b884f22b213cc2bf8581206a0ad479d405580d60152028c06b203a1cd41208e0f02d6021c03e95171fe6270c18f80511fa2409c0f8809d0036401429e803500b6050c657809b1e762134025885d250e00aa035c02f0e6a006c802806b1da61d5c2a9902720221fa403080872a2e3fcc0288eb122fa40fa035c02f0c1e157c98790270c1a1fa2017c02f00d60324769855f0579032600d9005010e3eb404188f3123a409c2a081e90ca21abc82184d9105d020e00d900528b6409c91f903e80d7006c802802f26aa3f443828041010e3eb40418ed3057a148c2ab901100d641842864083805e4d547e88055813a40740a1801b200a14f402a857f1e7e5672017c757005e3b4c7f98e0f0a46020c80880812622409c4e180511fa2496c00d90050e0a3b4c0f88f6f00b64cc2028ce0f1c220a847e8805124d2588c19b83a1222d020e0178ed300c2148c7f9801b200a409c28688fb12064564429923f28e240fc9b18fd0805f0904039804528d20c7c017860d02d6316c2918557005604f408f901101923dbc03392730a1900be03994690e6a56347078a3d1fa23eb4967802f0a46157c2ab901d202201ac041409da4b63dba041c01b200a143447d91592b3a015649e9034805f011403987352b1a51a47078a3d1fa2409c00d900525e6030c1a6802f202257dc987402f8a12149c31b8c631a2a0924656401b80363b4c02a902f005e492c7f0402f805e0154817902700363b4c2ae8083202209ac036872d013a18347d687e906821c640d48995086608042898ff312060f2c9ad409d80aa40bc00d809585a63b4a041c01b1da6383c70885c500aa40ba00dc02f00aa40bc00d8fd126aa409c7f9860100f71fc481f401b805e015481790271c1e384404a801b2022153c2fe85f901063eb40f485b700f5020e3998e512cf501ee017805300aa40bc708801b2022395c7f082970c0240fc399803300f640749a5809d05a20e447f9407b805e014c02a902f1c22006c8088e571fc2017c14b8601207e00cc81385470136213c8b8924d269a0b447f9401b806601548179027010a14d400d8293052e0a847f08ff324b61cd40438f6f26963eb426681e90b26020a00dd0270a6a0184284803300363eb43f481e91c69006e00d8fe1005e01548179027010e3fcc11b83b2803700bc02a902f204e14d404a803300a6383c708949b0e5a3eb403d901d12b237342c78f3b206a47c437f825105f2505c44b83191276077c88283c5027a04fc9bc8f6f063e08a400d407b80660154817807b204d0256019802f00aa40bc813870b00a64a4428390110ab2407404a8fe1052e01eea4d872d1f5a01ec7b780770b3502560178055205e409c02992912022180481f82371fe600cc15f80871f5a07a492d8593012908de381803328e20e44150936a80ab00bc300803da07e1fb4813402f805e40bc81382c11fe60154017902f046e40441608ff3059e409c01e8ed31f2e00c437c82a5056e3f8402f8f771f66213c426819522e24414102825304fa0e0c1e2844d09b2410a15bc02f205e00f476982a50df208dc80882c11fe60b3c7cb902703da152c01892af056e3eb41028b73262201742a68339099a252a167c7210e3a3f8481d8081056e48da160c02f0bae40ba11bcf97204e00f4769802f205e152c03082371fe60a9c9528be0846f00bc8178f97204e00f4769823700ab3f4402a935f05ed08de20480610e3e14240f6854b00621be4152809b109e21348219171234613641298511121a0e0c3f48fb31fc20adc1f5844a807b409c017902f1f2e01243678fd10df21d1c16090110e3e1fcc7f99043059e1ce426c88fb11fe240c8b88877115a227401e8fad03fe4a9c2288fe1078a0a6491a403d807a08dc0b2806b0c32)) (q (ReplayFast.packedGroup 6 0x54107912f0cd6393c4af858d052e41946da405da7d64c6202ac64d23f501467b882791e7901368f88505293100fea908c2e807b0974084403b87ee0fc423d402f82ca018c419401b80c6032c41d401180364014017902f002214fc8134011805e00ec00d803d0ad200f4769801b200a00bc8178de3007a3b4c008803b005e40bc00d9005007e16c428a8519204e3dbc02d929926c23e5c0ef81e9258e3eb201fc01b200a00f4769802f205e404403092a1058623ea01ec01100364014017902f0dee00f481a803f203a15fc4c9802f205e1c8438e80511fc100fe008802f205e006c80281611e46409a01ec3df1fa200fc81d802f205e00f43b0801b200a00443879043101225ec3c082ef0af2374201fc01b200a0f7c7e88011005e40bc37b871d118d004601f9035002201547694011809a3f84149802f205e383c70882a7054a3fcc0088fd080ab00ec017902f00360ea2026c02f205e0a7c14c8ed307be3f4201fc03b003600bc817803f1fc20a7c026403f8076006c017902f007e3f44152804d87523b4a01fc05d0526006c802802f205e1bdc707803f246e40ec38e875b0ac20ac4769804d1e76233c2c288ed11e223d48d18953129e497c3b982ef0746015202ec02f0e8640ba01fc293005e40bc00d90051c1e384400c800f00f201cc0408f6f1da640441538ff3264600fc18783051e761cec03d88ce807f4c8c1308265073a1b5436b916305160bb41f340118e260c44a0c82630022003c1d3839d051e458c36f82ed07ce0a2201dc03b1da6006c802802f205e0b0c01d8ed3005e40bc00d900511f6255401f8293054e0a7c15287451fe63f847e880551c1e3844988933b063e0cec18683a72076503c3c8875b206901562879010807f251c427801b200a00bc81786f70e961c7c38e90112076006c802803b1da600d4017902f0b763dbc04c887080770154017902f007e3f8400d900526364bd481d8f3b00762a2481a90270fda40fc3f98ff31b26410a02ad027007e3f84017902f00ba3f441518ff3057a3e5c98d903b00aa404438f801b200a23ac47691a3121a494c7d68f6f03fe3dea02ec055202200fc7f082b3008e006c80292f51286058479d8f6f0baa407202ac03f1fc2463430787412ac601cc120801b200a00bc81786f705724bd496a927726223dbc1e28131204e01547cb88eb11ee210c02e80471fa246447f992d71f5a018c4be405d80e609044e5802b03860df4a174055808a1834015816f0c6900fe01f8fd1005e40bc02a829d1fe6031c01e4055807e3f4402a83df2069015601f8fd1005e40bc390801b200a1bdc3a5894722b2233c79d805520220b140ad904480ab006c802802f205e1c84059403f805e40bc390801b200a0a6404e894725f500be0178fe100aa3f44035803f1da6006c8028fcb11da468c02e8557019101ee308903a80ab0154813405d80ba1d5a02ac0551f2e4d5403d4055807e3b4c02a803f1da60174961901100d600bc7f0801b200a471c47d915909e215fc2c09035059a3cea03dcff300ba4d8c03d406b80ba006c8028523204e149c808873300d63f44386875280d7017401f8ed3003640148138527202214e480e8e5b1e76148c39992ed206a161417c81612386414c3848045207e3e5c1ca84f680bb00fc04a40559af2407201fc01b200a00fc02a8ff3005e3f8400d9005204e01740358f9701063f4438682cb2349020e02f8705052e1ca2035c05d204e01547f9802f1fc24d547e882d1010601ac277903481070b4493a406b852e006c802870500be00d481f923f0c72438c47b81df03d20be44218fad1e76094c0b5804b0706064a02ed02700aa3fcc0178fe100be006c802805d206a01ac04193550dba1c247e8903f052e48fc31c90e311da07a417c91051f5a3cec00b8086810740ec02e90350eb6006c80286fd005e3f84393902700aa3fcc02f80350472137403593551fa20a5c041903f247e18e487188ed11ee07a48828939108609ec13e879b04a60c9c90188cb07b5020e0178fe100aa3fcc03593551fa20a5c168805d206a006c80286fd00be020c370875081070ebc1688e470bfe4cc40ef845309b2509a035c02f1fc2409c00d900500ba40d437e8f9709ea23b48d1805f0e520a5c7e894f71e7600d40f688f710a6025c09f8f6f028a050c80e405d80aa3fcc0178fe10036017414b8fd126aa540cb65405da04e01547f9802f1fc2017c00d900500ba3f449aa8f970e521c0481f83ad2d9501760178fe120761c9c81380551fe6017c00d9005006a383c70887050e520b447cb805d203a01ac79d93371ede16c419981592022526c7d681fd01060bbc8cb919e810701dc1b08367063e0cf4269827b08f622ac8238901251901ae18b804b266a057c2cc836102a612d4a7c810280bb409c0178fe100be006c80287050e523e5c02a8ff305a21c9c01a88ef26723cec7b7831702a2020ca61836080ab00bc7f0801b200a00d402a806b1156214402e405580aa3f4400d90050a4614ac8088733298101ae0178fe10036401401a806b035223da035c02f1fc2017c14d801b200a01ac04380551fa2409c91f903f04523e5c39484f10dfa15e481a831124fd08a6163936280d701ac80880551fa2006c80285b1203a0b1ca7b8f3b0b02233c27890351b923e5a035c02f1fc2006c802803500d6) (q (ReplayFast.packedGroup 6 0x1a2ca144433a1ee2204af18a09221d0fde351918287bf15bc8ed85ef042608441ef81c10a3e4f3a1efc0ff0056140c30243db8a0600aa19ec33d079b186c98c43cb8ade1a2c10786a5242e04e492182650f2a59ec31483c988ce19e21e3ce6315490ea628385bc873b29cc252839d15260ea49028ab2873b178c5398a93073a268a1d4c64307510ed6a2681bd0bde20e21cec5cd07390ece3d684230d063a7a014c3c500510e860bb83a0875f1a3441443ad89fe515a014c7db00510ea627184df0f8e4f6434e8918851f13e414787a529265ac43b58da723150e9e3d288050ed6524a1d1c8812bd10e863df90f8873b137427095350d0a161a1c7c4f929c203243bd94d9046d0d0627184df0f8e189219ec4e309c2196c44a822286770bcc0858225276a224c3e289852bf6177c19bc51524da566a199c48328cd0c9e2b783238ed6538218cd0ef1126237c4c294670fd64fea17cc4e309c2196c44a8889044a050410d42f7816e058a104c0b704110bce28a8e04859f120cab887e528cd0a86150915113025a6a166ca9511bd0b2e35593ce859312448de42c38c9a5972160c4a505ae11fc1da42bda12e3c5c14d9084857353d46bf42b786ee3e8a15ac2790567455473242b18d06262a152d3b12b4a0f6a151c5db24350a8632a86530f8e1882147c68f0266443c0bb89772b424c82145c777018d09f620b841d08222e8a0d4c68d103100760d4801c813f0a5404f40978082025a13dc4a509065a8c33f84c70fd61fc49d5966284f319f44c542778cfe4bf435b42658bb647da131ce3f1a2d094e35285db25610946036898f238d09160a795d0802b005471d4243802a116a00bc015002d090600a8da2847f00545b84237802a2aea11ac015059108a600a84e683ab005453741d3802a29aa0e6c01514bd064e00a8a5c831b005452d415f802a294a0acc015149504de00a813682a70054524412d802a04b20a3c015292d041e00a81cc81ff00540c640cd802a28ea064c0151461031e00a86f08057005401540979f961c1490f408380d248ea02fc47d2cbd00a63e58010804719347eb401d94ca3caa00ac153003a0904121823f028e00548a78083102e008c5028a0b06be27f4240868104623f4c25289d70992237c13b90ef21d60e4c1ea84b91405008e0a980290dd61b9412083511fc6017c0118f7080bf054c01480150bba020c80f823f1fa609047f186930ade007409e810b02aa054476a8e1d1e7a466402f80971fea0b4481885491169025e76a823f1fa6025c40a904109320e4452c40979c261fec407912f019a4d2480985b92301020e0a98029028e020c1a880968047008caca4097958a2a0c11a8a4480470ca4522401582a6007401486eb0dba00543c09037012e274a00ac24102a63f8c70a8e13028e007401480c9225e12740668015025212f47b88a83065203fc1ab89fe802b00a404b8e151c2644bc066823f1fa61bac37286dd002a1bbc0118785020e40dc8ad8f3d0cf61a3406382f9113628a424096c513b103260a9823f1fa6051c00e80290dd61b7400a802308be126c7558785020e40dc79e8a0f05f20d440648a2082a705644f4815282b320a40a3c01d186600a2064ca830192204c517414389020dc204bc357141d020e507801d80521bac36e82410286051c0ad8159003a27a41ac84d709a21e0c04b8e1d13a6382c041912e803b0564014814702aa05841498241047e0074332866d08ca19dc8ce8de50b86057c40c92751c0d007614981430052051c0ac815b0dca1b743778245003a0d7c0af87fb03262284406880b1c3a1d44120823f142e09d421680c6835328645328dea832700a40aa81610dd61b94869926b105d057e4148142803b00a41218245003a0bc44144159828613640a9c029105e20a4346920e828f090411f8a350fdd050e1498241047e284c081cfd3020340c414c8fe281ff28544098a3e8193128425189da818f28740778a7481673a4ca6d904b053e41c204ec6ad24c102668778aaa812f198c332912e80bb43ac87786a100ba088a04ac7c9002101ee3e3801080d74eacb4d402993722b1424789b900d62afc01481d5150500a64d089b90dba005437780230052124424989c50f8603fc51780e51e7100a64dc86eb0dca1b743778029041e11b404a834b03a610ec03d40958dd61b7400a823f00461e0c07f8a2f18a236e2014c9a10482025489789bf1bea02646fc8097052a29a450783550051026626c8e14812f0f141208df50dca1bbc6fc83cd0fb2384204ac9a10dd61b9436e82410dde133c25984b7096a040453481d313ea10ec52293911ebe3d8419183c680d7025454189b9158a19fc4d082410486091411f809701320d541a58a0f148a027406e831d0ed61a642578a9b100a09b44b68a6921de43ac2598daf103e27d43e2806b07fd027633f82411d2221fc8778daf13ea083c25b86ad225e43ec4df8df502160a5c0a340999342005401180ff145e03946dc8dbb225e134479e4097812a2a0c4dc89a10dd61b741208015047e008c2698491092629643c180ff005228bc74b8a6901ca21fc1b58f351e4a3ca479382f30792234204ac9b9158a19fc35789a10982129426488e711ba20c47098e152d322ac47288e26810f0654adc406b89b201aa041c9891c8a0a5472f407b9b8a371c897406b8482) (ReplayFast.packedGroup 6 0x576a39dc0052c510036002800c8e73001448246d3800a1b4a394c005120d1c86002883e8e3f001441b471d91c245aa37dc56116a635ec2fe8cf68b4b33bc2d28c308ac32f5c6ae82771cc6158200ec01d143115865a98561046230dc1a586fb293a09a4440888912f2528c2378719867a35122b0cb5304ee33dc3828c37213635ecaf48a0d1112158465e8979221e1e9454384350e271f6c04ac0951a891c169c8888d074635ea04cc09927211bfe4328e9084ef2d4c13b86ff09bd1c0e34393b08b0b1a642c296a28e03120c33f965e8dff2f5c13b8d871bba3572011c699004509de13b8d8517aa2d4c34380df196e348a37dd4912bd232d231cc6990dbd15861348d24864f17242e785d1197a35ec6b783272a0109de6c38b530c72361c5a986990cfe158415886b904ee2f3c372c5c9051d1586495892d21d6220487b93a12bc645148878bb502ee15845d446398cfe1a6437285cf0ba215f46bd8d6f0d6e18e449646e58d3219fc3728cbd09261bec35c892d0c9a51543de8d448dfb173c6bd46fb8cfe1a6435c892d11021bdea0d8d248dcb1a6437243a7874e200a011c4a500451bc6af988e11102511a377cdc10df51bae26c8fbe8dcb510ca909501141a17242e887a50ed635eca498d6e8dbf1934a2244f1886a13c236ed45518290cae258939102220b5c9da87c506551b6e20d826d20f6508c144807d2599091e468824707311b5e3df84991242054c12046cfa2e60f02336c6a7093903c601b80f08cd71b0c6c742c3885e0b0a334d2150cbb52a449b465b894245e231cc88121ee3a44a5180dd0ed628aa314c28f1689161e46f892b12da131c2a7ce670fe255621eac4b121de43ac1ea88d089e312441bb93070679138e1bb84372229138624193a121d2584a099d4e502663d5a269c7db012910063bf94b486831abcaaa4133800a1eb40318269224e04cc4bb8165030221240d78e91262621ca19ec88d12fe4c64a7283258f8a06544fb42f98966002e21a860a80131764147400586821a040058009000a138c270869928b218a4458897f111a24b435c86390a9e077c26984f1283a0cf42588f5729ca4c640ca87c50b0e4fdc53181af096610f4aab840110ea29441b48861090e236c17c83250231161e27184e1068251644bf84f126321f1444694e5032a507434c8681125a1ae47ab810b0f1617242cb44f189a61a442a7863906821a0427184e10d3222c4314888928b224b44bf84f128da39244ef864927ee5a5c4f289e302ee546421e8e8f13d609e44c644f189a6153c31c83410d321a0427184e128b224b435c85c9116218a4444897f2d3219249fb89ef09e22a745468a632a9a442c52884870cd1134e2a7863906821a6434084e309c2516449686b90b9222c446b89770c52222432d865d28da161c24784d31d22443c402957d02ee03743d2876b2cd63e1cb4c8a9c8cb70d0434c868109c61384a2c892d0d72172445888d712ee22344bf941d1eae539498c878b021606543e285970cb6161a32ec3410d321a0427184e128b224b435c88d712ee18a444488b113f2192424784d31d22443cabe89e502ee1e94a6f89ea8cb71f8c887454f8cba0d0434084e309c25164496897f2d324fdc4e489bd0cb612c425789ab0a9e485c4db465b8cba0d0434084e309c21a6445886491382516449696990cb6272232ec3410d321a0427184e10c9a22c232dc6b90b92160231cca8506821a6434084e309c2516445888e112fe120425296630fd6131a31ac4912d4118a61a0868109c6138434c865a8c4b03743b58e1c8c431ab409485dd24c118660778d9c8c2317bc965434186822b02269c4e309c2134a306c481034e1a7c71745ff819257f22fec4a11ac517e63f1880287bf1a3c1ef45d78a2a15bc2ec95088bab179cb0845c58bb253822dcc5cb0d71166e2f78e170ade583400b918a8a0b57cc28288de8b33599435c4597a882514a2c9c51f2cf9163e27c85e72d6216822c3c63f15710cf627184e1274a0cf22c2c7e3103d0cf6258833c8b0325fc19bc81f10421f143c583368aff44f435b44f18b9e13c22b0c7a51d0d0f1e46683c68a9f073c0e189aa87b739441218213042237ec09283da8a9b04ac1214511a2a224bc35d412382460474015450f896e0562282c05d05020d9a27ac123289113be25d904c89cf19fc746914489cb13948ba446d8f8e11b2272c5f302a5137e416800287bb09b41ee446d88521fda1e3c98126310e76352849c86830e745428341078e139c26f84f50c86139423682a113d511b653983c7068213bc279846c89eb29cc1e3834109de139c54584f3152d13be34e84e309c21a1c27288d50c8625fc27744f3904a453a236c3c714e6137c54b89f90c860a842724341878e5b040ca83410cf61a9c8e785db08d90f1e1e384e71cc62a72278cea91331139e1e386851566139c53984e309c21a74272834111aa190c0ca897f2d8213beb4d89e489cf0f1c1ce8a7314e229e432184e48683138c270869d122e0d02272c4e309be138434e87c71245137654a8aaa878f0f1c1ce8a84878f507c1e385790d4611b424e84e513462b1c26e84e1133913962e4920489a7578c3438f72899b1f141fb449d8d1a2094363446d8cf61b1c1ce846d104a1a1453b446d8d0e1a14554439d9cc60e7455244658d8621ea22dc6a70877)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40f43928877206e0c5c18887e502623f4c01c84eb047e09347b883391cf921de3ad8790867f44ec19f94f084af125c88e424f84ae1abc3ef824f10831aa41ef43b7831e583a12bc0310f2a093c7ce857907060bbc814964f2bfa13e41db960e84a311447fa912510822b32127c5ef0f2a00c430786af105e0d142918515240e09446cc901300ce0a4447d89031fc645c4429836507060bbc14982571fa62adc12789c7200e1be476a91f3206121d621c89dc83130624b0648658bde18c403f91828fdb120450f479580621e54aa084f78d5e20c477243b7876e401c27b8fd28f2b00c4357882f124a1a042f78481068a481c3e296632cbe261c2e788e904f63602379d3b3066d16e634c94f289fb192459b42b98b9e0ae21fdc92b0b710afe34c86b90f2a3a72018c6a90c1e17bc7ce83fb10ca148c28a92071b3206dc0e18e151c2640a4809806711f6456427e8031208258d48f687310d2219e42bb823f035e13fc2b2403183be1fc43f68ff5206207fc0fe844b057e3b547cc82931fc600c49c044fd8a461bcc27e9007247a487476a81fb1f3121961fd86a908ce0f7c1a2450b80924b721fdc5ef0d5e385470988591ca20d14128c5152026148c1e292071b320fec7f1872d04a248b418f829306c90d16357886481931a442ba8577019203fc30340678a1a471c28580671fc61c947b88345207921c635784671c263944432486f89425772432d6652805218610895f490b70124029820490b3113413e95308cb7120432d484f89465772426c69b1cf5212e955863a84fb212c13e842f08462e82425c27d176210a467f48438b9e3562420c41315a910060ca8400907f17bcb3e483bad462bca41cccd52d262c5a41bd6231efe15923c0c781057920ce6f886ba901b0004ad447f7894a1e56257968e8ebb394475f84668e2717446a646fd8b6e18ea305d3af2cf908be23e822e835f07040d742f186fa0bc2200c78b256d0dfe03a88c8851736fc7ed412d8d5612f487d858d038e04b20d7c1b70055064ea258469037a52340c9410f84ca2d4c0868099102e1e543f28bb6821b099404c88251b06043404c826516a6043c41284950d021c4c259843d197a50f434c887f288655d487785c90dfa1d7461b8daf0ade12c402e886319ee53845b7828706fe0a2a087cb53021a32f42be8e80821b09941a58265013220945a98d83104a043c389810d0b921bf4200875c821b1a6434083c503be555c35c810d2aea30da087c825092a1c4c25981af086a043a0d7cbd713663492087c10f2a82182a087c7fb296e0c24a31410d8d0224ac49690ef11023d5c6d7810f021a290466594e52d2e05940d781810019182e6c186990dfa1a0461b86b91af624ac49690ef21d622046d78e6519964fdc3058cd28f2b039c6bd46eb884e0924375479390c624aa3aec5d11add1bf637e8d828e8f56eca0242659aba099461b84a30fee1d7454a88df2ae50e3e404860884cb1fdc2b7875d0bb61a9404c868d04ca02643ae87f706c615bc352868d0ff6083c2ed880c84cb1d1c09c83cb0f2a1e4c1c78264901f15bc3fd880da2561dfc8ca47fd885e108c5d447f79aba2d4c0468d7a8ec71d8c2e147e5862e3cf2390c72111551e6e2ba80c88c3f120430f4059885e01623aecb530eba3aba3bbc8b908fa128416b957724051d7604c8b531aba1d7472589bb0df91dd60d7800d90ee00323aec56119791d2e34c94428e0b05ccac446f18efa1de406346c385c226a22d2c7c91a5d16163e48d448ac3129437844d3890e086a22ecdaf21de24ac34d845c813302646c3415980e2077204cc585013235ec5068cbc813302641a5815883471dac3ae415982b2398c0d14459820a0e8e3ba8f3c83472d4c0d1809902b215845a984b721364ee44438cf71af635144ae87c9197a0d54a118c71083609b484484d920f5068e67b8705186d02660ac856116a602646ae848307461a1c26984a51ac6116487281a318621e9465a818f0d42125c2708e251a79134e25e93b9110e12940088d630eed0e8e252874a813305642b08b53013212946b1964111c20e8c36185a487474ee43ed80110d861dda04cccdf02b215845a984d3184202649c88d5507462232269d3b909a634ba2c2ce6302b3161426081588b0b161426f8b528b0b0564193c4a50906132446f90eb0b0a2d420d1ccbb1a3905660ac8d5d1b062d4c1a583270ac2077c5a9823103461a6c61b41a38cfe30dc35c892d091e510c44090f71006451451195e30f4a322c0bb8e87192e12a4445819f03461d0cb6147838cfe1ae48a994068ea71744a2141598ea62d4c6ae815913f619fc67b8c37095a0444a358649001235ba3c0c2a72c2d056625b856116a6209ca128159197a54843d68d2482b312dc0ac802d00261ab42c690fb2aea077c249835501fa136ca118f3d11f229b476a9029028a407c2ec85b10eae404c818829f27010c36182830d08f51dee3e496e28eef1f2469e477581ce039465a47538ea635ea3b9c69b109636ba3a9cb531b060ac6af48881125a0ac22b0c5611b0d1bfe07386fe8df7134c5da466b8f22255c39c456184ee158433586fa8e9726c426447478272490a3a2c7fd22f51bee2b086fb16a630dc2518d631af51bee118856104ee19ac37d402f929e1ce2002c005005d006e002801a8e8700147e14741800a) (ReplayFast.packedGroup 6 0x19dc337801706aa124c44582670b9216a42008051061e0c1c35480b32af20f9c1fc84ea84e7019c133c0170b8214541a242558e5a144a033c0670b7600c41aa826704aa0a2435486e70bde0dcc6ed8630828310f422184cf03fe050212ac03106aa019c2d985bb00c20952133c03106aa477c033803106aa16ec2d98267018a01bc97180bc84cf019c2dd85b30ace095600b834482e30fb491441418bea366201ec0db007a0c72033c03106aa47848d28067061e38c491b817080cf00c41aa91e1234a019c25b84b3099e55e40188355002e3fd41a28f7120623f8c79e8515053a05042004067806247841aa80170926019c26d8e131ee23cf432b8267027e011c76a406780620d548f091a50dce019c249831d148e00c40b8caad02e10746a2a8c5882e300c41aa80171fa60d14080851504a2100204dd57926220fcc1f8829080cf0b9ca95809a80730bbc3078f3d1fa60d1401c85230a2a095480988972346019a04dc305061200c41aa8017092647848d2827311163f4c0808796802f00c41a5803103a205c400b85ab01361abc26c82d52916182a0b8c09b03a205c40dbc1c306e505c645a80170b9200c40e8946d0136145420086af104e13642ec9579114214340db85ef1c92481c0b8922314fe19dc2bb82bf047e39d2200c68108011da607f820c8ce31a043f2460b904e07c63fd867083a31abc00b85a30062134426c809b116a07c40e888270c16508cb4a80791b4a514414695ed231e1b5405e82c904ce47fa305c51509b2124c305807700de164c31b8e751eb2197c93883111031182e26c85ab0b66522c3058e751eb20c44182870d057e1da43d08d008c17157c010827483a307c404d85150062134445a849303a255e403e828a852355e495b9345246e47849b3428b8d5218dc319860b07e61cfc339954680fb1454354829100fa48dc9d7863083a31abc413803109b20dcc0188aad0a2a1aa424985ef0d2218c414581d10fa61f54378881924e209d40108f58851756fc9098e75106e0c44a3141f18136005c01884d90b9222d4145810b10661a040f886bb125643bc7ab8be69067005c01888b50136172426c828b0b561abc2d1820f104e19c634891da8517145435485230c1e2ab434081f10ce217bc1b986311fd6402c148841d0515143628a865f2b9a488c90344018d321ae449590ef21d62f9cb5994e5283a1f1420043d18bde3a2a0f8c64d0ce101862b385630e16469200bc89f002e01bc45a806101361454354803109b207c4286946d23ba03643c583d11d7e173c19c8c350d3612b46d78893130a20821e8c89522720f42286c06f00c2091405e80212bda012413a945107a21434a5d85d68a1b173c5e883392a5235021e8cfd925a23fa20f8c03109b2227c00b806f010a22d4030810b0136145435485230c1e0f44a3691dd01b207c48048fd910663fa46df9265078a488c00843d180de148c12280bd00420124022922703e33afc1284017916a227c030809b00621abc26c81f1002e39d443b88270b9e0f44ad58bd083e31454354946d0ace556c16a870b234a0362030c6a92846514442840178062134426c889f013622d400b8251189a2de42eb864d0f161a0473f40178a2a1aa4291860f20123b1c7f480610a1a240c456885317c23e3c00b858d1f4a21444948fd8802f148c00b8f2f26ea07c480a489f9182026a428d311121e01e406c47f38db2450237ad0eb1cb10a26ae2946d0189026e357809b0bd61aa423388b505120f7c06242898d521abc04d85eb08ce0f7c3578031013617ac45a875709b2119c41383d123fe0a221e8c77f0ade0c3c8a694631efd0a2635785eb2b0a380c728409b813622d401884d909a20a24af695c50eae119c35788270dea59941e8877f225647fca3192d88deb1d5c7008fe9202e3b1c15385ef0d2216dc804853718cd0a263548757006251b4aea9451018a0a247ac83d11191026e35488b500621d5c26c84672b32026c06287f3202e1bd47f447f38d520f7cb3246f58fe6405204dc75709b20bbc75a830f062e47fc1e88f67202e40647638fc50dea016cb48919f113e214446481df013620d434088c69193561480a48c78ee63132460c5150ae922d61aa8030817f17bca3a80bf114f01c403a93ce9143145431b8d9924464eba44ec6a911361704955863b0faa1c9244dc515259115d635485c10b7e49b42ba940c852b1aa42c681c702a509d613a8295053a568a14acfc9052a3f723c0c29d1fc50af615e87811de20a7c83e4895a02e3fa414e8fd883b7076c75c8ec103de3b22445caad00611e5e128879689ab1b5426a48779fd23b1c14d8fd88fcb2f9c258884c8f2f1a045f38773189e0ac462547959c6245ba3b3c67f0cfa2f4a392c7670f2d19c65b6877316b117d633885f508f513de33a959b08cd13ae7ac91ff26220004182803b0c750cfe7ac965523fd0ce62e78cf2857f0004249830526dd07260e48a37007509462e78c6c849b152c29f8ef48063093459f8f9d0062249427b8f9d0bde0934340884304a230941a2869b0d723664495819521de5392128c6ab049a210c7ce86810bde08c4a2883450a2a18c43e282be849f1a44724424d9f3a3b9430787951f3a0d142918031049e385470992c50a2a404c03388fd12ae23ec8b882e3063e125c1c182ef0692094494d8d01067e)) (q (ReplayFast.packedGroup 6 0x9ce34c85e11d5219f435b892b21d609cc60384af066d113e01886990bc219f435c892b04e63aa41ac84018cfa1a6435c892d11020fe69e58bf887e712bc5ad43ad8d220eb21f8cc072d56335a1f7c5cf15c10c6e18d8bc687db12a430643df8d1e163a080c6e702010ec61d8880c8053183c014410f802e043a1e7c6a92aa10d0e2408e6c867f128c71740618d021ad2018c061135a00c45e8430596d21a6c379403180620184326867d0cd10b9e25084a3180d00c601885cb05ce0c1218dd0eb066d0c165e5920d16d10b9e01885cf15c204a48ab8bb9149e018216ac68109020bd2161c97f111a4c64a0e94e51eae1f143c581950216165a139c4b104e50a662478ddf12590a2e354884a8513193404d42738a2a1aa487790eb044a088c085819514ce4aac3c588230c75026ea358f550216026a0f1c64d1ea901866ac80311786018442185cb0cfa354c6128b3f19c612b4326949d060651ac699819502160a2a030c8431ab21aac2e485cb1aa62cfc094851500c2299c2df87370b6900c6340860f04e60a2401884a305321a6c35c892b125a24dc877888111d2078c111429989461a6c5cb89b50cfa16e435c94d3125624b449b90ef110223a411190e12c92132c0b28063079e00dc071800c80630a24139803118062d6c33e86990cba1ae2144c27319c5078e24090e103c6519a139c27305861a0434c86b9125643bc14484ad109a1dcc111810b032a0a647b2896f0f160ca43e2859f256e1454233851f0d5e20ac34c86b9125a43dc6b28d59167e1e0ca188ca71a1e384c7f1835726c90b2659c82bfa7962c2214cc2730d5e20bc49289d11a1d0a2e28a85e10c2a2272144c031184909ce5e1803123622da2133cbbd231234b212fc5e114cd09162d79228846f1e0ca0387710cb2162a07ecbbd178a1e0c5c04031848a00c407e812922ae12944d68b910d0208da122c0310d021a6432d4031848a337433e86990d7224b44408031279631f2018ccdd0cfa1a6435c892b21d600c4094915727ee3342122c0fd0252455c122868112d234ca122cbbd0cfa12bc122896e84a31a6448542458f922ec211bc7c912dd05069fb8b7e8203478411b40fd86c6005e018834b002d0366a2a8ad4817b1ccc318409b8f16299a03ec66f0df901e684690cc802f00c403e86810926026c9c188b52af2005c70988711fc601e48188101053a0a7c7e98ff51daa0c140a04017916a005c57f409b80fa22d400b80310d5e1aa404d8681104e1fec34883df1c922bfc05e837300f2070c26c833f04ea07ec7bf83d0817b136405e409b892655e4259809a817b1d5c35796650bd6225204dc1c32af24c44145917f0c6d01e603e85150d5222d48ef80791b3218c40e195ac80f31454018807d28da005c33793af2b36042c2e48af1096201e203ec8b50062124c03e85ef017a55e404d9590817b17bc03e88b5002e00c4249860f15fe3f8c43885230a2a0dcc903901320520c6c47d890322b2214c05e80fd09b6036425b84b32b7d03f61f7844f04ba097c1d5906524de3e6476a8f77206102f62918fd31cfa04047e5855d200d029e2599122813755e4354931125660fac31d407d802e22d40538aff0d5e209c2f7869100fa51d482b407d8d5e00c445a88270136496c3ab807d06e5026eabc94510d52134426c87fb092647fc18883051c720afc1fc82c9013613acaf6865f25b22062053c8b5002e00c435788270d222bfc26c85ef0d5202f490380d9114e029a06ccf591cea1cc49b940bd8eae03147ac40a7a8ea02f203cc84d15e1019e3ff960480c3145430a85150d52299c44d92ab0e49005e018834b002d008634785010c09005e45a80170042175c70b85150bb200c4033946d00c2029c8ee8ebe80cf22d400b80211c2e019cade80fd1d7d019e45a80170042175c28a85d900c100e6354846707bd005e00b8870804300c41aa8067002e124c3548267021601e4144806f0a2a0084a3691b302760364109855f02824e0ca11825120621e047fa402180620d541338079051214540378067002e124c05e80212bda011425b945109b6113c01c8d792b3649b43988272807300c4133807900de0d5405e95ed096e005c249802109b651442278383048a00e2148cfdb05323f1a139c7d92c6a53aa01cd0311fa61be401c407984e600c403c826724b651b4af6810b002e0b5203cc03104e651b4133810b002e0d54249825100f210f4a1181c9a0623b5414f8fe280f357b415e8da9284601e46d293111baa072431b427384ce042c018801704e6496c14895ed05ab0d547098ed51fc6094414d8e7d1fea0c14b1184cf0b3909461288670852300c41aa82730eae1454291826724b6005c24982ef096e514414a84db089e00b41c1825d1fc6404c73e91ab1fa509ce1338031002e0d5424982912472384c76a93d704e50a461338031002e0d5424982ef096e514414a84db284600b4227825d0fde0d148188a6d1fa6148c28a8089232e404a139c10b1c2a3b548188671053e0a9c7f18ff528460d0c1f342678062019c35483550d5e29fc337866104ce1d5c28a85c10ab218c4938860284cf019c3578a7f0aee19bc133829104e617ac05881af835e3662148c2670062019c3578a7f0cde005c35483550926031453d85152cfa18c455695c909660fbc26d42678062019c3578a7f0cea) (q (ReplayFast.packedGroup 6 0x50f4440892d04620c6c60f405589021a0402a42bd8c22237a146d3b11a11099e00580fd010e099c0939157059d099e04380fd057a12c404386af105e1a6400580fd0d020c6c495893704ce43bc87588e9044a088c98c8821021606543e2878b29fe0a3496784090996356218dc69b153d099e49b88e9125643bc04380fd0d36099c240842f28cd0b3e3408699153e24dc474864d28aa45ac69642bd935a307a043c087051303f45e84087801608c4043405d80ba2d320f3cb4d0dbe32e2043c6990512005c07e808717e61b7c577408785121934043920d2cc9021e005834f0d5e1aec49590ef010e0fc41a294e50a2a136406281e684bf05dc3df8e868267449c4b690ef026503f6005823101f905c69d88b0481fb03f40b88b6881fb1a6c0b8867d063603f400b83ef057903f60b8800b059e24ac875941d0f1603f42e5825f179503f61928171059e24ac18d86af105e03f4709901f010e16a40f84299a7962e2a07ec2cf126e23a434d867d01fa58b414c431b82e20a241f782890cfa1a6c35c892b21de5394496888121d612c4426801702e2002c35783ad0cfa0c7c9e593190f8a06544d7814113ee2df42699697030205ec00d42cf8d3619f400586b90b92172c5e5812b05e50af635c892d11024f2c56786ef17010a66258869b00161ae44b7892d126e43dc474834d01fa0b3c5c6417185320c6c0b84299866e0e9415e801705310cde00582bd002e24c443383a5066e173c5fc9329069e2f9a1d2c92b057a1abc1f183a487e3019c2f543e3866e24ac15e801700161abc1d6c10521d643bc7ab941d02161e2c0438a7f0a2a16a475a834f01890e96417834580ce0d120f3cfe903ce3b1a19bc92d11020af400b82ec865b12e48de432981de2b9215ec289064a0ca414c82bd06350ca6192828906520a660b8892d110258ac21782988653002c25c832505121abc417831b06160ddc492892b065210244314329926e23a449688812a764f2ca338ca6864b0d3400541718d3219f40b8431b8d3619f454f430b86a20a320b8c1710d6d0af649688810c9a5274b43842f0d3619f4b5586b7125a24dc44088e909965a1a14cc64d0d3219f435b892d11021ba4b15428d88a63fd41f1842523f1097e095825e85171a6c992428986a6002a139c4a7065909162e78b1e846b145425682250446042c0ca85c1113608d41454237a79603bc1804149832a5aa204dc5cb0b9e2c2a018c4af2999002e34c800b0062005c04d8c7f16361b7c5cb409b8d02002c018801701362b6c2578b850d3250f4a22944310fe172418d409b801600c400b864d0d321adc496807d969a220402ed43d197100c60058cf30d0200c4754800b186a002c5e8800b006212bc34c864d28aa3a84b1b8d410f8a06544fb93251a41002e02e800b0b9e01f404d8a0d16ad026e03e805d0062052467e8b9d280e3aa44bb8c0711ba39a203ec00b0b9e172c2e4867d046e005c5818b0b159e12bc3548515002e19340f19693013651543c587c515ca2c1c27b8a672b36475410781cf00f908de018814906b2320a0a4c00b0b96172402e867d006212bc75481491aee2f7c1448c3e82931a6433e814905321ada0a4c4af0d3217240a481071bd216020a4c5c91bd20b0a005c05d0292091400580e919fa19f411b400b848a0524005805d141a2c82122c1490016005c64141498062017400580170cfa1a6435c892d21ee09cc3b982450d560a3433e86b91262219c0748148851b0ac4662427396ae501c5874251960e461459a4245987e501c5fc41718c9a2da2005c44f0015019e28a8086801719f4018828d0d7624b4440800b06161d5c01882731d5219f41ac8401048a12b4b1b884d032a019c80f86a92af229b419481712079019e80f8ff502c255e476a82bd00cd091633e8b9d2d5609420b8d2230489002e1858757006209cc754805d0cfa0a3435d892b06b21e1c200800b2c6e06541928435203e40c481b846f02c21aa476a81711fc60a7c5538b78864b12cc19284da80cf079c5bc400b8d7624ac25984010016019a0b8d31102e10c96230886286170d6c018427380ba1f82128d3cb18f5019e5ce8aa7199d017603387fb0cfa00c402e86910bde09cc18284af12de1aa412887c50c62083c2db9598860b19343248b94851b3aa412842738b9619345e542518d321ae44958611020f30b43258b6880bb019c02e96650d5e17ac35d892d1102005c082810705d90176033867d00623aa434c86b7125643bc02e85cb18022f2c6168ea12d5653943e28d3b032a27dc9928d1880bb19f434c86b7125a220449590ef00623aa413984af1eaa0c140438f570a3a147c194835906b60a34536805d04a24f2c64d43058cfa1a6435b892d110212545b483f904a22a9c60c8c110966518c3df843506ee4f441dd876b1c5a0c2a139cb9d0d7624ac87590ef180e0fc455394e526320c9466741f5885207d2033c67d04e6005c34c80670b9e2b8432686b7125a220417640678a2a19f434c86b91256021c1398017080209cc00b80670061021e87590ef0d5250fca7293190cde021a176d3cb161d041e0738f2e80cf17bc90383730d2212543fd820f096e071c0e781f100ce15dc176810708f613fc1d68d57074a180a0a4c14902165662139c5e100623aa428a82730aea042c18284af0962301a182c64d0609) (ReplayFast.packedGroup 6 0x62c8cc8f8d0c023bba281ccf909421a4c3fd856f2be6237c8778f571d4e042c2dd8d82897b12f42a685ea89f704a435685dd24c204048fb41cb8f7e57f2093c6930f7e0644281931e802b049c8ab86ad242e15bc2ee85c3039607148fb822925f204c48cc84fb002908ae25d81290d5a08ac2b785dd0b86072c0e291f70452040470e459d82fe09242ce8f8c893309245f2430b83be1304417830a85fb126450042fb85fa189417d45f59d5604a42ee845f0481147e2b7851e8bd71ab4107856f025208ac2ee86790e0a4aaa2ebc10b1c550bae1759131050e17fcab145bb8d52147e430851e8b6f1a4c3fd856f0bba1aa4430851f0b6b0484092802b0452140c2d0451f8d5217741e991f70202147c2cb459f91021ddc10a459da7163efa2cbc2292579163e26085790582163c34286188b1f130441785790582129434282a9124a32322c5c685055116063e393a92b5d15663ed84410021140669c81a71ad90e6607f8204823b047405a818504050b061608d7c86df1cec369874106de0e62206c12500550b066b080930a0231cc2ac842d090233e4160840d18750b0655e82c0819b3aac70c846b036606e40e680cd27e10f9625283e4881b0e7c6a38417081a44046c1450186a214022bac6850c3d14061ab85008ab331cc2528aa3069a3302280c5011981144e050802a83171c7ca424185830a062c01542f78bc20bda172c2e527e1143628e92e087db105c1f6423d847608f4468450199f238846b044f78d461272275c411100d0fce25883f289b71eb4244806a84bb097401544cf9cba4f62262c42d0989102eae994068673123c67a42c18d0a12946f780ed01c6132c6cb88df21de43ac146d5af09b508de205836b0581053667d81b081d3121c8e9409397b60a3419c809306962f445ce8825282a2b84074888d272219b45b440e9910239944928bac81274cb43b58bd11716024c5ce82d7091608da049cb8b17a2209424a868d06a62b84074829910fe221487788670d4a08c45b48f570216133c1a785c90bbe05340498b7886730ce45e184a509a32e2c4098bd0899f20548ad870f0f0a1d843b14339899e13445e88b9d17862de408d88df21d612849ec8bd711c22204877842d139e37bc01380ed01c6136c5b4945106722ee226dd4e51eae4c640b281150f921dd2268c4cf17a22f0c5ce85fd06ae2b82267c34d15c22f0c2528d6317a1129e0ca84cc88f70654266826488df1f2436144638ff61e6c8c04459a15243142a08f0885e30b8c25c82f088a759147218e3c875b15a43998562852b0f5446f428d97b62f44146829517be28345c5429597a20d645ef8ae10d0657a4073887f1112367c87790eb12f21dac88787a5075a2da425b909b06962e7425793d9228a2f5c5d6829529d216f21d6cae106964e445ce4339aaf21144a9142d582ca1d0a146cbd117862f6c252828d1ac62b82146cbdf17860a3474c8bd6851b178c41486c883cf127c16a405d86722c6a011c45303ce01740b8800b0d5e20bc4928681075a008c8aa828c83cf114c0b881e6889f1a4451641e79b9624ac8758699089e079c1a595af19e5114e00581711af50176340817100ba26b46ac405d801605c46bd83ad125643ac95a8d4102e2002c6bd84531b0205c41d6892d110201749d884930f7a3482229c3ad125643ac227d5af06a633ca128c4a90f963e0a011c25100463472200c49122450afe257969311b61f343e782be87e32cbc0728c94877b092479243ad8d2e37b21d2c497296d07de04781f686eb0ba4196432588e2118c1de42bf86ea1ca20b8c9ad02e1094632087c719a9008e23e802282e3094433e800b064a05c413286410d321adc495892d21d622041d282be85db139c672425180160c940b882650cfa1a6432086af0d6e24ac87592b5125a22043ef8251074a083c3208b2d276212ec3e38b25223220e2128c67d0d32099432086b7125a220449590eb1bfe0e945754171864a05c420083370c821a6433e86b7125a220412885cf05d9094619b8401075a094433e86990c821adc49590eb256a24b444084950ff6190434c913527962c14583843506ee52dc3df946307761d948b64171864a100419b86410d3219f435b892d02e2173c4408de927962c420b8c325066e19f434c86410d6e24ac87592b5080205c4128c67d0d3219041f886b682e319f435b892d1102094474281710ff22c42200c3370802173c6e5892b21d60d2c2274401866e100433e834b0d321904359892b21d6113a15bc21902ee1efc15b444fab5e2c7a200c6990c8219f41fcc6b307e324ac875892d11020e9219bc00b066d0f8e2e78400875b002c19b867d0d32190435b892d110224ac8758dff15e20e96739845527b10cde5a9810d021e1162192c337064a3aa432086970cfa1adc49590eb256a0d161cf8d32866f002c6ae8ea9064b002c34c867d064a37fc612867d0c821adc49688811bfe0d641fc43259aba0c94326867d0dba19f4b558d44864b1a6461b864d0cfa1adc4968881125643ac87794e5263206543e289f70ded0c6e3ed807a859f1f1cb494289895a386a005c00b051109ee46f95f284cf120c25286992d4609ec2c388e121d643dc2fc9662810f2894b09400b81fa099c043800b00aa08c4340801715de2fcc25290e4810f021c133801701fa002c59c8ca10d02)))) (q (q (ReplayFast.packedGroup 6 0x6f41ae84450b3e12eca27815f03aa02bc106459f8b3e16141b987128b3f1a64340944312de1f2464942cf8f7e518c188950a83c7143c3df953282cf43dc440848f1d22578c40280dd02ee1dac561409d82ce09dc04e802303c502760b38277013a078e7548bc2813b059c25786810bba02743c581e282cf059c01184af00161a045e88ae117ae173c3e3896e82cf166c0b386810b3e1efc492912b021a4eec167459f8d02026416780990c8218f42cecbdf00122f2a0b3c6990d02059c492810d059e1ab410787fb22ea17cc36b85c90bb2510c5a241678d3202642ce8167288a2d5a2cec0990c8218f42ce8b4500122b8a2cec69928862f7c3728bca8b37083c2c2ce5109eb119c15fc5d90b360dca0b3c4af05ae122c34091c91eaa5a4c23b892b125a24dc3c687d10ede23444408963057e059c10c449981320bde31f8681059d09de13b82f7199d11263c58620813b04a404e427784ee126417b81b30891126617b86810932002c0118ba908d718fc1674449a11644042408d211a4a34147108449191e0d5c62a41cd9d5611ac70c8f7527e2073224cc49904ed0bde13b82f709ea161408e91010b051616005802309f60fac5cc44f5836613d22c1c7db0ef6004227dc64d0c7e2e6227ac4c10d5e555434089ad04ce2e7a268d2b519ad0bde13b82f7023a44043ed81bb89a2004208ec4bb06ee513c21c81bb2b4e13d408e42f789821abcaaa82f689a31f1c2c242f785ee1a0413384d085ef0bdc27d8f8a85ef0bdc24cc481093113460118bde8943179c14742fd8d261dfc17e42f78942008c26841b989021a042ba8dab0b0645e20d9d10102521ab470c81b3037217748fb822924c20bdc97c44998d5a04a4250856f0bba170c3c584988a07119c12141ef8d021a647aa8c051cb207bcab2449989921bd446f427784ee126425285032be6167c63c450384ee126426088df21d63764b3193f704ca1f1466381cf20d51266281849904ee0c9c590449984ee167c2b08c8287d716748e4427787d609dc59543eb84ee128424c83ea8b3f130400b82650d2e1a042c786b70b3b24ac8758dd88b1f13042c5c63f04c915c62e78bd084ef09dc281c4c10681131646e969884ef09dc19384a1098a126608786970931131610784a10d021304588963d102623844738b4f11022374b24969901ba1d7413244998c7e0f7a13bc2770942120426488df21d612646ec809889331ab40de84a10902132446f90eb2a5a598a23fd2fd205109de13b810f0d2e120434084a10c7e3f5a13bc4810d021abc25084c921ce2384473888111ba592423f82772776472223fc0dd0016083c3ae444988260f921f5c68121ce323a1efc6811c6d0a5614a816901a7209c0694295852a35821d9c4f90766462a1eec68709420b046d542959a4e05a414a8d88876715c42d3960b07bd0b063b58f8a853f43dc14f4295894a11f426488e121ee220414a85dd0ade528c748876b2a6d0a7e9e98f8a852b0a5414f835b18e50a5614a829f06b2330214fcd2702d235846c484a5076635f214ac16905de1e1c87f829506a60a7c693816905de43fc3c38249104e41ca14fc29320be4e14069938709b20a6a14ac16905de43fc3c38293058220b40ef82952132112414f9073049234a468f8d0d19221a0cb3a429f85264e2c9c3905f1f36435478c81e1053e3eec1f59086854f09341ee429d8026003c0ee429b88fe0a6c14e82a71dcd0a6e841829b1e29093624c824d08b1126629c85450a8e3be223fd0911dda0a7c83c41e99f223e240f48eb888333c2483b85331df90f76b468f06878f014c2834295878e0a5463040ad97ee126460740a3815a028c01543c7884a10ac686416982d20df40b48359105e24941e3835902d10f1e1e383dd03be21621eec41907ba0e7c61143dd878e12941ee4419878e358425883dd9afa162c69343c782d20d640b489bb05810e2e28e96348713001442a437d81f61dfc1c442e181f61dfc70e41cd8156073205ac203016a54fa0c3c37d030e45a216ec2e109950a9634282a4852b1084629416985ba05a46b08295071611fc1a984431a8e31cc20d8cf904da1564abc8fd4871705a46b0847f05ba140c1c58d470f9231cc5ed841903320f1c1ee42dd82d2358414a843508fe0e1214acd2708fe31cc21393d502d2358414a8495098a3efc21e8d470ab251b416e8c3a8a070d4c67c44c58d22502a14acbdb1a4e10a423f81691ac22f6c0698c731a4e0a54660447f82d20d6c6b0438b9d5230ea1c4c6931c390e161bb844e8617058c05a835e85f7179ca4942eb86ee10d4227429589b21672125c377086a0d6c227416982d254141258d47082e33041258d4708fe34fa125c1690b1e35f4349801502d212e42528cc108fe30ec125829506ee10e443184e311be131463942959876163c6be81691982349c211847f0d425a7c0d88c05067e360c46f878b032a43bc8758f572632042c3e2918305d618da125c169098255541858bda82d3163c6be81690bea30ea0b4c1691a8e330467c82d708fe062e14a963c82d3163c6be869302d208ac61d4169998233e4250858f1afa140caf98cc10b1e35f45ed82d7094211fc34988df11c243bc4688f5729ca05a408981152aae330423f82d711720bec2ee8bdb157a04f469393d50b3e0e2c1c4824904960e1405a843f01ba) (ReplayFast.packedGroup 6 0x63217cc3ef0ae22b6a17bce912d122c4200ac01509790a262f78cc284ef069c7db4251a956069c877892b276e5a6432a86b104a1097e347856f0b69029e24880a6845301f417b824483c73ebc26c8f9e829305c45de41278d020a2207ec6812d31028616288ae80fb09dc0f18245013a09dc03e8c37014232f416b848b279621fc44083d50e31028604e824504ee01f461b80fd1af6110c256869b024e02643408cbd1b0e028435b81490c9235ba093ccbd095a1a6c340825f01421adc324954d1add03f604e827700fa30dc340869b0afa2f5c35b96ab12560be46a2407d848a049c13b807d01fa0d6400b40fd845215e407e844307c61244357882727060d6cabc83da87c715e411487870cfa13ec35788691ffd0f6e1ed8a0d1936562c62243db9a96562c63b412784ee01f404e812704520d6461f8a0d17f108a62bc824f01f9049e00b83e315e101f613b822908861abc2eb807c814324b4440892b21de122cb44821901ba028203ec127048a0f6c340801700fa2d3222ac2b7044501f634d929d00fa22321edc4550453167400586af0bba3b942c28827042211e4170822907b5167613b800b0d5e16fc00b800b092215bca3189250f7e07c42398e0d06c213641e18df707765b345134127813a167409345138156144a2ebc24f031e443441380ab0e55167622a8c34824f02742ce812700161abc2dfc8271dc908a6276812504524682093c00b0d261fec354856f0bba0b844308125024208a4093802a8b3b005c5fc8b690c722bc22a7c01716822834584451f891e1a6ca3583030d6e455415b44fb8b9e1dca193c0dd1d7d0b560c79560853f008c5eb4277853e091413b869b095a0c9c6ae8aaf0d02015424084fb05aa361a27dc05517ae120434d94a70c9235bc0c79557016e351420b93e1067d13460118bbe864f091413b829f06820c9ca53864900aa12b434d84d1001606bc6b481b91aed13462ce8455876e00e2193c2451aca0c9c3268649178606bc6a94327891e19fc54084ad0d360c0ca3586b7032a042c496888106e60adc23381df0486008a0d7c5ef0d5214542f080b70ac613fc0d78577024216fa170c6a90ff61a4c28f4277813a0d046128327187d091605a8cce82f31a041fc41499d1e02dc0bb8149041502860bb80a080bb091402e40b582f209dc05a809d180e1a6c17083591906110c0c78e8f08ce19fc5068455125a5a6435b864919ce21046744455941a19fc87b968b19e61e941ad816685c3027405a8c070cfe0b8408783f9865e5a62170c09d02f202d4603869b05c2320a182c2b704490b864008a0d05c2192418283338c7e0262182ccf3076e33aa170d445163d09de04e8179016a09dc34d867f03be290c67184a309060b562c390ef21be089415b88811112238449689790a9e0cca15bc06305aa086214fc10f06c509de33f826717fd02d60bc80b519f9097e0868924816b093caab85828143110c2488223044a06540858203016a0284055847126160422125c69b21de52b486f8225255a365c0cf817c839718fc67b417982f2072c6658179171e02748998bfc83c70d6408741cb82f22e3c3268023013a2ff425881cb0d02092a0e5c179171e02745fe864d0d36005c589944518f105f601b801a82f302740f1817916b6072c1f9868106ba2e64005817d0497266c2eb946a82fb483418241798396008c3268c070d36092c0bc84b306ee10d40be41798d36193409e81790d025aac35b8cd9053e24b2125c0230d260b8409e824b02f105f634087930d6d05e634d864d0d025aac35b85f9147224b424584b11102086410d830328d605e40be801a8397072c011833716b62b442b8836c8397072c2488c07173a193467e867f1cd25aac49687bd19ad072e603954104be0c140e584fa84bf1a6c2ec91ad09621a6c495892d21de43ac4408e77103e53943e2819513ee31eca238b1483c702746718c0700aa2e720b8c67d06b9027613b809d02e23aa46714171813a09dc0b881e304be33220f1c1e304bf51b4115d5750b05078e34c8b1703c633742e7867d0456005c15b826484571a6458b81e319ba173ca218c7c83c7338c25b94250d5e209c0f1954106c105c613b809d04be08ac754817084573aa45c986810d1e25a41158cd084bf027466785ff013a097c0058023172e2e64568867d048a1a5c15bc63f07f1097e5ce859b04be182c49590eb125a043c248954109a20ddc21a930719f9097e15b859b09222c0c5a986811b96122c2fa892d06ee10d444093070432097c59042b78b361244305892b125a43ac4408681288e17e46408377086a4f649838455056e3212305cdcb19ed180e8aa94468bff027413b8ce282e32e4c0b88cdc8bf325a463d45f592d22c522eccad1288a2dea24ccbad02e2348204ec4991d52027224cc499021e176400b85a7aaea0c6a24cc5d9013a51b424c849506c2111c2d38dbc813b027413b8d0e8b8b15bc2e245d98bb217ae17b810e8bb302745958bad0d321b7c64745a586ba2ea2167c445059d139610784e483473a44a5180dd03450a6614c8bd082bf51145c5409d84ee02740af8ea90b4916ee31f962e8b4b047488087db00221f1c2d2415f813a09dc0af84b7284a51b42d3c2f70219057e59f84af02be167e1c0810e82bf12bc0af826507031a041aec7c70701057e257820f2536)) (q (ReplayFast.packedGroup 6 0x8ee1a99554830743bc46f84810b0e26a464e40fd80b600fc09b869b0d5e060c11d84c10fbe1af4125884101fa0262125c6810b3108ee0c181370d3600fc02d86af000a1a043ef86bd0d721adcb32818d908216ea0c1c05b007e11140c7892b21de060c17490de830700fc2718183125643bc496805b007e111434d818f031a12a41748222831b2204a238b32830700fc2718137125643ac0028288826f1efc02d818f007e11141e192ff2a160c94234837b06f2096c0c681372add059e1fc8ca28297122c34c86b7126e23a41b841198d021bbc251824b04760f52081c6ef0d02128c34d95f31d36237c47090ef1102437c112968900c6059407580e10306046442e886a80e71a64162400586a60d3c00240518d361adc496848f12c6147a01fc05b00a200140c7892528c61efcb0f8afb077d0086a72801b1ead001601f800500a2016c0a580992536008432480731695008602d818f0042001401f814b01320a64221950f0f4a08c408181670d025a2c308896c853313f42a7960f1671059e02d8af3141a192457783b715d9052e31f80048207016c01f8005004201445848491088618fc3249653013201cc585403f80b6063c00280510d5e040c01f869b0296124422196532a1e54fc3d284750c7e0264a90884100e60ae4a21414b80b61abc3ef8333108220ac08289a4807f040c02d818f000a008402882310296124422196532a1e1e9431f8649013201cc01f414b80b61abc2c58c270fbe28344208c1e8207016c0c7800500420144042829902ce124422184b50206594ca87953f08e211cc1ed863f013217bc2c280730d5204144538131005651d4330916702161924340869b1956173c0a5416780b618fc324809902ce327a14cc00500420144118805b17de1244221863f0c92594c04c807317e1040e02d80510d5e040c2d18e1482cf4a6c039c0b1047e04c409b8e1702090016039802100a208c41c1805b03be1a040c782990d361adc496888102ce1244221953f06ee0cdc4d38b11166a0bdc10c84a901c203ac181946b033e0014aa443378706016c0c78491088654fc1bb86810d361adc49690f703be0cdc1a0968a866f1a0458389910952147a0b3c6810d361adc49690f711020e0c02d81df1682265c164910f0a3e1e94254816708722cb214cc05b031e1a045798ae515d62834248844315de54fc23a8299125a47241d94299a1ee4ffc0b3407380b6063c0108051046201cc24884432a7e0ddc19b869b053251141ba43b3908202621baca9919390a6634d867f0d6e24b402d818f0922110ca9f8377053212a418182e9832a081a14cd0f711023a4488782e905310cde74082310d02014402d818f004201cc24884432a7e0c061bb965085d31e940b340738d020ba434d8073288a1a6c35b892d21ee22041c1805b03be286c28f95e9221e12a465087a51db210e40b342e99d022fba144d3e91925040e221849106ee0b1ca9f4073a88a32a2010c4c100a2016c357833706020dd434d858f031e17bcab083b305121a3c1db80212bde03040e0807500e6081c5bb882b05d24c9c08143b389461204264864911be238487790df032a2204340964906e652521bac3010d0208c41338af286031bbc19b84c10d5e08c43ef805b0b16210418043418f4a543a19bc481066e1a048fd823110750cde24094a507d60264260805100b60b1434a83370bde229c34783b728ea030219bc2310d5e0c06082822110563cf2162c4a507bd088607380e517e5014602d8301049e0cdc180805b058a110c20483410d36063c102819506ea01442a784fd076e2ce2028c68100b6063c10281950d5e1f7c420882b020a3b540288f3d02160514110437589020cfa1a0c3370602016c1628443046219241a08c2717de307450683b7183d0d0602d8231058a1024221868106021abc3ef848109962384440884110560414b188ed51e7a0514b2f433780b60b1422186af272d0c06162830115f62492180c05b058a110c13286af105618fc81442eb809e4f72174caf515ee138458042c786ee06fc14f8184858b443402d429f84260dd214cc0e707e1016e02d838304520d340c4c3830452016c357818906961f7c962882f1c25062602d831b021d054635b892b21de24b42588f551d423d5ca7289630eb61c8c3e6861d0e7222c4067856c80c3174403040a3ab6e357202dc05b0146008c3b3811f2d3224b44408298823f002c14f40a381460d0207cc4c511cd028e02d838304520d3c175838304520d4c18d8336812f0c6c37d408189160c04b44405b870608a408f805b08fe38542a6809680b70e0c114809701b6016c0c480a280b7047c04b85e700b6054449283b280b7047c76a8097070608a42f3852301b604f42bc8f7102c6016c07c84f90312401c2b485630056379ca7b80811cf906262f9818885030eb42b487510e121c1ca49411f8d5e20bc1c1822906a6025a06dc2e9023e15cc07a80da812f0fbc492838304520c7c772847f0a4613e4803844f097210041b382930502025c7f18fd3058a0b1c1f1444f863602621f7c6af104e0fbc1c18229069e1364227847306ee161418d810c80c3180c03041ef894a07ba27dd06d1259114eb2284531c8620746eb44bd8a6242ea18dc60f06350fbeaaa882a87c740c476a8de11146398210cc48b0d0208621edc7c10f72) (q (ReplayFast.packedGroup 6 0x40434d8b3f288a510c2e88d531c2e162a089c35d16a5040607c8131184903e6098800502021bbc07c856117e60ad45f540f9820204c42b084a50dde1204340965f0992174447080f917e10406080801f161e001459584a30d36120434091fb1d36132408a823a8203007c0988af081f322040cf40f5a862192442240db8c7a03e201cc6491a25007e00f80390d36036c6538d590d024f2c440892d03ce1ada06dc0f501b6007c0808467031904062ee810081eb15e406d80390d36007c09e86810d6e24b444080f504325a240bb80dd0baa119c4208d5d0d360cbc35b40f58d361a0435b892d1102001450d8c8718fa134cb4b84ad006e51ac18181130711036e01c869b003e1a0407a8ca701b635649e58881125a079e35c85cb1aa606bc31f8d5c81b7036c31f8d5d046e140a0c9cca727963562075c92b21de539449688810d02122c10c968901d6064a07ac01f00721a0434d86b7125a2204495831f027a00140f380f5190d079e4968881125643bc340831f027a122c10c9689006e53940c9c165004103d624384d32d2e06040bd8021a1de12c411e802080e707042c940398262309400fc073003e00e407a84810d021a6c77190e12c9205dc06e81931972079c65e81af0c220fec65841e78902128c34d863d049632c42048209032a3a0a07ac073003e00e400280f503ce33cc9e5887f21de43ac30890df2cc6186c67b41e79c42045469040f58d1e18fc0f3825b046e13e42f380f50ae6168212dc63f0a06079e67b81151a49040605b84f91d7e17142b180f50202174c0f34039803e01cc01c825b0c7e32f40028c8f06a2311420f82bd2c71096e31f82990c9206bc12d42998946204c6bd42899ad228346bb424b8902092a12dc4a3102635a201cc01f00e6036c31f825b0072128411b8d868073096c06d80390c923a546bb425b8d1e1abc12d80b709f2179c1d68569105e20441a8875084b71fec128c63f0c9221046b74039800a18fc69282370071092e19f861b05b908ee46f88e1030205ec877888121be0894b248963003508de05b84f90bce583c2b1851b01fd007e0398131003e2fe417388131d3630d40bb821d8c7e30dcb0786491859007e0398131000a30445fc821d186a4f2c44088e1003e0d445f3421d846e30fc2508467185a18f410e42378ff618fc10ec841186d086e0988bf905ce204c61a41e7ac1a146407f419f864e592208cd0ef21d60f34a7241158232120434084a30d3658f477188df1d36086c87790eb047a06040bd80e121be089440f861b022a00349444119846e1204117811911bd064e2ee830a83074fdc4618ccc82fb0374269405789fe18249c980568297144431141318262052c0be818328da04145a9810d0745060e0a5813104ca17bc0de8593000a513409780ff28a208141038193015e112a064c5ef019207c20bec14b0262083c2c2809904ca043424a8cf082cf0acc35c414b8c1e169a098d1010262052c1cf8d44829704c40d9814b04620e7c04e868102ce18fc75484870fee324c66893d901de0b5c4bf883d110208741c683870b01059e7548d2c829708c4b4f809c826344040148699149e08c404e8ea9194604c466f41378c7e2d4a098c2d701d103f60c78e8e81f311dc3b78150800b0e0c0028228807f12b41c0400580b600fc09b82d506a204c4340800501fa08c41338c3901f22fa209bc131000a120407e8231010e1a041338c1a826308c407e800500b6555c127813109021a040a5863f010e3052098cbf5278e2fb431f869703cd00fe00284c1007e09941188681026e03f40be826717f500fe02d803f000a130435787df088a063c94d8207221a01c4057802b10820414098400581fa08c4002835318490016002805b007e111407e82310d0204dc04c869702ce18fca2286b715e62bac4968491260e0ddc340944515d105f634b863f288a2bc20b3c005026e0264340805b007e111407e823117f62fbc31f9699092224b41809306800b016c12780fd04620014612410392da25dc877884905d103f61c1805b0532067c0b380fd2aae10e4081831f05ed03e607c811a82071a0424084a30d360e0c02d818f03be040ca8787a502fa200c192833712d905f6b4c8cbe82071a04240892b125a24dc877888111d2437c1259639085a311a07ec1670706016c18f81df0206059c1c1805b01fa08ec24084a3053204f434d831f03be1a040be818321be0c94125c4a30d360adc2c34167833e016c07e83530d36092c1bb9557087212e4340816704a21ae435b825b0b9216ec144886312d9094602d824b06ee10e425c879282cf1a040b3424b833e03f41a9869b04961a0411d82510d721adc12d85c90b76283414796991aa908ee357823b01f9067e14c838300b603f409e831f03be093c16a82b905ee067a19bc2b71a6d0c9602d818f1102222447089792c725564204834085ef077c081419f8902128c34d86810306437c0be869b09462ad446f88e111020ada0bec69b0946060c11290df0d0232745198c470826067c956817d1d350ae602d80fd06a6093c34085ef031e329c6b2848d057225b44bb88490706016c340869b21de077c25882e984460ade8778225047a0ada15cd68b280e1e949478d5885330d4407e4289891a501c1d38d5884b75a646af4251925643bc69994ab1ab9092e64982511945) (ReplayFast.packedGroup 6 0x25633e85c6810f2ef40b881a280fb021c1a9800d00fa008c5b1867d00162d941f9835c810f003403e802300b62d745af800b2d3e2d9203ec00d0016008c1cf809680c71abc1cf882f089a09f43e3909c801b007c1a6800c8073343c2378d048037121c49682df126d003600f8359001a007c357882f00c6006c122817901e600e40d78d0a80731a04240869b04ce47ecb628d2b01361724692849b0469006e03184b100fa006c00681af1ab9006e243869b03be04f442784230072237c470833f1102006a03ec17900c7018c25284af0fee422c5ff4063803e00341c085e100a206bc61b4051819a03dc0e640398d36128c0e5400d803e0d3400f83590072451c357882f0d02007c028835d01e61a041ae8a911aa6346408a800d1aee205c6b44051807230b46a98481010e0e7c69d4039803e0d3401c8359003d00e601c86990d02007c0ef864900c60254122807d095e01441ef8d6480c7192434086990d6e24dc474892d21ee06c48938d6480731a6400f86af105e205c34081df027a192403186b7125624b4875888100fa12c4181946b2d3603cc00d80391a1d006e87590ef0d02121c2699697047a032c01b817b003501f634c86b7126e23a449590eb184a06c46ec807d1821018e32486990d02007c04a86b728aa24dc47481b106890036237868106ba120434c842303624ab46cb833f28ba028c46f80e301da05ec0319289047a003201cc68109025b148fd85cb0c7a03cc01c401b851a006a0e5c42328b906de06d840c836b10e41634015836600520d1c00b09a1067e347859683271ab427241878d560ed20c1c2f9012504de000830c823b1b8c08e413384220bc202bc2ef00ad04861c1822881e70e0c03e40b5870602d206dc0f305c9008e0ef8022807b11c401e409b8d420c6204ac34d0139007e02b801f0d0204c4002809501b612c4099812101362c342e88caa824348341ae81208267015c04a801f0262036c34d8681000a1ae4495861106da04860c38c8a81b700145f58bf3056a2b9204ac0570d02025406d81af07f232f206dc0571962025402b868107f21a6c32486b71256184465e401f803e048406d809909ea2102070c5c90d7224b444090f701c1048602b87fb108232f406dc13101b61a0402b80052d3224ac49690eb11025a6c5f58bf1064e134a06dc0db0a46119c02b88411979007e340801f00ae02540908467108204cc1fc8cac8267007c09084671082015c06d8cbc822b452c09940db812a0cbc530409582622fe402bc095022a015c06d869b026e510ca2285cf0c7e48346bd41378d0212c49068112822b025402b868101b61a6c00f8005057e3afc2e280dd0ed65a2443f8885110243bc45d892d0d6e04dc6d781cb2d3234941a782ff18e1025600f80db016e015c34081af096204541ae843d1d7a0252090c0b706b6179c27c828081c3068c19c40db80ae1a6c23380db01c22d24a21944501eb0944b3240e180ae038434d868103be03d4340864909620142070c0570d361d4c0c18005003e015c06d812103261a6c3a9848b0d02077c32481010d6e0604495892d21de43ac440968901c2267c146834f163d064e34d875316550486348801f092a015c34d875301b60014a058b2b0eae015c00f848b0242064a0c1c0db16ad048612487491f91036e06d835b003d036e23380570242060c633848b0d021a6c63b8a0d18da036c4208c708307048400286af0306346412488271fa646dca0791fd27164e4c61e8288830704843578757104e1d248184121803e015c00284950d22502c24581830242319c0c9c6810c9204040bb81d109620d7421e94c918e1060e3ab8d1918aa19243a4902080af060c02b813115e21a04a23887f110243ac49693f72d3230640db8c36830704c402b8c2d01d32bc42e8874a80af007c0c180b706b604c40028c11003e2f9c02b8249084e03a421e8fbe8307007c1ad8131185a0014608801f17ce1d5c41a842701d210f47f6405784c247f49c580568243092409040e98d3212144f98be7183209241b593f70f9203a4255818312fe260416c82db0f5e2314466839707b209bc138836e831b2dbc27c85e70da1061e5a982b5196904863758fd2822b1a6c106820b02ee06548d7821882031a6c27d86b681471a6405140b18ebe1e44469895a8147129417a401f8162007c0858131014604540958c250d36338c2568225111a22040c940a38162007c0988121194e30946b2869b01462cfca2185c90ba20a3c6a940a38202059c23380f91082028c69941218d0202c400f81310ff6329c612869b108204846ae8a4d167d059e2ee825e82431fec420810b020212c42dd946a82031774090812504be03fc27c85f322c102c600f810b090202c434d90f4816304c45fc80b10d0204c425290e515e102c600f80b10d36042c25182250d02115c240869b063102c600f80b10256086a07cc1b5030d02c60988bf90d0204c425295f31d36239c0bb88dd0d32087435b401f8262001400f80f90d0204040588bef16123284643869b0b9e059a058c131003e03e40808105000a063434d819f01ca510c79087130b9e412468480bb0162317c13083bc833f1a6c34082c910fe2204875892d0d721adc2e484fd2d360bcc132418d800a302457582b5183d04566538c250d362cfc4219442820303e465380f9003e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba200fc1b116bd005e00b8037003e1a6434086b7125a220487b941b228a1a6434086b7125643ac5718bbb288a4ad40878b8c803f006c00f834b005e139c01791c9125643ac95a893711d206c469a4037802e00dc02e868100be1a0400d86990d6e24b4440941b09a62b8c072834b1719017e34c857e80bb020401bc699006e0b1434086990d6e24b4440941b21ee005c243801b178a2b5c0c484770562443c08787b102a208c40744037805e5a7c01784e7002e00bc8e4892b21d6006cb4d9513184d005e34c803700ba005c34086b7125624b4875888128360364a2280f50281005e00f80170fb601ec017405d806e1a6402e86810d6e24ac496893721d62204474941b00be511415a80b5031208bc5bf40b5821e4ad40808bb280bf2b5c1178ad480bb007c017805d23920ad449590eb256a04046a0405d805e1a6434086b7125643ac95a8dd9165900de34c805f00ba1a0424386b7125a2204a0d84d32d2e00dc0bd80b50d3203d40af40b58d321adc495801b063e008405a8aca81ef1a643e3820f0ff6006c90b81390d5a065412091750b9217b40a540f58696006a02ec05f0d3203d434086b7125a24dc44088e9283603dc02e818881ef1a0434c86b7125a2204a0d893711d22b3cb1e8ad681eb017c080802301ea0ad45e840f580461a6434086b7126e23a40d88ad680bf006c00f834b0d0200bc8e4892b0d5e03d415a882f003e040400d82e3093612e4348881522b61ed437882870726544c02f8c1e81eb007c00d802f239224ac171849b09721a44357882f102a456c3da86f1050e0e4cb4f801b2a262baa040c0810035017625295f300ba132205ac2310035017e04d805e813b307c609887d04f102561fc802e81030d2c00f405d88fa2df202bc0ed17b100be00f800d021d006e017801b041e0174011858519ee00bc02b805d80362e74017805d1d52006c0408017045502060988b9c80bb0204017813d041e0184132809d2d3e0174017801b012a0404176809c812b04c45bd856117250176340813d0d32006c017809d00ba1ae449688810396068a040c01b005e020458f809d001a01f43108b930f160252040c01b005e027405a8087010102d600d802f016a003403e812905c22e6205ac01b01ee2b4202bce410139006e00d8699005e4c9404e403f971a1d4c5e6401b807e006c257802f013a083c34082b517a216141ae8bd68037006c257802f041e3aa4340803f00ae16140894057895e015a01fc01b005e3aa405a401b895e1a64017809d0d5a006c07a811f08fa21bc46f88e121d643dc410878b007e15bc090867f0e0236ac2e4876b24c20e9ca7d8f8708ce013c0c941218ade00bc04e886f11c2220434c84af0d024394b3784d30b92174406e8ebf1f0e2f343bf8b82807f00bc04e801b01ea00fa08fcbc301eb03d400d41018d5e26ea07ac13d0169006e017809d041e03d4080811f0036018c310878b073616145df401b805e027407a8101023e19fc2578699041e2b5c00d8db70d7216142e48628823f12bc34c807d15b606e456b410181ea1a64017809d0202047c23e8ae10c421e2c2118c04823f027456b8bc500c604a41708bbe820312bc03e80578016015c5a940f5895e00342cf801e807f04f40058265095e5a7c0a4402f805e003401f80f5048a26cc5ad40f5807e048460889b3007e00bc03e800d0d0211ac0768b64807f00fc122869b264a00fc017800d173900fe0178121007e03d403e80ed0516047a07ac07d01da19fc256835d01e700345eb403f805e03cc01f8681024201f42ee80f502024ec4695410191020b0c6c340f5824201f42db828b1a4903ce01f800d17be01f400685b717ad03b62c2821108f2059c12140e996be390460440b58bd6007a040d69f162d01862c2800a80af008c0b88ada805f00bc02b8c0700c215bc25786990d0202d45fc82d7288603a407280810b920c8c61640b586ba043a030c02f0016301c2578c3702e230d202bcaf1005f00bc05a84ad070203ca017c1d1020200bc0bc810f003e320c5ce869b19ee0afc675864b00c100be34081011b5e224c4c2941d0f1604449da87c5111a07449e487730ba200bc2e4857d0d52161482c8865042604ea017c5c90f1a1e3c34d8057003e043c3e6861311aa15ac01787fb0efe538407a402f81da172487b8881095a15e40f384891006528c4b1802e83cf35dc0be918a82032c7c595803f021e007c5a98b0f090a1a04570920d1692192c0bf810083a307440f3805d001608241b68cee84130ad412241e78016079a017c7b1005e497a0f3c11108ba4ed43e38d7a83a3002c5a981d100ba0db20e8c681095a002c08941cd98322ccc3778d32837f125c21c829f036a0ddc45781bf04b903b60768b2a839754d467941a3890e5822005c00b002e007a0c4c01f288a2e02093d1290021047e0938d2481ef043c00f40ed8c7e4f22071d1270f4625b2066c18915a5028e0738ca08137173c61a4097896e4dda00ac7fb0d260052031c3831d52183c0068062812b0e6c5cf4087873e0c6a03ec08706a6003408f807d001a002c1fc87c706da18fc15093b50b921424085801112ce1702043c00d00fa008c2588087001a016c0058023012a2e9cb4f8bce812b01f4258800d00b6002c011867d0b4a0034005802317ae11f433e807d09621a6c04a81191fad) (ReplayFast.packedGroup 6 0x72e0028b888373001459841a3800a2c720c6c005173506260028abc830700145aa4181800a36220bec0051afd05ee0028b3c82f300143284171800a340a0b6c0051a61059e0028d8282bf00146c24151800a30aa0a7c0051875052e0028bc0829300146a84145800a35820a0c005191904ee0028baa826700146934131800a2f6a095c00517b9049e0028c9882430014660411f800a31ba08cc00518a5044e0028c42821f00145f24107800a315a080c00518c103de0028c7481eb001463540f3800a31ca075c00518c903a60028ade81c7001467c40e1800a338206fc0051af903660028d4681a700146ba40cf800a35ca05fc005168d02a60028d2701522eb405ac689013a4ef2054c005027a349c05a80bf111a22040548d2b104a0ee468c864f019d02a60028d272bd202a2067c005027a02d405f888f22a2022c4468909110205dc3508d27104a4cb43b580cf1a4a066c3e3862303ee195462a80d1a87a0d5464740cf800a349c364914f07a2172469084ed01ce162205fc0051a4e1a240bb86a503be3a9ca72957f1a4a06540f081e51a0a17bc1fb90f906e618143ea80bf23d6368423140cd8916395205ac6a1016a21fc44190ef01163a9ca72929d1a4a06546678373069e346462a84312b0102d60028d272bc657ac69584f31a4102c60028d27104a00146958d27015b12c4350843312fe223498c84a7044502a626e8d20813b026c0ef809d182202a40868039000a1a7c6938a57104a34ac247868709621f1c9ec93b512fe2614440889308a902a6002809d1822349c34481df14ae1a8c2f780a91a1e2094695848f0d0e1a84258833928e6223443f8305044502a604e8c11098200e204ec0051a4e1a248e78187000a349c9dc8d050d12473c353820f021a027468796c121361f1c0ca869d256a26048a896a70b56119c68c86790c8653f204ecb2b000a349c1188e63199e17f469040398136343c59584a30d4200e404e8409085a31542408e1f199e0d242828c8e813b00143508d0f0946349c26588df21de43ac11193fb2d3606543e283f71a49026e00293bf1a4d0256350833a807f049c01f408781a2053c652404d9c6252e200cc0190aee0132040c0750a4101f6002855880f30b5c07140638d3a1294343827b141a43bc87594e51eae4c64a0e87cf0c3a236406780b080c3178c8f3405f8fd213a4008405da77e016e002829480af015403c908d21261fac86c40558f4a249c84690cf0fe2425201fd025205a1f9c0084037854e093401b84590a7a42b201bc5492c9900be00280ac8047001459484231679008600280d2803f0dac123401b800a137a00bd5d31005005600280de801b0014757400b800a1102004c16d2cfd001600d8231001619fc133800d0012001400d834b18490036005800900b619fc04a400b8012001400d834b0d5e005400582fd187d002e004800500b6006c1a5800d00161a040178017003e026c0e687d10b71007e004805b001a2bc200bc00900b600bc006800500360d2c04e8aea802b002402d8179005d002e00d8009000a0b8c02d834b092e1abc005882d1c263854196400b8ff604cc0df400980160084754801700160084754801f0042002c03e8009002a3444240844903dd0056010800b00fa005400d40218042006c1a9800a80430024005869900fa006c00f80211812129424081ef0f1604ac1e983df0c823032010c681001601f400480551bfe03b4685401f8012002c0068bac8017002400580230d3200dc00f8499191e1d4c0108d18803f03d400f403780122caa011c081003f002c00bc67f0012099c687400b801234ac01b8009001619345d6400b8016005c34c8009288a323a00bc0f5003d002e00f84950d3200dc34080090036033401189690c9a2c8c35b834b00162b9c07b920b002d00de040801f801200dc00f803f0932015c647810f020219045d740578ac2343a00fc01f006f002401b8699007e511424c8c8f020234aa01fc009019a26b45924037801200bc8e4892b21d64ad4682802f00360c84a8980091821005e5a994451915002e004801b063e03ac58240098016002403e8017006e190432584a101da35ba01bc00b001201f400b84a101da003401b863d17ad00de0068bca8017002401b80170c9a01f4006800b179a18f402b400b80fa003402b8681001a01f4043800b16d50086347868109f20384147400b8232017c75f4009806e005c010800b0d32193431f8649021e026401f80090f5a593ca908b82807f2b8c15f803e8017002c1994037802e193402e807d01da017403e800d002e4bf42f3801b006e18fc1a693bb0d2612541a7818d28162dd409580a880bb008400b863f0d32043c2be805d0d26018c107806080c71a64087805d00c602d408386990d021aa42c28611017e21fc4958d8d09a6051435c40b5821e0afc02e4063857e593a02ec0230016060c5a99443170d00de02e8037002e01f431f80ed0d02129415480f280bb00dc02e801680bf21fc0be405d8c9a003431f807d01da2efa01bc0170c7e0994357882f1c260182010c017003f18fc0174017802e006c1a986810d321adc49688812836007c00b9455001a2ec413e86e8803f005c00d835300360c7c00b813d0d321a0424386b7125624b444084d32d2e06040bd8021283624dc474800d003e018c5648bbf0ffa)) (q (ReplayFast.packedGroup 6 0xeec0e980d70761040e3e3806b15c2191c24786870306200c4b2896d086243ac57f95af033d01de0c1868900d62b8420e87c900ee2d4c08190f90f4a259432796a71691040e0c1804b15e201dc5a996c1038e426c0c8815280ef01ac0c1804b15e20f14344848f0d0e5b0484d80770c1e005c0ec87a502d605cc303406b80962bc42478687030612dc353946d27722d4c599806b016a110c44380170f4a479c8868d7900ad01ae0c1804b15e24ee4599946d16a6123c34387ad002d012e0818ae10306044c025806b16a61f1c0088ea50fb650ac5ab406b8306044c27b806b2739044e0258183167e11f435084232d3e0cfc16e84a716a5040e025810304d22d5a081c04b02fe040c59f84210946044ca778b528227060c3518103167e012c73881b08207040c5a9804b085212c40bf94ee820713dc0c1404b830602d40818b3f0096041c5ab404b809602d2083c8251249040e35081830902040c57f842d05ba0cfc3e287c7032a0fdc5a9410382062c3c05a846f16660ddc0258b57086e1efc9e8410388de2ccc05a8183020e2bfc2718b1f2c7a388408141078962060c55195f302070b345a640a98c9e13349d3404b80962cfc05484f11666561cabf810315c205dc22195e324323fd2081d4e5032a2cccabf8ae10886081a025c4a3091e040c26488e11102237c8778687133e041c5a9869f2d0611540254107891e132447084330305040e2518d5a81532004035cb570d0e123c0c18829015a2d4c03584db2b6e44cc3d280a9166618d4570404f809e4caa04ac6cb075e1b1203ec6870cce1a54303810327fd012e251951129a900be2ef80948003072c11280e3039607ac01780f3009601f408381510006135c3fd8001084e06d405a410f80221f1c086410780fa012c0a8834b084e0e1409d407d82a200041a5810680970544000834b01b2106c083402f81c6072c0f5815100020d2c0ef811f0096079c03e80151f7e0504093915f005d041e00a821880fb077c02581e7002a3efc1248171293a00be118802e8097044c083841d002a01f4a4e8119021e05fc072812d1f1a012c794411f83be038c0e581eb02a200041a9834b0406047c11481190226043c214817f01ca3e34794804b23de1e24966411f8ff6047c114c431043308647df411f8232044c21480e5226637dc794966d023d080e0a8834b0709072e11580e2836b06d4457415186a600ea000c353000200ee26c8003030500061a58229281e4e4c115800309ae0004ab4939f041100061158003069608a48fe940f09ae4e2c82f81510002039479a4001a81e382c82f938b270e000408981cb0536080c9278331007508ae1a9818284530d4c09942119f1a3b0453d951e83d7067c0e4c34f01c507162ed868b0e8e3a220dbd67925f20a8a0d7c64708d9067e1a78355033e33f46418e63141a33ca0cfc495104a22449ce8582830b066c0ce8c1882a313640a840eb8eae00dc07541519fde3b340f58f94826f04940984023826600340114133802a060a092c42f028903a60a580e9039a05a42518343025504261b28169106103f64168ed51bfa3f4a07ad5e30265036e0a781810312045405a40518016016c07e835902d220c402840b38202043c07a84a30ae901461ab8192804305a4010400b82d20d6402d883108720d341ab819f01b605440ff81fd28220614028829d035e02cc09281b7021208440e48831001612fc09b400b8fba002c83a9089052e3c7a059c16906b220c402d849706ae036c0b1830f032602cc114870b0e12158c1e0807f021106be08f810f020e0fb4080418582d220c42f0819282a3016c06d818502a20584b0a4185824a05540c2415180b6036c0a893330a25054602d843906ae01440b483591062067c06d8151038a08a438581af0ac508a63a891a52bbd07160a88567035f14640c2c185040905463ab821b219243447dc8f170a8e08a40a8419f82d20d5c1ac8831035e064e3ab821b206105f61888f8a82f305a441680b301e504ce013817c81a314fc475891b02f102d60998039182202c4695809b0cda343a04dc13300723044353809d175a10bc04d8b2b094a10ec7118d20816302d468780a981523494099803918225b040ca848f013a2eb432380b11a423aa45958a0d1ce6323c441808b06aa07dc62a40b1826600e4608909b2d8201dc343809d175a02a469286470d4e17942338193038a067c2188c550456245444090f729461dac05880d1165508ae099803918221a9c3e396c1032a083c8ba85ed14f9067e099803918221a9c2f28d192d82065404e8bad033e022c75495d91655067e099803918225b040c981c50d4e179468c909b00ee065404e8bad12e6528c3b580b116561194aec4193826600e460886a70bca119c84d96c1013a02a47268192816b02745d680a924923492058c5e9033d02a604e88010072304409994511a0a02a468796c10f9200443f991ed0c561a246c840a9813a2eb409990dd0866238204ec0b5026500e601c80a90162349404e9133175902a61158c8f026602a459593c3229e34ac5068d20845702a41ac8b2a800b0014a864229800a14020b4c00502d1024e0028092844b00144fd4223800a098a10ec00515f9086e0028516843300149ea4003800a000a104c00521fd07be0028eb283cf001460b41d1800a4e220e6c00516cd) (q (ReplayFast.packedGroup 6 0x1a248ed40ed8046166c04980ed04d203da076c20f01da15bc0f8818081db03d4076802e81eb03dca2880fb001a03d207dc0230af2024c35584b701b2560c25587c9054903de07680b481eb03b4078c05b003d03b60998005004604c40998ea9024a166c0998ea9028a12940b4804b04122532011c0230d56061c8f34023a89a04bc09a80ff289611a4a28944d01da008c0de946d040e50bc22580af02a503b609a812f037a0e62011c023037a51340ea820480475134042929b2202553c0978153047e02bca36838300460054111821d02f6068c08d874911ca22cc155826b04da21d40dc40eb886e2952070c0c30a5e3c32061c0a9016615142968f00816715242a384bc8153106483b854b0a6a42e201ec65f2461001605981610d9a02cc0aa815b02c202140548357069a0d64177813d02d203ac002821f073e38640f794e3105a065401e8f3d1fc6407c7b884cb00ca074406588e111c6045c24190f70116217cabe81f310ae03c201ed4e301c20404af0816c800b00141ab80f2800b0d640a280b301d60d34215800501ee00f4076816902be0b044a6403da91e238444088df21d610ac0b4815502c2053c07a8177007a57ec2e0403d869a0014054816900b605540ad835701f6030c3438e9f0f4a59ac01e40c380ea057c28a85ef28ea030a07dc34d000a016c0aa815b0cc219ec025803d80ea125c74f894d0f4a1dac304803d0aa21b3a07bc42b090249440a740eb815204c2059c0a9069a0d6405980931cc60df4095814b07ba0632059d3bf01d605dc02e80b306ae0d341ac816901f610241d5875701fa040407b86871b2d03ee3ab81250212086c84b40eb81d2076c02e80b306ae0d341ac80eb0bc604240c940eb8166040c054835706b203ec3ab92a70fde03ac04ac6a50129040e0be951a81f7125c05980a906ae0d6407d85fb0eae4a9c907817881f70f041bb84508167178405986cd00b503a60f480e903c207b47d340e99d92079475d40b3892e17840548357069a0d6409e811902d220c409b80b302c6042c09481151daa40a47fa80fb1f3207b40e680e90fc64ed207dc177075639f408080f71892040a059c0a906b204dc0b4883106ae037407d8307061e3fd40b4883108a20e7c0598e7d1c261f7c1f341198bc21b3208ad3112d2a159a081c4832a85037e38a81a8815302a434480508153483c028406b8cc24c72014c029186a02a46bd806b2266024a014c0a91af601ac04980df00fa356401786470f8e19b46c096c1032a124401480111a820fd421a930712fe21ecad78cf3033e4e6c63681f7003d02a603e8d5900d6024c06f80a91b0204546a08119186a5b040ca841d0d123aa400f843310f657640814119822a3504035949d0125045603e8d59005e02a46c0945109e230d2054c0df0d4601f424e8d58805f037c03e8d59022a065403580932d8230d40cd8d7b005e13dc6c0402f80d6024c08a807d1ab2037c0ca96c1186a066c6bd80b50f5a10a435084b1005e02a46b4402f80d6024c03e8d5901be0654b608c35033635ec258802e822b02d403e8d5901be04644128114823f10a4a774119823230d406f94e511262614b4d939d1af5046605a80df00fa356433681159b0201ac134809282273aa400f4103ad4e35a203ec1131b02037c08186a300d6024c21784a522d6237c875807d186a04549fd86530552365c1d080b4822b037c3e287c907ee073c6a04113820601ac04980df08661c72081cd7b00d64924049407d80d6024c924916b1ce235ea03bc0df00d6024c2f18689239e30d403b92491af501de03580930c2257c2035c077020601aa03bc07d016a01dcaab8d8080ef040c6ac80df277230d4251807d016a200441480768207037c03e80b5020635049dc942b186a13c46c0410381be00a46bd946d09ee30d40568d8080fb0e0c03e80df1ab2044c27b8d8128da30d41c1810322963502089c0df1ab2044c6a0942b1b024ee461a8ea51af5044e6bd836b07c230d420880df0f525b02081c0df00fa3564a158d81277230d405a8aa101af3a9408a407d816a01f4b4f8d7a80fb037c260807d186a4ee4035407d884611f425182bd098501ae6ac8d4100d602d41b58417090208bc46f969f029a1edc6bd8c352a9e33ca035cd411ab201ac20b80df0d1201f461a91cf04625a9c6b481871af6190ca4f8fea80fb11bc6ac4077831e0e0c06f86890902077c9d18925273230d403e8d8080d74efc06f404b82d2060200fc18300962bc40358b570cda2cfc03b8103023e12943fd820f098e237c87593d916a6044c59987c9023239445a680d70ca6129426388e1118a237c24d8def1b2e03740bb90f90f4a1efc404801f0169047e0c1804b15e201ac5ab866d09022cfa081c04b15e2060c20b842f16664ee457040778306012c578806b16ae19b459f810327722b84089807682331294a1b41138306012c578806b16ae1a343fd820f22ae073c165862707ed040e0818e630305040e5998b0f0306012c578806b16ae19b459f8d43169901ae03580d78306012c9d18af080ef49245a9406b80d62004414406b80ee02d43d6806b15c210a40bf868701ae4f7c59940d780ee02d43d6806b15c210a40258af128a22d4c323941280ef035c03b8b3281af012c5788491096e060c84d96c1041e0ddc21a945116a6040c3d293ef2c0e) (ReplayFast.packedGroup 6 0x261435185ef112653940ca83f70c661fcc39e96350201001e005800100a2237c00380270362354a013c05111be21fc2bc805916162c9c59b811b15f203ac0bb802680b31a8408893b50f8a1f1c13283f70386024c02c8d52800f001c66d8ea31631001e005800100a221fc23385790972017400395351a0e327c27192c52a5e31740df8093018a575a003c3c509622c2c5938b370692001c57c405d8016014446f805d03622cda02ec00b00a221fc73240518d4212c487790eb29ca207cb4d847a80031a84a6e888d11c2014402e8223017e06c494e8001029101760288169141a034a028d4dd11c222344bf93cb111225e4a03805129ca065435084b12d36207c3e283f71ae25054af98d4e80a34f2c44288bb01de537444694e5032a25fc35084b12d36207c3e287c907ee34ec04c826516a60cf4996929d1a2a1dac67482ff069e318a003c42d001634ec23392c500a258e446f80070ed6125c14f84b92a5e06fc171805d0126095c01582850725017669d8467258a0144b1c88df21de001c3b58fb128c6238402dcd6f086635da028cd3b08ce4b1424080070ed6199433984b92a5e06fc17183a516c210ac26388e128c630bc3438338809710cc9ec8264807708841948aee806303a4049402f91be4952010d39d0019006eb688506802b578c68d400d8fb600443e393c48017002c01080d902620034a4e814e801b008406c800d001604c420780ed02cd003605a800d001604c401080d9083a00540058131004203640ca8199033a053c04b8166802b005400f802101b2006c0b3802f029e2ab4376835b2846038c079826d14da3f52017c00b02620084a4e80d88037002c010860f0036075c0f1401b802a044a006c0b5002a007c02581450906008406c800b026200340b389cd01da053a006c0b5002a007c02581450906008406c800b0262051420a83e48017002c00f800d002a02d2006c00b003e003401080d90036059c1b580310812111c079869d23a201440d68195259a04e4071400b8042036400580b506d6018c01880e300ce008406c800b016a012c2478078801700c422284430206008406c80310886051424f804b091e05a4204805b0016111434393e70ed63a7c3d587a70f4a03cc4188189063e001409082090eda0bec10d875721ae4214138866a8017002c01d800b0062008406c816700ba110c0a283ed005d018e01884090042036401d816700c64742005c00b016a4784373804b02d2008406c882724461f0c3e490da801700c4005844508860d7a033c00b0241018e01080d9032a069c704814e80b7018c0b3802101b2012c018840900b6051424183e480c700ec07180310042018c05a84452af1018e025802101b21a1c275405b8062110c02d403b863e00040a2804b2a9e053c350802109c20362018c02101b2006c0b3803b003e4ad44c388e90062000401080d9028a005411780b48063006c0b3802101b24ad44c388e900621fb40a2403180c6060418f801b02ce00ec028802101b24ad44bf87d1092a1f6c01883550db603ca018c31f00420364255812106c20b5c2458031107a02d41b482590a1d018e01d801f10020892028c02101b256dc0a7403b807601441a980e280a302c401080d90036059c95a897f21ee00ec02584ab05ae1234887883d00621e941b480b509224f0201dc04b0036059c01080d9028a00ec071805102420b5c20580770366019a01dc0050036059c0a2804b063e0484031802f8462053a00dc01b01c600bc0a2954f029e008423780d8805f000400dc03b0036007c088808e803700ec08581690036012c0288121091a0b5ca26814f02d200bc3c583d300520824a03897511765082017c0510242008406c941d130622fc139802e81630144090408f8046053a00dc0ed0302006c00f805102420b5c033c1450906053c010818b01b100ee076814f0042570c06c402f86b603ca010c02f003e000c010882e805f019c02d402180ce008401d8131003e000c017814f000204449da87c50f8e57dc086403b803e12cc017814f00ce02d401d808f090e03cc000835506560482017c02f2aea04c2017c39f003e51440174067802a007c058814500960ddc01d8067029e128c06180b329ca4c640ca87c5268a117c9838d8e80cf005400f811d00ce04c2059c015003e012c4bf90eb0165019e00a801f02d2019a061c015003e012c44690ef01674c1c13d8497024102c60588ea9029d02c6278804a805f023c07980b1001a02440678015016a05fc0b380b312fe220401740b3ab5e0722058c015016a10a400a80b502fe077c0b3803b1f1a3b0402287891f3e066c277814e805f02d424382151cca037475f802e811f005405a817f027a077c01d8293084a023c108403b816212ec01d800d1d56007a058c0b1003e02cc098843900b902ce01d81450162007c025848302d2053c204925100ce036a058c00d007700ec0b480b080cf06040588145090620c40928ff5086e064c059814f24a2519c0b3806711bd02cea28924902cd02c60c080b30162209c05340b3904e0e0c00180f0815302a406180b301c23bfa08ac6d90ea904260148c450ee231da081c00506bd040602983a881fb1c9c95440f781ee089c16540a381ca028a029c5bd00a643e207bc0f72cae03b407dc5df08cd03de076920501da49e410785ab01eb)))) (q (q (ReplayFast.packedGroup 6 0x8043ab80b70aae15742af803d1b66099402f92710c11018607480d100c201ac024800b03fe08043528e6325ba141c34480e523ce1b64907806713da017c95d93ae80d701240058075277e0302030c0d101d2002c04180ef00c201d497c8e5b0d4a398c03580870b85020e074875680c30344074800b03fe1a9403080ef080a004413280ed011a16c4041861b01b63e82041c075018200b42028011231a3e9c7b48fdb01be3cc40d081a5019608e4390808281df03bc8069021012e3ff2068c0e90eae002c1008e6301e203cc100800b01d2398c078875708ce03dc8108ffd00ee034480b40f78402002c0748e6301e21d5c23380d1011b023406780db202902367fd808d1ff103460ef82010c1e034400581ff0d820f3a068cdd31bf6381c0688e0281e740a480380db206103c6024801a81df03bc05880db1fed03be805809b1ff502562aa809481db408430d8fa881d71a34b5340e994e6002a072c6890f3d038e0458be681c308040ff800b0d4e163422f8469008e03841e093a30f7e20a2070c00b2772112a055c6a70b1a11a498a80ab02ae048c01e817481bf463482282908003150400040dd8a86000206dc53f000103662e6800081af193c00040d38a7a0002067c53b000103362a380008187191400040bf8c86000205cc537000102ce29a8000816314cc00040ad8a620002054c52f0001029e2968000813b14ac000409b8a52000204bc527000102462928000811f152c000408d8a8a0002045c74900010166348805880cb019407e407d8072599a03cc70b078d01de29c8000800b0d7c002836480cf043413294270131017e02f8e5280c7024400040558092015202ec20d03b6024a02dc16f02e600c6102803080b31ed4a6c4037806e15a40004055a5ba037c28340398d1a002a006c0750b5203d429040078ace02a4000400388a600060038d5300160004353843b001600043368d770072000c00f95e91ad1000e75480018042000c005805b185a50540008b428007002c02d8233265a209402a800d185a000c09e87b500b2205c378805d0d46147454793cf0faa484c3c4801b07a1016601c8c2d0016016c996876b00b232c424580e5287a50243299113116d016609e8055001a30b402c806302fe00046894063807257ac0668ce7069632aa02ec4b10002344c6b3817f023d016602d800b104a01540068c2d0072205c02e84b100c605fc02c4063819a322408f8cac80bb002c4128817265a1a343fd80390d4617bc36485950b2218148bb8177050603340cf8c4080b7015401c805b0e0635da02dc00d1a3101668998d1480ab000c5e5400d985a003405384f10016209402a80211ad50156005882500724f2c000800519650086731800a801b30b401c800b000634ec00681772bc60084412805480430084005400d801a30b469d800b000643e43df80ad00ab52745e640398016015401c805b0cda0164605405b8016015443f90eb21de000c02c8ba529ca4c6475381950f8a0fdc68a40598016041c01cc05b00ba30b402c805510fe43bc440800b1d4e02b401c8d1480bb016c02c80551102346c01c8c2e80b7016c005920510fe35bc87595af046233aa02dc00b10fe0164b60819521361a9c10789130bc6016c36084670b5616cc2d8867901ee17b404c86470f8e29f202dd3a30015016600580030126116c001809310fe002c54a8b6080ab002c441808b00aa580c02c82330f4a211c43f90eb000619b402d805d2d362f2202ec0550016220c045960300b2000c42382330f4a19b402d887f21de3a9c6b7405b96c206bc61440598016000c5e68d710c8e07d40ca819b2d8230ba02ac88912f2002c00b8825224e35da00bd39d0015000e0018017273a000c00b8055090e0034259843d27064ee4a1584931fea109c02c8c69185e32cc1ad819f06562d2a02cc3830f5a0ff482093930e2e0abc05c4055802e3464053800c8007005c02a8003017d015600b835b0325005e00b804b904a002a00bcd7700b251b46b7804b1a76123c343800b0d4e12acb0c801700b632c468c8443096e221c1aa875700a9016e267843b1ad101666bb804b001a209c0568c2c8097002c41293b91aee30b42788a9101ae027201cd49d067a34ea00ac5ef252d001e0038d77090612942648015094a002c26088df11c243ac025400789020054260803900b235a40038c2c80b300e400a800b169230b4350846f1c3e34ec6758a9511be046c0d88c6709c6026a01cc039002a2d24046807c8073002c346820f0d4e176c40783cb0ff6005472880390ed62d246758cb101ca1eca01cc5db038a4af40db9242802b002c2f180151aee009e005868d2325005600584c110024f8a000c001000e002c2bc8027002a024c02c86a30bde51cc43f80388003001c005857900022d2c0138015012602b402c400180b600046588007001615e401380150126016435185ef28e621fc1a595e919d9016e350800b000e15e401380150126016435185ef28e621fc01c9133253a016c4464039904a249434293b1007101668998d6e802b12c4a15843d0d0a016404c93d912fe2614440889329ca06541038177031e5a5c00a40598d4617bca6480ad28e605dc7198b4a804f34ec3e49319130a224c006801129ca1a8c2f787f3032a04041c58632800f002c2bc80071a761f24adb931904ca) (ReplayFast.packedGroup 6 0x31c029802500d1014e399800180a60004055405380a602aa01fd4891b161e1c404805902421f5c01f406181de00966bc80948017033c066947b252d001606a80050f0e012c1b340058eae018400280690b620c5c0054015817e0432005c757015602a406d813f003d0016002800b00c24e3402e875708ce136457d8309062a00540368d8c802b4b74007938d00620174012805b0896093c00a4025804a0fa2002c00b00c208c4047938d000a0172047c023019a442c3ab80690b621f6c984857b1052202430481fd00ad002e03080930016024406a8063003d002e047800b00c2033c233938d25ba004c0078031041e01dc2d885ad23e902463ab80aa811f024c0308757011d002e04980610eae002c047cecb204207b4000938d1f25002e04980610eae033403b80d5003e16a40318d8d0156002c9c692dd0bee047c0fc803080c3035428580cf08ce023c3ce80610ce60244081838f09a90246285875701dd0186047879d018a0184a9c80cf28e9023e06280610a161d5c103942d00ea03ba029c08f01ba3fea000d02100023ff2001c76b0006014c08680772042185c806407781a2023c05c900a803703c403b80f100363bdc0488efe80f31cbc0948d790e5e048c03c8094813f1d5c04f82d30129027e39786d50eae0b44169820d02460f1a03cd1f300f2027a056c113024d027e40d805c803703c405680d321410066006809f017602bc010801b0c0207ec00c40ff84264b4a06dcf631ed2036c7b5400d81be027c09780bb014a045c2f7812d03f603fc233918304261cf4006412f8bde04b40fd883e813f04bc04f40cb8e6600ca04fc1170196042c06f85ef114e51d4096809f018104be08b80cb01be229c8344019823e04842f7811700e6366407f84670032040200ac117002902f608b803300fa02f2076c5ef02590056085801480b70a740ee805b01c9032e06a80ca801703b400540e581ca002a096cf4100150216042800a8107020c005412b873a002a02ac05500150146028800a801b00340054129a3ae002a029c0530015006e00d800a820304040054127a732002a07ac0f5001500f601e800a824b1274005412384a6002a090c5bd0015047e87c800a823b4ef4005411ba7c6002a08cd1930015045e351800a82271a94005410b8d12002a083c5df001503ee2ed800a81f31b2c00540f78d8e002a079c6c50015033e360800a819b1afc00540cba3ce002a059c0fb0015029e900800a80671d5c019874e813f07ec189409da7b63a42015c00b038603e42f795f72d5e481434485930b52119c3168213005603fca3a912c80ef033405380771de5025e21f806680fb1d5c019914280db381c0478e02808300cc3ab4035ad4e002a019c0cb019e01f4168870d0e161c243a6829305a60aec01a8efb216641fc82e8033269a225c88291a3115242d402090a50b6216bc31781072161010636a86d9246a48cc07940358e121c343858035013a02cc04b8ee11e0a01049a6806d112e44148d1809f246a03cc78f83c50c1e53b201ac7090e1a1c2c2d885af01ee00d4000903d0b621c243868f851fc601940858fd281ef3adc07b8ee8821722948b8934d2081041e393806525b63d6a067c2d30e1601f43a680ce820716b4b3d40fd80d6041203ec07d01971d34168870b05a6040a03ec2d10e1a1c2c384874d05a601f406580fd0722041a07ecedf0fe23b6a065c107072239e40008fc080fb01ac3a682d10e1a1c2c3838709016a01f441480cb00161a9407086c1016a598400584670b7a5ac4a85810d117a075c05b80c3030a3e9a070c6cd0015025e04b80e11ff502ce07e8f1c813b420404e8ee8812b02547648ffb013a402a04ac095000202cc7fb4107a0063b44000902482073fac76080011fc903f6859809d218503de7788f1b1e3a3bec77080650082366a04bc0970166000485240979e0a025c77d40f380da0952078c0f1214e3bd4059909e81e303c4000809d216d03c677e80971e0d03b636083c881b300a406c80b180d6007a001c00325ba02c2075ce031bf6000405540e390124e3a058c0e301d602c405c8f0e81d73c0c04790bc81c73c5486580b32181038604e901281bf481400540d58bc6002a068cec901623b12067c0cf215e431c0698f12819f033c85580cd1df5033e03b80011e1502ae76580ab1d91032e21a849106ee58ec3ab914305762752054cf311e56036c799409b813602a47fe8091201902a606780a91fed026e8048ff90136405a05bc00b1cc6024a055c0db1d85025676280971d8502360468f511e9a025c7a4408d811a3d1c04d8f4a811b02c406d8f44810b1a9404192f925ed020e35291f701aa46d2035d3bf001501a62b280ee800b13640024067801629cc030c00b00c20804221806709ee1a8c21e80691be61fcc8f690f880d317bc033c00b00c2019c26c840680cf01843ab800b03fe5b0421e839d01323af405f80670f8e433a033c0bf01c6022c13b8c5880c3002c0ff820100d6018498a80ab01c25512030c06b00ce018400581ff040210240ef808508ce038c7038f9320423ea404180bf17c601a461040838d120f3c902406982ca046c47288e31166211c00282ad05560c7c03481ab00d20594439887910da22ac73787f507ae09fa035c00b012a002c03580671cd501ae005855b01d64f8a033c00b03fe)) (q (ReplayFast.packedGroup 5 0x470a009c013002b02c407380288027002403580170b5616c40378011004e044c0598013011a01240a385072302005200bc017001201ac0088027013202c4009802501de101403a8899231a020426a8031005a006a018c57b0012004c0358011018250b4103829d09664b9c1ff834708c20c741b0402d8af60d540f5803b02223de2012c0090022012428386d5022a02049d780e503f6017a00bc009002616bc012802d01de012400b402d808224fa012c0091af2009426b80ac804b00b43c3873700124c6c0088013006212d41a783350fb604543eb937d0e8a009470540318022259a016c0110696259a013c10506aa0132012c2750211006e05f8f30802f141c38a8056801303a408981250022002400b918d021603cc07b85b109b215ec106820b02d618bc03f967b03ba1b8436a89d50f86015a00bc10b004200240348113002203dc26c820d078e180400ac11500ad002600a801100d6005c08780f9020e002200bc0e1020e01f200ac0cb0aa60382008c0190021004e22380668023004426c80168023082c0e08011022e042c2f780ff0ed1004633180b30231002e08580350042042c08e800328c620a4035810b023a000c0c7849108864434103807100160304072850f0bde17cc05081dc8017110c248806b031e004c05780470086002ca4388af032e0562007d1cd0105001e00d804f000d00360358e310a4244fc36a963f006e021c0218084801717bc085811728ea229c060400980f200ca002c1130b524602001c00300961e1c07083550009000e00180090066009426a803d0072038a004c00d0012024c035800301c2001414985b10b5e00fc17780db001e002c09680eb008a0dfa007c10b08ce19cc2f796c7021a030c7fd8fdb2046408406e8065015622941bf9171005a011c0448fc6801b000c07740098006003c03088290012000c029800e8013000c00785a90b62001406780cd08ce003405780a50a42463420292590dc213546c583490cf220244058609059e17cc0fd8201146e08b42018008801f00dc04d80df00ea148401384d48007016426c805d01aa20a4285805d000a4b74007938d0062016438888090202000c11881f9087e016a001c10b01c617c400186f106c5000e8b9938d25ba142c00a805d000a20044048711020201b46c582ef0022463439f80031e22433c05c90be80db5224019873505de004202ec10b023600f407140158e2220a44048101002901669c6850b00b9004638d802d006200440ef8fdb1c9a0f1402c401180ba024c21f87db002240947e38f910f320e544b540599d9240947568fc6804b00cc399802480a700fc02c87790efa) (q (ReplayFast.packedGroup 4 0x400480930086000c1aa834b0eae3b2c0458029189a31dc0188046800700241aa80188003003c014802703be126c01a80070ff600e408e80032ad2000405f80250bde1eec05e8073002e36e40548f332c36001403b4001893600d401c800f023a000cab48029004e077c00387fb1e62380c1758001002200dc2bb80f5004a00b403d400f893600d40038029004e0036049804301ae3cc4764803d02b9001e06c8039000e024c02180a71d8e000c0248055003a00a2003c1df0052009c06f80d9004a02fc7a7800d001e001a01ac039006900be2608045005d00fe252803e804b01ac012404b813a02c2024c06b0f29011e37f80b0808b01ac028404380c602c2020c06b04c900fe6b180b0807b01ac718403babd202c201bc06b194900ce73980b080630444058402781ce02c2007c06b0086003a000c095004e000200bc7bb2c7e03b42f78031002e02f407580c88063044c286807d0e7a03ba016c07d0c5e03ba009c0130409007e03580a3003d009e2a980ca804b099400dc009016d006603580c4802f07ec009c0e90023004400c918d080a06ec04b84028023004403e806b0012004a008c06b00120044009c63700be0992008c02101de216c283883f0e2a53b404b8758801303840958107001200840094009801200449878041013e) (ReplayFast.packedGroup 3 0x280010046000a002c005000e1f6c03d8040800f000caba8000800700840018092800300040028c250902050c47088810066008401440058036000e07480e10086035c0ef80fb0052009c07d8f3100923b22000c00101d2008407e800300120054003400381fa001400f800700521a14005800d12fe26144408893042e53940bb8002801b5a6c98c80410f9200ac649400b891600cc43f90eb2d364c6402087c9005634ca003c0d9001a3cba002c03f0051000e0ca8012800303a40108003000200bc00280930052359401d888912f23594893800b016900160018001005e010c06c8d650052009c025400381b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34627 : (runProg 6 (evenMask 217) (s34627,get4 s34627 0) p34627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h63 h64 h80 h88 h103 h106 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,(R (R Z7449 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z605,Z4262,Z605,Z605⟩,⟨Z1409,Z5225,Z1409,Z1409⟩,⟨(R u106 Z2182 106),(R (R Z6318 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩⟩,⟨⟨(R u65 Z130 65),Z3452,(R Z7604 u64 64),(R u65 Z130 65)⟩,⟨Z967,(R (R Z4537 u56 56) u120 120),Z967,Z967⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5425,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6588,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3649,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1119 u24 24),Z4797,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u106 Z1755 106),Z5588,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2530 49),Z6850,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z476 14),Z3883,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1304,Z4955,Z1304,Z1304⟩,⟨Z1937,(R (R Z5812 u56 56) u120 120),Z1937,Z1937⟩,⟨(R Z2781 u120 120),(R Z7152 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u65 Z28 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4334,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1425,Z5262,Z1425,Z1425⟩,⟨Z2210,Z6366,Z2210,Z2210⟩⟩,⟨⟨Z172,Z3496,(R Z7734 u108 108),Z172⟩,⟨Z1003,(R (R Z4605 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u29 Z1555 29),Z5455,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6666,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u103 Z330 103),Z3735,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1160,Z4824,Z1160,Z1160⟩,⟨Z1815,(R (R Z5621 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2579 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z525,(R (R Z4034 u56 56) u120 120),Z525,Z525⟩,⟨Z1341,Z4979,Z1341,Z1341⟩,⟨Z1972,(R Z6002 u108 108),Z1972,Z1972⟩,⟨(R u113 Z2934 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4397,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1450,Z5317,Z1450,Z1450⟩,⟨Z2249,Z6426,Z2249,Z2249⟩⟩,⟨⟨Z190,Z3559,Z7782,Z190⟩,⟨Z1025,(R (R Z4695 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1606,(R (R Z5499 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2475,(R (R Z6782 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z357,Z3773,Z357,Z357⟩,⟨(R u88 Z1184 88),Z4857,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1833,(R (R Z5676 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z6952 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z547,Z4083,Z547,Z547⟩,⟨Z1358,Z5007,Z1358,Z1358⟩,⟨(R u103 Z2026 103),Z6078,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u106 Z2992 106),(R (R Z7401 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3385,Z7533,(R u1 Z92 1)⟩,⟨Z930,Z4490,Z930,Z930⟩,⟨(R u93 Z1485 93),Z5368,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z6518,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u14 Z255 14),Z3615,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1065,(R (R Z4747 u56 56) u120 120),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5537,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6805 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3854,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R (R u88 Z1250 88) u120 120),Z4927,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨(R Z1865 u108 108),(R (R Z5743 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z567,Z4204,Z567,Z567⟩,⟨Z1388,Z5196,Z1388,Z1388⟩,⟨(R u103 Z2063 103),Z6220,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u60 Z3054 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3195,(R (R Z7453 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R Z615 u108 108),Z4290,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1413,Z5236,Z1413,Z1413⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6328 u16 16) u80 80),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩⟩,⟨⟨Z147,Z3458,(R Z7632 u64 64),Z147⟩,⟨Z983,Z4548,Z983,Z983⟩,⟨(R u29 Z1507 29),Z5433,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6606,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3672,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 Z1125 88),Z4802,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1765,Z5599,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6857,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z3959 u56 56) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1315,Z4961,Z1315,Z1315⟩,⟨Z1947,(R (R Z5864 u56 56) u120 120),Z1947,Z1947⟩,⟨(R Z2786 u120 120),(R (R Z7173 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u65 Z32 65)⟩,⟨Z768,Z4350,Z768,Z768⟩,⟨(R u60 Z1429 60),Z5271,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2230,Z6380,Z2230,Z2230⟩⟩,⟨⟨Z177,Z3503,Z7742,Z177⟩,⟨(R Z1010 u24 24),Z4615,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u29 Z1565 29),Z5462,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6690,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3756,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1167,Z4833,Z1167,Z1167⟩,⟨Z1821,Z5645,Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z533,Z4044,Z533,Z533⟩,⟨Z1346,Z4985,Z1346,Z1346⟩,⟨(R u103 Z2004 103),Z6012,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u60 Z2950 60),(R (R Z7301 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,Z7495,(R u65 Z65 65)⟩,⟨Z894,Z4416,Z894,Z894⟩,⟨Z1460,Z5329,Z1460,Z1460⟩,⟨(R u60 Z2259 60),Z6440,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z194,Z3572,(R Z7807 u64 64),Z194⟩,⟨Z1029,(R (R Z4716 u56 56) u120 120),Z1029,Z1029⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5510,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2485 u80 80),(R (R (R Z6786 u16 16) u80 80) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3799,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1228 88),(R (R Z4864 u56 56) u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1837,Z5700,Z1837,Z1837⟩,⟨(R u60 Z2648 60),Z6995,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z554,Z4099,Z554,Z554⟩,⟨Z1365,Z5015,Z1365,Z1365⟩,⟨Z2030,Z6114,Z2030,Z2030⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7405 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,(R Z7547 u108 108),(R u1 Z102 1)⟩,⟨Z934,(R (R Z4498 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1489 93),Z5380,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R Z6532 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z263,Z3619,Z263,Z263⟩,⟨(R u93 Z1082 93),Z4772,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5545,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6817 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3866,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1254,(R (R Z4933 u56 56) u120 120),Z1254,Z1254⟩,⟨(R Z1870 u108 108),(R (R Z5757 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z574,Z4218,Z574,Z574⟩,⟨Z1392,Z5206,Z1392,Z1392⟩,⟨Z2071,Z6260,Z2071,Z2071⟩,⟨(R u60 Z3061 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3205,(R (R Z7459 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4300 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1417 60),(R (R Z5243 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2191,(R (R Z6344 u16 16) u80 80),Z2191,Z2191⟩⟩,⟨⟨Z159,Z3464,Z7718,Z159⟩,⟨Z988,(R (R Z4573 u56 56) u120 120),Z988,Z988⟩,⟨(R u93 Z1527 93),Z5441,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6630 u108 108),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z308,Z3691,Z308,Z308⟩,⟨(R u88 Z1134 88),Z4811,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1789,Z5606,Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R Z6867 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3989,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1322,Z4967,Z1322,Z1322⟩,⟨Z1953,Z5974,Z1953,Z1953⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z7195 u16 16) u80 80) u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3316 u120 120) u124 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),(R (R Z4356 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u60 Z1433 60),Z5279,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2236 u108 108),Z6392,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z182,Z3510,(R Z7765 u64 64),Z182⟩,⟨Z1017,(R (R Z4678 u56 56) u120 120),Z1017,Z1017⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5469 u56 56) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2446,(R (R Z6716 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u103 Z342 103),Z3761,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1175 88),Z4844,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1825,Z5658,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z537,Z4062,Z537,Z537⟩,⟨Z1350,Z4991,Z1350,Z1350⟩,⟨(R u103 Z2010 103),Z6022,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2964,Z7309,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,Z7516,(R u65 Z69 65)⟩,⟨Z906,Z4447,Z906,Z906⟩,⟨(R Z1464 u124 124),Z5341,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2264 u42 42),Z6494,(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,(R (R Z7822 u64 64) u108 108),(R u65 Z221 65)⟩,⟨(R u88 Z1033 88),Z4737,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u88 Z1641 88),Z5521,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2497 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3816,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1233 88),Z4889,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1848,Z5712,Z1848,Z1848⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7016 u108 108),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z558,(R (R Z4108 u56 56) u120 120),Z558,Z558⟩,⟨Z1374,(R (R Z5025 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2048,Z6146,Z2048,Z2048⟩,⟨(R u63 Z3018 63),(R (R Z7409 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3422,(R Z7556 u64 64),(R u65 Z116 65)⟩,⟨Z945,Z4515,Z945,Z945⟩,⟨(R u93 Z1493 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z6544 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z270,Z3635,Z270,Z270⟩,⟨Z1101,(R (R Z4780 u56 56) u120 120),Z1101,Z1101⟩,⟨(R Z1734 u42 42),Z5554,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2521 113),(R Z6838 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1267 29),Z4941,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z1905 109),Z5777,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z585,Z4232,Z585,Z585⟩,⟨Z1400,Z5212,Z1400,Z1400⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3068 60),(R (R Z7441 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3209,(R (R Z7463 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4320,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1421,(R (R Z5254 u56 56) u120 120),Z1421,Z1421⟩,⟨Z2198,Z6352,Z2198,Z2198⟩⟩,⟨⟨Z164,Z3489,(R Z7726 u64 64),Z164⟩,⟨Z993,Z4584,Z993,Z993⟩,⟨(R u93 Z1533 93),Z5449,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6648 u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R Z323 u39 39),Z3722,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1139,Z4816,Z1139,Z1139⟩,⟨(R u103 Z1798 103),(R (R Z5613 u56 56) u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),(R Z6877 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z518,Z4027,Z518,Z518⟩,⟨Z1329,Z4973,Z1329,Z1329⟩,⟨Z1966,Z5988,Z1966,Z1966⟩,⟨(R u49 Z2895 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,(R (R Z7483 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4373,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1442,Z5301,Z1442,Z1442⟩,⟨(R Z2240 u108 108),Z6406,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z186,Z3528,Z7770,Z186⟩,⟨(R u88 Z1021 88),Z4687,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u93 Z1590 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6749 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z3765,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1180 88),Z4850,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1829,Z5667,Z1829,Z1829⟩,⟨(R u113 Z2613 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z543,Z4070,Z543,Z543⟩,⟨Z1354,(R (R Z4998 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u103 Z2021 103),(R (R Z6042 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u106 Z2982 106),(R Z7387 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z7520,Z88⟩,⟨Z923,(R (R Z4454 u56 56) u120 120),Z923,Z923⟩,⟨(R u29 Z1473 29),(R (R Z5359 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R Z6508 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3595,Z7840,(R u65 Z233 65)⟩,⟨(R u29 Z1050 29),Z4741,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u88 Z1650 88),Z5530,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2508 113),Z6795,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3823,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u88 Z1241 88),Z4921,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1856,(R (R Z5721 u56 56) u120 120),Z1856,Z1856⟩,⟨(R (R Z2680 u120 120) u124 124),Z7062,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z562,Z4194,Z562,Z562⟩,⟨Z1382,Z5045,Z1382,Z1382⟩,⟨(R u103 Z2057 103),Z6204,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7415 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3428,Z7583,(R u65 Z126 65)⟩,⟨Z958,Z4531,Z958,Z958⟩,⟨(R u93 Z1498 93),Z5418,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R Z6576 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z286,Z3642,Z286,Z286⟩,⟨Z1114,Z4789,Z1114,Z1114⟩,⟨(R u106 Z1749 106),(R (R Z5577 u56 56) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2526 49),Z6842,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u14 Z460 14),Z3879,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 Z1286 93),(R (R Z4948 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,⟨Z2769,(R Z7121 u108 108),Z2769,Z2769⟩⟩,⟨⟨(R Z591 u16 16),Z4247,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1404,(R (R Z5218 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u106 Z2171 106),(R (R Z6308 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7445 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3181 u61 61) u64 64),(R (R Z7450 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z612 u80 80),Z4266,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1410,Z5226,Z1410,Z1410⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩⟩,⟨⟨Z139,Z3454,Z7618,Z139⟩,⟨Z970,(R (R Z4538 u56 56) u120 120),Z970,Z970⟩,⟨(R u29 Z1504 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z6592,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z296,Z3651,Z296,Z296⟩,⟨(R Z1121 u24 24),Z4799,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u106 Z1756 106),Z5593,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2531 49),Z6851,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3884,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1307,Z4956,Z1307,Z1307⟩,⟨Z1940,(R (R Z5853 u56 56) u120 120),Z1940,Z1940⟩,⟨(R Z2782 u120 120),(R Z7156 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 (R Z3237 u61 61) 63),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4345,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u60 Z1426 60),Z5263,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2212,Z6368,Z2212,Z2212⟩⟩,⟨⟨Z174,Z3498,Z7735,Z174⟩,⟨Z1004,(R (R Z4606 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u29 Z1556 29),Z5458,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6668,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z331,Z3737,Z331,Z331⟩,⟨Z1161,Z4826,Z1161,Z1161⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨(R u49 Z2586 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z529,(R (R Z4035 u56 56) u120 120),Z529,Z529⟩,⟨Z1342,Z4980,Z1342,Z1342⟩,⟨Z1974,(R Z6004 u108 108),Z1974,Z1974⟩,⟨(R u113 Z2939 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4405 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1451,Z5322,Z1451,Z1451⟩,⟨(R u60 Z2250 60),Z6428,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z191,Z3563,(R Z7795 u64 64),Z191⟩,⟨(R u88 Z1026 88),(R (R Z4696 u56 56) u120 120),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5501,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2482 u108 108),(R (R Z6783 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z360,Z3774,Z360,Z360⟩,⟨Z1186,Z4859,Z1186,Z1186⟩,⟨Z1834,Z5693,Z1834,Z1834⟩,⟨Z2628,Z6953,Z2628,Z2628⟩⟩,⟨⟨Z548,Z4084,Z548,Z548⟩,⟨Z1359,(R (R Z5008 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u103 Z2027 103),Z6104,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2994 u124 124),(R (R Z7402 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3388,Z7536,(R u1 Z99 1)⟩,⟨Z931,Z4491,Z931,Z931⟩,⟨(R u93 Z1486 93),Z5376,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z6520,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u14 Z256 14),Z3616,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1070 93),Z4749,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5538 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6807,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3859,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R u88 Z1251 88) u120 120),Z4928,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R Z1866 u108 108),Z5745,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z568,Z4207,Z568,Z568⟩,⟨Z1389,Z5202,Z1389,Z1389⟩,⟨(R u103 Z2065 103),Z6228,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u60 Z3055 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3199,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u1 Z16 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z4294,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1414,Z5237,Z1414,Z1414⟩,⟨(R u106 Z2187 106),(R (R Z6330 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩⟩,⟨⟨Z148,Z3460,(R Z7712 u108 108),Z148⟩,⟨Z984,Z4555,Z984,Z984⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5437,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2357 109),Z6608,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z300,Z3675,Z300,Z300⟩,⟨Z1128,Z4803,Z1128,Z1128⟩,⟨(R Z1786 u39 39),Z5602,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2551 113),(R Z6862 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z499,Z3976,Z499,Z499⟩,⟨Z1316,(R (R Z4962 u56 56) u120 120),Z1316,Z1316⟩,⟨Z1948,Z5966,Z1948,Z1948⟩,⟨Z2787,(R (R Z7188 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3313 u124 124) u127 127),(R (R Z7475 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),Z4351,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1430,Z5272,Z1430,Z1430⟩,⟨Z2231,Z6384,Z2231,Z2231⟩⟩,⟨⟨Z178,Z3505,(R Z7747 u64 64),Z178⟩,⟨(R Z1014 u24 24),Z4616,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5464,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2421 109),Z6694,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3758,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1169 u24 24),(R (R Z4834 u56 56) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1822,(R (R Z5648 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z534,Z4055,Z534,Z534⟩,⟨Z1347,Z4986,Z1347,Z1347⟩,⟨(R u103 Z2007 103),Z6016,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u60 Z2957 60),(R (R Z7303 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R Z7500 u64 64),(R u65 Z66 65)⟩,⟨Z900,Z4428,Z900,Z900⟩,⟨(R Z1461 u124 124),Z5331,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2260,Z6444,Z2260,Z2260⟩⟩,⟨⟨(R u1 Z195 1),Z3574,(R Z7818 u108 108),(R u1 Z195 1)⟩,⟨Z1030,Z4734,Z1030,Z1030⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5515,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6787 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3800,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1229 88),Z4866,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1838,(R (R Z5703 u56 56) u120 120),Z1838,Z1838⟩,⟨(R Z2651 u56 56),(R Z7002 u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z555,Z4100,Z555,Z555⟩,⟨Z1368,(R (R Z5017 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2041,Z6116,Z2041,Z2041⟩,⟨(R u60 Z3009 60),(R (R Z7406 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3412,Z7553,(R u1 Z103 1)⟩,⟨Z936,(R (R Z4500 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1490 93),Z5385,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z6536,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u14 Z264 14),Z3620,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1083 93),Z4773,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5547 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6833,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z4935,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨Z2734,(R (R Z7076 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z579,Z4219,Z579,Z579⟩,⟨Z1394,Z5209,Z1394,Z1394⟩,⟨(R Z2082 u120 120),(R Z6268 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u60 Z3062 60),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3206,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4306,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1418,Z5247,Z1418,Z1418⟩,⟨Z2192,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2192,Z2192⟩⟩,⟨⟨Z160,Z3465,Z7720,Z160⟩,⟨Z989,(R (R Z4575 u56 56) u120 120),Z989,Z989⟩,⟨(R u93 Z1528 93),Z5443,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),(R Z6632 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z314,Z3716,Z314,Z314⟩,⟨(R u88 Z1135 88),Z4813,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1791 u39 39),Z5608,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2555 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3992,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1323,Z4968,Z1323,Z1323⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R u103 Z2829 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R (R Z7479 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z776,Z4361,Z776,Z776⟩,⟨Z1434,Z5280,Z1434,Z1434⟩,⟨(R Z2237 u108 108),Z6396,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z183,Z3512,(R Z7767 u64 64),Z183⟩,⟨Z1018,(R (R Z4679 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u93 Z1580 93),Z5471,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2456 u64 64),Z6732,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z343,Z3762,Z343,Z343⟩,⟨(R u88 Z1177 88),(R (R Z4845 u56 56) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1826,(R (R Z5659 u56 56) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z539,Z4064,Z539,Z539⟩,⟨Z1351,Z4993,Z1351,Z1351⟩,⟨(R u103 Z2013 103),Z6024,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2971 u42 42),(R Z7313 u108 108),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,Z7517,(R u65 Z70 65)⟩,⟨Z907,Z4448,Z907,Z907⟩,⟨(R Z1465 u124 124),Z5347,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2297 45),Z6500,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,(R Z7830 u108 108),(R u65 Z226 65)⟩,⟨(R u88 Z1034 88),Z4738,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u88 Z1643 88),Z5526,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2505 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z383,Z3818,Z383,Z383⟩,⟨(R u88 Z1235 88),(R (R Z4890 u56 56) u120 120),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1850,(R (R Z5713 u56 56) u120 120),Z1850,Z1850⟩,⟨(R Z2677 u120 120),(R (R Z7038 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z559,Z4114,Z559,Z559⟩,⟨Z1375,Z5027,Z1375,Z1375⟩,⟨(R Z2052 u39 39),(R (R Z6174 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3041,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3424,(R Z7560 u64 64),(R u65 Z117 65)⟩,⟨Z953,Z4516,Z953,Z953⟩,⟨(R u93 Z1494 93),(R (R Z5408 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6546,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z276,Z3637,Z276,Z276⟩,⟨Z1102,Z4782,Z1102,Z1102⟩,⟨Z1735,(R (R Z5555 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2522,Z6839,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1273 29),Z4942,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u109 Z1906 109),(R (R Z5779 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2755 u56 56),Z7084,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4237 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1401,Z5213,Z1401,Z1401⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6298 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3072 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7464 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4325,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u60 Z1422 60),Z5256,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2199,Z6358,Z2199,Z2199⟩⟩,⟨⟨Z165,Z3491,Z7730,Z165⟩,⟨Z997,Z4598,Z997,Z997⟩,⟨(R u93 Z1535 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z326 u39 39),Z3726,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1140,Z4817,Z1140,Z1140⟩,⟨Z1800,Z5615,Z1800,Z1800⟩,⟨Z2575,(R Z6880 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z519,Z4028,Z519,Z519⟩,⟨Z1330,Z4974,Z1330,Z1330⟩,⟨Z1968,Z5992,Z1968,Z1968⟩,⟨(R u49 Z2902 49),(R Z7286 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3321,(R (R Z7484 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4374,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1444,(R (R Z5303 u56 56) u120 120),Z1444,Z1444⟩,⟨Z2241,Z6408,Z2241,Z2241⟩⟩,⟨⟨Z187,Z3531,(R Z7776 u108 108),Z187⟩,⟨(R u88 Z1022 88),Z4688,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u93 Z1591 93),Z5494,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6764 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z347,Z3767,Z347,Z347⟩,⟨(R u88 Z1181 88),Z4853,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1830,(R (R Z5668 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z544,Z4072,Z544,Z544⟩,⟨Z1355,Z5000,Z1355,Z1355⟩,⟨(R u103 Z2022 103),(R (R Z6044 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u106 Z2989 106),(R Z7391 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R Z7524 u108 108),(R u1 Z89 1)⟩,⟨Z924,(R (R Z4456 u56 56) u120 120),Z924,Z924⟩,⟨(R u29 Z1477 29),Z5361,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6510,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z244,Z3596,(R Z7852 u64 64),Z244⟩,⟨(R u29 Z1051 29),Z4742,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1655 u80 80),Z5532,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),(R Z6799 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3824,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1244 88),Z4923,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1857,Z5738,Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R Z7067 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z563,Z4198,Z563,Z563⟩,⟨Z1383,(R (R Z5047 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u103 Z2058 103),(R Z6208 u108 108),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,Z7586,(R u65 Z127 65)⟩,⟨Z959,Z4534,Z959,Z959⟩,⟨(R u93 Z1499 93),Z5419,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6578,Z2329,Z2329⟩⟩,⟨⟨Z289,Z3644,Z289,Z289⟩,⟨(R Z1116 u24 24),Z4793,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1751,Z5579,Z1751,Z1751⟩,⟨(R u49 Z2527 49),(R Z6847 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u14 Z465 14),Z3880,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1287 93),Z4952,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1925,(R (R Z5803 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2777,Z7122,Z2777,Z2777⟩⟩,⟨⟨Z593,Z4248,Z593,Z593⟩,⟨Z1406,Z5220,Z1406,Z1406⟩,⟨(R u106 Z2179 106),(R (R Z6310 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3182 u61 61) u64 64),(R (R Z7451 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4270,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1411,Z5230,Z1411,Z1411⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩⟩,⟨⟨Z141,Z3455,(R Z7622 u64 64),Z141⟩,⟨Z979,(R (R Z4539 u56 56) u120 120),Z979,Z979⟩,⟨(R u29 Z1505 29),Z5429,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6596,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3665,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1122 88),Z4800,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u106 Z1758 106),(R (R Z5594 u56 56) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2532 49),(R Z6855 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z3885,Z488,Z488⟩,⟨Z1309,Z4957,Z1309,Z1309⟩,⟨Z1943,Z5855,Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R (R Z7157 u64 64) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3306,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u65 Z30 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4346,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1427,(R (R Z5264 u56 56) u120 120),Z1427,Z1427⟩,⟨Z2215,(R Z6376 u108 108),Z2215,Z2215⟩⟩,⟨⟨Z175,Z3500,(R Z7740 u64 64),Z175⟩,⟨Z1005,(R (R Z4607 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5459,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6672 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3739,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1164,Z4827,Z1164,Z1164⟩,⟨Z1819,(R (R Z5639 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z530,(R (R Z4036 u56 56) u120 120),Z530,Z530⟩,⟨Z1343,Z4981,Z1343,Z1343⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨Z2946,(R (R Z7299 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3331,Z7490,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4406 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1453,(R (R Z5323 u56 56) u120 120),Z1453,Z1453⟩,⟨Z2251,Z6432,Z2251,Z2251⟩⟩,⟨⟨Z192,Z3564,(R Z7797 u108 108),Z192⟩,⟨(R u88 Z1027 88),(R (R Z4714 u56 56) u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5504 u56 56) u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6784 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z366,Z3793,Z366,Z366⟩,⟨Z1193,Z4862,Z1193,Z1193⟩,⟨Z1835,(R (R Z5694 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u60 Z2637 60),Z6992,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z550,Z4086,Z550,Z550⟩,⟨Z1360,Z5010,Z1360,Z1360⟩,⟨(R u103 Z2028 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2999,(R (R Z7403 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3393,Z7537,(R u1 Z100 1)⟩,⟨Z932,Z4492,Z932,Z932⟩,⟨(R u93 Z1487 93),Z5377,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z6524,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3617,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1076 93),Z4769,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5540,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6812,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u88 Z1252 88) u120 120),Z4931,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨(R Z1868 u108 108),(R (R Z5748 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z569,Z4215,Z569,Z569⟩,⟨Z1390,Z5203,Z1390,Z1390⟩,⟨Z2067,(R (R Z6234 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u60 Z3056 60),(R (R Z7434 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3200,(R (R Z7455 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z4296,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1415,Z5241,Z1415,Z1415⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6338 u16 16) u80 80),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩⟩,⟨⟨Z152,Z3462,(R Z7715 u108 108),Z152⟩,⟨Z985,Z4567,Z985,Z985⟩,⟨(R u29 Z1509 29),Z5438,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6620,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z302,Z3689,Z302,Z302⟩,⟨(R u88 Z1132 88),Z4804,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1787 u39 39),Z5603,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2552 113),(R Z6863 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3983,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1317,Z4964,Z1317,Z1317⟩,⟨Z1950,(R (R Z5970 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u63 Z2802 63),(R (R Z7191 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3314 u120 120) u127 127),(R (R Z7476 u16 16) u80 80),Z35⟩,⟨(R Z772 u80 80),Z4352,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u60 Z1431 60),(R (R Z5273 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2232,Z6386,Z2232,Z2232⟩⟩,⟨⟨Z180,Z3506,(R Z7748 u108 108),Z180⟩,⟨(R Z1015 u24 24),Z4676,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u29 Z1567 29),Z5467,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6704,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z340,Z3759,Z340,Z340⟩,⟨(R Z1170 u24 24),Z4838,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1823,Z5654,Z1823,Z1823⟩,⟨(R u49 Z2591 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z535,Z4056,Z535,Z535⟩,⟨Z1348,(R (R Z4987 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u103 Z2008 103),Z6018,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u60 Z2959 60),(R (R Z7305 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,Z7513,(R u65 Z67 65)⟩,⟨Z904,Z4436,Z904,Z904⟩,⟨(R Z1462 u124 124),(R (R Z5336 u56 56) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2261 60),(R Z6446 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,(R Z7820 u108 108),(R u1 Z200 1)⟩,⟨Z1031,Z4735,Z1031,Z1031⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5516,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6788 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3810,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1230 88),(R (R Z4872 u56 56) u120 120),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1845,Z5708,Z1845,Z1845⟩,⟨Z2670,Z7003,Z2670,Z2670⟩⟩,⟨⟨Z556,Z4104,Z556,Z556⟩,⟨Z1369,Z5019,Z1369,Z1369⟩,⟨Z2043,Z6126,Z2043,Z2043⟩,⟨(R u63 Z3011 63),(R (R Z7407 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3413,Z7554,(R u1 Z104 1)⟩,⟨Z941,Z4506,Z941,Z941⟩,⟨(R u93 Z1491 93),(R (R Z5386 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6540,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u14 Z265 14),Z3632,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1091,Z4774,Z1091,Z1091⟩,⟨Z1712,Z5549,Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6834,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1260 29),Z4938,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1894 u39 39),Z5774,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2743,(R (R Z7078 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z580,Z4220,Z580,Z580⟩,⟨Z1395,Z5210,Z1395,Z1395⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨(R u60 Z3066 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3207,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u65 Z22 65)⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4314,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1419,Z5252,Z1419,Z1419⟩,⟨Z2194,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2194,Z2194⟩⟩,⟨⟨Z162,Z3467,Z7721,Z162⟩,⟨Z991,(R (R Z4576 u56 56) u120 120),Z991,Z991⟩,⟨(R u93 Z1530 93),Z5445,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,(R Z6638 u108 108),Z2382,Z2382⟩⟩,⟨⟨Z317,Z3718,Z317,Z317⟩,⟨(R u88 Z1136 88),Z4814,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u103 Z1796 103),Z5611,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),Z6869,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z512,Z4000,Z512,Z512⟩,⟨Z1327,Z4969,Z1327,Z1327⟩,⟨Z1962,Z5980,Z1962,Z1962⟩,⟨(R u103 Z2832 103),(R (R Z7197 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R (R Z7481 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z830,Z4362,Z830,Z830⟩,⟨Z1440,(R (R Z5281 u56 56) u120 120),Z1440,Z1440⟩,⟨(R Z2238 u108 108),(R Z6398 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z184,Z3524,(R Z7768 u64 64),Z184⟩,⟨Z1019,(R (R Z4680 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u93 Z1581 93),Z5475,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2457 u16 16),(R (R Z6733 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z344 103),Z3763,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1178 88),Z4847,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1827,Z5661,Z1827,Z1827⟩,⟨(R u113 Z2605 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z541,Z4065,Z541,Z541⟩,⟨Z1352,Z4996,Z1352,Z1352⟩,⟨(R u103 Z2015 103),(R Z6028 u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u106 Z2978 106),Z7314,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,Z7518,(R u65 Z71 65)⟩,⟨Z908,Z4452,Z908,Z908⟩,⟨(R u29 Z1468 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z6504,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3593,(R Z7836 u64 64),(R u65 Z227 65)⟩,⟨Z1042,Z4739,Z1042,Z1042⟩,⟨Z1645,Z5527,Z1645,Z1645⟩,⟨(R u113 Z2506 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3820,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1238 88),(R (R Z4894 u56 56) u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1851,Z5719,Z1851,Z1851⟩,⟨(R Z2678 u124 124),(R (R Z7053 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z560,Z4116,Z560,Z560⟩,⟨Z1376,Z5042,Z1376,Z1376⟩,⟨(R (R Z2053 u39 39) u56 56),Z6190,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3045,(R (R Z7412 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3425,(R Z7566 u64 64),(R u65 Z118 65)⟩,⟨Z954,Z4518,Z954,Z954⟩,⟨(R u93 Z1495 93),Z5410,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6548,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z277,Z3639,Z277,Z277⟩,⟨Z1112,Z4787,Z1112,Z1112⟩,⟨(R Z1736 u42 42),Z5572,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2523 49),Z6840,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z455,Z3877,Z455,Z455⟩,⟨Z1278,Z4946,Z1278,Z1278⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5781,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2757 u56 56),(R Z7088 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4238 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1402,Z5216,Z1402,Z1402⟩,⟨(R u109 Z2122 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7466 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4326,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u60 Z1423 60),Z5258,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2205,Z6360,Z2205,Z2205⟩⟩,⟨⟨Z166,Z3493,(R Z7732 u64 64),Z166⟩,⟨Z998,Z4599,Z998,Z998⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6658,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z328,Z3729,Z328,Z328⟩,⟨Z1146,Z4821,Z1146,Z1146⟩,⟨(R u103 Z1808 103),Z5619,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2576 49),(R Z6882 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z522,Z4032,Z522,Z522⟩,⟨Z1335,(R (R Z4975 u56 56) u120 120),Z1335,Z1335⟩,⟨Z1969,Z5996,Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3323,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4378,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1445,Z5305,Z1445,Z1445⟩,⟨Z2247,Z6416,Z2247,Z2247⟩⟩,⟨⟨Z188,Z3536,(R Z7777 u108 108),Z188⟩,⟨Z1023,(R (R Z4693 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u93 Z1593 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6779 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z353,Z3769,Z353,Z353⟩,⟨(R u88 Z1182 88),Z4854,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1831,Z5674,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z545,Z4075,Z545,Z545⟩,⟨Z1356,Z5003,Z1356,Z1356⟩,⟨(R u103 Z2024 103),Z6058,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2990,(R (R Z7398 u16 16) u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3382,(R Z7530 u64 64),(R u1 Z90 1)⟩,⟨Z926,Z4464,Z926,Z926⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5363,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2313 109),Z6512,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z247,Z3613,Z247,Z247⟩,⟨(R u29 Z1056 29),Z4745,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5533,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6800,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z392,Z3830,Z392,Z392⟩,⟨(R u88 Z1248 88),Z4924,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1860,(R (R Z5739 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u49 Z2688 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z564,Z4202,Z564,Z564⟩,⟨Z1384,Z5049,Z1384,Z1384⟩,⟨(R u103 Z2060 103),Z6212,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z3049 u124 124),(R (R Z7417 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,(R Z7587 u64 64),(R u65 Z128 65)⟩,⟨Z960,Z4535,Z960,Z960⟩,⟨(R u29 Z1501 29),Z5420,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6580,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z292,Z3645,Z292,Z292⟩,⟨(R Z1117 u24 24),Z4794,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u106 Z1752 106),(R (R Z5582 u56 56) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2528 49),Z6848,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 Z470 14),Z3881,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u93 Z1292 93),Z4953,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1935,(R (R Z5807 u56 56) u120 120),Z1935,Z1935⟩,⟨Z2778,Z7126,Z2778,Z2778⟩⟩,⟨⟨Z594,Z4254,Z594,Z594⟩,⟨Z1407,Z5222,Z1407,Z1407⟩,⟨(R u106 Z2180 106),(R (R Z6312 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7447 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3183 u61 61),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z4274,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1412,(R (R Z5231 u56 56) u120 120),Z1412,Z1412⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6326 u16 16) u80 80),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩⟩,⟨⟨Z146,Z3456,(R Z7626 u64 64),Z146⟩,⟨Z980,(R (R Z4540 u56 56) u120 120),Z980,Z980⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5432,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6604 u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3668,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 Z1124 88),Z4801,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1761,Z5598,Z1761,Z1761⟩,⟨(R u113 Z2549 113),(R Z6856 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3886,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1310,Z4960,Z1310,Z1310⟩,⟨Z1946,(R (R Z5858 u56 56) u120 120),Z1946,Z1946⟩,⟨(R Z2784 u120 120),Z7161,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u65 Z31 65)⟩,⟨Z767,Z4349,Z767,Z767⟩,⟨(R u60 Z1428 60),Z5266,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2229,Z6378,Z2229,Z2229⟩⟩,⟨⟨Z176,Z3501,(R Z7741 u108 108),Z176⟩,⟨Z1009,(R (R Z4608 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u29 Z1564 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),(R Z6688 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z334,Z3741,Z334,Z334⟩,⟨Z1166,Z4828,Z1166,Z1166⟩,⟨Z1820,(R (R Z5643 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u49 Z2588 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z531,Z4041,Z531,Z531⟩,⟨Z1344,Z4982,Z1344,Z1344⟩,⟨Z1976,Z6008,Z1976,Z1976⟩,⟨(R u60 Z2947 60),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3333,(R Z7494 u108 108),(R u65 Z64 65)⟩,⟨Z883,(R (R Z4408 u56 56) u120 120),Z883,Z883⟩,⟨Z1456,Z5325,Z1456,Z1456⟩,⟨(R u60 Z2252 60),Z6434,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z193,Z3566,(R (R Z7802 u64 64) u108 108),Z193⟩,⟨(R u88 Z1028 88),(R (R Z4715 u56 56) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5509,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6785 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3794,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1200,Z4863,Z1200,Z1200⟩,⟨Z1836,(R (R Z5698 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u60 Z2642 60),(R Z6994 u108 108),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z551,Z4088,Z551,Z551⟩,⟨Z1362,Z5012,Z1362,Z1362⟩,⟨(R u103 Z2029 103),(R (R Z6112 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3395,(R Z7546 u108 108),(R u1 Z101 1)⟩,⟨Z933,Z4496,Z933,Z933⟩,⟨(R u93 Z1488 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z6528,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3618,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1077 93),Z4771,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6813,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u88 Z1253 88) u120 120),Z4932,(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨(R Z1869 u108 108),Z5755,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z573,Z4216,Z573,Z573⟩,⟨Z1391,(R (R Z5204 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2069,Z6238,Z2069,Z2069⟩,⟨(R u60 Z3060 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3202,(R (R Z7457 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4298 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1416,Z5242,Z1416,Z1416⟩,⟨Z2189,(R (R Z6342 u16 16) u80 80),Z2189,Z2189⟩⟩,⟨⟨Z158,Z3463,(R Z7716 u108 108),Z158⟩,⟨Z986,Z4568,Z986,Z986⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5439 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6624,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z305,Z3690,Z305,Z305⟩,⟨(R u88 Z1133 88),(R (R Z4809 u56 56) u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1788 u39 39),(R (R Z5604 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),(R Z6864 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3984,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1321,Z4966,Z1321,Z1321⟩,⟨Z1951,(R (R Z5972 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u63 Z2805 63),(R (R Z7194 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7477 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),(R (R Z4354 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u60 Z1432 60),Z5275,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2235,Z6388,Z2235,Z2235⟩⟩,⟨⟨Z181,Z3508,(R (R Z7753 u64 64) u108 108),Z181⟩,⟨(R u88 Z1016 88),(R (R Z4677 u56 56) u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5468,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2435,(R Z6712 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u103 Z341 103),Z3760,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1172 u24 24),Z4840,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1824,Z5657,Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z536,Z4061,Z536,Z536⟩,⟨Z1349,Z4989,Z1349,Z1349⟩,⟨(R u103 Z2009 103),Z6020,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u60 Z2961 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R Z7515 u108 108),(R u65 Z68 65)⟩,⟨Z905,Z4446,Z905,Z905⟩,⟨(R Z1463 u124 124),Z5338,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 Z2262 60),(R Z6448 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3585,(R Z7821 u108 108),(R u1 Z207 1)⟩,⟨(R u88 Z1032 88),Z4736,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u88 Z1637 88),(R (R Z5517 u56 56) u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2490 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z380,Z3813,Z380,Z380⟩,⟨(R u88 Z1232 88),Z4874,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1847,Z5711,Z1847,Z1847⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7009 u108 108),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z557,(R (R Z4105 u56 56) u120 120),Z557,Z557⟩,⟨Z1370,Z5023,Z1370,Z1370⟩,⟨Z2045,Z6136,Z2045,Z2045⟩,⟨(R u63 Z3016 63),(R (R Z7408 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,Z7555,(R u65 Z115 65)⟩,⟨Z944,Z4508,Z944,Z944⟩,⟨(R u93 Z1492 93),Z5403,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z6542 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3633,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1095,Z4775,Z1095,Z1095⟩,⟨(R Z1733 u42 42),Z5553,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2519 113),Z6836,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1261 29),Z4939,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5775 u56 56) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2752,(R (R Z7080 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z581,Z4231,Z581,Z581⟩,⟨Z1396,Z5211,Z1396,Z1396⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3067 60),(R (R Z7439 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3208,(R (R Z7462 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4318,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u60 Z1420 60),Z5253,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2197,Z6350,Z2197,Z2197⟩⟩,⟨⟨Z163,Z3488,(R Z7722 u64 64),Z163⟩,⟨Z992,Z4583,Z992,Z992⟩,⟨(R u93 Z1531 93),Z5448,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R Z6644 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3719,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1137 88),Z4815,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z1797 103),Z5612,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2557 113),(R Z6873 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z515,Z4005,Z515,Z515⟩,⟨Z1328,Z4970,Z1328,Z1328⟩,⟨Z1963,Z5986,Z1963,Z1963⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7200 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4364,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1441,(R (R Z5299 u56 56) u120 120),Z1441,Z1441⟩,⟨(R Z2239 u108 108),(R Z6400 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z185,Z3527,(R Z7769 u108 108),Z185⟩,⟨(R u88 Z1020 88),Z4686,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u93 Z1582 93),Z5476,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6747 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z3764,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1179 88),Z4849,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1828,Z5666,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z542,Z4067,Z542,Z542⟩,⟨Z1353,Z4997,Z1353,Z1353⟩,⟨(R u103 Z2016 103),Z6036,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2979,(R Z7381 u108 108),Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z87,Z3373,Z7519,Z87⟩,⟨Z920,(R (R Z4453 u56 56) u120 120),Z920,Z920⟩,⟨(R u29 Z1470 29),Z5358,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R Z6506 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3594,(R Z7839 u64 64),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),Z4740,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u88 Z1647 88),(R (R Z5528 u56 56) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2507 113),Z6793,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z386,Z3821,Z386,Z386⟩,⟨(R u88 Z1239 88),(R (R Z4899 u56 56) u120 120),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1854,Z5720,Z1854,Z1854⟩,⟨(R (R Z2679 u120 120) u124 124),Z7057,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z561,Z4190,Z561,Z561⟩,⟨Z1380,(R (R Z5043 u56 56) u120 120),Z1380,Z1380⟩,⟨(R (R Z2055 u39 39) u56 56),Z6192,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7414 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3427,Z7582,(R u65 Z125 65)⟩,⟨Z957,Z4519,Z957,Z957⟩,⟨(R u93 Z1497 93),(R (R Z5413 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6572,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z285,Z3641,Z285,Z285⟩,⟨Z1113,Z4788,Z1113,Z1113⟩,⟨(R Z1737 u42 42),(R (R Z5573 u56 56) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2525 49),(R Z6841 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨(R u93 Z1281 93),Z4947,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5784 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,Z7089,Z2768,Z2768⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4240 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1403,Z5217,Z1403,Z1403⟩,⟨(R u106 Z2170 106),(R (R Z6306 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7444 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z724,Z4332,Z724,Z724⟩,⟨Z1424,Z5259,Z1424,Z1424⟩,⟨Z2209,Z6364,Z2209,Z2209⟩⟩,⟨⟨Z167,Z3495,Z7733,Z167⟩,⟨Z999,Z4600,Z999,Z999⟩,⟨(R u29 Z1554 29),Z5454,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6664,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z329,Z3733,Z329,Z329⟩,⟨Z1148,(R (R Z4822 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u103 Z1809 103),Z5620,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),(R Z6883 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z524,(R (R Z4033 u56 56) u120 120),Z524,Z524⟩,⟨Z1336,Z4977,Z1336,Z1336⟩,⟨Z1971,Z6000,Z1971,Z1971⟩,⟨(R u113 Z2933 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R (R Z7486 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4386,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1447,(R (R Z5308 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u60 Z2248 60),(R Z6424 u108 108),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z189,Z3540,(R Z7780 u108 108),Z189⟩,⟨Z1024,(R (R Z4694 u56 56) u120 120),Z1024,Z1024⟩,⟨(R Z1604 u127 127),Z5497,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2469,(R (R Z6780 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z354,Z3771,Z354,Z354⟩,⟨(R u88 Z1183 88),(R (R Z4855 u56 56) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1832,Z5675,Z1832,Z1832⟩,⟨(R u113 Z2616 113),Z6948,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z546,Z4080,Z546,Z546⟩,⟨Z1357,Z5006,Z1357,Z1357⟩,⟨(R u103 Z2025 103),Z6068,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u106 Z2991 106),(R (R Z7400 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3384,(R Z7532 u108 108),(R u1 Z91 1)⟩,⟨Z927,Z4474,Z927,Z927⟩,⟨(R u93 Z1484 93),Z5364,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6516,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u14 Z249 14),Z3614,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1057 29),Z4746,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6803,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3847,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R (R u88 Z1249 88) u120 120),Z4926,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1863,Z5741,Z1863,Z1863⟩,⟨(R u49 Z2693 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z565,Z4203,Z565,Z565⟩,⟨Z1385,(R (R Z5052 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u103 Z2061 103),Z6216,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7419 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3451,(R Z7596 u64 64),(R u65 Z129 65)⟩,⟨Z962,Z4536,Z962,Z962⟩,⟨(R u29 Z1502 29),Z5422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6584,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3647,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1118 u24 24),(R (R Z4795 u56 56) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u106 Z1753 106),Z5587,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2529 49),(R Z6849 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u14 Z471 14),Z3882,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u93 Z1293 93),Z4954,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1936,Z5809,Z1936,Z1936⟩,⟨Z2780,(R Z7127 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z599,Z4258,Z599,Z599⟩,⟨Z1408,Z5224,Z1408,Z1408⟩,⟨(R u106 Z2181 106),(R (R Z6316 u16 16) u80 80),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7448 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34627 ok34627)
