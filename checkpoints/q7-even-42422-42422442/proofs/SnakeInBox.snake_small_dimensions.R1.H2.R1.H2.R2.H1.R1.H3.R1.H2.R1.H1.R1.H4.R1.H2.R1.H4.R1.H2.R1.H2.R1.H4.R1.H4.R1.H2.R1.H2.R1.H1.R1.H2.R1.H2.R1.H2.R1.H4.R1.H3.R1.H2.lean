import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s30637 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506479) (lf 1153055660595642472) (lf 155653)) (node (lf 1351717) (lf 774702707113295896) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 1008918473160114252) (lf 4362543153) (lf 4362543153)) (node (lf 8389369933) (lf 8560027923010472411158) (lf 8389369933) (lf 8389369933))) (node (node (lf 9740205143286557491204) (lf 3440993) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 783713202218582046) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745221) (lf 7231862342004387381256) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 8781587017975575740452) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389090457404407816) (lf 878300893987373086) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 105564995961004) (lf 819749698503360556) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028331806791) (lf 9003074032256896827400) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449944145) (lf 9002902917461288992816) (lf 7449944145) (lf 7449944145))) (node (node (lf 48929945346057) (lf 105558351306816) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655833) (lf 918833285667848244) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 7969786151448175050766) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050138345532) (lf 8781587035567761784900) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 810731504132325400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 680003) (lf 936826796073680910) (lf 680003) (lf 680003)) (node (lf 1826975) (lf 7969885235038023893014) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3424627) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 7896026205547059920926) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125705) (lf 7674638242969750470664) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 7674638259462424887334) (lf 16577798375) (lf 16577798375))) (node (node (lf 12147925139) (lf 86869740642334) (lf 12147925139) (lf 12147925139)) (node (lf 64324987297813) (lf 94566322176044) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412361) (lf 7231916387398939181068) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 1153049059767681072) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462601) (lf 109962102538312) (lf 101715094462601) (lf 101715094462601)) (node (lf 499755) (lf 864791189650931766) (lf 499755) (lf 499755)) (node (lf 9076770979996205891734) (lf 7674737325460087685134) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 9003083072441500418116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 8265042148516679974936) (lf 12416508041) (lf 12416508041)) (node (lf 1026932878448541828) (lf 7674476113383164837896) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827427) (lf 6789194542823244169252) (lf 827427) (lf 827427))) (node (node (lf 5301854223) (lf 3473789) (lf 5301854223) (lf 5301854223)) (node (lf 91276186993368266130636814) (lf 7896125284738862252062) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560262142083443769480) (lf 1153022668803866632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 1153030367398641702) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546408279848181766) (lf 1008913530458210348) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424645268) (lf 864786791201767470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 9002983962463372509196) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706416615604) (lf 8560181064089500958776) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12617678988) (lf 117653516222531) (lf 12617678988) (lf 12617678988)) (node (lf 104466222563498) (lf 100063880314934) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510288969) (lf 9076861011850404134926) (lf 6510288969) (lf 6510288969)) (node (lf 3244303) (lf 9003056051943247773766) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279761125512) (lf 1008889887736987672) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8486466154191170060422) (lf 6124985639985762959368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 9076626836764408348708) (lf 1990819) (lf 1990819))) (node (node (lf 122889) (lf 900809545872900120) (lf 122889) (lf 122889)) (node (lf 8781505959783715618958) (lf 7895990184446622285868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 1153030365385375752) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 9002839867066505691184) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145159) (lf 98966985932852) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 963865986091106350) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995510293) (lf 7674584203072756809742) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913337) (lf 1153049060304551992) (lf 7986913337) (lf 7986913337))) (node (node (lf 6509813785) (lf 7084261376612771282968) (lf 6509813785) (lf 6509813785)) (node (lf 4362592303) (lf 963875879145553984) (lf 4362592303) (lf 4362592303)) (node (lf 778315) (lf 8560172037099036901396) (lf 778315) (lf 778315)) (node (lf 3309861) (lf 9076861048134287851600) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1153056760375722092) (lf 1204357)) (node (lf 10773348923200854310916) (lf 783709903281045528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197728441) (lf 8265105227498765598796) (lf 141300197728441) (lf 141300197728441)) (node (lf 1826911) (lf 8707655918795945803798) (lf 1826911) (lf 1826911))) (node (node (lf 10268778629) (lf 3539297) (lf 10268778629) (lf 10268778629)) (node (lf 26941055082509) (lf 7084360459103108497438) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852041) (lf 8781388844198808289288) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547813) (lf 8560262117887677497380) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 900806791725080606) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 7896071249239915102252) (lf 12148170899) (lf 12148170899)) (node (lf 61029271330887) (lf 1153052355618258952) (lf 61029271330887) (lf 61029271330887)) (node (lf 7315726385) (lf 8560226095687728234544) (lf 7315726385) (lf 7315726385))) (node (node (lf 5972893717) (lf 1008911876090257472) (lf 5972893717) (lf 5972893717)) (node (lf 11511056563710617616408) (lf 98961684283444) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 122610110881943) (lf 7231952417295469838350) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249001663) (lf 8560262135479863541828) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 8264961083723387158552) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 1062946277337956400) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 8560262110191096102934) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5167751181) (lf 3408249) (lf 5167751181) (lf 5167751181)) (node (lf 6936768500368374268044) (lf 7527136360068471586846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 8781442887394336833544) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 1153018272770555942) (lf 16040911047) (lf 16040911047))) (node (node (lf 12147925125) (lf 819749701120606252) (lf 12147925125) (lf 12147925125)) (node (lf 93091568025198314593222676) (lf 6715425586424339398702) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223439) (lf 8707655913298387664908) (lf 6510223439) (lf 6510223439)) (node (lf 8389566579) (lf 9003083061446384140336) (lf 8389566579) (lf 8389566579))) (node (node (lf 119307280490633) (lf 112163272900684) (lf 119307280490633) (lf 119307280490633)) (node (lf 516139) (lf 900819986267308086) (lf 516139) (lf 516139)) (node (lf 53332287348821) (lf 8560226076996030562318) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 7896125281440327368728) (lf 11879620745) (lf 11879620745)) (node (lf 47833655336967) (lf 6051171642093026263048) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925349) (lf 7969786163542802956324) (lf 1925349) (lf 1925349))) (node (node (lf 96217938911371) (lf 734173610880778264) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 963857187447881758) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 8560172030501967134728) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 9002947947960004640806) (lf 16040943787) (lf 16040943787))) (node (node (lf 87421443301511) (lf 819750800632234030) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508519) (lf 864786794288775214) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 1153051256375050252) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986896951) (lf 7969930289725995352120) (lf 7986896951) (lf 7986896951))) (node (node (lf 120958896734348) (lf 10939760724) (lf 120958896734348) (lf 120958896734348)) (node (lf 8389140541) (lf 7527172407557188288576) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509769) (lf 1153056754067488782) (lf 123709622509769) (lf 123709622509769)) (node (lf 3277077) (lf 1153055658313941062) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3473751) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 7084324430306089467934) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 7969660047360073564168) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 8560172045895129923620) (lf 7852597349) (lf 7852597349))) (node (node (lf 663567) (lf 83568521404440) (lf 663567) (lf 663567)) (node (lf 3288719405) (lf 7379508371979579588652) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 8781587002582412951560) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307833036972) (lf 7969876242132420296752) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7896026202252887867526) (lf 1008913530995081268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 819754093462863924) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632852) (lf 9002749776382260445198) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597337) (lf 1153055657374416952) (lf 7852597337) (lf 7852597337))) (node (node (lf 532505) (lf 711652309645639704) (lf 532505) (lf 532505)) (node (lf 4228243487) (lf 1008911876090396736) (lf 4228243487) (lf 4228243487)) (node (lf 1810643) (lf 8707800032884510294036) (lf 1810643) (lf 1810643)) (node (lf 3227943) (lf 1153055658985029712) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 6715425574329711493144) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933595545776) (lf 8322187342) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6376054863) (lf 7674674279463350894614) (lf 6376054863) (lf 6376054863))) (node (node (lf 900803497552822404) (lf 3342691) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90673421184014633310388236) (lf 810734799982854174) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 99135164195684672269221896) (lf 7231871349203642138632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 1153040262869221412) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161436819) (lf 86867056287774) (lf 14161436819) (lf 14161436819)) (node (lf 16308920467) (lf 900814491796176940) (lf 16308920467) (lf 16308920467)) (node (lf 100949364581849158054887438) (lf 6493893502061884063756) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1657385142991847472) (lf 9076734929752535203888) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 3825410057) (lf 918844280247222339) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719513) (lf 1008905279020630068) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164807) (lf 8560117990604973473806) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999085758) (lf 9076770969544670511172) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 864774696573861912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 972891874627551259) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 6789149506826970382372) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11610988677) (lf 3506553) (lf 11610988677) (lf 11610988677)) (node (lf 8707709974640019669132) (lf 8265006123018195828766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668971721) (lf 7231952413996934955016) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 8707691956389057855526) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836387863) (lf 900814488306475052) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447573) (lf 8264952088618760306734) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 8707691942095406694412) (lf 5436448841) (lf 5436448841)) (node (lf 8389566549) (lf 7674728341350577111096) (lf 8389566549) (lf 8389566549))) (node (node (lf 972861642219094152) (lf 1008918473160097859) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1007659) (lf 7896125297933001785398) (lf 1007659) (lf 1007659)) (node (lf 6510288983) (lf 1153035863346249742) (lf 6510288983) (lf 6510288983)) (node (lf 3178761) (lf 9076734941847163109446) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3539277) (lf 2617319431) (lf 2617319431)) (node (lf 15637717129) (lf 963853888912998424) (lf 15637717129) (lf 15637717129)) (node (lf 98530627489893313900199942) (lf 7231763262812585050120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925351) (lf 9002803831672416895012) (lf 1925351) (lf 1925351))) (node (node (lf 95667109314694) (lf 774702703288090648) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403519221903) (lf 1008893184392724510) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710789) (lf 9076680864566774104072) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742765) (lf 9076861025044543668262) (lf 7315742765) (lf 7315742765))) (node (node (lf 118207768879239) (lf 95665833664558) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 8265060175009817395246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151123) (lf 6051207674188580175886) (lf 5839151123) (lf 5839151123)) (node (lf 16577880279) (lf 9076734934150581715000) (lf 16577880279) (lf 16577880279))) (node (node (lf 105014031999119) (lf 117656066375747) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 8265042170506912530496) (lf 12953559221) (lf 12953559221)) (node (lf 123159866687688) (lf 7969786154746709934100) (lf 123159866687688) (lf 123159866687688)) (node (lf 3359007) (lf 9002983999846767853648) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 7895981169550786134046) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 6789077433839769534472) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 7969885242734605287460) (lf 7315693605) (lf 7315693605))) (node (node (lf 5435924489) (lf 89620399226904) (lf 5435924489) (lf 5435924489)) (node (lf 4362477613) (lf 8264952087519248678956) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323533) (lf 8560262102494514708488) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 9002893910262034235440) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 900819991971561526) (lf 1677910037) (lf 1677910037)) (node (lf 9076626847213796245654) (lf 7527136372163099492404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 7674593210272011567118) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825560) (lf 8560181070686570725444) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1297089473536049176) (lf 6641602569237720039448) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1581247) (lf 1008911877969543232) (lf 1581247) (lf 1581247)) (node (lf 1728715) (lf 9003074038853966594068) (lf 1728715) (lf 1728715)) (node (lf 3375405) (lf 1153049062452035672) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 810731501045317656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901296) (lf 1008923970718318676) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1843423) (lf 9076626829067826954262) (lf 1843423) (lf 1843423))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 7084369466302363254814) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311039013063) (lf 1153012773199069192) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798663) (lf 9076861023945032040484) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801155093) (lf 1008895937332641822) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 918828890305691692) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 6493992581253686394892) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 8781623053369664536624) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 84628054252196339615170568) (lf 109956800512067) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416622745) (lf 1008905280899776564) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 7674728318260832927758) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 1153049061109858372) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 15637733541) (lf 864774699660869656) (lf 15637733541) (lf 15637733541)) (node (lf 1026932878649893058) (lf 1108015258960576620) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1013431976714764496) (lf 8560036937906308562980) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 900806792530427934) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769540) (lf 8707691939896383438856) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 860233) (lf 1153029267886997542) (lf 860233) (lf 860233))) (node (node (lf 47832447049751) (lf 918841537910636588) (lf 47832447049751) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 7896026214343152943150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 8707754992490189996044) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 9002893914660080746552) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 253979) (lf 112163273277516) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 963870381587415094) (lf 1548459) (lf 1548459)) (node (lf 53332287332425) (lf 9003056021156922195982) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 8781623065464292442182) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 4764852231) (lf 4764852231)) (node (lf 15637880969) (lf 1008889885857841176) (lf 15637880969) (lf 15637880969)) (node (lf 118210990497927) (lf 8707502788712033533960) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 7674674287159932289060) (lf 1990891) (lf 1990891))) (node (node (lf 1006739465) (lf 819738699561877528) (lf 1006739465) (lf 1006739465)) (node (lf 7010555477762724118670) (lf 1008893186271871006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344237589254090412032012) (lf 8560181037701221892104) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 7305739412282139934768) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782145171) (lf 900818892459933748) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 963865983540953134) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972369477) (lf 6493992582353198022670) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 9002983986652628320312) (lf 16577650871) (lf 16577650871))) (node (node (lf 122058542669974) (lf 6346391613663047041048) (lf 122058542669974) (lf 122058542669974)) (node (lf 1548469) (lf 7896125303430559924288) (lf 1548469) (lf 1548469)) (node (lf 778333) (lf 8707691946493453205524) (lf 778333) (lf 778333)) (node (lf 3178785) (lf 9003056057440805912656) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1677795335) (lf 3490139) (lf 1677795335) (lf 1677795335)) (node (lf 15772016811) (lf 7084333437505344225310) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 8781325793804024987656) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 9076689887159191650340) (lf 15906709733) (lf 15906709733))) (node (node (lf 401417) (lf 878296495940796446) (lf 401417) (lf 401417)) (node (lf 11879702701) (lf 7527091331768779194412) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 9076770936559321677832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 7969885249331675054128) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910025) (lf 900825483422752832) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558581) (lf 8265006135112823734324) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 6789194530728616263694) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 1153030369411907652) (lf 1024123) (lf 1024123))) (node (node (lf 1351843) (lf 7527046284777389129752) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 1008916274136907848) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 6125057705276382412822) (lf 6510321741) (lf 6510321741)) (node (lf 3506477) (lf 9076897081329353392216) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 9076870070726705397868) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 7084333434206809341976) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806208975238779568176) (lf 963882476215369804) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305037) (lf 7674638250666331865110) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268778631) (lf 3473761) (lf 10268778631) (lf 10268778631)) (node (lf 24741897609229) (lf 7895990176750040891422) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 7305649318299359805448) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 9002947946860493013028) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 864780749256523806) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 7379562415175108132908) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 9076861008551869251592) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449944113) (lf 9076689893756261417008) (lf 7449944113) (lf 7449944113))) (node (node (lf 48932092846103) (lf 105558753960000) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543157) (lf 7896125296833490157620) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415315) (lf 8560081961807954444302) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852565098911132447113276) (lf 9002947964452679057476) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 7084369463003828371480) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1614019) (lf 936830091722448916) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 8707800033984021921814) (lf 1843297) (lf 1843297))) (node (node (lf 909820592747806859) (lf 3252619) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130304007577765) (lf 8264961087021922041886) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 7969786148149640167432) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7969786164642314584102) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268876933) (lf 107212987924510) (lf 10268876933) (lf 10268876933)) (node (lf 93091568025198314593337380) (lf 8265105209906579554348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465225) (lf 7305703363693911605260) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 9003074054247129382960) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280507017) (lf 109959484866627) (lf 119307280507017) (lf 119307280507017)) (node (lf 499739) (lf 7896071254737473241142) (lf 499739) (lf 499739)) (node (lf 9076798002144061472918) (lf 7969885230639977381902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 1153052359644790852) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 13221601413) (lf 13221601413)) (node (lf 15637880999) (lf 900803496679899160) (lf 15637880999) (lf 15637880999)) (node (lf 1630279) (lf 8707493781512778776584) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 7231916400593078714404) (lf 843843) (lf 843843))) (node (node (lf 5301985295) (lf 3506557) (lf 5301985295) (lf 5301985295)) (node (lf 91277957880799342247591950) (lf 8265060166213724373022) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5302231115) (lf 7305793433487435923464) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 7969930279830390702118) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301523) (lf 94568939749420) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 864786791604420654) (lf 1499191) (lf 1499191)) (node (lf 14027423944) (lf 9003056020057410568204) (lf 14027423944) (lf 14027423944)) (node (lf 16443539636) (lf 8707755016679445807160) (lf 16443539636) (lf 16443539636))) (node (node (lf 14765162636) (lf 123151745450051) (lf 14765162636) (lf 14765162636)) (node (lf 1548349) (lf 8265105215404137693238) (lf 1548349) (lf 1548349)) (node (lf 6510288921) (lf 1153051256509267982) (lf 6510288921) (lf 6510288921)) (node (lf 3408145) (lf 1153049061244076102) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 1044936280432230536) (lf 6420241643651337650206) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1035945575395639430) (lf 6789068426640514777096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1153022670682914852) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3288457225) (lf 900827138058944536) (lf 3288457225) (lf 3288457225)) (node (lf 8781505959233624260750) (lf 8264925065921484406828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 7969930263337716285448) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307833233612) (lf 1153022671488221232) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 6715326495144419672198) (lf 98961684193332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 1008901982364893230) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 7969732108252646506510) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815065) (lf 9003074058645175894072) (lf 7986815065) (lf 7986815065))) (node (node (lf 532511) (lf 7379409281792660979736) (lf 532511) (lf 532511)) (node (lf 4362592287) (lf 1008911876090347584) (lf 4362592287) (lf 4362592287)) (node (lf 680011) (lf 7674737328758622568468) (lf 680011) (lf 680011)) (node (lf 3326245) (lf 1153051260938453072) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1153055660998295662) (lf 1335429)) (node (lf 10773348927598900822020) (lf 783709903683698712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728433) (lf 963882478765523020) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510338135) (lf 9002803823975835500566) (lf 6510338135) (lf 6510338135))) (node (node (lf 110511187370117) (lf 3162467) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 7379508364282998194206) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 9002749773083725561864) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 8707836070477622345764) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161191059) (lf 918823944785068062) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 8265006130714777223212) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 9076897037348888281096) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315529777) (lf 8707800048277673082928) (lf 7315529777) (lf 7315529777))) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719541) (lf 963869282075787316) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 7305739393590442262542) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248936159) (lf 8707836088069808390212) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 819738703387082776) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 140749836845083) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 9002983967960930648086) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11610988683) (lf 3424633) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488486564) (lf 864777995108745246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906181) (lf 9002803816279254106120) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 7305739406784581795878) (lf 16040911015) (lf 16040911015))) (node (node (lf 810731505810817156) (lf 864785697394393132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 7084360467899201519662) (lf 101716973740181) (lf 101716973740181)) (node (lf 663631) (lf 9002803818478277361676) (lf 663631) (lf 663631)) (node (lf 7852679253) (lf 9076897059339120836656) (lf 7852679253) (lf 7852679253))) (node (node (lf 119309428007061) (lf 112155823800387) (lf 119309428007061) (lf 119309428007061)) (node (lf 516123) (lf 8265042165009354391606) (lf 516123) (lf 516123)) (node (lf 48934106603593) (lf 8707800029585975410702) (lf 48934106603593) (lf 48934106603593)) (node (lf 3482023) (lf 8707800060372300988486) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3440973) (lf 1105927) (lf 1105927)) (node (lf 15637815461) (lf 8265060162915189489688) (lf 15637815461) (lf 15637815461)) (node (lf 56630687948871) (lf 6124958618387998687240) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990885) (lf 8560081973902582349860) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911367) (lf 711652308504789016) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524477583) (lf 1008893184392675358) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772246155) (lf 8707745983091911983112) (lf 15772246155) (lf 15772246155)) (node (lf 1071986469458493610) (lf 9076734924254977064998) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985504407) (lf 864786796906020910) (lf 100615985504407) (lf 100615985504407)) (node (lf 30239992635415) (lf 8265042160611307880494) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 1153055654421626892) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 8707800052675719594040) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 8322187331) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 900825483825446976) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509721) (lf 6493992585651732906004) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162391) (lf 8560262142076933308496) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 3020251147) (lf 7379472335485979164702) (lf 3020251147) (lf 3020251147)) (node (lf 57729259987013) (lf 8707529810309797806088) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 8707745998485074772004) (lf 7047258181) (lf 7047258181))) (node (node (lf 5436219407) (lf 963853888912908312) (lf 5436219407) (lf 5436219407)) (node (lf 3288719405) (lf 7527082324569524437036) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323589) (lf 9002947931467330224136) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307430383788) (lf 8560172052492199690288) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7896026205551489900678) (lf 98966986260532) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 8264961099116549947444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726246480931749908) (lf 9076536752677232869390) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852597305) (lf 1153056756886061112) (lf 7852597305) (lf 7852597305))) (node (node (lf 794649) (lf 7895918115857467949080) (lf 794649) (lf 794649)) (node (lf 12953575607) (lf 105561438453824) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 8560262109091584475156) (lf 1810635) (lf 1810635)) (node (lf 3260711) (lf 8707908156658962727000) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 7084360455804573614104) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231151800) (lf 1008923970718318670) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6376054815) (lf 7969822184643240591382) (lf 6376054815) (lf 6376054815))) (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 7896017198347805163550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 7674593206973476683784) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 8781695104366632828964) (lf 7047274535) (lf 7047274535))) (node (node (lf 945853788350218387) (lf 107212987596830) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8929043885775664726162) (lf 918828887621337132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465358) (lf 7674485122781442850828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657384043480219696) (lf 1153035865627951152) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5972893705) (lf 918844288233209928) (lf 5972893705) (lf 5972893705)) (node (lf 12416639129) (lf 98964368687156) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 8707691943194918322190) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753998954686) (lf 1153040265016705092) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 864774696976515096) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115941660810297348) (lf 1099008059235991579) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474265) (lf 7305658340891777351716) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13758472325) (lf 3539321) (lf 13758472325) (lf 13758472325)) (node (lf 8707709976289488437388) (lf 864777998195752990) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013001) (lf 7305739390291907379208) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 7305793449980110340134) (lf 1908841) (lf 1908841))) (node (node (lf 47832447000599) (lf 900827139401121836) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 810743598760230958) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 7305793435686459179020) (lf 6510223437) (lf 6510223437)) (node (lf 8389566517) (lf 7969876246530466807864) (lf 8389566517) (lf 8389566517))) (node (node (lf 972878684850667668) (lf 1008918479804039244) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94905178124558540946620442) (lf 8265060179407863906358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401673) (lf 8560262105793049591822) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 1153035867104346182) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 4764803079) (lf 4764803079)) (node (lf 12416589961) (lf 1008889885857792024) (lf 12416589961) (lf 12416589961)) (node (lf 98531217785703672605851654) (lf 7674485120582419595272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 9076590807967389319204) (lf 1990887) (lf 1990887))) (node (node (lf 95668115988618) (lf 878296495538143256) (lf 95668115988618) (lf 95668115988618)) (node (lf 131403384971431) (lf 86869740781598) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 1153029265873731592) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564993069) (lf 9076897053841562697766) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118209782161559) (lf 819754099167117364) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 918829989817319470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 7674521152677973508110) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 1153035866164822072) (lf 16577880247) (lf 16577880247))) (node (node (lf 122606218043535) (lf 123156242071648) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559213) (lf 900825486912454720) (lf 12953559213) (lf 12953559213)) (node (lf 123159866687640) (lf 8707655917696434176020) (lf 123159866687640) (lf 123159866687640)) (node (lf 3440927) (lf 9076770976141740277840) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 8264916051025648255006) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 7231799291609604079624) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 8560181053094384680996) (lf 7852564549) (lf 7852564549))) (node (node (lf 401421) (lf 83571205759000) (lf 401421) (lf 401421)) (node (lf 4362477613) (lf 810742499248603180) (lf 4362477613) (lf 4362477613)) (node (lf 121509793800333) (lf 8707836055084459556872) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 9076680886557006659632) (lf 7449731119) (lf 7449731119))) (node (node (lf 13745439023113) (lf 1008913531129298998) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 864790089736650804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 7969741115451901263886) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862825528) (lf 8707755023276515573828) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 303139) (lf 6715389545532692463640) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 8265060189303468556360) (lf 12819292335) (lf 12819292335)) (node (lf 122060556353738) (lf 9076861015148939018260) (lf 122060556353738) (lf 122060556353738)) (node (lf 3391789) (lf 9003074076237361938520) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597579) (lf 3522875) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 810731501447970840) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 117656066375764) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 7674728322658879438870) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577771) (lf 7379517371482252951582) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 6789194527430081380360) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 1153055656032239652) (lf 7986798631) (lf 7986798631))) (node (node (lf 83418980840614172431630340) (lf 1008893184392585246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 1008900880974069804) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 7305649320498383061004) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 9002983982254581809200) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122774184073) (lf 109964249694280) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 7379562420672666271798) (lf 12953526425) (lf 12953526425)) (node (lf 9076798002144061571270) (lf 7969876223440722624526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248813248) (lf 9003074065242245660740) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 900803493592891416) (lf 12416589991) (lf 12416589991)) (node (lf 918844288368394372) (lf 5239505895649074839560) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214564942040) (lf 8781397866791225835556) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 8265042151815214858270) (lf 61026184060967) (lf 61026184060967)) (node (lf 7969930299079227113608) (lf 8781478916191355863048) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 7674737338654227218470) (lf 15638257865) (lf 15638257865))) (node (node (lf 84022336846697872777953286) (lf 94568939421740) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 8264961095818015064110) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 663625) (lf 8707800028486463782924) (lf 663625) (lf 663625)) (node (lf 16443654372) (lf 1153029269094957112) (lf 16443654372) (lf 16443654372))) (node (node (lf 221195) (lf 5637783619) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 1008906378532208694) (lf 1564851) (lf 1564851)) (node (lf 6510288981) (lf 9076842997451894620174) (lf 6510288981) (lf 6510288981)) (node (lf 3358987) (lf 9002983994349209714758) (lf 3358987) (lf 3358987)))) (node (node (node (lf 2617434119) (lf 3375445) (lf 2617434119) (lf 2617434119)) (node (lf 828759099600830600) (lf 83571205898264) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035945575462789314) (lf 9002650693891923230728) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 7969822192339821985828) (lf 1925315) (lf 1925315))) (node (node (lf 122893) (lf 864780748853870616) (lf 122893) (lf 122893)) (node (lf 8781505959783715651750) (lf 6641611587432091074604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827885064449117683724) (lf 8707754990291166740488) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 59930162339885) (lf 7674674293757002055728) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 100615985488007) (lf 900818886352986164) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 1008901980485746734) (lf 135802505339063) (lf 135802505339063)) (node (lf 46734814781461) (lf 6789140487533087719438) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 9076770962947600744504) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 122058542669966) (lf 6420178589958019465240) (lf 122058542669966) (lf 122058542669966)) (node (lf 1548461) (lf 8265060184905422045248) (lf 1548461) (lf 1548461)) (node (lf 761931) (lf 9002839851673342902292) (lf 761931) (lf 761931)) (node (lf 3178789) (lf 1153049061915164752) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 40133852209159) (lf 40133852209159)) (node (lf 15771984011) (lf 7379481342685233922078) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852101) (lf 9002686722688942260232) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443580645) (lf 7969930278730879074340) (lf 16443580645) (lf 16443580645))) (node (node (lf 663561) (lf 783715955963707422) (lf 663561) (lf 663561)) (node (lf 106114751783085) (lf 819749695819005996) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 1153040260990173192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 8560181059691454447664) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3825410071) (lf 900827140743299136) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813337) (lf 864790092823658548) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 7231916388498450808846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347548) (lf 7969930296323065118788) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368227) (lf 774702704428941336) (lf 1368227) (lf 1368227)) (node (lf 1564847) (lf 8265105225299742343240) (lf 1564847) (lf 1564847)) (node (lf 8389402717) (lf 6493992586751244533782) (lf 8389402717) (lf 8389402717)) (node (lf 3522861) (lf 9003074085033454960744) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 1106053) (lf 3375413) (lf 9076897092324469669996) (lf 1106053)) (node (lf 55528894341157) (lf 7379481339386699038744) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744825) (lf 1008918473160163404) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843421) (lf 7969786155846221561878) (lf 1843421) (lf 1843421))) (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 8264925058224903012382) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 7674584199774221926408) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 9076734923155465437220) (lf 15906676901) (lf 15906676901))) (node (node (lf 1543675923) (lf 864777994370547742) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 864785691690139692) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 1153051256106614792) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449747505) (lf 1153030368069730352) (lf 7449747505) (lf 7449747505))) (node (node (lf 1677893641) (lf 963875879145463872) (lf 1677893641) (lf 1677893641)) (node (lf 3825639449) (lf 8265060178308352278580) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 9002803819577788989454) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001711) (lf 9076734940747651481668) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 7379517368183718068248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 936830094608564244) (lf 1630403) (lf 1630403)) (node (lf 6510338137) (lf 9076734915458884042774) (lf 6510338137) (lf 6510338137))) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 819742001921966110) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013061) (lf 8560081958509419560968) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 8707655927592038826022) (lf 15638257831) (lf 15638257831))) (node (node (lf 12147957909) (lf 810742501865848876) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 963864886579478572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465225) (lf 7674638245168773726220) (lf 5436465225) (lf 5436465225)) (node (lf 16309182643) (lf 9076861030542101807152) (lf 16309182643) (lf 16309182643))) (node (node (lf 119309428007063) (lf 109964250021960) (lf 119309428007063) (lf 119309428007063)) (node (lf 1007677) (lf 8265006136212335362102) (lf 1007677) (lf 1007677)) (node (lf 9076798001593970114710) (lf 8560181040999756775438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 1153055658179723332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3539273) (lf 11074183301) (lf 11074183301)) (node (lf 15637733513) (lf 918817892102406168) (lf 15637733513) (lf 15637733513)) (node (lf 47834058006599) (lf 9002641686692668473352) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 7305703376888051138596) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43433863667727) (lf 3539325) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122169870) (lf 918821193724297246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302214667) (lf 7674728314962298044424) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 8707800042780114944038) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834835) (lf 94566322036780) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638441930791) (lf 7896071250339426730030) (lf 34638441930791) (lf 34638441930791)) (node (lf 15034097868) (lf 9003074034455920082956) (lf 15034097868) (lf 15034097868)) (node (lf 2023543) (lf 9002902921859335503928) (lf 2023543) (lf 2023543))) (node (node (lf 14765490324) (lf 123158389325908) (lf 14765490324) (lf 14765490324)) (node (lf 4362575925) (lf 963870384137617462) (lf 4362575925) (lf 4362575925)) (node (lf 5973286937) (lf 1153052356020912142) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 9003074066341757288518) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 11208302727) (lf 11208302727)) (node (lf 1044936280432214152) (lf 6641602572536254922782) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1646665) (lf 7305577260705321746440) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 7674728330355460833316) (lf 1876069) (lf 1876069))) (node (node (lf 5435940873) (lf 918817891968114712) (lf 5435940873) (lf 5435940873)) (node (lf 1450033) (lf 6715425585324827770924) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 8560226073697495678984) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307833233580) (lf 7305793455477668479024) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7895918115861830975622) (lf 963869282075697204) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 7084369478396991160372) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632900) (lf 8560027918612425900046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986815033) (lf 9076861034940148318264) (lf 7986815033) (lf 7986815033))) (node (node (lf 794655) (lf 7526983234382605828120) (lf 794655) (lf 794655)) (node (lf 4228309039) (lf 105561438404672) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608356753915930) (lf 7969885233938512265236) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162407) (lf 9076870055333542608976) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 8264925054926368129048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197695665) (lf 1008918475039309900) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338127) (lf 9076590800270807924758) (lf 6510338127) (lf 6510338127))) (node (node (lf 13490004101) (lf 3195235) (lf 13490004101) (lf 13490004101)) (node (lf 59926672416781) (lf 7527082316872943042590) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745161) (lf 1153011673687425032) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 8781623046772594769956) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 918821190502998046) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 864785694777147436) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465414) (lf 1153055654153191432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7047094321) (lf 8781587024572645507120) (lf 7047094321) (lf 7047094321))) (node (node (lf 48929945329673) (lf 105564056027200) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974297) (lf 1008905279020580916) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441649815) (lf 7674674275065304383502) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248936127) (lf 8781623064364780814404) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 12282290311) (lf 7379562404179991855128) (lf 12282290311) (lf 12282290311)) (node (lf 46734412161093) (lf 140749837393976) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490649) (lf 9076861016248450646038) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13758472331) (lf 3449251) (lf 13758472331) (lf 13758472331)) (node (lf 8707655931444491223180) (lf 864777995511398430) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502109321) (lf 9076590792574226530312) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 7674674288259443916838) (lf 16577781959) (lf 16577781959))) (node (node (lf 1237015) (lf 864785690951942188) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 810743596075876398) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 7674674273965792755724) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679221) (lf 1153055656837546032) (lf 7852679221) (lf 7852679221))) (node (node (lf 119309428007049) (lf 963882476215304259) (lf 119309428007049) (lf 119309428007049)) (node (lf 417835) (lf 900819989354315830) (lf 417835) (lf 417835)) (node (lf 5973401685) (lf 8781587005880947834894) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 8781587036667273412678) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1006706695) (lf 1006706695)) (node (lf 12416491657) (lf 918817895189413912) (lf 12416491657) (lf 12416491657)) (node (lf 47834057990151) (lf 6493893499862860808200) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 8707655926492527198244) (lf 1876163) (lf 1876163))) (node (node (lf 783713206178758790) (lf 878288798956634136) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221927) (lf 86869740732446) (lf 131403519221927) (lf 131403519221927)) (node (lf 1053954476615417994) (lf 8781532959386884407304) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 1153035864956862502) (lf 1941613) (lf 1941613))) (node (node (lf 118208171548823) (lf 864786790463569966) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 918829986730311726) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 6051198666989325418510) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 8781587028970692018232) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080563215) (lf 1008923970718318659) (lf 2080563215) (lf 2080563215)) (node (lf 8389107765) (lf 900825484228100160) (lf 8389107765) (lf 8389107765)) (node (lf 119311441666201) (lf 7674584206371291693076) (lf 119311441666201) (lf 119311441666201)) (node (lf 3277079) (lf 8707836094666878156880) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 13355835527) (lf 13355835527)) (node (lf 7181017131) (lf 7527046288075924013086) (lf 7181017131) (lf 7181017131)) (node (lf 40136939708425) (lf 8781316786604770230280) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1153029267752779812) (lf 7047258149) (lf 7047258149))) (node (node (lf 106505) (lf 1008889885857701912) (lf 106505) (lf 106505)) (node (lf 4362477615) (lf 810742496564248620) (lf 4362477615) (lf 4362477615)) (node (lf 114912724033677) (lf 9076734907762302648328) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 8707746005082144538672) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551422750854) (lf 98964368547892) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 819754096549871668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400518164) (lf 1153011674090078222) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852466233) (lf 7674737355146901635140) (lf 7852466233) (lf 7852466233))) (node (node (lf 6510092313) (lf 8264852997332330070040) (lf 6510092313) (lf 6510092313)) (node (lf 12953575599) (lf 8265105220901695832128) (lf 12953575599) (lf 12953575599)) (node (lf 1827027) (lf 9002983966861419020308) (lf 1827027) (lf 1827027)) (node (lf 3309863) (lf 9003056061838852423768) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 7379508360984463310872) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620231151792) (lf 117656066375758) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6375989279) (lf 8560117995003019984918) (lf 6375989279) (lf 6375989279))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 8264952079822667284510) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119310502125765) (lf 7969741112153366380552) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 9076843009546522525732) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 963857187447791646) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 7896125292435443646508) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929432590) (lf 7969633027961332547596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 8560262124484747264048) (lf 1990771) (lf 1990771))) (node (node (lf 5973155865) (lf 109956397858883) (lf 5973155865) (lf 5973155865)) (node (lf 12953526453) (lf 8265105214304626065460) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 1153022669206519822) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753462083774) (lf 8707908145663846449220) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 7896071238244798824472) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115943859833552900) (lf 1099008059705819244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474257) (lf 7674593222366639472676) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 7527172388865490616350) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 7674674271766769500168) (lf 128107132035209) (lf 128107132035209)) (node (lf 860263) (lf 7674728331454972461094) (lf 860263) (lf 860263))) (node (node (lf 47830836371475) (lf 918828892922937388) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025301) (lf 7084369475098456277038) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 7969876222341210996748) (lf 6510223437) (lf 6510223437)) (node (lf 7852564533) (lf 8560172056890246201400) (lf 7852564533) (lf 7852564533))) (node (node (lf 972878684850667656) (lf 112161125793868) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564861) (lf 918834387863830582) (lf 1564861) (lf 1564861)) (node (lf 48934106505241) (lf 9002983963562884136974) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 8560262136579375169606) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543626759) (lf 3408207) (lf 1543626759) (lf 1543626759)) (node (lf 15637881009) (lf 83571205849112) (lf 15637881009) (lf 15637881009)) (node (lf 98531217821732469624815622) (lf 7969633025762309292040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 1153018272636338212) (lf 1892547) (lf 1892547))) (node (node (lf 95668115988614) (lf 810737553325326360) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403384971407) (lf 8265105202209998159902) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 7674737322161552801800) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 1153055656166457382) (lf 8389501005) (lf 8389501005))) (node (node (lf 100615985488019) (lf 864790095440904244) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 1008901980485697582) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 8707538820807587446798) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 8560262128882793775160) (lf 16577781975) (lf 16577781975))) (node (node (lf 104464276177038) (lf 123153624596547) (lf 104464276177038) (lf 104464276177038)) (node (lf 1581245) (lf 918839882334961728) (lf 1581245) (lf 1581245)) (node (lf 119311374549144) (lf 7674674278363839266836) (lf 119311374549144) (lf 119311374549144)) (node (lf 3473695) (lf 1153040265822011472) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 774706005648179230) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 7674521149379438624776) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 8707755005684329529380) (lf 7852564517) (lf 7852564517))) (node (node (lf 663565) (lf 774708756708950046) (lf 663565) (lf 663565)) (node (lf 401453) (lf 7084369473998944649260) (lf 401453) (lf 401453)) (node (lf 130305886822541) (lf 8781623031379431981064) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076637231) (lf 1153029268558086192) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 31337759301653) (lf 100066497888310) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 864790090139303988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 8707610878401625505806) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862694456) (lf 8781541999571487998020) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 319523) (lf 7084324427007554584600) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 963880277192065096) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 9076897043945958047764) (lf 1810525) (lf 1810525)) (node (lf 3440941) (lf 9076861052532334362712) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 7896017195049270280216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 581699) (lf 123153624596564) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 7969876227838769135638) (lf 1827031) (lf 1827031))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 819741998834958366) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 7231916385199915925512) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 7231916401692590342182) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182981059645083369476) (lf 1008913529518686238) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64325255864357) (lf 963864884029325356) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 7674584201973245181964) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 1153040263674527792) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462613) (lf 1008916274136809539) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 7527136373262611120182) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8191327264458147414166) (lf 8560172033800502018062) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 9076861041537218084932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 900803493995544600) (lf 11879637129) (lf 11879637129)) (node (lf 8412634141899923931268) (lf 6493884492663606050824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942032) (lf 9076545771971115532324) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2080497671) (lf 3416479) (lf 2080497671) (lf 2080497671)) (node (lf 61026184060943) (lf 900806795214782494) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 9002839845076273135624) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 7969885243834116915238) (lf 15638241481) (lf 15638241481))) (node (node (lf 84023517438318590189256710) (lf 1008900885470511148) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 819750798014988334) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794705) (lf 8781587004781436207116) (lf 794705) (lf 794705)) (node (lf 134706416615604) (lf 7674737348549831868472) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12684796045) (lf 123151745400899) (lf 12684796045) (lf 12684796045)) (node (lf 1564843) (lf 100063880265782) (lf 1564843) (lf 1564843)) (node (lf 5973385289) (lf 1153049057485979662) (lf 5973385289) (lf 5973385289)) (node (lf 3440907) (lf 9076770970644182138950) (lf 3440907) (lf 3440907)))) (node (node (node (lf 4764917767) (lf 3391829) (lf 4764917767) (lf 4764917767)) (node (lf 1044936280432230564) (lf 8265105198911463276568) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 963880284776317062) (lf 1152999579059339272) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 8560118002699601379364) (lf 1925283) (lf 1925283))) (node (node (lf 3288457229) (lf 864774695835664408) (lf 3288457229) (lf 3288457229)) (node (lf 8781442908838841073806) (lf 7084333445201925619756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 8781541966586139164680) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 7969822198936891752496) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532423) (lf 918833285130903604) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 95665833803822) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 7231862345302922264590) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913385) (lf 9003056044246666379320) (lf 7986913385) (lf 7986913385))) (node (node (lf 253977) (lf 6641539518842936737816) (lf 253977) (lf 253977)) (node (lf 1564735) (lf 918839885421969472) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 7305793440084505690132) (lf 761883) (lf 761883)) (node (lf 3195173) (lf 8781713142954398154832) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899020805) (lf 3375457) (lf 4899020805) (lf 4899020805)) (node (lf 8633859947400709554314) (lf 7527055295275178770462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 6125057697579801018376) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 8560226089090658467876) (lf 15638241477) (lf 15638241477))) (node (node (lf 5436219401) (lf 810737553727979550) (lf 5436219401) (lf 5436219401)) (node (lf 12953460911) (lf 7896026213243641315372) (lf 12953460911) (lf 12953460911)) (node (lf 8707854107422429315212) (lf 9003056017858387312648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976937) (lf 8707755012281399296048) (lf 7449976937) (lf 7449976937))) (node (node (lf 5972893719) (lf 918839888039215168) (lf 5972893719) (lf 5972893719)) (node (lf 3825655861) (lf 900818886755680308) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 7305703364793423233038) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020088513050675347516) (lf 8560226106682844512324) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400995) (lf 7895981166252251250712) (lf 1400995) (lf 1400995)) (node (lf 1564831) (lf 1008916276016054344) (lf 1564831) (lf 1564831)) (node (lf 6241820749) (lf 7305649325995941199894) (lf 6241820749) (lf 6241820749)) (node (lf 3359023) (lf 9076861061328427384936) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 1138821) (lf 3391797) (lf 1153055660864077932) (lf 1138821)) (node (lf 10773348927599370608674) (lf 7527055291976643887128) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197744817) (lf 112158508220492) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810637) (lf 8560081966206000955414) (lf 1810637) (lf 1810637))) (node (node (lf 13490004103) (lf 3514795) (lf 13490004103) (lf 13490004103)) (node (lf 33538393350181) (lf 783713204902936606) (lf 33538393350181) (lf 33538393350181)) (node (lf 57730333810761) (lf 7969732104954111623176) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 1153035864822644772) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 878307491057238046) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 864785692092792876) (lf 12282405043) (lf 12282405043)) (node (lf 61028197556295) (lf 9003083039456151584776) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315726417) (lf 7969930285327948841008) (lf 7315726417) (lf 7315726417))) (node (node (lf 3825410069) (lf 1008911880586788928) (lf 3825410069) (lf 3825410069)) (node (lf 4362543129) (lf 918833288352202804) (lf 4362543129) (lf 4362543129)) (node (lf 122610110881991) (lf 1153018271159943182) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249001695) (lf 1153035866970128452) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 819738700300075032) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 1062946276330831899) (lf 1663171) (lf 1663171)) (node (lf 6510288977) (lf 1153035863883120662) (lf 6510288977) (lf 6510288977))) (node (node (lf 5167489035) (lf 3375481) (lf 5167489035) (lf 5167489035)) (node (lf 130304007577741) (lf 7379562407478526738462) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 8707655911099364409352) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 9002803832771928522790) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190661) (lf 810742495423397932) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025196665124454420) (lf 1008900882853265452) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223439) (lf 8560081960708442816524) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 1153051258790969392) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 112155421147203) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 864791192335286326) (lf 516147) (lf 516147)) (node (lf 1777753) (lf 7969930266636251168782) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 7969930297422576746566) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 918817892505059352) (lf 12416589989) (lf 12416589989)) (node (lf 56630687899719) (lf 1152998479547695112) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 7674638258362913259556) (lf 1892581) (lf 1892581))) (node (node (lf 81605370723245044522893318) (lf 3383707) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 91277957943850287122137102) (lf 86867056377886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 7969876220142187741192) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 8781587019075087368230) (lf 16040943819) (lf 16040943819))) (node (node (lf 118207768879251) (lf 107213927448620) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 8265006131814288850990) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034097864) (lf 9076861010750892507148) (lf 15034097864) (lf 15034097864)) (node (lf 7986896983) (lf 9076689898154307928120) (lf 7986896983) (lf 7986896983))) (node (node (lf 14765490316) (lf 8322187299) (lf 14765490316) (lf 14765490316)) (node (lf 4362575917) (lf 1008906380411404342) (lf 4362575917) (lf 4362575917)) (node (lf 103971162662587912732344344) (lf 1153055654555844622) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195157) (lf 9076861042636729712710) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 6715389548831227346974) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 7674512142180183867400) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 7969876235535350530084) (lf 7315726437) (lf 7315726437))) (node (node (lf 401423) (lf 83568118751256) (lf 401423) (lf 401423)) (node (lf 35737416622125) (lf 7084360466799689891884) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871693) (lf 8707800026287440527368) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 7674728336952530599984) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7896026205551489900690) (lf 1008905279020490804) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802505322663) (lf 7527091336166825705524) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 8781388847497343172622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986683961) (lf 9076897063737167347768) (lf 7986683961) (lf 7986683961))) (node (node (lf 6510092319) (lf 711652309242986520) (lf 6510092319) (lf 6510092319)) (node (lf 4228309023) (lf 963875879145603136) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 8560181044298291658772) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 1153052360450097232) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 12148121765) (lf 783709906368053272) (lf 12148121765) (lf 12148121765)) (node (lf 869299194305118384) (lf 123151745450062) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338079) (lf 7305739397988488773654) (lf 6510338079) (lf 6510338079))) (node (node (lf 13490135177) (lf 3309923) (lf 13490135177) (lf 13490135177)) (node (lf 59926403915789) (lf 810734799580200990) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 6494001586253917896712) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 9076770951952484466724) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161207443) (lf 918841536971112478) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 8265042159511796252716) (lf 16308953267) (lf 16308953267)) (node (lf 100948774286038799349235726) (lf 6051171644292049518604) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657385143260282928) (lf 9002947953457562779696) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 48932092846101) (lf 105561438314560) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526455) (lf 963869282075836468) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415255) (lf 7969822180245194080270) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753999085790) (lf 9002983993249698086980) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 7527136356769936703512) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926090784102505085681668) (lf 1098987168514752539) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490641) (lf 6494001601647080685604) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552835723) (lf 3473785) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 7896071241543333707806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595131529) (lf 1153018270757289992) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 7969822193439333613606) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650343447) (lf 900814494413422636) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573461) (lf 7896017207143898185774) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 7969822179145682452492) (lf 5436448841) (lf 5436448841)) (node (lf 64329148440629) (lf 7305793459875714990136) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 828746454143238280) (lf 1008918477656555596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 352283) (lf 918834385179476022) (lf 352283) (lf 352283)) (node (lf 48934106603545) (lf 9002947934765865107470) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 9002947965552190685254) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3490125) (lf 1543577607) (lf 1543577607)) (node (lf 15637880997) (lf 83568521494552) (lf 15637880997) (lf 15637880997)) (node (lf 98531217821735768226848834) (lf 6789041405042750504968) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 8781442902787499622436) (lf 1876131) (lf 1876131))) (node (node (lf 86871016292486) (lf 774708756306296856) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015240155279) (lf 963857187447930910) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679437) (lf 9002893888271801679880) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 8560262118987189125158) (lf 7315742797) (lf 7315742797))) (node (node (lf 100615582834823) (lf 1008913530592428078) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 7896125293534955274286) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718232147) (lf 7674512145478718750734) (lf 7718232147) (lf 7718232147)) (node (lf 13798700558169410289718) (lf 9002947957855609290808) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 86441664369572064459407374) (lf 1008923977362178134) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 7896107289032050409536) (lf 8389107757) (lf 8389107757)) (node (lf 123709622395033) (lf 6494001592850987663380) (lf 123709622395033) (lf 123709622395033)) (node (lf 3490073) (lf 8781623070961850581072) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 11208417415) (lf 11208417415)) (node (lf 7181033515) (lf 774706002963824670) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852103) (lf 6124994647185017716744) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 7674737337554715590692) (lf 7315693637) (lf 7315693637))) (node (node (lf 3288440841) (lf 1008913529116033048) (lf 3288440841) (lf 3288440841)) (node (lf 401455) (lf 7896017206044386557996) (lf 401455) (lf 401455)) (node (lf 130306960662733) (lf 1153035862943596552) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960495) (lf 8781532981377116962864) (lf 7449960495) (lf 7449960495))) (node (node (lf 1253401) (lf 864791188308672547) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 7379562419573154644020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 7231871352502177021966) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 7969885260326791331908) (lf 7047159865) (lf 7047159865))) (node (node (lf 794689) (lf 711652312329994264) (lf 794689) (lf 794689)) (node (lf 12953575583) (lf 963875881695756352) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 9076770943156391444500) (lf 1827019) (lf 1827019)) (node (lf 3326247) (lf 9076843038133824847960) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 7527082313574408159256) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231119024) (lf 123153624596558) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321431) (lf 8781478923887937257494) (lf 15101321431) (lf 15101321431))) (node (node (lf 80396297311661228071944203) (lf 3375473) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 97318390292645) (lf 810734802667208734) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 9002758780282980319240) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 9003074047650059616292) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801122323) (lf 963877533244899358) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638579237) (lf 8265060173910305767468) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644899552838074382) (lf 8707502790911056789516) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986913395) (lf 8707836077074692112432) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846089) (lf 109964249645128) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703129) (lf 963869284625989684) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 7305793436785970806798) (lf 135804653068487) (lf 135804653068487)) (node (lf 135255903944894) (lf 9003056050843736145988) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 8265006119719660945432) (lf 11208532105) (lf 11208532105)) (node (lf 112713432342661) (lf 1108015258624950299) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345441489) (lf 7969741127546529169444) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13758734477) (lf 3219847) (lf 13758734477) (lf 13758734477)) (node (lf 26941189349415) (lf 900806792127774750) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906121) (lf 7969822176946659196936) (lf 128107668906121) (lf 128107668906121)) (node (lf 860261) (lf 7969876236634862157862) (lf 860261) (lf 860261))) (node (node (lf 47832446984211) (lf 918828887084392492) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702322458773) (lf 7379517380278345973806) (lf 134702322458773) (lf 134702322458773)) (node (lf 663629) (lf 7969885229540465754124) (lf 663629) (lf 663629)) (node (lf 7852433461) (lf 8707746009480191049784) (lf 7852433461) (lf 7852433461))) (node (node (lf 972878684850651272) (lf 112158508154947) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548467) (lf 100061195911222) (lf 1548467) (lf 1548467)) (node (lf 5973401625) (lf 9076770939857856561166) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 8707836089169320017990) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (node (lf 15637815433) (lf 963853888913047576) (lf 15637815433) (lf 15637815433)) (node (lf 98531217821735768159698950) (lf 8559928836122088685576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 7305739405685070168100) (lf 1892515) (lf 1892515))) (node (node (lf 783713206178758790) (lf 810731500307120152) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 963857189998084126) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 7969885227341442498568) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389500973) (lf 7231952435987167510576) (lf 8389500973) (lf 8389500973))) (node (node (lf 118208171532435) (lf 864790088998453300) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669491) (lf 95665833754670) (lf 135802102669491) (lf 135802102669491)) (node (lf 1089988771729391762) (lf 6125057700878335901710) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 8707836081472738623544) (lf 16577781943) (lf 16577781943))) (node (node (lf 122056462221454) (lf 123158389555296) (lf 122056462221454) (lf 122056462221454)) (node (lf 12685058221) (lf 918839882737614912) (lf 12685058221) (lf 12685058221)) (node (lf 123159866572952) (lf 7969822183543728963604) (lf 123159866572952) (lf 123159866572952)) (node (lf 3490079) (lf 8707908152260916215888) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3473755) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 6641611579735509680158) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 7969669054559328321544) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 9002902910864219226148) (lf 6778560549) (lf 6778560549))) (node (node (lf 5436219405) (lf 774706001822973982) (lf 5436219405) (lf 5436219405)) (node (lf 532529) (lf 7379517379178834346028) (lf 532529) (lf 532529)) (node (lf 8707854109071898132676) (lf 9002983960264349253640) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943791) (lf 7674737344151785357360) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945346069) (lf 900825489529700416) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 7896071253637961613364) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 1153012773601722382) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693417238545760312) (lf 9002902928456405270596) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 352291) (lf 7379472332187444281368) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 1008916274136858696) (lf 1564855) (lf 1564855)) (node (lf 6510321749) (lf 1153055654958497812) (lf 6510321749) (lf 6510321749)) (node (lf 3457325) (lf 1153051261475323992) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109418018) (lf 8264952076524132401176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 614467) (lf 1008923972597448790) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 7674737329858134196246) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 819741999237611550) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668906183) (lf 7305703361494888349704) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 7305703377987562766374) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268876947) (lf 89620801880094) (lf 10268876947) (lf 10268876947)) (node (lf 64325255864341) (lf 1008900880974118956) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465229) (lf 6789194529629104635916) (lf 5436465229) (lf 5436465229)) (node (lf 16443662515) (lf 9003056039848619868208) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280507029) (lf 1008916280780783688) (lf 119307280507029) (lf 119307280507029)) (node (lf 516157) (lf 864791189248278582) (lf 516157) (lf 516157)) (node (lf 9076798002144061571222) (lf 9002893891570336563214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 1153051260133146692) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3408201) (lf 10000375941) (lf 10000375941)) (node (lf 15637815463) (lf 7896107267041817853976) (lf 15637815463) (lf 15637815463)) (node (lf 1026930679425286276) (lf 6789032397843495747592) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843877) (lf 1153012775078117412) (lf 843877) (lf 843877))) (node (node (lf 3154370575) (lf 3441021) (lf 3154370575) (lf 3154370575)) (node (lf 61026049777679) (lf 918821191039942686) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 9076626821371245559816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 9002902911963730853926) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 84023517546404981246148614) (lf 1008900880973979692) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 7379562416274619760686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 9002947933666353479692) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443654324) (lf 7969885253729721565240) (lf 16443654324) (lf 16443654324))) (node (node (lf 14832279693) (lf 8322138179) (lf 14832279693) (lf 14832279693)) (node (lf 1466539) (lf 1008906378532257846) (lf 1466539) (lf 1466539)) (node (lf 5973385241) (lf 9003074035555431710734) (lf 5973385241) (lf 5973385241)) (node (lf 3457291) (lf 8707908146763358076998) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 4765048839) (lf 4765048839)) (node (lf 1044931881714614408) (lf 963853891463200792) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1035937878814244998) (lf 6051198663690790535176) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 8781478931584518651940) (lf 1990851) (lf 1990851))) (node (node (lf 5435940877) (lf 878307490654584856) (lf 5435940877) (lf 5435940877)) (node (lf 8781505959783715651726) (lf 783720898397323308) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 9002902895471056437256) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824868412175078228012) (lf 8707691961886615994416) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 118209782210711) (lf 98961281540148) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 8265105211006091182126) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 7305649321597894688782) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913369) (lf 9076843020541638803512) (lf 7986913369) (lf 7986913369))) (node (node (lf 4362330137) (lf 6715326495137909162008) (lf 4362330137) (lf 4362330137)) (node (lf 4362592311) (lf 105558754050112) (lf 4362592311) (lf 4362592311)) (node (lf 778323) (lf 7969876226739257507860) (lf 778323) (lf 778323)) (node (lf 3260709) (lf 9003074071839315427408) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899151881) (lf 3408225) (lf 4899151881) (lf 4899151881)) (node (lf 1417261) (lf 783713201815928862) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 6493992579054663139336) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 8707800041680603316260) (lf 15638241445) (lf 15638241445))) (node (node (lf 663601) (lf 810734798842003486) (lf 663601) (lf 663601)) (node (lf 12953460909) (lf 8264961094718503436332) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898083468) (lf 9076842994153359736840) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976881) (lf 8781541988576371720240) (lf 7449976881) (lf 7449976881))) (node (node (lf 31337759301641) (lf 918839882200670272) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 900818889842688052) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 7674638246268285353998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675216444) (lf 8707800059272789360708) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1466531) (lf 8264916047727113371672) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 112155823816780) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 7674584207470803320854) (lf 8389369941) (lf 8389369941)) (node (lf 3457327) (lf 9076897090125446414440) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p30637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e843cf50bd8d8e133285dc09d09c602e2231c07108c5415e17d905688c710942cc86ad08c542e62cc90b0a16f0fec3cb44398cfa10e285ac66d0411425e2129096a167162c23050b186d2427a857c6ad215b1c6c1b0875aa1570c3c1e050a9808e04aa853c01702c942961ed83c0a147041c0b4509d884a4272850c497213120be43d882e8fbb22dc3ee509f8e361d6a84ec58d0932117284dc49b21331a8c84850978b1a126423047e382120f023d2c7a50fc521be44a886ea12b02840675093884a1172848c42508bd4236212908ca11f08c435586af0f2d4236358845ea11707ec1185089821a058a843c10702c5421629f8638a1071814809485390a6231c43e508184e20b7a83fc10d078141f6356907b884a118a83cc39b05fe103a83bc4250d62118a83ac1fb0d6208c2839c8c710a51f2644a87c8a0e31c6c39d4863916e20b242bc8c710c51eae3d588568fe722f43f9506fa03e21fa836c863118e22e2435c88710d541ae3d48866a0d3181c833c3d5038d4196417887b0fc1418e1e9888a90db20b445b886ca02b181c80a50618e660f343bf505f85fa414a82ec809115a22fa82dc27105b5416635086be8dc309c4370821305551e9e45d86d70f4e2264389489b8f56226a82bc3d3081d414e1cd840ea02f0e5c80b504f877e0b8a822c0b3038d41060fe81ff0781222e13882ae8ffb02ec17147af911614fc31b862f0c0614643cc87af0ff924be1ef903e91c3412420147af8f5e23844974b11841e0f5c154492f83d224ba57bc3c9078e2c424b8c0cb03b524be80a8af7125e289452189f707be0dfc17b87790dae100c41087a711761e042ff8a3c925f1f4480a89710386071427180b307b217cc822892f1343043c0ec4971a02a047c0928123125d25664108807917a201a497d04503b2076c0a480c900420bdc4d0897112b224bc36b83df20951f4621384290be51ebe470851917a62f2c5cd9041209e2a9c0dc81dd0c2a0f9c516901516060f3c17a86d720a622e445d88bf0f5e1e9c3d487d10f8620240e7812d179a1cc482a8115024a2dbc1be8305064941560e181b1014a01dc08050538ef21e042ff8bcca09f07640ed80690192413a828c5ad0a9a15a2827d04112f625dc5e98519202a2c0c17a901b0dda1e5c82781c309c602cc2f9810f0041413e5cd897b12ee2f4c08380210252048c5b78bcd02d228b41ce873306fa1d442df873f1eb141362a6857ea05f40843894af787860f1c8174ae98dae0a4a51fc30711c709c41eb83c091c3146457b8ae9208a07640ed903b00d2057c0aa80bb019240540f482f711c6238451d8a4313ee28fc010901b01661bb40e3879707b21d4c1b09047142a28f439f87330b5a3d62822d01505ee4112825c77907061ccc201877d2093407c410504583d2078c8168abd14d60e0c39987790dae1df445d88bf11821e9c3d487ab104220243fb8403074e0ea41928293022a02940e14af79796405458182f515ee410605d80c103b62a9a57bcbd3202a2c0c4bd8bcb0a32406c37687970e8a1d643a98bcf15ee2a9c0ee8a2d208a0ee4820822705c5410680a8b030dae0f3c3bc83d916de1ccc3be88bb0f4e226438988b90f5e218c1db8bcb0c2241041bb822706d604b403480cf0ede02842bf854b0be541160e381c509c6047c2ab85f2a083405458186d7079e1de41ec8b6f0e661df445d87a711521dd42d68bcc95ef25ec4bb81d903b640ec034815506c2032451680210b6e02cc0e383d90e7e2dbc5e683850e6e3d623fecaf70ffa2f4c5e58b3f05de1bcc061901b202a2c0a80dc779079e1b5c387889711321ebc3d3885311761e042ec901a8ffb41043fe80bb03b641223fed04115d21ff2820d041207641123fec7fd03b2076c81d806902aa034400380992085411e1c3838314291ff61f087fd070e0e0c0f1902d93c62a2c5d6c3d9166f04940e24af7975a40b459b904520922bdc1bf9046a093078c0618ab6a08f2ba43fe504583c629ea574c3c3078e2ba23fec2ed0806207c3d787fd03c62adc3799015058a09a4535502d97a62f2c59f8b9b05de030c1f29015205a2c0a5d6c1d903b601a405d80d1000e005c00d80a1013217cc5d68bd31736410c0a68bcf0e9a2f3c5e685570e6216b438e87211ff12eb65d69043838e070c1ec812aa08307a45024bad975a2cde1f083df166d2eb657b837f208206740e14af797522cdc5d682f7202a40b457b504185ee410480a8300a083347c0768c9b0336070a81fc30506a540f61c981b4a077052c0ec50398cf61afa81bc687087d40d63ed80d5916a1f92069c0d3001e0352445c3dd0a7e180c28c87991116078c5e580c1202a2c0c17a83fb17a640b459f4827903e100a3d6c7ad104d200e3d68802911714fc28c879907f6180c1ee888b05ee40541fe8a7b156e2af453580c3205b1b5c816488b87fa2a9a3cec79d11161912574d015160607a41e28ae8a067020c818c14f036940be80a8ae9079a2c423ffc89d0ffd2ba680a81c513ee0494574502d8de609a4387902b858a225c814c8c70ff9409e0838020a04b085413050238e1e1e04810c899203f22f445d501d918e1f423ebc8870fad406e2ed8512a0330e5480bc3d1081d405605b901387b6071a69ecd3b1a4a1bfc69e50118cb219440ec814d02961d6a807c08f036d403617686f30e21) (ReplayFast.packedGroup 6 0x67485146438d3a07d411082b5083a190a37ac4232389190e35091bd0cb21c5432286f5239d13563d988b7105a190c84c84971cca106c0158433086246742af91d709aa3a0c6e68e851a3a0cd41a7803f1bfe067489b51d78836475a321c05103ea1ecc3db88b710f620b43f682230c861a6c7429099092e39948ebc02b086646742af91d71d060cd46e651dd8f6622dc41687b710f61fb402887671d0e3a148ef8343068e47742cc8dfea3bf07d4111869723814776351842508c21d6c24b871b1cca476474151db9cca125c22f50fba1f620b28ecc02b2339475e015919d1d06475633d912aa3a71c6c33d873aa3a307d434d834f0445471602391c4a39f1bec74051cd83ea1a7411151cb9d0e1e1437f8e80a3930ff43108792a38f008c0158e65084619f48e2c4ab087d470e15c8220a3831e1474051bf883a1d6c3c2856f1d021a5422a51bd883a07d434e822308aa0d0c2b7875aa37720e48d58220a34f3a048d2c7851d0d44e620e86990ae21152865d1a5219644e4642806700c239bc6b0847501ce39ec8dd8e46a273038423c8d6100da39ba865d1a50096432c642806700c601940308e6f1bfe38d489c8d6101ce391c8d38e7b237743c4741876b2373094c72c50cb9cfe038407c8d611c8e01a437e8e811d0e0b443c590cb01a546de0fa87e504420ad406991b587fa449a8aec1f522b9469e0fa841d0ae6115441c887b0fda088415f91a6a35b001400a9036a34f3a048d38e86a34b39fc0258e65235a32140708d6100d601b40348e351cde46946ff42a58302020474387b710f61fb437e91a71d010a661528299078146ce4318834a363094c72351af866a04aa8d6ce6500ce39bc0328e3500c637fc73f804b234946ae43d87eca35317bc27b51a588d6106c37e8e811d0e469c3f7881d107646248d251a7a32246963c28e84a3470a9c05c84cf09ea399401584308b13001400786671cfe19ac1538e6509ea02e22c2c5890b0a17ca167c0271b9a041c0158e650846463401180f901c2391c6b08099004207fc0fe81bd078207441679132a3430aec110519f83ea1a4c322519d883619cc2ae8432a337196437247b5863e046a2f6c76d1d05114620e81cb106e1ed422880810182463488b8d608b470c543a045a18b4217b42d1508d80e642328ccc55f086543c634390f0a32f108c81b5195809e04fc0008080a32705e40405191869e228a8c7c76f0ed2396419a8e82a31b00a40128d1ca317107422a813d22e220da8c4c6990af211528c3c87b0f6d0dce356806708c10dc61b883bb06e5461601b9130a30701540e6813ca19b07cc86651778e760c2c39f48a383ea45da3e0c8a30f8146062c68460a2ff00240028162a2fb00140b2517b83ea08848bcd0ff010145de349805b044545d6212845aa2e707d40828175068e088c09f87eb22e322543e6434180da117a19fc341076e0cfa8b7c6170c7145b62c5845aa2d7129c33e86bea2d31d0c5bd83cf15cd1d0e1e483c5078e2bca0b5c3f70f25059e0b5801102cd1cfe3a1864b0e7d1bae00b80ad20851ba637586490dd1459e29f860309fd45963bc86010152176c36e829322c723043fbc89d0fed4586399873717d5457e0e1810720851fee41487fa91771ccc3be88bb118222f444e88990fee1c3c07a8292a2bb1f9441982210186442a8adc269058945663458218a2af14ac8aac2f52035454e38d86870e7945463029118a29f0ed48a6c61b03b5452e30281c6a29302a469d423187ea0fe411851478c3218e246dd14711b6078c464514783ba07a4481514587e60daa8a1c10702c944ee295913aa2830ff40ea513fa27e07740f58a84a27f283489ec1e513b544ee06186f31b593006295853d0a6e300289cc6910d263aea104c1f3005a0a3c1045137820e04aa89ac09901a144ce04c80cca263026405c512f81320082896c62103b544ae38d8740a25327fc0ee8a72934326842f951278c420762892c6af0461448e3028638a243034413980990561447e1f88414a0ff41fc0ec481b876620a440d480f915a203a88ec4230d16110288dd11b223a07bc0f289e0a23b446c4f681e3146d446e0ee81eb03d22ac288cc61b0c71445e04c80cea22b07f41398020a2270d24111511187da103a887c2b50df544360098662a2171a74884c41d08a5441e883876b0ed23d6a883cf670ede3fe2882c05100be337a881c3070781315e0748c56a2031d843af8f54a1ff03543d850fd821e16142ab50fb916e1eca87cc011002e033a87bc27105b143d62b290f3917e217e456885ea0471de481150f1884612b401e843ea1df10740fa87e51066088c3a68454a1db12ac35f50eb8d021b8c80a86e4a1d30e041c38b9a841b07cc832820ca1cf0f8420150e5917e22ae3ba87a98f5222aa871c3c90ef943862fd877aa1bf106c218444f883a113a86ec8b51065436e0f982088efb1de43be50d980c6024286bc0ed01f603e4692477b8ef21dea86ac779079a1df2869c69f0d7d43461cb879aa19f106c335847d0861433618d866d0062082a865c3fd03b1432631083fd0f2940ee1fa903aa18718743ac87928bb70f3c36e878089bf186486144db89b6176c26f50c78bee16e431450c58c021b5481150c38f3243061f88794883341ac3e9441788320ed420b50bf808e10ea3d0c0170022187c067479f8006)) (q (ReplayFast.packedGroup 6 0x4ec3f388b70f8e483c90e867b1d0619f4732817522f200cc0c1520fa1da38d402f8e591bfe47ec642869d00f211949078e850af245cc90ec1f11b99483e03c846520b239f28fdc07704b543b68fd90ed1cf547ee03c8e7d08ee47ea876ce7d21da47ee1228c84a1db39f435290ed00f147b633d91ec902f231c40b83b2a1db11b473287b58cfa43b20c1c1050f6901e603c818300ce32148ebc06d241d469e35191d6830701e473e818304b2469a2f6c9e30bda28128d3ce7d234e01e28fbc58f225a059a8e1c1f52385469e642818304aa47da8bcc67d0cf647ec73245ed87f207520c1c5ed0106019472c80631bfe01848d38e7b0306021c8bc51a78106019403080631bfe396425b817b22f338d472c8dff068e358451282571c8e0ae48bc8a048bdb3964737804b190a469c73d85ed1c6a1f646ff8069241d486e1a1921982ce471e1fe912c8fb315cc3ec45ed8bda32128d3ce590096469c03780691c6a35848e381910d3a10748bd8081056a0afc3dc87b71d02207443d869f10761fb422a9113239a15bc7428343242f1bec32c875aa34f471c72c804b1bfe469c90b8e34a34f05fc8d3521780d6483a90ac6950a164422907c0e11ac147c632c86fa8fb310743ec51bf87de07528d3c08121fe04ea3ecc69d241e04ea2f6c06b047e35840718e4682770d1c8e640799cfa01e46429213027507c60d4818f8072024209dc079190a39f412c8e6f027639642f68dff083a091412b8e351c8e07d402f869d237e024425b86bb1cf6481c742818f03e2115441c887b0fda088415d91a683e3041c71a805f1c8e15bc8a1816903960d0c8e687e5116a1f640ca84010b6207c20c7ce350d3a017c0fa8e47083a063c22a883910f61fb41778220a14f0fc480c418f9cf6373472c818f1c6a481c742869d00be391c2b785b10eda3a0c38d80e708021d6c6b08343239a1fbc3f2881d116a20ec3ec90a7039607c28dfc03701e634722f6c05d083a091471a869d068e47343f7881d107611542b785731cf612dc2ea413b9cde04ec6ff81a31cf6396412282571c6a391c90380f301ce3a1468e8d610d4202648df83430bda1c6c3ad814d019d17b62f68e58a37f481c742805f239a1fbc40e883b0eda033c7418e8702961c6c8df413b9cb201740b7841d048a095c71a8e4703ea1a741a382230fde1fac40e889510761f3422a85731cf606a46e680e701e604146b08d1d23e204ea909c4250d46128c22f520780be481a908c423087d483e8d58454a413192437d51f98be217bc2cd51ed8ec23a0a8f2c3d5038147861ea840ea3b71a848f05179a28a0fcc1df82d8a16728943208401145942868998d608f971d84742464387720b62320c3eb06d60edc20744d58066157c0828433027e20ac228c8b50f9501e673e845109aa01e46ff920323d901e622884d523f239641218e350c823a1403c91db0c8647da320d1f91cb205bc8598e7b031a06046e68dff020e16641b0816889ab45e422884d523b6190431f82431c6a014404087b710f61fb411091e51cfe19bc85051799cb2135422891db01f2391c904823f010238d43db887b0fda48348898dff1d0a476c35184250c8218fc2cc8461092e39943398e830e361d6c1a183691c6a01448bc8222a41b190431f9205868e088a8f9c42300864812228c45123da05bc26a8665032239640768179030a34746ff8dcd020e00fc37a812b1cca0cd48f9520b8b1e0d840b3515d85920f02228ce6f08a247da198c33106560f02228c4d50c7e08fc12a8e351cb211448ae5207a27246ac889515d80a602043d888b522ba358490380990d314826028823f1c69444e0fa9112a3f305fc0cb8dff240639ea1adc35706b60a628f8c1cb222d135626a805123f238d234cc0ed1a39190e34d81f5069e088c3f288b50f6202040bf91f089ab1a6473791db0c863a148fc8e350d3607d49048dff240639ec0c980810f6e21ec3f6822104460d2472c84d523ca39fa904c69b03ea0d3c11187e5116a1ec48c952038d46109490151db8d46109401591daa407127c8c0469980a6190c74291f91c6a47746ff82cf0c863a1402991f91c6a47746ff81f50d3203e472380e101da358468e8099240e02040b78191030a39646e681bd020e48249018838a413107422a90a70ade0744068816905920d541e0520783ea1edc901c87b0fda08848fec2b501a1429e20e84550ade429c06751dd883a0d3c8c491cd235746ac41c4643a3ee08fc71a82551cb2190c737920323b9190e8fb82551cb208fc71a80510c8647f4228c001238e0b3c2288e7aa3fb01448fe46438f661ee43db88b7103a21ec446883b0fda190c885520589ea10f2901c4250d42008c015918d1cca19f424b8461087a16442cb84f389e613942f951dda16639ec028819723ba02028ebc67d23ad48062c885f2a3ff02040138dcc88a337fc0cb869d00a20d1c2b9813f23161f3444a8450a3fb064404051fb8ac63a0a859c4250d42127c85951f9847e47de07c8e46a3eb054c0da51f38ce63a0a1b3c05322710d8e1b18367078147c612a8e58a3df22dc4468644a143428473251ed832639ea8f5c3350e8147a619a91e7830a37328f2c2b50d46095472382bb238a3a028f1c1f500a2444e34d9112a3c31d9c74251df87f60f028ebc4970d7d473e20d802b0865471636286faa147) (ReplayFast.packedGroup 6 0x166438d8dff232a37348c791fb1cca00ac1528e7f0d021cf28ccd1a32311465603c8027244a1ecc45b882d232248bc7325191883619ac8cc4833a3121edc2b780011cf6321403c8e6f083a1a440298455106a20cc45b88b5105a1ec43b48e83244a373403c87631d0a47ec732866b005602042df84328f6f46240008e7b190a01e43b187691d0a3a0c743835f1c6a07d43498051232237fc1b0909f0f0a1ab47408e6f237610746b080692146373491287b90f6e207443d883b0fda114c3798220a32301e43b18e850ed23a0c1af8e3500a206048c892250102373401591fb1cc9464603c835f1c6a1a4c3dc87b7103a21ec41d87ed11460d0c84f86ad1cde463620e922286bf1abc1af909ea313000481bd2211cf51f9603990768713042c2f94223869e0e22000c079190a088c2b780010b163a142c68dff0eca39643e58e47047638d48c8834f0fca1fac45a88950f621f340bc919484471f2c7238c85231a088c02883888d9f07d415f82208447088c8c68c8500f21b3c742875d1d06475c446c3350e7d1b3e1118001233e37fc038918d190a1ab41b091c12311088e000919f1bfe01c48c681a5190a01e43d987b7236e22dc43d8e35111a20b43f681f50d26088c1a190a302d23734004802723ce3a1421280790e921d7474186cf1cca125481b46cf80f2106c33584310c8a133c36086cf1cfe1a0437151e780e2428c6e680790d5a1a6484f84951d0639943348563234b106c219519fa34a3a14642918d233e01e43ae8e8302f202048c480270ca6191c8f58dcca34b32148cf80010d5a05e48c4519f8002109403c87b30f6e22dc43d888d0fda46dc71a81f50d26464411088a31d0a0d0c356909f0eb63a0c38a8669234a3a0415f86ef1ac2467c036841b241611828dbd1a3231b0b3c72c5189800210946428079010200ac013918d1cca373424a90bf08c213d486550a183ea088a2c4c1f50d264812167c0790ed61d94741922d1d0900066428e6f00a6462403c8691083a0b3c2b78455106622d43d891b7107221ec3f68835116e20b43e58e470002163c9198e850eba3a0c743840d047638d40fa8223068647a41ce40019bfe32147378053231201e4348841d059e15bc22a883910f61fb48d18e3503ea08840bc82b500f21a4420e8c8500a6115441988b50f6220d445b882d0102008c000918d231616240e580bf214146de0b781ab23fd468e3e5823b1c8d0b3e7379189234637fc0d282cf1d0a321402980790d221f2c72386b30eba3a0c11d8e3521de22d43d8882b246606146e68335020e175485484bca3470b3c7428e6f2312321402987cb1c8e47741c4c23b1c690b3e73791a3234a46241c4836107fa0694642805300f21a443e58e471d0208ec71a91b7059e46ec6b080692383428c8f351bb83ea485415f91ba859f47dc16751b7a3121f2c723823b1c6a07d4642805300f21a4420e87b90f6e207443d883b0fda114c9188220a3471f2c7238e6f231208ec71a8dff190a05e491a9189190a014c03c8691083a1f2c7238081004600ac013918d1cca37348fd8e830cd23a1c0708d61236e026445a882b234639fc37e91c0a46b07d4642805300f21a4420e87b90f6e207443d883b0fda114c11091a5246148ce6428053083a0b3c04080050b124632918c6f31d01462603c86b304c2396464280530f96391c8c4806f246220743dc8191059f014c167523180f220ec91991db224b01bc0fd83692249462603c8e59190a014c6ff817f231202040158e652462476a919c2cb059a358490a8e808b131f2c7238c8500f2003c2c491a3219548c603c876b1d0648be38d86870e75462603c8c8500a610746ff87b9103a20ec8c48e851cb21dac741922d9d0e1e1474086fd245739fc914c68120e1489e8b99226a443488403c52278ec63a12912c027031a0202167c2cf0101488e2b98454a4431dbc72c51a183ea468290fc07108b948762f2886790ce22b443a520f8eba3a0a905c4951cc9480e036907aa4031d7474251f780d247da8f6d1dd23d947ee38d868723d547b68b98e84a3b71d947425173a2e601e28ebcdcd004e472e0c28080a2f31a0436286e2a2e73a1c3c287031d0143b687d80808b2f165c9004e7d88ca424240ac07124051a6621280710b32118222fc05b22e5115e3518183884a117a03cc1831cfa1a8c03c8465084a115c22fc06708bd115e642818323ae060c03c8465213239f20c1ce7d0d32321412c8e6f03061a6464280651c6a1a740308d6100c637fc025841d1cfa396409d87ef103a20ec40a869f0d423a04742850b0af2115a40ad0ed102a391a876c699190a095c73e48159cb239f48768e8523da2052876ce7d102a19e48e58e7e902b01e423286bf1cf9060e0c1881504aa39f240ace7d04b2391c3e5c0f919090e260d2920a830739bc0c18e591cf639f48ed8e7b00f211a473283891cf9060e7378e7d03061a6412b8c848deb19f437a46999cde39f403c846d1cca19f423286990846010c21f43898cfa119435f41839cfa0e2433d8e83030643b48fd8c851cb201e423287cb0346163c2ea4389a1da47ec642807908ca07c48768e351cb2391c02f807908ca39f46e690591d0a0d2488987e5116a205435f8401030e194c1c48761062a1cf474147c78c3218f20c1d0ed23f6321471a8e5900be01e42328e7d1bfe))) (q (q (ReplayFast.packedGroup 6 0x39bc72c81a721fa35446a68d651aae358c6af869300be15cc22a883510c6114c7328d5ca2b337e402b8dfd223b3a146fd4e59a1fa39646ad510b8ede358a880c3471d2942d600090b5218a03a484b50b59a1e00dc00090fd216a430c82b50b580ce321485a50fd81d20002877c607038543ae2f786389ccb1da473250cb8c36075a862c06721253a0e7418e610ec63972861c67d242142fe0338c84a17b0fd40ea50b59aca40dc0d690f11ab61dac6b450af8992028a84ec4d321bd39be73780371a1f343c00050979abe119c6ae508f8e1a356283ac70d047a3562737c0011cde018c04881a101d2356a830c6930441415e6b284711abd41166b2847d1ab940de6b184871ac93a4e38687051d253a5643391ab116d3a1e26990ce9d0b1a7415c8dff10cd3a0e3b3876f1d293a0651f869d1cff0ae46ff4e6f9cde34740004e6f84ae39ba73dc60507b2071a737c063000202440d180e91cb1399690886871ad139666b1876f1ac9391e30281c29a1f03a407a8d0e9c6b140c2808d669bff20ec3e582209b9b39143868e729ac31ac42304d1d81d203fc6ac4c858d461182574c05f237913560bb84d492e301748c5492f80a245ea463c779218922f634a91ba8fb3017c3ec48ad879e4592452c0492239228636290ea913b07ec8474895879e2ba2167c423059d224602d920c911f017c8ee413b80be04ea443c75d220122160f990b48bb71de42ed487b8c0e41123c1c7790f05081e0f98206841707cc105442f883610ba21ac41b086921e61bc892e839f06e40e7422583ea089210ec1f50439115620e8454844307d4110421f83ea087a43bc3f912e11b8617c86e090531de4830477f8ef21dfa3c0c7790f01114e2408452902720a440947bf910e1efa427c88711092076443884e8f9f221c3e747b9903a1ee2001c87b000520e643d88388f4722743d1484d913a2132421c89d10851f1644e87c48e3322b438c4841915a2102404c8ad10111ef645e87bc909322f44244819918e20623ddc8c70f75202e463880a90eb2254452471991421c62322c8910c8921ce44786448bcb21d42f2487190ee179240cc8710bc91efe43c85e48f7b21cc2f243b390320eca04bc7bd012d1eee3dd80968f471efc04b40038f46000a51fc69d00be140c88448b780be47321b9c42506e50d9e23b8366868310941a0423183f608c245ac1f922b108263388208914710a487e486780be442a3e6c42721791bae21190be8d330fb482b456180e2427221cc4230871155e038909684fb07f413e44cd884e133210cc1f9043110ee211843a8883108c2204461884a1182189c1ff062511762148556887f1ab434c443d87ee430a039c07320e90b3e276843c85670efc1de836c8003000473782cf00be158471a407982860082000c0010566018c21280791cf612842c6845c80f30acc03c876f0ec61da472c8e851d0610ce2cc90ae8863041c8d742b3800210c40328dff0566017473786b1212201e43758e59000237fc159805d1cde128421942b38dd610fa156c2ad07720aca375c001048210c66ff8e350dd610c473d80790f9a489c72347cd9bfe38d4375843110ce39ea384c481232110c6000805b059e01e42188e850e121d747418171111a3732384c00100b60b3c2188e85069e06b403c88a30fd622543e68709027e040c0828dcd007246bc90747098002128403384250ade1172375c0791cb210cc6ff8e351cb201e402d82cf000210c48ed443f887e40da229c033232110fe00082cf00f2114c21f84a10d07019c334c6a92121114e03c8001059e10c474287651cb110c625084250b160dca167c0790d7201e41678e590862114c73d4431859e396400091b10d060b3c72c86eb1b9a19a403c8e6f0d22107400091731d0a1d7474190f11cca00cc2b08e350e0643bc74088b5105610c438484cf22f239fa433c00100f21dbc8dc46838d06391c00082cf23711a0e03c86b91bfe1a0c71a91ed1cdd1a0e000868300f21dac3b287091d0648ac742482d87e628fa3f7c315025519a600080790cd219ac74190f11cc91f2e40e87ee8dd700040d4803900f2018c08391af1d061d7474283610b1e428a2b0c0010ac21a0e1208e588ac3000403c876b0eca3a0c74292291cfe1c2411e8e4688b70d0c2b7816888a71d8c7428e87000201e43c2843f9d021c0c8d844338ede39ea152c033083a1f9c3f788b7103a20b441d84310866115422985610ab6184426185e510ce15fa111c6070dd500066428079000211942428479091a39947378e7b0846088c0258051009e38d46ff86b12301088e6428079000212147328423091a39ec23c8e6f08ca088c023843f0c8e1a1c741845b0b164802111cc8500f200042428e65091a39ec23c8e6f08ca088c2c68423243d088e6428dcd054a01e4000848d1cf611e473784650f96391c6ff810502e61a0c2b7858b1d0a088c09f87cd112a1fac451908d1c691a0e03c8c85000211e473784851cca119468e806d0d06358268ec079190a000423c8e6f08ca1214732842308b92176356916c8d07432c06c868323e63472152ce59190a00042328079090a399423c8e6f091a0a9473d483390fe1ede45e885c854b108c03c876b0eca3a0c74291ad0b161ab42304001990a466471a8051233238d441991890f6e000473d8c8500f21d8c3b48e851d06) (ReplayFast.packedGroup 6 0x3e748cb900508760c74276820b005a351a281c34702f6289202cce571fea12b47ce84b71ffa12cc7f080a71b82016434884650a06442441a883b0f961f74335825304923d9445b8e9906fa00d41054e638fba082a72bc25704a638ce6fe8ffc90df019c909445f9cae37ca053c06104ae08f41298ffd1da23d947328e6f1f3a39e4053847d090211ac7f08ff51f8e07c46f990930ac215bc22f8e2c814f39e47378f9d04923a6412b8ffd10de351c016866d04a63d940538e330072398c7f04e799cde3e74232808d014d39be1298f6504ae3ff472f8e3e9c771f243ef4e018ede3ff2053c0a7035b095c7fe40a79c76106c437866b1a8e00bc7008ff5035206b40d18df31eca38b4082823d1da207d402d85890fce218c3cf80a721bd39963498e59847a3b4271dc0610122095c11e8ffd1da221bc71d8d47002e396403084b309423f847e38a3b1ad620aa71dc86f1a8e092474c802d0cda094c7b28e3b1fc228ec41887a5219a082c7008df3062a3fd40d4812a9c7721bc6a3825304923a640168f6500c238ec2598e3e9c7719b471d8e639be643343f0882f21be114c2678ff50a92398631b90089c7707c471f486f90de38ec7f04e5fa1e21dac8024e5d824a0f6472dc607038939667008ff49caf1dbc0d38f6490df08f476882531eca395c23284a910de3e7272bd0090a8e18dc71fc76f1fe938f616880d09c6f018424e8e371fc121be04c803700c219ac71d8fe1093a12cc7e38ff51ad61dbc3ed882b1eca093474c803521b6437c13f886e9c77018471b4e399c6a3c9271bc70d1e4a1c048018e3585a244d2719c03b007200dc74c8df31a8e28ec418870d0f4a3c9486682531ec938c67f08ff50e1a3c94700c2531bfb1dbc7b247ef806a1fbc1054df9893237363808fe089ff014491244058f3610143cb44fb89f617ac27f437381aa35ac45b801706e510be019842e9ad71a7402f80d51ad347f41104d6785ae1aac845405d80ba4632357c6af216105d687e81751bf200026b2c391081d358638687011c9d357e18383389abb09e433148399c9639043b288389ab719443714d578d92354604d827c97eb0fbc20a4ba98ed2394255bc6071a1d22f60829182885f157c217483787ee0f021aac35502d11c1602d858888031aa483d417582ea11940008401096e128c12b86bb04b220dc7188e2f1c6e1d9c71e8e3f0f0a1c1471d4837800220dc6ad8d631abe1db43b38d691ad635b438d87850eb638d46ae48378002015c41b8e711d02392241bc00101d63914720920717ea2ea2200c001080220dc6b280eb1c95223e02b8e80906f10040ba84651aa220dc6ab8d59156e357c44788bc956f12846b18763117b35ac6b687030f0a359a41bc00102ea10046a88ab71cca05d4000870d00aa1194722888f117a2ea441b8e4e9aa31004000908f000205d4200825d156e119472c8e65000240dc00084651aa2015c0438d610686428c0758e451c92372c51f88bd095a20d47278e4310c619ac01991a50e0e158c450ce4d114239426b0c4651d2a37326a8c763175203ac5fac0571c8a395445e87851c9d2ea602b8e791d02394a55bc4a1156e1c347244ab78ec620e6380870d1c9e394c41bc7851ca910060ba808708ca00041298d510802359471c8e5d107239cc25088371d1120e6281910088033544129817508ca00042008d571ab60d1c5fa8ba91abd10066a88175000210041298ab6880301541298465080220e472b888f117a398472f87851cc520e604384a11cb620de83e8e828803015423285890fda20e451f876f0802128441b4d5184a605d40478465000243f46a88d571aca356c5d48d5f24362fd63b28d6b1d2a38d43c28d6c975312848854ab79c621c043b28e3b1c7e1e1471e486f899e02e241bc7650e0e39e43b58e75245239da2f6c60309ed10063b28e8f1d221e143808e8c86e70d0c0b4417580020dcc6fc8373048a0004737883702ea0dcc2f680651ac2090411e886f1c8a100472b4a3b805e3a1a200c1cd02f610044f191bf145917b6700823d0e1a37ea1b9c175106e39bc1b985ed175209646ab8d511ab60d1c6ac817b216521be0008503156e28ea2f6c837000239bc0ba8373175209642f6850310de2fd412c8e3102f628ea5fac0591d0a440472045ed84b242fc7198e451cae0ae46fe81cd02f617b25d4c25706e52ade5fa813302622ea485e8ab686e743f41b98d651ab21c340004373a1fa35947378175000235446ab83731abe094c6ad852b22010dce1b98d6b0eca094c6ad50378a063732732c70d1c5d39666fe850322b135761a18e949a9b39242ba8e5282eb000487e81751aae01946b0824520ad05d673790fd1aa2000441b8d5d1cb242fc84b86f51a9a43c46b48d5f0d3a09646ad833f02ea0c7c22f84451431396682b8d65208a0dcc8788d6b0eba35a26aec00121fa40dc6b190bf08de357a41bc83721fa431473790b5000235746fcc24520ea35926aecd510002355c68e80011abe06a46a681ad1ab6357412b8d649abb01742c4876b22021f9c6b4886321e23574019851d219d343e1ea81c4906f20dc00082571a3921be02c911d1bf120de86290b51a1e00dc0b78e6f0002396487e8d511aca358c6af86910ae6017422a883710de189c73285c71aba15743b1876f1ad235ac1af8d5a9cb3431485a8d0f006e)) (q (ReplayFast.packedGroup 6 0x7ac0c98f251eca38b46f98ff500d2041c8048637081a261c4c580209d2b00ec681802900563a647ce868b09da1102053d0031c02029a748c2471bfe3d92700c03b1a063804747c0f91e493a3633e84a7059f010c1674e87a34a437c2fe854d1d0b137442688709d071a5c8d04e818076340c014824f1d3139fe81c90051cbf0c7472f4e7980e24262700c03b1a063804737c0ed1a8d399633b90de990b1a8c6424e5f8cea082a72cc1930101395e0788d469c7719dc84e4e37860e0dba719c03b1a06014411f8ed0823738ec08d4e0184aa3d946ff9003047e3b4434b803b1a0601441258e9904aa3d947198221035a0ad415f8e2d1c023702719c03b1a0600a43f691870102119445e8e331f8d22f601d8d03117a11b40218f9c9c6700ec68186a3068238c60708dc09c0301a489a4dff807606446814d69807603b46814c8589360d02217d09b21323f8424f84d3085e3fd2512c03b1a06090c40a8f65032e3fd24b8c03b1a0611cc2368fe122d63e7245ec03b1a061194239846d1c6d223e01d81791a05155e276843a80b3068c86c403b80763f8402c80ff1e4900ee01d85568b1312dc2a3403b9cc200ea2abc03b0966151a218c02d0512436a126c0330636082a0d6c05b068e42820a0c85f0bc9024e28c8f9d04023c946a382ad09f60a2426989f880cf20c43d2820a80773fd402c8f2500763f1c0a08e9900ce008c01e8039006e3e746f98d4708d2157c1448a2480cf3fd4033803b1f8e05041268ffd0126119423490c31f39024e7fa806700763f1c0a0824d1ffa3a6404986650cee3e742579210812709347fe8e99012616242188f9d020e00d46f9845b10621e94105831b0359024e1268ffd1d32016479283150126066c0d08df3067e00c433d820b0fb61f8406a882f08b63e74257824521a63b44801845f80be1a748d0445b8abe4692049c06300b23c940488245096a12bc7688fe11f3a017c34e888f006a370410580930fb510c6031845f0fce20d42c48f9d006a155c41887a5041610c41228ed100be1a7445b845b08a910c60cd81a10861162602c8f25095e19f407f80f31cca3f8222fc06310c61f742ab8f9d095e117c048820b033600c46f94557806a46942af8df3033604aa22fc063095e024412c819b08633d9418d8df2849b3a64218824d1bf910c602c8f25004600f401c80371f3a37cc6a3855f0512155a126c1a108ea1a4403180591e4a02441208ed100be1da4802824d1f3a12a422b424d849a157c2188df2849b00d43368557234a20ac06a82eb044105061268ff4812743741b9856f08a900ee03380631fea01647928093004600f401d8039006e3e7474c8df31a8e157c144845f051205042abc4811449117e2328a248127019c7fa80591e4a16240494141a1323ff2049c063012206847b28e0100c64262033c0591e4a38b42ab8d47006e25c46e080551ad23f1c03380931ffa128c1228c8501223b442b7816f04b20ae47b28347043a1fac8b881cd0281024e7fa80930d2638cc76840939ad23f1c22f856f0126431222fcd691f8e019c71689711b8201542ab8d47006e3fd402c8f251bfe3b4415c82210fce1fac4319171012602440b7845f1f3a22f40d39197220d117e229845e9bff38cc7fa4d699c5a25c46e085571a8e3fd47188d690ae6015401b80591e4a0ae434e8dff1ffa39fc72b48bd917a37ca72bc57308aa395c2348e379fc23e7433e82ce9bff1a7423a8dff08a938c671685731b82015402c8f2508ca38c47fe869108aa20ec3e58e3723863b4271bce311ffa38ce1208dfc9c63370425a80e91fc128fe3818f2492e3155c6a38e2d1fea25c451f8d699da209041228e32947f119451f8fc7094638dc7fe4a3f80b6026403085730d3a115441d87cb1ad125c67fa8e2d0aae351c030803700b23c94048816f147e3d9412082590736069c7688ffd1be61a4c08285031f8e168423a8573179e078c4b845038e06140a51fc061006e02440b780991c5a1dbc3b68ffd200a091433d8ed100b60d1c51f87eb22e238c435f4e578ae611bc22a4e318caa195c35180211f8e040c2b9813e947f47f410e424d849a09447194a258cee436c83291a48b13128c24e84571ff9155e02c80f31e49115e3868fe0835b09647b2405980b23962053c7011ff9024e24e8e3080b3016472b8ff480b306b40538dc100ae07d402c8df308ae12b425084b3096e3e747e38fe11ffa106c019866b147e20d443187dd219e28ec8d284cf1a8e00dc2ab80b901261e7c08b824904163a622abc27f0542221474c445784a63d940d680a71b82015c02c8df304ae09247fe8e99219a19b401887db0fc203544178e5f0b123e7471690df034640242eb85370c6e3f820d6c0a71b82015c02c8df308ae3f8451282531eca06b47ce803304923a6433b831b04161f6c06a82571ffa1a4c2c4846b044238b47e382bf0aae1aa480141ad944a094c7b28e5f035939961678d46944b11940538dc100ae01646f98ff504ae3ff423a86931f8e019c12982491eca3a6486687db01aa088415f85038cd2400a22bc4650a063fd4243846f1ffa115c7e3450384ae094c7fe8f6508fa397c7ce40599cae3fd402c8fc700ce12840f840599cae3fd40d48039047a3b4402c81f104a6018c12b82491eca0dc47168ffd1d3204ec33687e70fba140c238846b1fc2) (ReplayFast.packedGroup 6 0x127c24d819720f63fd47f087b30f6215bc43187dd01aa11448ce9005059e3a641278f6502fe040c716813f1a8e10bc19b8df2827f091c11c8ed103f200ec681802b0126158402080990042041c0ab8df301ae116c15a863f0441040e123824f1eca08e476881f90076340c015841b01261584448834709aa437c09f8df309a6040c022912f1a8d0b3e01d8d0300563fd4232919d200a091c35e85610cee38ec105845b1a8e0c546f980990e8200fc330871d00421874083859e81270134123869f0ac200ec681804b009e01440298e331c5a3b447e38a2505ae08e40398e310936125c74c907b1cb23f840a980990125091e026803b1a063ff41678e99048e012c027805100a638b47688fc7046a1aac3478f64848f0b3c74c8ffd0ac2013401d8d0306b23f1c354806d1c6239f41998df3004e10243d988630a063f8422b8f25048e38d47b28d470ede28ec7fa84951f39115e1ac8fc71ffa0ccc6f984570a070134354856100da39f4718803b1a06124c24c8708881300ec681819701023c940bf850886670b3c74c8ffd06663d943b59005066f0cdc39f41978076065c68143339ffa0b3c74c82471e4a0d647e3804d0d5215840368e7d0076340c19991870a063e740158197832e03bc6a343339ffa0b3c74c82351da21a4c199868b06b23f1c3f6906121420ad41a1839d009a1aa437d90090f1a196436484090782359e08483128d173ff41ac8fc7009a1aa42b0806d1cfa41ec71882cf1d3200ec681816f0b9a3fd43458f9d005602043d98863233a401434483370ede1d047b290090e3a06743c5859e8d1701342b0806d1ffa1aa4718907b0b9a3fd46fe8561059e3a640368ffd048e140c79243598076340c1ac80230056009c0128f9d1be6351c1678e990d1639841998d669cc30b3c74c868b1ffa3d943b59005066e359e45280b70431223e0358d6686b30b3c74c803b1a060d6476882331d1d0d667fe803b1a0611e41678e9906b21ec444780d5027639ba447c2cf1d3238b44478e611cdf3d9412388848e133e743848ff49cc31584034803b1a0601341bb82631c6a39ba447c2cf1d3208cc442cf25007603e468143598076340c0408e911d1d0b3e7fe856101760134376803b1a0630dc61c820100520d647e3805308f20b3c0358ed104be0b94442888f0101221633680290f661ec43ee80d5110a082c83083cb04d23982447c56100d2223c71642cf859e00ec1008561009a026471a825f1ad30b5c068435984021584026803b0d5201b483d8d691a8e026471a826504be359c16b8e5906b2035c30f81d8832f158404c806d009a1aa483d803b1a06065c716858d1fea38e40288ed11cb3359c16b815f01ad38e601d8e591a05065e02685611c6200ec681804f010238e40c08fe109323fd20bfc56100da0134354907b0076340c0cb817f1fea16347164e618d26014483090a1060a0f943ffc2c50ffe0eca71cc56100da013401d8d0301e203f471c8d469c7f18643c94e3180da19a2700d0ed23391c26013922521f61c226fcc7ab10e11fc640b87f10525373688782209b83194c8f847ef8cee1fba51fc61f03b51c7e38f83128e1b010c21d45038a061c342498fe08e0302743e6468fa0f6163471f45818d9209f22b0ce311b81155e01580808a13091c7b2404d809a0b3e6b48d46827b161c2c085f2809b38047fe803b1a060134232848b090a3f847ce811b8086155a053c11b041501367008ffd200628fc01d8d03014e01346e080511da2012c1659134814f14247008ffd027a3a6433682cf014e3f1c801803b1a0602043d987b110c61f7406a8885041609fc38187011e4a3f8480485611da208ec7b2831b1cbe1dbc6f990051fea00fc82b8df90c6e3e742a484cf21bd15868018e011ffa1a3c83090a1056a0df4180840d1ec9142601d8d030a1203ec7f04509814e3f1c01d8d03032605e47fa85611c5904f6167803b1a0639846f9813d1b82013428480810316038c7b282471e49142609e8dc1200638047fe8dcd147d04f67308df3008207e416780a71f8e10947008ffd0076340c04c806d0042040c88b81cb1d0e3a5404087b101aa1144284856f02ae04f47164e958076340c02780511c5a3b440ab90769d0f00ec0c28d029cc3029c7e38e311cc23702284c06d01a241ec15a86b10a113986020842503f201b404c8021021200ec681911701a20fe407c8f25037a4572718c03b01c2340a6e6c03b1a0601347008ffd20061ec406a82331da20afc83042cf814e3f1c7008ffd200600ec681802900563a647ce868b1b9a124c16740a7814e008c0218041007e3e7474c8df30076340c0298e31230e472a718ce011ffa400c80487031e4a19ac3f687e1049a22147b2827f081a0c0411d82b50a13418476840a78076340c718803b1a06029c7f08509005200ac74c8f9d09da2292284d0031c023ff4347803b1a06014c74a84550ade44242848507014e3f8404c80a5186e30e481b90451fea415c7ce8e8710621ee4040816f1cc2174a82bc4a5232d3a1e3358e86a08b00ec6818053200638047fe868f032601740408e2d0f6201a40688d6b1da20b2c51f50379c023ff40539005206e1da47fa50379fc238047fe900520061c0c3b58f2520123d9431b840d0f353a560538fe1013200ec681805310761ee474a808101f206440bc818503d2)))) (q (q (q (ReplayFast.packedGroup 6 0xbac149488f869610540b781ef157618148168383111d35ae36e86010f05359630085da911f29ac1788d65111e1b5c55e4d658e6e2ae2447cabd111e43524bdc737078e25ec410840307520e9c149832510121fd24bdc7f3100e25ea140c3ad05020c8a6a3c3c705e622541d4904a9a07100c1d383249873130c26e4c378b5a1cc43ba4a258a9a16b42bf497b85260eb419249778f0217fc55c488f878e22fc46088c510121fdc3d6840307520e9c14980a52296391c1ec811515161ccc192434b911e0d2c20a43b38c321e5a1a5c34b07662af24b8c85f0ad122f6117914487670d2c447816f079222f417b83db202a181455a83b3157240b40e286010e620e0c8258115074e158245ec88f069607bc55d489187d63592447c34b154e0d2c26a89e303d60a6455d4885871e103a2bbc30506fa1582281c3f1081d0d2e0ee834b0aee078c51685030e11219e29986288a072f3480a83db12f625dc302872f038a04540928b6f17a6219c5e785cb02a2140a433cbc90372184c2a687390ef217f42d6856910b620642618bca90b3083c19c48038f7e230a3ffc74d10f11fbe470877e8aef078c2bb47d9860a1ce42b0424f8bfe1dd4127877e8fa71e0411c84d68aef0d2c2bb8bcd0e622f4a2bbc34b03ba28b42bb839916dd1cbe302872e8f47169c2e58bcf179a184c09c874d20991c6636a84d68aef0d2c5e68577060a0d2c38c8bd28e5f420c0e2803f0156047c01047198e320ddc2ff85608e3b06ac31d4719822a0f6c0e286050e1307945e84561879a1582360c3e70c2604e43a681cf06a6203c3e946a987f60b622bbc34b03ba078c2bb8a2c8d1f034c6c2468b8a8618e231fc3c90daa412a2d1c7ad116515de1c98b9a86b7185406281ce869713541ad429987a60a641a54561864a202445f877e8a130e6c281c083036913561e983f120f1134e817877a859f0f4c17d82ce898b01ac01041378c9604da255c0f918b9125629b88c686b70f4c0ee849503ca290414cc0930c0a07141e983f10c321e6414c879308261c8c084832b06b60c4a24ac1dd08ae116e0f28a4088af0f4c1a544519186213c314442f8bfe20a220ac1e303d2278a204c61b20750ece36a8ab486b31ab48ba434da0ba0c921a5c3f10f3210521a2c5ff0e621dfa19bc3f108250cce42f8564859f0fb420a42b78c0a343a152c305102d0a1e4018858849f1ea445f42478d5a060a11cc81d118506fe45f87a90eed065e3988ff2831b36cc0e68e288317230442684dc82ff0aa413a86e2826f196437140d7844e0b6204bc7ab0a1d024e302906680bb01c4849404d87d60e44209403b837e17ca012c04d0ac2091c02e8e311f8e009434e8ed1047e090c79280d7031500960c6824f04720094026856100ba38c47e38093048e02ec01d8d03186e30e40bf8e2d012e3c94077818b04863b448c981f3083a1ecc3d887dd01aa437486d88b7221211541438281069a0d2c09b83b30f3e13143d1418b8ac200ec68182391c5a025c79280ef1a8e0264100804d04b601ac0cb4097809a158402e8e311f8e091c11f8255012e3b447b287b101aa04ea0bfc18d04720094026856100ba38c47e38093048e02ec3768c37187201a415287b30f621f7406a90db0416035c1e58f25047e095471a8ed11eca351c45b8221062e0a0c1a287fe81af01342b0805d1c623f1c15287b101aa05fc3d987dd031637cc083806904720804123803b1a060b940778d47013200fc06b82b71f3a1fbc0ce814b111e096a15bc03f21850a964428097849e00941238255012e3d920c6c05d009a091c34f86650d7d062e026856100ba38c47e3824703163d941218ed10d3a093c049869f0076340c61b8c39056e06340b98ff50d7e1ed433286491f3a1bec152817e856f01342b0805d1c623f1c123824f004a024c34f803b1a0602043d880d502fe1bec32486be8317093c11c8025009a017404982470d3e00ec681818b01021ecc3ee8e7e849f01342b0805d1c623f1c123869f12e108e674c804d00ba091c33f90d2804b01342b0805d1c623f1c123803b1a06008c014802b004e00947408e991f3a37cc6a38f6503f208e421186f5013222f47688ff50fb238b4081c069204d0176123805d09563fd42328093020638e4123805d094e3f8401d8d0300523a64125824e8207091c02e84a71fc200ec6818103049f03f4792417f8126158402682b505ae3b4409fc69d0441040e3d880d5048e01742538fe1092e3f1c2b0804d0076340c11f82551da23d9409d8e2d00d238d472b405d848e1af4232804d0d3e158401d8d031f3a00ac02e8f2505a209541258f651d3219dc37d8659012e1ecc3ee8e5f0416168c8024097812600ec6818dff0101017601d8d031f3a00ac20d824708ca024c026869f0ac202ec61b8c3902063f1c09f806b00d23b4471681f50d3a05fc3d987b110c61f7406a90dd027622dc110886708aa01747b2813706960ad415b85771fea093c3cf86fb09623a6426286c11fc219dc8f78e3b234a082c3978719012d065e16b888f01ae0fdc893417f88ca024c123803b1a0602040c080fd1fea12c47f0413f8076340c0778d471f3a040c7e3803b1a0600ac23280930ac2013404c813f1fea38e43d88d6b01a20b5c768413f8076340c12384b101fa3f82081c03b1a0600ac1238465009a1a7c2b0842500da) (ReplayFast.packedGroup 6 0xdfc55151ab81aa087a8d2ca5d027227b28d1c3bf07720cea8d0c0c9004126860ec89a102d1467e5148bc302622a8a8cec5ff0f012c6e58d80c114e52c5e36b8b16a3330c24010519787ae238c820830b0cc546561fd912ca16701948594dff8e6237fa8c9c607039144363ab910ca323181c1ec887b038a21dc111918f824200828c4c1c52312071a6aed0411aba0f028c6cbbb01822a8a8c5c3e307be2a8a8c4c03f0171460e1ec9181838e071401f9130a1030fec840517b86160f028bcc64b0c8e1d6a8b9d17316aa03045425173817e030c565517183b2076c8b6c06901a1459600b8168a2bb1f7410351598a8a3c4a8a2c061228144d62a28c011e2544be81a8206a24f027c13e511d8c420ff43cb510f8df2198a886c7530cc5442e0548c398a3e30e2878c6dd21e1441e3798b8ca2030fd41e050fd8daa14dc8178a9aa1f717c427b4a9b8daa2a6a878c0a90525434e40e87f8a19b04941ec81c8a18b0f640e25077841e09926a3c6d71a8d37f62fb8dfc8447001c111504d8c16413233ac67520ed38ee1fb8e3a85c3020c1704ff58a363fd227fc48d09fd0d5608683548f77015c8e141bb83761eea115c2f90455399601a8e64827f017c09f504b890647626b5c3cf1ad51abe2c786ae90bb109442e48b587de453238fc3c920951a1e883875d0eca1d8c7ac432f865e1c7a220c6870881012602488b4a17f0fbc14a422b87f61be4115905aa17b08b4030825ea16b089c8a2416b8c3205aa397c3db0e5d42ce03082dca13b0a041fe909ca1630bb4873504d8b52413206bc3f301ad42760ed8280a1330efc1db820f0555131616d82df0132131284bc3c90689423e1fe8280a0fb08c40ec43a5874a0e8c4384f9d8c2215347ce857c8e3f042438f506180a24182220c047088141e601a8677234941de190820aa0eb1d3445b4dcd8d3a017c06a8dcca0bf00d433b90daa0bb0054886424d8cee093282bc0710b3541560f081df1315411635386fa814f19d419080a6a06f40d486d502d85a2034a813c6a10f2d402634f916a901f203c41150058d8e17ca801c1fd03f60b620aec15702ba00827fec27705bd3fd62fc8c389fc30fd430f815f03b13f1e30f814d03ad3e7628787ab10d10a5630f814d03b10a4614a83a105213b467be8ce508da3ea220ac1e711990a96233847f19650a06140841505490cae3bc8ed0854b0cac14082a503ba28b27b2c733200d3c962c185f2957715342d785688e1342dc38085f2831718040c58d6a85030cac152828103c61c224bdc38312f51e8e092833e84331a2410c42e1872608b412d42dd85c20ef416e45db87b22aea1a5c5f908a2176a140c28106560a941a58f250f453a461318e9104b52e6e2a688188f472c0c17a8e810c0a2f4c3d18619173618ec3d78542973714645b78bd30e66186458183cb0c6e2f3439f85ff16061b5c8118f2d0dda3a3c18047a39d022dbc39986190796181473e8639179e169c36b82f5179a43542ff854d117222fc460885710be1ea43fb87a30ad22e6c08a83f7038a070c1db80a5052a37cc18d8b3f186e089c3a2836c9e4b078c1524ed190061e0271dc7591c753a66778876d1dd13a560a881b49d2319fc10c4e8f87f61e52743c3c705e6100a140c39905013a063028bac85030e4c19582a50696078c14046c1814a0454723428196062dbc5cd830507ce2f4c36b8779079e18141bb81b90e66435445c88bf1182202c42b881710121f1444d87a304ce09a41408325228e2cfc08a8519038a1c3c1da86ed1cfe02ec3609055179e04b430b83530e8a1e5a73fc2df04760b8a73ec6170b9618e2737c3050d81395e05281c097e717ec4144b0f84d20ba44564113823e1554089432b86560a941a58e57161e07945fe4b0f83ca2c3c5fc86d7079e0bd41a288c10fee39845a582691be622b4052906917e539861ea8e5987da417a72bc32b0e3b18141ea81c507e21e6430c871d0825031613480c5058925c64b888be9c77054c1b74e398c3218ea55dc12503810a1e06282c5050e144a195c34b054a07741954a9b8c021e02085c10b147b1c8422e445b912a458c3c0432b8656116a502c5bb14790cae4fb8a43012602941ea8605038a0f3c36b82f5153623043fb8df3112a281413383ed0f3218641e084130f260cac1ab8ab58e46359a54dc3451479278e1e88412911f1bb426f47c78f321f1a3ebc0a51569140e3eb8800854b0a9455d888f154e140c1cd81eb13c525de26e85e10c510a964478aa70a060a941ca8a8a854b223c5538503071e223c553879906962af428182a507da18643c9874506ee29ac36b83cf15360c14399877d117e20243d483250eea06241cd89e2854b29ac36b83cf12ee29ec13486d7079e1de445c88c10fee37cc052838f15360f941ca8e39151617741524e3986ee0e5454583050e6615841ea8ab5822a0702281c88f154e2ad4281888f07aa2a9a71ac3b9076a0edc11382db0f0a0db2719c30506fa0c8a55ac2e5111e2a9c17e8a7b1c662a2c4478aa707e20d2c5358269157a1b5c55a83d508252ad655e834b14d622b455a83cf111e2a9c3cc8abb0bf620a446090690fee02941494e33869629ac53d8269157a223c553831507a238cc4568ab50f322aec0f58607205938ce4478337154d38b62fb85bb0c5137fe2df87749bfb16ec2b44df384d2)) (q (ReplayFast.packedGroup 6 0x489c84c92d30c9a1b8a1b2c36507fa18840ec91c708262fd48e490c90d4e1bb471e86c9052a050c808875b0cc24b4c0e18089195e03ec8ac46c988262fd431090c90dda38f41fe922923763b8c1ce83d92082463c89a436587fa18840ec841317ea47241b286c9255e49cc13890a48d93104c5fa91c907fa18840ec836502aa0d8481d91c721921bb471e8ee3146e0f6492a904107821b2496942118422482290fc0b10246070271ed24d13ae4af44c54413a392432435383fd0c42104c1ed82f9238e48a40ec921f1a920f0404f8e3c8827104c96852b386c20e726a4c365256d28de51b92b316f134166828d4901b2370a209c3d508260e548e483d508260ff431081d906c2471c86492b707820bfc2c052d7a1ae31040798ca0a43f083c90f525b800e496a0d0c1a103b1033e0038005019d033600b80110199417682e801b01994b5654a80bf16614b4e065904484bb097412d808f0d7d4b469478300a56f0434945c723062522ee13486d705ea0f3c45d47f584d20c141e587f11be606e43fa89ed10124ada0e1c6070246070a0a2c145251541261e48379085e41248735233824a48cc2ed52cf952a077450f52cd94c2077456c52cb950a077450652c99546077451449e3872a278a963c15100c206d28dbc61f236d4b161ed9192862f1cc45c842c787960a0c18e8317058d4aee36b92baa5670ffc95952c3878a0c92960c6d70e3d070e05981c2a57f0a9c18052bd879212522f7c3c90f0113262f784c897eb0f545fa52bb8e661df20f8c4b303e14ae61cd8416a56f0dec19252b5800e005c0954b17962e303436c8b26962f1b5458b52b3946e0e1c50f52b1846a0aa205ac2110169400e00c801320054abe17b82ef168d494e2228faea44b0aa436286850dc5461e00c801301991bc637886b50e211dd63a685ad0ee90eb68c3922485830eb4181925305814ab600b801101a1224e3e58892a55701dc0d852a9847230e2953c73718394a9682083c105564a6439182130cc502d605a82a8a5471c942aa8312877f4a8c1df8b78a5470e0c1be8ba4971b03045c652a1861e0db294fc2f715614a7617b8b7886470c14191520fa41e2b6294dc2f9044e0fcc82d431186220f0294cc65f003e0c4a94bc7390bfe04642b0488587d6221294ac3cd15354a4e261851f0a25414e1f79052a52311942a34a3787060e1451b51d9a3b22ac2947d0c905a2471a902c2fd07da221239ac3f7240910461c784108e5b1cb439a8644877f0dfc5b542d3844e035c16e83bf05a542d606b83bf21694a3634d8220a5170c3485a528985a20c022c0c2d50b0122ae45f838511554a1e16d83b9081d4a162f1857a90370bf420b42c7903623143be42c3858e0ea416152838cfe0ab2940c67b0e7949fe03080d0a4fb2d8c05f8ad8a21f1bdc8875215a4ee485405c527b878e0a4a93cc2df05b601ac88b5277801e001405c4127842a049a5fbc52b0a762fda8ddd1bb24ed486e90d85c50b7e2fe290dca590b7a29028ddd1bb243549de8dd8ba4850b0a143be52758cfe19ec19f527385ee0bd4585412f826604bc56a52718cb219443ad526f8dae1e0a936c6810dc9204e40988b285a71e14169526b83fa07ec16d5269879e0bd436b889522c61df2933c61d0f2d400e0679002a4cb018488b42d385a60db2931c6510dc949860ad81550041497e01f8041067d1bbe01f86eea4bb0ff48e6525b800a0342692c62122e1160604f85809a230fbc8e640df81be344406c80e51a4949662df8c18a4af15542f9525587b204a4377525384360daa8c7c3d90c0e397443d8223231d49463988782a49f14ac80d518fa31e43124d7c9af13660082926c7d10c0e26ca925d01f0689492645c8344a48f0ce4344833ca48b21243db84d90bc615923c1c3cf0526458c3c15101860e44028f4d23b23d1490e1e78344a4830294834523f81521b74148416380d2058a91ec75b223948ee1e78d6b22c643c291cc74d0a9a16b409c857ea3b702ac15391db004148de31087d0a04f1a7c813523584e20be4155523385420ce245ec14f1179085e1eb82172411104e1f78412a46340545ed4e8f8c3a1e6c747522d88d633528a2c063228948ae29b84dca453076403481daa44f0f5c09480b1038134466268d1101e235fa06fcc4d187a037c65052238e760cea910c0370121487e8e29120a4370e0451b5215801205a2909c2ff2031483e0608c16a14f0bfc853520d85fe0fbc80c520b80720cfa8cbc3fb232d238e1fc88e2a41302c4154512d8c420ff4896520787921dfa902c7590f2d465e37c86f7232d480635c87768ddf085419c426f84de1bbc1624127824e0ce28ffc6ed0e8a44728fec3fd0c42475a8fbc1a503b147ce35c8712a3e3054422c85a0a3db14c421684daa3d707fc8cc4b3787ae0fe42ed8b37015602c42f38877234200820a4c5f5175901e60a48078a32702dc8c951e99cba2f6a8d0c30911c5032e06591a0a3cf1e6c8e451dd8b1e174a127c7310b7e093a6b2cd650472442a8edc25d00ca09928ecc0c117c5475e8e685daa26744cc0029130a39b076c04c917090b3049442c51cb8c4240ea8e1c1db013e45c28e0c73b067946f60908129004146ee1c3837f1451442e30086dd221546e600d80cea36f05740ec44c9899245c2896c89d00d644b28d8c647241146be107833ea35b) (ReplayFast.packedGroup 6 0x21fc3db901f0aca1dfc3bd83a309a220626a5c3f90c42471c0ec8143019534361bc840290d721ac4584c5d8d4645d24b8c42f0e7225c2620c6132471085e1f38216828b0e4c0a24675806219d261dc02900010dce0348372898b49ac262432b87920caa230c58d08c130b60f0890698570f3c3bf40dd81be038c06e80eb188103de07e80f718751186038846084f709ec3654a3793c6331c51b8cf086770eec1da833a97ef02a40c54b8d802e002405c42ab83f20aaa115c1ef04552c6e1e891109623027c1e04a6ba37a07124f1c9e31f1211b47da42ab83fa0aaa51bc46b19ad278e23c84851edd20de92f9130887720dc21d492f8b6216ec56748bb987e326c07b8cb4906f0f64094804303811fd696b90d701ea03fc61e47d587b247ac19e833b03f246f227bc60709ed1e4688e83fd087e07623b9cfa71f9611e4671475387ee1d4c95047658b861d92039c07304bd1d962d885bb14ad1d0618388368e4716c42dd8be68e2b05342e6859c8dbb0f64820919907811b2632986470e751a260fc81ff0d111a4e2dd8ad28d1319843279222861f170c18744ff94d616f453744138bf617e42fb8c068823188c88d430f8b7628ca170c33d0e360b3692391c08537182c2bd422f801e45920c5c6dd079e062a115c1eb11bd085e3098139039d083e29791f283ef197c3268740821b053c117837082132ad41e04055821a015417281f7255e49cc1fd900307b609c41e081092342083c58882172132446c1b292790732465c33c91da821301540fb92af07f649cc086929f053604243c987910c12187437682f7174a2f8c8ec8bed07ce04e40e787d50f564a4c9184109a55e0fec93983db04e20f0494c929d04560b9480187232516042487c9193210230042a286f7221e4a9434082f723b22fc45f487391b5d07de02a82e503ed0a6e1fb805505ca0a6c93983db255e09c41e0830f01ae4a6c113810d20060b842098393059a0dc4109814f2372443a170c3f700aa0b9414d927307b64abc138929b0dee035c086900322360b34109910d05ee262a166c2e1222e0aa214dc3d50821015608680550536446c1668e5d22690b3602a82cc866f078c56a42cd8e7e0c5c796412f825e467a14dc05503ef0f5488f4055821a01540fb83d90536446c1cc8bad0bce1e4c1dd83fb24660c0214dc3f113c507de02a810d05360fec17c82fd0f220b44166825503ee0cda209c10d22350cde6e48dbd0eba1cfc6e342cd80aa0a6c1fd87930c3a1e44166810d05f20bf415a833723b22c6c34483831ed61b24950841323161d349608c1e866f0fec3c882d1059a0bf46ca8dc9077e1d941b68dbd061e24ba14dc10d053645cc1809015021a034c60085451b610a6e02a810d07e20bfc3c886ed066e0e6c45d4055821a0a6c17e805509fe0e6488d44ff80aa0a6c17e82f9021a13fc0fbd1d916361a240fb918b2582483a0fbc10d03ed13fe17c825304aa1cfc18b810d1a1a400462e80fb01da1bf451b8fe91a9613c480343398df21d6a151d06121fe13fa0fbc3932235015614d82fd05f2043488d80551cba28da02ac10d05360bf417c82b50e8a0a8c8ec8b1b0e861a241c187f5231a462c201881f1046202c3d4887900aa07dc35983170ee507de18283830e8a1d0c201881f10160d4410d8c2b185a205c13681f706723d8438a869304424b0435b87e713aa47ba3fac10d05460bf48ec868907060be415a8753044e1b2619c9281062e3da2344cb8d15290ce6086911b02de2fdc047826100921a2418b8ed51a1a40047d286930d910a8e17e810d0fea0efc6ca902d1d1e104c8bc833922563da439982a28feb043417c82fd22361d4c113892f17ee023c13080490d121fd46ab4bf7821a151c5fb8fdb0d720a02497c10d05fa092c12b92811aae0ad418b810d223605bc76a8d0d1d361a5c014892f08ca14ec2a38fe88feb043488d816f056a0c5c76a8d0d20023e9434b86c980561ae449746898d121cf214dc10d0fea0a6c12a825307320e6c364927d25aa1ccc39f80e11a191b26086873f0d92355e18b8c5d9b8e40b480546c98e7e0c0418b8d0d200203b46a586fd054e401a19ccb99183e39bc56c4317862e4a9c5cc43178e660c5a14dc7f5021a0cdc180833922e60a6a19cc3db024a083c1b281c10f460ce491380ab0e361cec0ff83070612191c010875b06c7020c0a881ae85370cdc08686c91b2a0efc3a9829b04964a046b68dc7063a0a8e5bc82a183c62a5214dc7f5066e0c04364829b1b2a0efc6de87571b2a1bec324912b0ed6371a14dc3371b2a0efc3a983db02de37141518465011e317414d823f04964a046bb8d6d1b8e1a5c014831d220e24ba14dcdbd05421bf41b1829b1b851fd6086911b021a0bfc19b838f072a1fd430e90c10dda22ee9659129259e22ec96647f587e20f543fa86a70eb6196439183c11aae09f495a81c08feb0f5408690c10bce071c0e280a5022a4b2c9649129259e4b341f287330ef21b5c3fa433787aa0cda682c38f072a0c4a5fad18720ba198a0b2c06902c90a8e2a382a2946f2c5c60085450dd23f8a364c10d01a50a8e5fb8db0854309846de82a105461bf46824413974a078c55140cd819a058a1b2c91d03c6262a097c12f234904361fe862103b2471c2098bf5219247241b292af24e61bdc16a83db202a41041e08d49021a))) (q (q (ReplayFast.packedGroup 6 0x52c4a38423084a12ec12880010cb619343738197001a006c04782570172245c69e88d3051e0a2478548df8cb6193437388de928f003400d80b9096e196c32686e704fa1bec49ccd3b01da339a48bc1971f9a3c1c37f8fce91a7170c46949079fae3f7c3b58f4a84fb09f43e8c19709bd1e2e238848b198514b62ff854d023225c200fc3ef003e197c13889068a4314844d4852d132d148628d8521132509f6805814a832f09f40cb90030456052a0cbc78b032e400c48b478b84fa065c3c587d10c661e6a46fcfe30df724e44a386d9137113de37284f68cab0e6c8f0427d87aa0fc446f865b003619541e0827d1cb2006c32d88df04fa0b548e39003119a052a32ac94f0cb6195417e86fa929f0fc400f865f1a0a478246fc8df07b60fc432d86550df609c41e0801f0cbe341434c492383ca248a46fc65b0caa400c0a5879b129e237c37d494fa0061e6c0cb89178c420ff40ec91c90c42253c8ee49079a0a0f0247cc2ff20ed237e167822a8a83407c3bd422b83de241a0fbc2fb20c1065e11590030296196c32681f703ca244c48785bb0dc6247449186d5032d07de801814b045623344778607202a2eb43c581f703ca196c32686e50846248c4898dbd11f108ae31088ef0a82400c2a283fd2006052c2128423097612e4047825704b247841154541a006052c46f900b0a823e644c9865b0c9a108c48e89a50dc6371c4cd48df9f320a0431088ee882b245c20a88de922f07b461648cd83ca07ac466490783ca241a480c917122624042d4854d12e111e623c8cc492d32134441494fa392238681d88e092830ff4310801b22e123be30387d08297271432d864d003e0054006801b029626bc29b89d7123a1b8c4d983648297275c0a5898b202a250417a88ef138a39744b4873703ee41a4052865b0c9a1b5c93486e51e4609a44a7491d8c9a197c39d48ef93ae23bc32d864d0cbe077448e92370c42181c92686e31366271439d853706cb1cc42a28fde829b1cf47b2414b92e60d944b483ff0296193432f814d123a415439d88ef024a1e6c6fb414d93ae0f2491b85f512e61dfc45f885f0c420ff40ec814b138a41444e7814d03d223ba4b9ce2b13ad0d961ff8365138a275c39c85ff02960e0c84b8561117e0c1442f897320a23f844e74f678e6e4142715c7311389253e17e894e8297052c4778e2b12d204644e24e2b822a052c47790c50c0e07a40ee898b123a003400d83d50382483405c4def8b461dda19ec3d1067930de37d911c91c3195432f875b0fdf0ff414a41a595361b54460884d09b5052e3f7814b11c206948da8364933f1cc438a48e1822a1934006865f003623844b48e5d0bb61cec8d780b891c31fbc18a86550cbe0d941fe8621052a40ec4e789730eb61d344eb864d0cbe25a439e873306fa3d9a3f7c11507aa071430389b30cb6193437185e7249a271421187ef133e10b429785491efd1fbe08a83d5038a181c4d9865b0c9a1b8c2f3924d13ae27148f2865f02961cec39887ef1a02003400d80b901f20bfc79147ef896614dc7ef414b822a3e644cf814b011e0e6c0db414b82960d9238ac3c90fdd10a61e688e1085d052e08a864d0cbe3fe40a5898b072e1cf48b989c482970ddc08a89c513ae10942148f99133e1c544e7864d0cbe1cc484b873b117e1ea46f785ad186e052c7dd85791c551c5630f8714a2e70e4485f8dee9ff33e644cf8115201d37be4b986550cbe108c4e7875b0b5a1d347fc8def0ac63e4219ec30707160cf28b2c30707160fac1b551598a360d2a89ad01f085d44ae89580ed01f234a2895cca701e6310a840c0db01c2310a68bcc5901da345a831c2fb20c5371e36a8dc69fe31e6471c49398daa1b5c49c4fc38c2e16727ccc4650caa193435f8ff11f8644ac8408f98947f0fbc51f512ba5223f0a87bcefd1c8a0a3c69150ed872e2c6a830c3ed21ed3f0e7f8842520c243b4234848108f63ea27ccc4231f8611a423a8f989f8710942118f7909023f0a88dc61b220f181431d50ed884a108c8768f71090e3db2876c47508de3df27f8c423220e3fc483090ec9fe341847f850ff8516417a7f8d10708ca3fc4235911a9fe3119487f8ff0a2530fe414a511f8bce071288dc4230a8e42047c951118d2e06b2883c4250d7241847da42d387ee0b4a87fd0810a8d43b68768f7b08d63f2a876c47108ce3e2286bcfbb08da3e3a4f1c9e308ee12342418f70a18318742f950a588d211d4664420d806a08324d9c9b30daa275a84cc48119b10a9e27882a70171400e3029002a103109c214862f20cb18d42f9506188ca417632a864d0d7d1216242922c9f4b3e0c31b8fa4a017149c29989a8a00718643e850018ac610d27fbc61b0c753fa67f480f901ce31527f4cd8101c2328a7edc3cf0dae17ec3c046818d0244aa76ac6711da93dae30c854695771ebc31d41418a9a050455d422583ea1c5c1a786450f9608927b0c107033e05a27a9d0ed239d155e24285569dab0a2c86d4e9b801e1332355c69f0d56097a747c61b07de0762106c677041939be03080909c7b1a543ce4dc9863a3e0a0beccb702fa31c26dec6d71b79371e7e68fdf0aba3dfa6decdbd200d083610684349b8b00047f4831d1ea5370e01a8e5f20ca10d26decff70aba3e7a6cac3ef236d35b687292069aaf16ec39886010ef215343058e2d10fa) (ReplayFast.packedGroup 6 0x2462462c97503c6236c4858e8111f61b5438f88fc912305344a1865d0cae193c330889112960f6c80a86e312fa1b544ba89191206236c5fa80bf1d021cf446a8dbe91230be40a641ff8cae198491e414d92860c040ff8891118a24ac36b864f0cba1b9433088cf029a2552467c00b03fa004c00c89cf0dba0fe446d48c5918a1b5c46789cf1a2d233e3278661124a1cf44e483831ed2078c0f488f5119e0fe430d91f722352316327865d0dca19840f181e9118a1cf446a900691930fec4a948c5801607f40098019139e1b741fc88c8912307fc4a18301251e24620ffc9430f36250c18082e51c7207fc00581fd002600641fd86190dba24941c1893b08520e9c1ef83e3252e24a447a903b119d1df645f88c510121eb4681431f87060f2438f90d5074e0d320ffce390792250c180864f0cba1b94172800b03fa004c33080190dae0fec36e873d03fe0c7c46a877d01ea03b44608fdf1a02226c31b82530e263fcc3b78f62863f193c330873d11aa35120ffc64f128638e433081fd00320c041fd801300161b7439e81ff0cae224430c86d70cba1b9417280a5037a0c7c0fe80190026002c36e88d4863f0f240fc8e970efa37c40f18b3712920c7c18d903b11f938e64a183010c9e1974372892b0dae0b94327800b03fa004c33081f900320fec36e90410e7a25543998d691d2e230444d8e391a8a06f405c8df106363d8c12a82531ff6340435c80fb0f5e3f7a71cc0f501521c4c7ef897d0d721eba4e7c3d9024a273c2ed468987b21a2271bc3830e2938ae10992349c1b17248b74e018d462c46038907a83a3447c0ec40cd80d2033406881d11621029e08280a68f9b027427187cc9bef17ec39990e51051375e0158f529b9b00ac2418e008013002400281689b8f492c43f491d8b52247227cc60709f136f601990009b2b11dc852448588fa1212341c0511d050b1e24e8682851f0a3c16349a1a4522682160c3a70581233672e88cc9adb08bc90a490187b224026b4c3cb2575357617992c09a970f3c87847918c421e42093c399024d34ee69d82e5055534f61ed89748d130e643444d3b928625aa68bc1e9119d2bce1bc83052585261e0ce8af292a718643ca491992a6240c0f7891892a707940f1898692930e0c1bf895291f70f8c1ef83e111f610244a44d138bfe1cc42d68d6c92c325844944d05860a4a5a634c3210cb5318e3a68e0c857b0afc15e8ea0985b12ec12c84b88123195c32781fb0016004c0fc8091136b1afc12f497587fa4102141c283102d25ae17b82f51255250e1f88c2c926b25ac4a186d5126925ae36b86d91369258636b897491ab25ac3998960863f07e40c388d506360c7c74b4c2d87aa410249ec9d30dae24f20c4cc2d0312064c0ca8c62985b30b465b818718d130b60c881851bad2e1e0c881791c252cde46088c50fee1eb493d83a908052bce30d80130032432c0ec83f901a12bae1ed80b885571974327901507b61b8c1554ae9a102345a535c1b90c2a130c74249d78a7e45424e7c00b0032396c05c49c9924a1ccc4a149c5a12a0b8a4b5c96b0e6e27224b0c73112c11b2e1dc86ca81ef032c8e340df8d46480a06ec0df01ba03dc62980ef1a2526e64dc8f570ebe3d8a4dcc7610ece3fca408c84f102126ce8528cc2935f04e41be874d07ce40fa4d4c7790bfe1ef24d2c3f92299266e3088525088a14524cbc3f900190b9e17390e693270454862498ba0de38b24b9c3ed05fa406245ac3d50c0a452c45a81c48ea31d543a88662916b3a3c49188b492e318643cc83f10f2521de30d88768f1f18743c7400d8c36453400681d8929f181471c49478052014481b90a09283022c0428020926701ac6b44923813200fc00644f9886e02cc27c491d8a9a182c2be49178d4e20ac06a90dd1b9a196457441038e821d6a006c00d0205244e0068d4a921f00346ca4901801a29aa3eac00d0fa91b7600686dc91df00348de48e1801a498203cc00d00f1237e006910e91a700348c748cd801a4642065c00d019522460068d5c8fa3003459b47a3801a4432262c00d09891cbe006872e82bb00340ae473b801a4452331c00d0cc5008600680208e07107471e46fb8bfe25c232dc65b0dae1b54575465b970e1b64579464d8cf21b922cdc6d7154907260488039039113de01c80630336024220ac3f124cd08ae004917c82970edc0e2401590be212a006c015001a400c0a584f704550d9617b8712832f18643c74015801a400c0a58415032e005200fc3f70f29006e30e859a802b43243cd800d8fa2052c00a81e5001a405448e84f70cb6193437187d1029614f44918913121e1b541b240158fa2052c466800d07a6005400d91c701a2007c34c442787d6109a373c3ed05f6416a32fc3d31cb1109e1c58e36801b109c3e8800d0c0e197a006c7d10a8a003232fc14b246e2332290c3970f4513de0cb911d0c422382213c00d0fa2052c73083d51282151472e860711de071430e8115124617ec0f28900884b20a42d8845088470fc48f0427d88a23f6a006c00d0cb61934213842309ed09461ea8890801b1f440a582510a4209f432d864d0dce1bec128842508463eac7bf8fd708d6264c499800d003602e48a4427da0ba0946128865b0c9a1b9c13e81970cbe1bec46f8fdd1fae1c0c39d8fde8e071dac7a5840d0e063c2a128c27d0fa2)) (q (ReplayFast.packedGroup 6 0x144648191c701761bb428888cd1375144620e841f0a461f4c288907310791e468e38e310f2122be81387b48e171f4c4df41df921223340ef83870706258c247ce5d11d1077e1f189030d72106c20e870b0e66077c41288430a76123a0efc3e3202a3a1c0ef89271cba2342385c3c90d72106c20e8777115222bc459901f10861eb4871848f0e16100a484c921119a2442481c0970502471c8da80690a5e264480a81f91262268c57b895b05e61ccc36b8d6907060c7c480cb37022a029487748418c062aec31c47d38836107435c8523091d1f4671885a08c9f0f6c84180ab038a02c432745d988361084217873921e9124620d841d00fe1242297c7d10fa617644e586b9083610742fe85bd0a5e123c420884a8fa31f440e588f5812e0a022ecc41b083e17623e8c7d111ea14bc2fe89ca91eb1f4447a8097134623f44a286d905e6212444c820e91fb181447dc3db210602ac0e280b107fa0032297c097134614bc20d841f09ae136436c80a5210625123e8c0970836107c36a860107922a6c460884d0fa2135a47ac0970836107c484852f0bb22482477c5bd12211f4e04b87d18a5e1ebe28e89948bb30f2430087d0812f1ebc29f85d9012e269c3e989be812f025c3d7853f11de0ff44db861b0a32106c20e8605238e46d405d88eb126e1ba48c086d722aa0f64376895d0f2e1ccc2318fc522a63dca477c5d905ee025c30d87af0a7e146420d87d307fa18140ec81db11d625148c080a90db20f6426d896d10a20e0c3d687fb24f60ea41e3840291d718141ed908311c3002c0e240978f5e14fc2ec8097121a24843e9c3c90c021f4a3d7c0970f5e23848a8892091c31ebc2e785d911bf07a447947af8f5e169c2e785d9119a17640f488e88fa7106c20f85370fa31b543e947af8f5e45442ec809703d21f421bac2d706e921c6183838d1c751f4647a88ca8f5f176404b9151122a24442d688cc8e7b1cf4432857c8bb3025c2ec87af120a18148a8898f1c1a169c2e791c7236a26144c188dd0a5a255c1ec90c50016452a3d7c6050f8d1c6639890f48bb314fc28c80970bb21e644a7841b083a129424c8f788bb3186420d841d083e263c4bf8981120a180436a83fd09ae211c42690731182181491491c701761444379894d019220a412e89568657184c0dc8421083e16bc4d4832a8a1b1b544d6432b90ca1f4204bc1dd10e20cac3d780970c32235204bc609012e14ac29b89a6812f06e4210841f0bb225fc4d3850d012e26a442a46098c2a239c38e89808bb31de40dc841b0842107c3008819108e1c62195c87107921ebc20d841f065618242ec861511aa269c54d86d51182213426b851922450cae43883c90f5e06e430c88d511be108420f89ab0c021b5419548df8ef2108420f85ff11b7206492448d58c064212438c61910e1223e3ac85a090e3078c4c787990f5e441a286c41d083e223c28640978ef206e4210841d083e26ac4dd86010c2a030404b887091a7179430a88e6919b106c21087310bfe43d484b47af8b4e17242e781dd0f5d17962ff85e4918b159c08a82b6916b1cc42ff85648bcb106c210841f0ef21cc4199c3330bc91f46210841d026215f23d7c1b90842107420f88eb11d2184c3d788650af61d144b888dd11e61de484b85ff10051ebe0dc8421083e26a447947a387a2440a3a8c34f128d138633b84831bad0e26270838921511cf620f84210f791cbe1bf838106fa284a36ec05f08d244e48d9907881af0be406b46898c3607f40ec4031806a00c2331c2e904d2442c8698d4a8aeb15d42b88e0e87770eec82746619c1e38642b88e128017002c491465d8016250232bc00b0ea1193e0058996801b002c00640f7801603da279c00b11690dce00589128557002c487425d801624020ffc00b11dd07f600588e080f3002c03c41fb8016237a0fcc00b11a5068600588cc8197002c065415d80161f420a6c00b0f45029e005815c8123002c39740678016198a010c00b004100c683c867700cd007602d91d08033179c0ec40138062029a005c00b03de0072005c01d0d1234ec3118943131a0534327800b03fa004c330801907fa1b7439e88fb0f363cb200ecd3b05561a2430d8605029a195c32781fb03f2007412e8987038a07fc1da91f70342275c4da401d8c9e198434486050c3605344ba83d90e7a46d48e3865703f6004c00e81f90122119432e91511c1a231422e8e4703fe235427984cf1de239447538e6520f620ac1b98f008cbb002c00e853f025607fa155c943029a197432782ab0dca24f43cd8f268d131a244a188da8d1323f44a1814d0cae193c0fd866103f20aac12e879b0d120e4c302873d11aa25ac327865d0dca053432b800b00263c8c49a8961120639f429f87af0d7e48448488f1f1de211ac780490383f60534753865700260074330816d0eb6382c1a78f2a91fb193c33086890e7a053446a8d3b1e5923ee399895491eb181473e48f18dae149c2fd9022919f0c7c3608b36918b002c00e85cf0255228e36b902288a317ec228842e87af0f5c3a041ff8c0a002c00c81c515d6391a0a6c14d128626340ff81ef13a507fe4a188a307f641041ed814d131a078c0f4891f11e2471c3f78409251207fa451c14d1286263418081e31a7a247a448c8a30be505360a6894305ca22441ed9015119e0be446248cf92ea) (ReplayFast.packedGroup 6 0x18544de41398a4e18a200ac13903be144400a81e70536182c195841b083e07bc4bf85350c520d2c43f892d10920f6c72b84d88537079c28880970922270a0f3c0150a220cac04b841b083e4794052829b1362079c19984d883cf025c0f389c2853700548f2851106561de414d832b09e2107429489a6883b10740f2890c883b343c2f3841d083e14941f781db025a02ec7ce89a689e3182c8f280a50836107c297429b8c16029420d8421083a107c4d5853509b2211c42b88190afa06e40968608802b1444195841b083e0454092829b09e2029400a860b0a2e26ac297c5350a5d145e00a860b0656106c21085670f6e21fc2ec85ab0c51005604b89c313620054199c51f13790a6e09280970536049419981150656145c0f789828a2f182c20d84210ace1edc43f886689e3049428884f1066726ac199895c89e3049404b84f105370a6c4e144f1a0ce179c305853509e207946ab891089e3025c1f781d9025a067c27885451861144604b841b084210744db89d50a6a182c2fc8511022a272c2b3801510b602940548857128a15f41ed812d03de07940e3898f0aca2482288c09713aa14448f285168a23025c4ea85f90c1614d420d8421083a107c05284d9108e215c2be812d03de07944c7852512410cae04b85fb0c0226c214dc33312cd079e425885f0e15077e09c81e70536181c1958911038607bc4c181df20cd0cae0f3860b053614442fd860b0c0e106c210841d083e39740e181ef0666255c47f8d0f20ce0454056832b12bd144649089cb0a22145e0f7898e8a23070c2fb86070836108420e841f1a1e419c08a80ad137e0cae2b380790a52216c8df90730176143a14dc1e503cf025c4ea829b0656246c0dc89c303ce39744b3432b8536025c72e832b12cd109e1fc80cb03a90cce2ff85d88657025c210841d236a04b42be8865226a270a14dc0970c2226f20f3c7790836108420f85ff0e720cca0efc0ad00f246d209cc1df012e23b409c85f711d104e604b88ed083a108409c8745053641ac440860b0c52149c473413991e61de42b781e711b204e4096816707fa144209cc779012e23b43058421083a1a2c2be81390a2d079e3bc809711da182c210841f07ee1444096832b119606e40f387bf11ba230c213882911ad1a2e210841f10ca1ef40dc8517a36a232a288c09711da182c210841d083e15f4288886903721eac4658621223a076c37680bb0a2e239a304c525122114be29786288acb0fbc00c452f92d213620efc1eb03be025c4e144f18ef213c2292c3ef0032343a0efc1df012e14940f5891a8a4b025c29291b5238e01a429789d510be17fc2ec8731117e259c3bd81f90daa26c2297c0970e162752292c5f703da182c2b7841b084210748da91c7025a2474432906b0f6e22042b385650c52045408c87270a4a479468786070a5e16ae299895c8a5f0264034833d00120e543ea45258a522602248c097119a2622195c12d2369077e195809703c2275200ac41b0842107c00a40978a4a077c4c781df0c1223742978097083a12440dc89051d021e444ab87390e7e30ba248c52f0bfe1de40ef8491130a025c4bc85ab0d1624148da812d0e7a1442345c52f0922077c4c2809712f216ac30985e48c131a2c297849103be261404b89790b56106c210841d0c1224148da812d131e17fc2b3885b10ae15f439ec61113011a2e302852f03be045408c90c512ad1826297849103be2614195898e8a5f077c4c185258922025c3cc871d0baa253a278c6010a2100562fe84d9002a159a248c4f10b96169c30485250e7a14bc4d588e5092220fc3db870b136d14be39e85250d1613c42e585a70836107c29788e9092220fc4248093014a136430089ca8a5f1a2c27885a7083610842fe852f10c22312297c5250d16106c20f852e8e7b1494304868b09e2169c04b841b083e26444cc85fd13461c2c430852f8a5e024a292c0970c1214943d789908a4b18242988525134d182627886090b9623a434584f303ba2442385c41b084222d2304c6090d1613cc27885cb1242077447946098d16180c6878115202a13cc27885cb0b4e106c21085ff0ace218442f8843117e1c2c47a8609092206e4469470b812e490c29d89308d171a2c0ef809712f2148c4c0468b83be26040ef868b120a13c404b897907fa1e448da858f23921ae43e9468b89e2077c4c185a7037218542f2898e8c13232c2e2849089e313c404b86170c0a1a2a297c84d014a1362278c61703be14bc278890503be025c4bc86170d720ff43c887ef115e171446e44f18c0618e42798841202a077c20d890511ee024c49084ed09e223bc36b8f8a8a5f405430b86030c7618e428c81df083a107c0ee86090f3223744c0892d1d0203044ab850f10aa407c6b4898e8a23108420e873c83bf14bc0ef89b703be14bc48189ab0b7a23320efc5110c32180c0ef85a70c72146448185c50b7a1ae480a848f0e16234446b86d71ad240841b2470b83be240c2d985bd0e160ff414a89c08e17078c488451183be240c2de89ca83bf077c46f8511108a1eb40ef9015128a0bcc1e38e81038625b41c190b1080625441f18373124114460ef870b1205077e0ef88cd12061ae430c809707fa1e4428890c9115e1f4c29189ba915f106c20e8fb51ede19f441ed0270d7d1f4e30c841b083a18dc7b688af1f51))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fe20488731aca18fc1ef822515f918fe74082250c7e2bba439cbb90daa3a041ef871f17151f4e1b98be1044a070c5848d6517b11cf645785d98bfe1804601452f802e0574740852f06021cf40f185d90fa6212e5498d5d14e1176630c8e8108120ff48da85d92452050c425841b1c8e1cfc0c5819b1a5603b4655484b9096216e6ae863f8c7e2c52425cb2f17062c3c577473d8e7a2d12297c6191d02181480a90131096078c92e87d3159e14bc549484b9d022d145bb8bd9079a216c24a418b8e661cc45c7415d82ba0ffc0c583379cc2005a0aec15d10e60cdc439884b002e0dcc609886903862c8c6b28c0890e707bc0aec84b02ba005a425c84b10e60cdc439884b002e2d7c1f0862120762f0c4598b23161e302472e837f172a10a460c48b38c4240ec5e191c7236a135c60c9049172922be2b28b8290e707bc42545d987c21762434c3db243d05765f681e5155e2f84294815d161235945ec884383860dca0aecaaf17c218340ae886916ed062e425818b1085211e8b1889490872d7c60c85ff10e62c8c13487312476302483480a524dd062e0f2887303162a0c5388acf079e09a41a28847118241a43fb80a51129062e439801707de18848da92290286062c327c41b20d1062e8da8143239644b41ea83ef0a7a471c0c580792262027c8f285db10860f02269c6530625062e2fd812323ca029401b804109a62d645a78ae10b761cc41a585e10315134e2698b151806193c134925089a72c3c58e87310daa134c359839b04c121ce26a801690cf0bfc8f0484b802e2fb45a288671612212c5ec8e5d16ee2f84306852910d32f9c391845090cf2fb40f28aaf002e40545ec8be70a6a1c8c5f0860d08a22ddc8da84d7238d216e3798be0907f14ec8f9429f85f643b2001c003107d0a5e14b829f0781212e3318be08a230f4c2888016908f2a0c5608b0f14e1211617f86548a2346d40a183ef0c4248a48e391cb0a22135c39d91cd07824794421cd670fab4a2c329c6530cb230da3dfc1250365193e36a86d71629144609180b123c9005e288801714be07a45f781dd09e62b5a288c0170faa14440f189eb0c9e292480a89fd05e20f248e391b500d207e436b8a1d0f7e1ccc1c189010ef9193e32781e313d5193e302864f11f627f2327cd6514a115de1f18576844b18143274015802a0892396c0150e5920fe00a8872900700548f74645802a19123cec0150f39000e00a80028f3f00543cf47d583d214423e9c3e307c22a0a1cfc0c30de60e7a3dfc3cf068a295a288c511002e042c51a47bd8daa48aa1cfc6d50a6e0bbc463870f07420e7c8154511802e042c28847af85fe12423d5c0a520251e0633c883c8a2314443c046eb8e1a1bac723478183ba2aba288c0170f0213cc5f0852b134a186c1fc81d911d62c241e780bb22aa1bb488e87450a22093c5f3451189e60e041c28ba316ee0f642884781802e13cc5a284f311fa1cf65848be10d171bcc0619156802f1a2c00b848e8d17005c0f581ef146917661ef8b388ad7183460a40178ad60fbc00b8c1f14ba18842ec8b23236a48a460c85d30b7e1cc417f9019092247845ca873f214604646f645d987aa471c8da8c131aca1a2c60440178ad6176400b862103d614f45288a570eca18343988e2d08a221fc50e901f0342438436a8a488e171834528468ba0d2181c4704627879e23c2312c5350695005e2b591c70c420fbc8da83d522e247340038017013e08bc8f28741025518261ca88f88bcb170c1c28df6820745ec08145d983d6297a2d5c2fb072a2c6a2bbc3df154115ae2b58a5d03ba2b522b5c1e503d627aa2b3c5ff133d15963998e368a5f0e0c214410b856e024c302861909be25c43e387cd021617ca28bc6d71ad21ccc46745118c0a452c0e2803f0a1b0fd43448099229913c639c85ff0aed135e91385db013201e2248c3eb071e4782210d01f1ad1107e052829086671a9c90b41df8d5a077a14dc6a3092e45d20efd07b08c603160369140812f1bcc1f480c4802b0ccc04b89d50666025c0ef89890666025c4e180150b7a26742df88ed0b4e0a6c4b38125072e403a14dc0970666270c2ff8779002a16b44e685bf11da1fbc48d81b90842107c14d41df812e0ccc4e185ff0ef200542d689cd0b7e23b43f7891b0372108420f81df212d123e3cd805487470fbc30f83a3147d02260448145010600821d2c95915e50cce00a83330749106e05680b300410e962dd89ca866700541d285c306650e9600a841b0c4e18942fd86d507491076879856a8837106c3f7841d0c1e16ec488441d8fde05bc2fd87790842107c2dd89ab091e258c488841d1051106e2d885bb13810e9620d8421083e135c42688c1074a1e0220ec1b910050cce2dd88e883cf41a40058d0e802b005404b81e713aa0ccc00a81e7083a0794490441d8fde07ac47943a380160762199c01513a2079e04b81e7139a17ec199898507e2079448a86212452270438587310bb2217c4b288bf03f214348704333919a2702195c60d22b1079e0f381e503ce0cac488870b0e62217c45f8fdb21c223dc36a901512190cae3f7832b03d623a2195c70b10be22fc1a283a30bca18343f781eb11cd079e04b81e70bfe270a0f3c09703ce270a14dc82903bf22e40ef881883cf025c385873110be22fc615877b127e1b5480a89b083bf) (ReplayFast.packedGroup 6 0x14c61cc85308b5f0fac3d143f587ea1a22296c5af0a59035e13880d68ce719cc6de490388d6245a147c779051d24061e38b36802b1a6c00a48ff87c20f8c53e48fb8a52291247cc6d50bdd23de3068a7e84eb09cc13a84cc8c1f18343078aaa85cf0f1c17348f58e661cc450d48f3826e07ac0f789f5145e280c5878a3891e30bbc17a8adc91df2f945ea8b0f160909ee265827a916b22d486048ed8d0e3fb22a0d28b0a811d4634d875091d30234473c43709791b862ca90c08623360c65280d91a4d02d681a8ed4815f09c405a82710dc208a40fd8311015d23963c285a491c31cdc569488f82a6223a46fc679250523762f391a88e6b187439a48d981c636ba46bcd8d1db6038c65a48d384c6409c43948cfa11a233a468c45900e9091e846824706e1233e43986a304c521ce131887304b51aae12f86ab211523363c285a0855b02fc15648cb878222d4945859e918f06dc22084be918b191c6ad42ad81822d5a0bfc17f05591a162fd85f914990abe05f80c313cd0aa61578685055122d695183c0915b22d44568aaa916b03040618a788bd317a487d471d8e3a4722459c60d0986146c28748af8eb20dc2456c0bf16811eae3ac87aa914b37442b18ee890e719fc35f472f8b161cba38ec58f236902be38e80af0041219e13891de90b701a4843485987b60712429c69b0cee1d423d5c5a10e5f447471891408d8f1b1c05084cc82c3058439787aa8faf098445284be82c31cbc3eb415982c20564010484b87022a62400cb5701822a1a3ebc387070628423d5ca23070a2d9239dd16116f61cc45ba471d8e3a0082390c7310ad111e6768848508f23db2366c0ab0d991c7639d90ae8d9b02c4053421184e20be41ed82108ab305442ac4205815608122f0cbdd17ae10bc5b843bd877a48a439d41db8c3e0fe40ed81d902ae032a2ecc5290a6a2f522b5c5bb1559156e2e691f0882b054428442b18dda1d1420a4137826e0ac480a83db03d607944f289ef13d20c3e2dd830e85630f6c1588e5903ca07bc1ed9015026e2ab455485bb061e2aca2acc14700410c3e29985f90e621b5487088bf1182230c42f884d109e18a42f085df09ba1f5c6fe41b3828e047c0d942b18562429c187436381560d8c010430f83ca07ac09b855913de40540f281eb13ca27744f485f91052230c42781e503d60c3c4f3437b8b9a0dea2acc4d50561150639d83c086f7008432e8e94861f183428d8e2c856307bc09b81e5202a2aa45568a791556062e29a860d0316214c71641378c3e3f841ed9015061e0fe413881db03b2032405380b1244e070402282b1078204dc6b343318bbe1bea187c30f0c3e0fbc0ec8157147e42fc1bd833110cd0dee1f7922901a24734003812b23c90cc630f83ef03b2055c91492270e76473419891e4865b0dec682430f83de1fbc0f591c7202a28bc2fc85351fc20f6c30f83fd236a48a451c8a33061e1cc42ac91cd019a28c40e0832d0c1a448471686cd0a8221fa2acca39142611443068a308a630f6c42c45118022001409544d98eca496452e44578e6e1dda19bc6b91bdd081605880208407080c1028002866702a436c8292853f1bcc8ad41a58e42043c22e418b8c1a030c0aec6f32525005e0ae818b002e0bd459240178316005c0d2815d0cbe0bbc5b041a58316057417b8bee8317005c0ae829f03160694162c2e50f55069617a833283170a7c0ae82e508ae0b1414f815d002e0bdc3e98779155e03cc07c80ff1d0240540488b7717b217645f3818b0e7e020c1e686d5034a14c467b855914d62f82162c2c502b90a7e2b5815d053e0cdc17782f515c10a7e2888c13002e15ac80a8c090a3e130c0ae82e504a22f0c60c85d90ef20bbc5af87d30d320a7c56a8377172a062c0dc8615085e0c1445c88c10ac203cc40c884d0ab61362288c0170ad614f428887d3053e07945648acf152624bc30684508a23057428881e50e391446288856a8e3b0bbc541456b82ba0bdc2b58bed03ca2aba0e8c143023e07422b5c15d05ea0ccc00b815d0fa60b12199c2f716110b1617782f71689057616280170e3a05741998b25002e0b145f781e315ae3a045cb8409178a0de418283df238e46d405d812d1d0e207c41290291016226c1a98745223a1bb48ad8b6106e630540e1852b18161b6438742c5802e05741998c1f1096398429e8b6110b6306c0f28ad723960b14400884f0ad638b2162cb61178a0f945928269058a1bcc60a485b817602fc8e38ad68667005c42d887307a6137c3cc8971059e0134199487382ba2fbc42d88fd03c62b5a425c15d1095216e0ae8c1f10b6079456b485b82ba005c28b884b983e07bc5f747d390d20dca3d5c79925711cf6325919a8c7f180c31785f28aef173c46a451787a60bfc829415d82ba042c28b452f8d7243f228bc15d002e145c29745319d022f642e78be70e7e2f3c21685310dd63e9228bc63f0f5615dc80a8e8107921cf41f18a9314e20e0c28b473d83c6212a2bbce810aee1bb41e4873d092a0f8c56045779d021cf41d483e30aee2b04456929b14e11cf639e86d503c61c7c54947ab8c323a045bb87ab17b2405458486d71ad2230444d8be10a561c4c35c8bcf0b9e21023d5ce8116ee0f3430286010daa2a6c460884d17c2359461c87ab161118fe3e983730386102431f8bb11d0208941ef885b1705)) (q (ReplayFast.packedGroup 6 0x2b4c0c58acc926b07943ea81d1126e24d23d3c7a71fb524de09b8e5d14da176c49b8ac49277002c0da4937814a211a49ac5410faa074449a46278c4e279a49ac13712160f4430381c7014a24b4423893183d62762423c26905d6211c7ed492d83d627ba495c5bb14dd24962fd85f715a523de72e84108a4f149c555454183a2188c00b84111cba1e6c2a081ef03ca15aa3eac31303a2079453b4313862607443ea8e5d03ca29f454085350b76355c54188f7026e0d2c5314297824a0e5c1e883eb060e094414b8d5e921f16c400b481d860e14c23eac1d103ca2a1a2a0c623026e1eac1808f1d0b9a152429e8f12862720740e8c54103de24ac8fe8b2b0a2e07bc2a0892b23fa2cac1ea83ef03a22b6c85f8b2f239646d42c08b2907822ccc3a68d4906261b5c39e8024853f0bac14f45418faa24ac49283bc89a7472c8da814307fa188491491c7121e496c1e0854109a50ef631083fd10d20f6c0e8903b245249741de854103820f0488e8dc11acd1f5631083fd125624940f7903b236a050c49683d50b020f043ea8312925b2b9c5bd862716e51c96392831292572494496892a8c8b1f2c322492d826e005c0f59015142e14f45108d57143524ae0f7892503d6284c4f883d511e6005c5108a1b0c163f6c29e898a9253496c737492787de47820efc1df080244722c0d1c70c420ff4893858120224472492d1fd0c420ff48e391b52452243c1ec81f9255a1d04485816891e723cc491c6071a1e0e8c0e349219702247e1bf88368e17182c38548378e9a344a0ebd25b226101e609285db218a02c405585e700f2075c93f81ae902f397441b85da86b71ba4726432387d20d6a142c3050796208414288070645204e4d788130ee90a163bc881f1042205c80f8284898b17fc262491d997206146ec491b99723d2c2398f42923333943b9847519a913660b784d884eb09d42f949178a9a487462048f991f206440bd8c7891f332ec0bc8e1688af16fc22b44d98b6e1362478c39306e1236e35c85230e2510666208419042d21e60d7858f036d1fc62618b5480b7130c02d47ed8732403a3c9c80b10f11dae1c18e8685e70bcc4bd4721870642c2362c6d5252a180495444e185ea0f3c87e42af855e282406089da82ff31440738c9c806300c4085817e89b7153439044c58a9a236a1e3c4c300b622e21d6c1e313cd0d762fe905080b718445cd403182fe00c447e805a863323ac8da405b80b628bc29b89e10c0a0f6c0e290830162029430c8a3114721de430086d5073e29ac501854b04e20fec2f987e30e020be426242398c021cc48f682390ef5016e26d81e313ce130c84180a50f260f2402d8239153500c60bf8031063211344fa431986320d7430289f90dae0bdc8e3918107b2285c6b48383063f1ccc18f86c112010d7618c83c90daa0bdc37491c7236a0d7424a86ed0c0a460488e83d913e24acc39983830e7e3d8a1aed1b5238e01a405d82f706ba03241e48a9b118221343fb86d50c02181412e80a9112a30e41d4871f14310d761e48a9b11821fdc3e286d505ee0c0429b80a921fa040491f89010d6601dc100837704c90c665268a0111e214dc0548605238e46041ec8a3905ee471c8da8a2106321ba41c183ad1a523c2c7938edf230a002c8988637073a0d746538dd30082010c78b8ea51c9a3bb4028855f09c10eb615a91b5238e0b4494782cb223a118c9598f4b1a623d0c75885430c6e4614005805f027e11947ab8cb91bb20eb43f64319947228041e386e90602283c6138c291a520f8413487f1001644c46e9804106323932018c17f0f2600c451784db83c62792018c0310d8a27d2018c60111f2230444d884d0fee22fc42f82f7079223c430281e313b248fc29b80a921fa083c26e84db1a8e24043b7876b0bc6277401889930ad11e4e51c81e313dd14763ca87931b821a9c822875b0b0640120bfc51d091e292c5298a61073e283417d84c312e6287c0bf9295014a2304426805a8a3b292c48b89fe850f147430a8286922f294c6b28a6084ef0ee413b9188922b033c737414d829a1e5a489ca3713c626ca488cca51dd6120c78a410b8f3225c430c84df0c0a024c08591070f8e1f34792444d8d8a28ba225c74d1bed0c3604d80b88423219c18682108007112c2268002826714a45ff4131826604c454c490f8c420ff48e1490d861e29ba0fec1fd2369084610880cb01ad242e11a88f303d607bc51748f3846a23cc31181eb026e27e429e82f5149a1ba42a286d7121d08d629a813703d623cc3118545121624340f786e9046a0bd436c890f85fa3c2a486c1ef14620f5452a830f149d242e09b82a907aa242a362c23514610aa60f789f4846b359451c417f8d320f4c13882a920c605fc37182350d8a1b9a484c3f3220523ce479813703d6281c52689f90d162912313c6f305d6189a479c8f307aa24340f58909141d243647983d5026e07ac4858b0f14b6062c52a490b93f60c3c5004909861e282a482c1e503d6279240ec1e503d6276a143c2eb04d20fa426186f3050d0af62fc884f103a25da15dc1e513dd0ae615c82bd1afe0aec6b848f18daa1b6450047bf8daa1b6453a47bd8daa1b6458042b99e1a3b1c15c8dac8b83170c2e08a0486670bd4199405b8c021ef200ac05b00291eae17b88f08e5f163439747a382be1eaa344c3970f7d) (ReplayFast.packedGroup 6 0x5a2e0c44b07e2405400182bb20d217ec05281e50a7a24c439982f524d20c3c13386ed05fa49e20f3d1c70c0e079c8da454185fa0e3c71a8884889707ac2a085c103a2112c09b80170c16405427783310eca0524314887f1102407c3d4929514b608d43d78a2a8b83150489e844b0a820aec80a890503ca0e7c4f3454189aa112e001854103a2144c00b89130eca182c22583cd0e661dfc461884f0a7a18a2225c0030a26005c305876503a228045078a5b079609a429e844b1c5a045443f8d0f0fe6181c19981488a83000c89e800303ca150449645bb900216e606180bf159916c66108df88b531a941b841d58d8e17ca089c5590226008202ed09300ba01b40ea457f83c207b4559414983d6291c0a48a4c88a329541548a5a869711441a589fa8aa31e142cf45398f524802212c60b084906862ff81a088af0e1422b421187b6084226dc5ff09b514ce2ff87d8841f0f14107451387aa23ca284c3c50e4113be299803089d3170490d438987aa248a198c68500610b5e3ea8b308223044439240af85ae02ba15ec4e907110ac61e2877c837719748188020827326e401240038272000c0dd81e514dd06ee0f280030272040c53281bb07aa14f44958a750a260af209cc1030272000c0dd83d503ca2a444928ad3079614f417a86d7204615443798ac68273079409c427d87aa181c0e19069038a02b408f80210ab2142209cc003037614e408187310bee3f6c15888c3109e04e439f853d0dae09f42e685bb06623f447f981150dd213bc687427d802e24bc305827c827317dc2dd81388a73040c39f81bb07aa0ac40018623152e1a4c29e87370736396454382690afe005c2e681b30a723f422bfc3cb0a7a17dc305844b0c52045443f8d0f0fe6181c1998ac48a7315140e19069015a0dea158c00305020794081873f0a7206ec00186230afe1cdc15881151a1e4794303870d0a921ba47c18fdf085a1b5c56242b187e21cdc29c85b907364784172844b002e1ae42d490c70bbe37f443087b7113622a41584331866211422d4c8831102226c3d482b18e220ac43b8444b8bee182c225451388a2181c2ef8513038915fe29c8a9705ea1ae43d3456d9d6e3e243828e1c8ad724ec0db413982722a3a2a8ce591501153e0f28aa88a4f1cdc1be88128a370794556441383ca2aca1e8cb01085e2bea1d2c3df1ab90cae0a9903c86270e9410742e787c22a1a107c3df1a1906ee00181bb03de079453441bb83ca000c0f78ab31fb6230c42785fb07a2062a0d0c739085e43cc2b641398c1a04e20c5c60f0a4e18a2099cf4b05163b6a011c12d0f25000e10787ef002e188c29a818b2396000c01182e7121e0682011d1b5025a0c4a001c20f0fde005c30586230a6a104c0c591b5025a471c05d91cb06e6008c001853d0849000e3058413138e2c846088c07178204cc05484c3060a16c43a6837d0c5221f443f90731016215c42488b306a615fc7fa83a90a9e154436986db0376000a107c18b0c4614d4081851a8343083c0d042e785ce2eba189c4130626301a0d0cbb706562bea0c5c6230a6a472c3f7818b0b02005c8da812d238e02ec1fe8621020647340d083d523ca0f046b38d490ca506860e8856b034207bc47741a18b52182c2fb8529055206822b5c5a90c1615ac5a68adf0c4a2d5a2b5c5a90c1607442fb8529055211445a941a18bee18a4228888916322f745da87ad0341062e3118535236a04b43f780171cc216a430585f70c46479c3a2904d20d622040c586288a6b46d40a183fd0c4248a43f786071086132420d85f320ce28f48f341338a6a04ca290cd6517bd146e5768b89170235945c9444b889618a2289c1150df5112e4198f66846b1cdc11a44118bb218a2189c60b18222f045ae851b060a0f942d8837d0e9a18a4408835285cf16c410742a98b52146c261862910fa41cc42b851323fe413213ec53d04f908d61be8774841f0df422541a186f20b9a0a4c5a908a1040e08185f70bf2052410781a103d607944f4420f83d6291a0d0c149062a068411a41498292040e1078103062607ac15481ef08990c4e18a82350822068631081a0857b0af453a418b83de1762081c20f03ca0c54311810303a2062c18087ab11ee15bc30585db226624bc3cd8d8701d20c4a081c20f03ca188c1fd83d90f3614f40f78521052a040c8e3452187a2183c18943d183de15aa189c1ef156629a44a08aac841f0c5449e83d1062a250c107430f879e228a107c12523ca029472e820f07a2079418a89730626211c15eca6f061e29b2107c3d1062a250c72e81e5158a14d453a812523ca02945d685e7072e1a4c1f8901705ca1efc15e889f0ff21c4c107870f05221acc14086ed0402023c80787970a42098435781ae928739640e84941879e371c314493fa1ca30aa49ec973046908ce170823306d924de04781b482db176c72e8b8d24ee05b249ac1a32369244e2fd85f714b5059687c8164921b0bdc4f048fb946e244c4f18d9521311be62398fb48d77085490542d58452021c03a40678d761af4033410387f243248e482d50df2040a299c53311f5189e03881de846b062c0e881e503d6104430582348a83189c4ec423587a214f44f48e2d10fe407c4f7830f1fb6279480a89308317005c2a087d503a224d40f284cf046a176c052813707a2062c423890c8317))) (q (q (ReplayFast.packedGroup 6 0x5b41608689072e174404781ae83cb01340fb81eb0581049e0018b6b03ca2a52026c18b00aa013414e821507aa0a8472e83070b5e176c093830c8543000c578831704d22c3c934924117090a7615083d9024a0c1c3a0838d059a19646a885da842b000c5858b7905d209a439891e8809b000c02a829d07aa01341c88b99024a16bc10a8d5e853b07bc15083d9024a1d041c68d5f1cba08562ed8215061907be0018bf0831701540c581ef052e135416042978006078c55191ad106d07be00183f7103a0a744228b788317000c02a818b17320a5c0f5418b8006062c0f782c180062ac40f28ba4831701540c5829d87b60a8409285db07ae0e3414e8d5e8317000c5f1901503150a8600182a0855b1b5c36a8b128287432c0ec805b876a460202ac56f00aa0a7c0018143055a2d1c18a805b00aa0ef45718b5b00060bc43bc87390bfe14d45a8923b1ad62d541d783c6855b000c02d814316b617fc39c83d500aa0c548e58b3b09a61d341be85ad127e2b8a154c00317662c3c57f41438006016c02a8315239646d41fe81430292079c1ea82a909a6160458b86e907824a2c3a680248553000c5d9839f1775016e02a82a909e6102402d8b3d16921d341e2837900470f7c17b8403103e008c8da42a980062d8c02dc05500b615bc14fd1b502860ff48e386050c3645c405085f3147a194c22e41498006123a02dc05b00a90206232808080b7000c8e591b5178e04b41f2830506fa1d341a98c1d1016229c11a4055855a0a7c30c860500aa0524160857700b62a04563839f157d016e3bc85ff0552425c1d583e111fe22e402d8a7e85830e0c39982c115022ae428485b3066d0b061c187330552425c2d683e1117e14e453d42ad83c60152154c38307fe08b4214811510b21eaa14fc055051f000c1ff848e850f03e462d414f8006030405f8b5480ab052402a8287051e29e415b814f15010a3e02a810b050e01540a4828f0f560c0456e8d691172202c4d78b3507262d0c6b488c10fee1b5c3998315045a1cfc08a8ee11c8e0c6c20f428f842e2d0a143c05502160a1c02a8149051e29a43458aaa851f18141ed81c5029e2ab2143c055021602fc02a8149062a1cec39f82870f560c043474287a02a085c5eb839f17bd085e30283db038a053e08a822c80ab000c0a4877900aa2d1c54281b90c262d6c2a6842f0bfe08b445c8819022a343c30387f116a10156001814900aa1e6c1f8814f15a208b408a8d0f0c0e2b0c4228b0f14e5053e001814900aa1e6c1f880bf108a053c10b86071a1e04541168b1f0d16303a116c54d0b5a1bea0a7c003062a052402a879b0e7e1ccc05f80d307e221142b78391051e181c8348d0f023e106c0a7822d010640cc03a8c5b0ba2126407d8dae842f000c18a81490f361cfc1ea8733162e0a1c37488b9117e36fc80e885f230244cc10b85f523ca2efc08a9050851f000c12882e507220fa430981b9062a052439f83d50e660f3458b82870dd222e445f8f631b7e4074814880910be460489981cf0bea47946a2812d022a0b041939051051e2c7a143c003105210bc3008c0484df17f461c414984de05240f18a8684df052417682e704de142440f8825104640a4839889b0f522b4c11a815d159909be0f1814883ef000c0f7c1e315b1057630886f3018614ac14f815d0e1e0b0c388826f0a2a1bc433386df00be224c8504149829207bc026c00320d2181c687811f0836070c80a83d50ade042c0f58b63072201340a7822d0ea60dc422e87850f0e17cc0698c17217644ea0f7c149062a2acc5a480bf202a1eac180873b0e7e1a3a0f5c00302162b645b18c1d178e079605f841883a3000c02a4149862a05240e8800301a6042c6068ad90a8a0c5c39f851f055a36ba0e8cab316922f74156800317e21814308828702ba2c3442a83db0f6e07145f5873b022a0d720c5c00301a618445588bdb168e2fa42a281b90182147c261854d0bfa16c40ae414980062f940858c16826f01bc0fb410389a21dea001c18b0292188c001810303ca0744471882d061604dc19c41e58006040c0a48137002e40540f784130a36153c29e8d56800707bc0c5814903ca0aa400181eb14250aa68e380bb236a04b40c581d1202a04dc3e981eb002e1c2c1988a1714320aa450d41e5831605240f781e515110ce63cd91e70672432215dc5b9150d07b61dc90ae83c31d34512886b0469062e1a582bb0292188c2f2874523ce0d2c5f988c3109e0aec2e185fb03c207b40a4818a86970aec0f6816f062a0524311857f236a0e1439f873b0f3647249598f6885cf0f8c17342bb82920d2c15d8315079a07bc80a8137002e182c2fd87230e761dfc461884f08210aee1a582bb029207bc20987d302920c541de8412869707bc0a4800305762fcc461884f146218342948e2d14650aee0a481ef1471052615d8137089605241e988670c420fc48da922906961a620a4c2bb089616ac15d8137002e052429e901503ca2a5c5468d5715210aee15d800302060524311851303ce14f43b285d30a8a1ba432d8fcc857705240f58003020607944ee414988960fc415d8621236a48a40a483d3026e1a64433834b8a2e0d520a4c1eb0576000c29e91c7017646d4096851303ce005c38589130eca05241a58450857707ac22585c10576197c00142bb92160aec19884ef084a) (ReplayFast.packedGroup 6 0x8c5bd88431512184c80a8ae70c3215dc5b98b6f05ea1b5c060852b22ae16cc46d84450dda225c85b907310ae1d14942850e80bb022c044802303ee1814026856f0c320fec374865b0206150c8a381e3037610241b9805d126a47dc0918e47014a05140e7892116cd073e30085ef1182213461c8b8904722df20a2cb7f16da0dfc48d4103a2d22dec5b88ae716de0bd4297408b83ee18141ed81c5022a01341128023028a078c08140898112008c0a581cf004607dc04485cf129e196c374804d07f6181413b856f0812269443b83730176077c091808b1c8e06dc02184bf0486095416d86ed0f0a00943a68b6d16d2455c57241cf8046078c0ddca9714ca2a3c6b28a8c82972dec5b88b731aca2b9a044c1f70b9e1814026856f0112451a081c103152d022630283db038a420c30c88670112044455a85f30f9a42da044c3db10ce0fec30c80910022420c13885cf0c0a0224855835708ba1c220a2cb7b03ce2dc208bd2950bc104361dc914a80ab2acc5868beb17ba01545f240bd95522aac6b28a6881572c3436c8bdc811302448418869015600440dd40238046042c0fb403b95ea0bd436b8d691182226c38986b9108202f2011c1f700761cfc0118089009a078c08681170e660e0c17b814510860dcc15681230e3e438c72383df1182029457d87f71a8d051654f8a6f07be079208bc225028904361c183cd0c321814026891f045a425c689811511821d1472381c50fee42dc05283db0dda351c53382f7092a210c57c408983ee00ec39f80230e760134044810d155a1f4c4218b070a422f5a086c3cd0c0a01341168345022a22fc0e287a907b608d457a8a99108602f65ce8d65173d02260448ba1021a26bc5838421101902261e68619009a08b42d685ff068a149c08a8117118225bc72387f7021a029457a926905ea1b5c136826b05220c6c49f87450e8e1d2c85b8203173e1bb405e924e804702241e2838303c6052c5e08ad30e9a008a0a5c7370a9a013417b814b02d62a945808843176a1ba45de87bd0a6e02a42fe8611098630d46198e8482d708d42d1820e82970f14302822507b62a940e28115062502260268ba717d608d429388a9156621243e98843161a2f745f280a90db209ba01dc089007607dc39f804d081205141c182f702961b5c18f8d68829701343998383081218141c98f6903c629bc11685ad022a052c10a41458e660e0c30283db202a219c0e28303022a08b42b0860103c62afa044c03b0e6607dc30c804d07e61024302856f0112253c0b5863d0f2a173c3ab85190dda45d439f85431f9240541408445160a2f7c17a8250811300ec39981f70e7e04340e786d70c3201341f984090c0a15bc0a2822707261d4c22e85f301120edc1dc836d117a1e144e240898c0a452c0e2809d024602e404490bb09ce340407d8fde842f1de426241cf8c0a2c1c116811504660712086d083202a085c0528bd70d8a2f7a01dc1f70076102439f810d129e05ac2e7885d03c62b4c5668abd0e6e0a5a086c10d007607dc204804d07061cfc1db81cf15a61cdc2d6821587e6089c1c9836b1eb2068c31b8cbd01f63d3a0e7c03b009a0e0c1e28613039d04360fb8409007615bc0268383042a1cfc14e86190c0a452c0e280a5022a047c14f8ad30e6e0bcc3df8ac5072615dc20d810d157a0d6456684451e890a7e0f1803a853b078c53a42158c320fcc3028214807707dc01d894f02d6173c42e8be50e7e1cec5e98297888a3f2201dc1f7007608ce1db83b90c3201341f984090c0a15bc0a2822707261d4c1b688bd08ba1e144e285f2807707dc39d873f009a08cc30c86050ade452c0e28123023e089c1c9875308ba00ec04e90bb017200848a38577021a21745e98be50a76494a119c61904650a1636b89010d820ac2128c5ff061d073e1dc83b707c60e4c71a81cf05ca407441341cf87e6089c1c9836b06da04b43c287fd039d08ce1f986050ade08561ed82710122420c80a81c52156004422e803b0e024a6a0fbc04d1cc205220f2c3cd0806079438a41eb901e083a0f2c5dd0509015629580a90db217f461c8a6b10a20ec43fd8332809b01340858055009a07942b78e8116560a7c0f18a7683cb0134085804d0ade0a7c0268e8100aa07940f581f703c629943458a8e83ef181474083db038a04540f18103952216b4081909683d707940268e8100aa07ac5b8901515ce1a2c5b941eb9d02079c573866316e5079e3008e810c0a0f6c0e2873b16ea0454828885f0daa22fc3bd41e5809a3a0402a8b7b0317078c54b416d8b5a040e87984da809b000c02a804d05ae176c5d68b630bce2d6c0818a8520762cec48f8d11168d040e0018b6316b61cc42d68779175a17d472e8b510bb602940dc861303c62d1c0b68b3b0832245c62080e910ca491480f810282db0e5c09283d9060e357c1f5823304a101360c58055009a472c8da91c7225a07941ea81e703d604942ed839709ae4614898881702da1bba0f5c3bd0541079602691c7236a079472e85db09ae075a0f2c003009a062c02a91cb16d60efc5bc874d1a262e420c5c00300aa013431083fd23ae2e620b6d02524ea45da026c00300aa01340c5816d07e22e4472e8c05161e211458f416d800605b20c5c003183905b609381e315a1049e0018be8809b01542b7818b009a049c09281e5052e)) (q (ReplayFast.packedGroup 6 0x19e39a82c7111d01760a48023002e1814119808f007700ec02ac05d0e7501060748a910e622a5a01dc1490046005c2e586170c0a010403980d307f607dc420803b00aa1cfc73e801101460224642902722d6019c0f185bd09fe2a7c56983a51521022601180170b96022408b40a38292008c00b85cb0c2e1814020807301a60fec0fb8115108200ec02a873f1cfa00440518c85204e45ac03385bd16ea2e845838beb060a35a41be83cf0699028e01180170b9602240f380f90d7233f2044c023002e172c1fd80550c2e0b441648797028e1d540f2834101da33f467b847519bd01ce0118017029200ec0844067a1ae33da02ac1530e6a1d643e8403b8292010401180170c2e15dc30280d307f600ec0398151212a43042a985950f2e1bdc033403b8292010400880cf0046005c30b85772262391c2e586050e7e00ec0a8819d212a1b8402a403b8292010400880cf0046005c30b85772262391c08a860523020f0c1db85cb01a606d4044803b0146078c0dd80e98e662382051c37701460b940f181bb05620c4c1e88d691549028e37481e3225606ec17b8313020500ee0a48e47022a1cfc00886e90046005c2e586170c0a39f428c814b0e7600ec6a280ed1a0102261fd87350eb20dd2020c023002e05242e58041038602440f68151036a185c39f86050c76210473e80110112090c12a8075234e3fa42de818b05ee02e43af80a3021a3bcc2418cac814705145c98aed17121a2c59640898046005c0a485cb0082070c04881ed02a206d430b85770e7e07dc08a86050c76210473e801101460224172823b060201d40d8874303d6043410180e903c62a443998ad2821b0fec30287850b2e0b8c85d810c83d7078c10085bd15220c4c54f41b18e7e1cec10085bd17be2ab406086b91b71022639f8fe90b7a0224114825f0092062c08b82f70ed224420c5c73f0e762c1c17a80b881133fa439f87ab0112079c3b481451c0e360c0e68a90822f0bdc0f340a38046005c0a4809b8b960caa020c1490046005c3028e7d0a860524302804100221cfc039809b048606740e28255076a0ee416c87ab0112017405c409b8046005c020807302a605242e586170c0a39f424d80110c7606dc09185590136452c1dc80a3099647e435e865681371ba40de90bb0136430445a85530f1a09ec03340738292181401180171cfa126c00885cb0c2e18ec374859d0b4217c42a987850f121d64039914b0d96019a020c1490082008c00b81098c0a08ca039c023002e185c2e580110362048c0de818a8083052401180170b96185c302863b1cfa146400886e900e6054c39f80411c8e452c0848115024606741da83b90ab22ba432d80550e8a1e141718ffd04360b9401d81e30706040c1ef830503d60d42081c59b14cd00ee055803b09e20ab202ac235047101060118017002205242e586051cfa185c31d80730082054c39f8103056a0fec13b8147038a06dc1e183771cfe1e1438090c10a96015410a822d04760bdc08b4215840609443af821484a31ba46f58feb18d23a22116c22d04021d8c6fa8d0b05463b4a08bcfe9045a1d8c79540558022008c00b81490b96181439f807302a604b430b8e7d0a32052c39d8055045a02f401d811707ce0c1445c880b06a61d8c100ccf701c236d20a3c6050046005c73e8011024606f485d88b48207008c00b80110292172c3028e7d0c2e01cc020815302a20c04132819d038a1aac12f83b5224a1e5a020c049008212fc85d8593218101ce0a48023002e172c30b86050c76024400881b1036a048c039914b076a0ee408481031cfe00840a385f10145042639f87ab06020c447f48769017332ac0708d8480e7008c00b81490b9606d41bb81b10246045430b86050c76024400881bd0172026c08485a104d61d0c12888cb07ba0fec3d5807308060804410880703c606ec0a2832884d700440a48023002e172c0d881230172026c0de86170122094446583fb06020222128c1490046005c2e5903c847323b43438f5d0ece3ffa11ac727110e1a1c7f7876d1ebd08ce2a18e7c845b33f40708db8842b33fc0708dba84071da43ae8db701c233e20f3c1e7050107de0e181b121de02b42ac41ed8c0e106c01081ed038d04263c487590211079e78f8cab091a3c6a0f2cd43188a12346a04073860201ca0e7cc9b1db603c468f418b971a02e404d88ca81d7235c07580fd189d051e30e855081d31cc42de8737031a2a5a048c11f028e06c2008c4d50021021607c80e718b501366bc80e91db5004604282710292008c00b86170c0a172c04890151cfa0f6c011801702a200441fd804d1195040e0a8845905a9022e78d80f919ed02161ed81490e7e18140e281150046005c30b85cb0c7602440a88011001e21a480a8e7d09a601342a180d30ab61164042837b11a21e142ce82430476152c25f842b0112022c02ec14503161cc402e408b81a6022c081805d0bfe107484b41458e6e1ccc0f18ad28207040c17b8d851e52142c7804103878a078c17b83131539022e06981e305ee0aec6c240898e7e1cec45682871b0901760f18a90809b1d642ad85428047008c02e804d07b2396202ec0231d020522011c1f70216008c02e9015011245a40fb9015009a210c01186190aee078c54b8a6505ee2a3c54586d711b6226480f8345152102260fb805d009a) (ReplayFast.packedGroup 6 0x7b403c8bd31796040c3769157202a2c0a0f6c079179602ec06091c7154d051e80a8103820601e414b81e08207051c3cc8102828f01e45e48bd300f20a040a38b3f044a2f2c6b28b02828f01e4140861b161e2c0c18c909c8207181430c85430c7901e60a38281020601e409b81e9142a1ccc52141478502471c03c810306320bdc09b904703d2285452189f7050a35a2081c07907fe003203cc3ff0502051c011826f007607b472e8fc72252075c03c83ff020600ec0a3410387fe0a040a3838d0fde040a0a3c1e9028d0a5e00c8280852b0fec1d9429187e21952143c28701f203ec7884287995a03fc676414f8c0a391c0e2922100c2453a086d1b500d2471a061c14f046a030c0864213803205120f5c01903c902a6054801903d507fe12e835a83ef0e3410941db83b636742338da483b711f42388d96834f069c0fb81db03fe335a13dcd611c9509de0dd86d7033909be2ed803a84db1a5c36742378e7e3d3c117c1e90e7508b63188584842b157c10a41ff83ee11c467841f7834e076c243846f19b1076e24584890df1069e48c8773091a11dc7d441698aea3d1a0a6c3f70299056e0ad8479090a1e2a0adc47902b611fc2338cd882b733242398f70828317ac87541398aaa04aa09bc3d9229602248e3800b2369048e6429141087e01c4334911c822f1ccc3988aec81ef067492181a681d30f3c8ce40cd8dae0422048c2e505fa0bfc08581d1080e103420582390122029405490690281024611c822d0dae006411a81dd0466008c0fb81230bfe490c39887831182099c44d83c1107e03a404785cd082a0cac0db8091065e0494327928b0dd204e2065c64724c502c62a6924320da15ea01bc1bf0ef500661f780190c3e076401b83d501621b340e08157217e28fc92d9213025500de1f780190c3e076405886cd071213cc0ed82fb0a8a00dc3fa40b187aa00641c48a3f07de187c0ec8fe1217e13cc05882b504ba1ba4177854518024734066820303820324197825304ae241a058c0cb003213cc1c48a3f01620aac01b90bf000609743748545180203d66f4818519cd032e00c84f3071228fc05882ab006e0e8c12e86e9019315146008938816303240a0822d0472359408b4037807200dc8f2409f988603d4673401987de005c011809f003246d41178d248033027c1f783d501ee1a641388019016208dc2138205019604da07bc0f7013e005c01191c7236a01a4164823702d103de04f83ef07aa249c07b8019838e00642f3922881ef07fc01f815b024203da0adc15b03ff027c00b80231a1e14943038d6c82b7005c011803f226e46d204fd1b5238e005c011815502b6193c00184f3013e4794102918503fd09ae48e8191030e31aa0ffc5d309b206241c582650e7e33dc0c28dec813f056c00b802302aa193c00184f307aa0e3c135809f03fd09ae26c85d3226e099439f803919ee06447ac40198382071c8518018846f0fbc1ea907f07de0f542f387e31a1d084e1838023024a0f6400b8d5f05c2054c1b88237035d027e04f9100840709743748f0a8207040c0f681e10426247c101403d895e00f490842158902114c4368214806313cc0064003800600c2097c003025d0996001831684bb000c58b4251800627b211dc00313fd08e60018ae2846b000c542423380062832116c00316c5085600185c68427000c5d5421180062f1a101c00317f108060018ad083f7000c52c41f780062d6a0f6c00317f507ae0018ac283cf000c55141e580062a520f0c00317a106ee0018af08367000c5c241b18006287a0d3c0031721067e0018b78833b000c5cc4199800629720c5c0031451052e0018a60828f000c5204145800629ca0a0c00316a1048e0018b5e822f000c5aa41138006294a086c003159504260018ad88207000c5fe40e980062d2a06bc6c9207102f605e929b05f20f6c05340cf81920fd205ec3f307b609c485582f92536035c0fd8211222e084c71586792179029e13892251115016e559804580062fc40ee8a39001b18145d6803a800f172430b88d4800b000c5f886050c3645440068007000a09740228e47038a02c402180b3006e0ed4586805b089a076405e873f014d02f65f28bdd0a3e2fbc3088bdd09862dec5f581190bfa308c612873b028101160018bf10c0a0034003800504ba454430d8115008e011401c8123007e1cfc841914b161a0ed40ec812d014e2fac51c8b7b0baa1cec1c281df097a02f469f8f4f00020a2412a8f0e817b0e142d386b308ae22c43e780fb0331029e0018bf11fc238342c6839d02c21cec5e98f39054a3d3a006c003014e2fc48a8861b0c0a0ff48a681d9001a23ac0cf91370446460a053c00317ca2fc430d86051c8e02240e2850d16f60ed48a78ba703b2026409680a717de18440f08bea81730fec71f4085810a02e2051c01100460e642988125002e0c242ed886906c5022630290c480db01b42004073a04e45aa02dc023002e3f1c02d829480cf02f4559405d80062bc4593842f163d00ee01180170fde008c00b81490b96181473e803b0c2e18ec033805d0386210403981b3011221bc12b82450106106c0f680211c8e452c069809f03360ed446682da81131cfc02a808903c61ae47f68f5d0b7a0e0c54840898d723fb47ae85bd16ea0df45d04073838618140d38e47038a020c05683b70225)))) (q (q (q (ReplayFast.packedGroup 6 0x39448568e408057000c727803d095e12d40008501022605042f68e4f0ade00f4724802b18fe128c25a8175011e096472280011c8215cc2808dfb02ca074c0ca800311aa044a015c6a10ade00f472481811c8a15cc0368dfb010e000c0158e43094e13d400080f11a3100ae0158053007a39246e680811ca21ec438d80d5021e1d6a0c0c0771c9e1a8401e8e49092e126c3f2920320f6118c72180011c5e096c6ac82dd009637ec28281d7057e0604504429b80da391414f829b1c850a7e0d38dfb009e01b472286a303af05bc01e8e490726373484f8e50834f01b42318e4480db00f472482eb00da390c01e8e49034e39441aa84a70ed2392a0d3c06d1c86075c01e81a7053e01dc8fd81b483af00f495581a7853e01b47218053088601dc0b7803d06aa129c72581a70d220d440eb8dcb004e02043d890dd06360d342b78e41215a0d7c3538e2f0632393a1a8c35500da390c2538e4b007a2ea4724410f86860da4087434d86ee01b4721844300ee00f472484a71c96069c3b4853f118e394215bc76f1c81069e14f806d1c8601dc01e8e49056e39040d384a70ede392a0d3c443007a39240d3867d0eda0c5e8388e50856f395414f806d1c8648bc72890d104c90a7e0368e43007a392472987631c9609ee253835483ff474c728406d8056014c0b7806d10621ee4040406d807a39248258e51088601dc21584bf0056014c0b780810f6243741b391d31ca500f601e8e4b056e01b42598499094a31fc7228e4300a619ac015827b02de173c2ab87b310c60c7c267829909aa07fa13dc03d1c960adc03684b318fe129472184991c8a014c13d802b0cd6155c00187b3099e0d3213dc2b700da12cc0438c7e821f22dc717408781da03840c281791a320a7c6ac406d86ae0adc03685c902ea01842508e45095a390c0438001007a392c13d87071caa39343168633011a090400b8e2f062e346404c80210f0a394c2bc8dfb021e17cc27386c6862f28ec415890301aa41d47294087807a0d42036c317010e391401e8e4b00020d6c729858b00da35821adc03d1c9600043ae827b0e0e228218bc2b7010e39142508c7f000203946ac408786b600f4221815b010e0adc04785d2810f0d6c01e844302b6390c00082b71c9615bc043808d1a3a0c5c41a88631476346404c80210f420d8a18bc6910a560c5a1b1c555007a392c221883510c609ec29b81d1219e00cc6e5810711c90d766b0800086b70adc256835798fe0d5607d800086a71c1c72643519072000215bc03d053a392a01ec2b71c8a0d4c63f84b7007a0d441a98c7f0b120d4c63f84b7056e391401ec001058600f4721435381f6000415b8e4509620b347218e8d0dea43bc21c43518c6e39521a6c863063d0ade4378c7f0d46127c3da8e430612000464280e11ab10a7e6e5800b1bf50a663cd8e5482bb0bdc1f0815c840307a40014097853e025a0b4c66102d23cfc2bc8f5a82d315cc0b441d58c420752049c345155a024c53782990401024e0498ad30d162b1a049cad3068a2ab454083ed0122080415b809307aa00fc05290191cb20104095926904ce1f8a1a2c3ff040207a400689e882db05b41a2434b853a1c4a18cc05f0d2a035486e813f0de60c6219cd0270f0201cc35f90391f6e3dbc33f8fbb0dae39c4399820c866f1c6484b41d5a36a43248e491c7034a0752199ce891ce60b1c73443319f2e3fb41638fc0865f3bac77d82c71e290ca677482e91dc90c9e74f82c71d390c8e7ac8f39058e3d1218fc46521bd0c6e232845486331194884431788ca113a03cc48300f10c4e240807880fb01f403c43118a4601e2186c5bd00f10c2e29d8078861311fc03c430388fa01e203dc07b00f10bce244807885e316d403c42ed8b6601e2175c47700f10ba623a807885cf11cc03c42db88e201e216ac46f00f10b362368078859311ac03c42c788d201e2161c46700f10b0622480788577111c03c42b1891a01e2155c48700f102be17c80ae83c300640f0427b9d2609ea154c019029107b686681ec819f033c4d240058032001204bc2eb012d09b602b826c8247126c09141a58b2a069201ec67d007902be1fd80ae854b1814723803920850a8e23d807885434054001429f8a060c8a108c2111b520384672421181f6315a0fbcc9503223aba0ebc4bf034e14fc220407f80fe01e20e7c99b00f103ae0fb8149072e073c8f0809103b6176c07582b52266049486285e724ee1ba412e81e1017e22740eb8d7483b70aa410841d79b26008c00b8125068e0d246aa80250b1e166443c87ed0a8a095c03c843b03b5073e1f8814881d7008c00b85db1f8e44a40eb404d81d60132077c1cf01de22ea0dbc1b70312000a14ec6b900f10a5e0b3812f1c110a36222807885130fcc94342859bb6061465e4281a1ee0a0468d828b1a710a06144828d1ce903be07e80ef1a59002600490d883b7076c6cc8da108d636a20d3c4c1034e01e20adc4bd02b601e2137c8fb00f108d6216807883db419c01d41e1828e25cc11a4147828a09a41758201015204241e786d70bfe116a054c0a520d202a2081c5c500f30a5c03c81e1001a28b430c908f17a6040c3cb8745028e2c0c1e781ed179e1cd4874824f179907b603c81e117a618648478103028e2c0c3cb8745001a28b42db81ed16de04dc0ee8aa683db35a439988aa8207) (ReplayFast.packedGroup 6 0x27bc1e483450bfe05b42b28199822a02244ee417782ee14ac4f34177825e05dc4f789e1121a005c0cc86b50d6e0f2415a8251000614fc30c84cf068a247c2a685ff0b5a1cc419b816d13be04540198227258a0c7c4ec882b0dae0c3c06a86ed043e022485b8ec50d023b220ccc12f13de27840cc812f13de27841b286d7054227620ccc899203e425c1a24177825e243400b829d0616066410a86ed0e2205dc4f3421587f604bc185829d002e0bb448682510c32000c26788c9216e1d144f789e706b2184414682150c6e3ed415083390162276210ac25113de0fec14e86191dee3ea43c082f91f56073e36b89d8833304bc4f0801713b6279c185900d0de605de44b9073039d04be08580cb82260a8411d814b042608541508177236a04bc0a5823b0dae062c0cc82f5052e1cf4065875b18c50856150814b042a08e611981130d1608ea10ac54103a1084e345809082ef042c0898019025a000c12881770466025c80a823a82ef000c80a82b50122052c12880c102ce08ec8ab86ed02ed08263018ff683ff0bec1f6827107a61b9c93c92b083af328c1668ee883a70bac1638c9c834f0cbc19482c906263be20cac3b50c850606361880282ef0e3c113828882eb0bdc17a89f481ff039c07f8c5282cb0bb400b41418282366c6d182c91b6505060a08d97062636920a0c2c705d2367206bc0d7067502060408d35059234da040c2e9062634ca01dc0810075043e07e810f010313541ea8e590101008e0118016821f0b1407ec00d007503c67c28fb1059a33b2029c09d00a5039666f82c319d5028e07e88d88077028c01d80d99cba03aa043c3fd0c36173c49a91f711a5020617782f5047100c60e5803105ea052426a821280db0bdc39d405389c61332027c04f05e60a8c64e404f994201e4773402b804e07cc01582590486014c036808105d601e4781804f1d3e3b9433d869b1d1a40246918eff207219440438efd050219c410486c3128e1f6c3a4879c8103014c1868c8f193e32b436e875f193a32ac33e8e8d201240e461e8ca90ca20204653808789d61b8a040c69d00be07cc33882090d861f6c06a87030e924282036c0530d4201b464f82c722d63272036c6a105d601e48b58ee480a7014c65082eb1ded014e16a82f3193d013e780875f1e0500ae351802704b2090c0158c8f234e327415180350cee32846428c4d0d7e19e433d8ca719561d7c6568caf007a1e14654403d83e61a5c13686c30fce1f2c3968e628057090c03c802b234e3a72015c02b00f20bcc01381f3234e3b9c6428d7b007a0364690403d8d4640e4778875f1de61afc33c8eed190a090c186810305da00f400184e914ae138c2c8863e807b35ec1cc87851dde0b7434b826d057e1b0c3e5872d165900ae03c91a71de9009e01e8e49010e31fc01382b105e60bac03c8e4b0002391472186a322d5009e015808718fe00f47248193004d00ae0438c7f007a3924027805100a637ec7178e45005639041218e4b0ec60392015c08718fe014471780531c8a1ac40278dfb007a39243b687671ca242e47294027804e00f4724810f1ca61d7c72887671c821cfc1ca8298804f03c472580271c8a126c000808701f631fa013c03d1c92043c729808718fe110c0368367000620ec29f87b9097610dc01e8e49021e394c3af8e510ece3904015808718fe02040138dcb002e0cd489b85a0821f021c63f80f11c9609ec0438c7f01e2392c01e8e491c86373472886bd20e103c601e8e490ed239443b18e530ede39040a084331bf600ac08784931c8603c44468dca828300f472487631ca61da472886b3010e48bc25f40e588c6394a043c08701ca12bc72580df021f000401e8e491ac239543b187851ca5039601580df0002021c01e8e491c8603942518e4b0ede1da43b18e411ca2394c2198dfb01e2372c19a868106a503c60bb821481cb00f404380df0972392461686bd1c821d9c3b683171ca5037e01e8e49010e12d472582b7010e12d472584a91c86127472282411c5e00ac01e8e4900be1a4418d883510c6114c3b48dcb111a3942043c03d1c92021c72282e91c96037c12c8e4081bf00f472480871c8a0ba472582c71c8619f482c87671ca5021e0c1803d1c921a8c3568e4b0ec6394a015c03d1c920bb42db802b1c96395407887631ca6021c0478785000614fc1ae4087807a00ac7248e4b0ec6394c2db85ad010e07ea015c03d1c9216dc17680df0282128c72285711ca61a840118e550f0a00aa06fc03d1c920bb42b780df02ea03946fd85731c8a128c63f829b1c821db40ff40e5834e043a06fc03d1c9215bc0b2803d1c920bb42db80030a7e00042b781811bf615cc72284a318fe039406f8d58830300f472482ed0b6e000c29f86030ade474c728876d1c820d8488c8166828300f472485b70b5a05040fd4175807a39242b781659ca635342b88dfb1c0239120a0c0f118fe00f42b7806d1c8a1a8c0a08d4d162237ea0a0c03d01e231fc2b781a7053606d2078c03d1c9215bc72587630ed21dbc7298e511c820d7c12f4087807a39240438dfb0ae639143568e4b0ade1da472a876f1ca21e14720909f1c9e0e3434086fd1c99021e72580f1010e1ab4722806d021f023c63f40f1807a392421f82e91c89021e2b78086805700f472485731bf615bc01580879c9600f472487690ede)) (q (ReplayFast.packedGroup 6 0x31946308c5f18d6017c01a8ed50fb6035409f8e83056a46c4636402780f6158c009801d04b219fc33c86bd1906336c190828b004e083203dc5630066007412182590cfe19940278435105620c406a87a50cea31f402f813f1d060ad48d88c88809f1af40098027899e150a009c01d04860964144867f0cfa19e435e800103ca004c04e8ed50fb6035414086bd0cfa0a2412c8243003a19fc000807b004e004c33d80e503ca19e404e8ed50fb6035402787e1105e0b346f185630ce602d4267803b00fe000a027ccc51d6a3db4341813f009e3e02009c07b0cfe0a24000801d0486096433e86790d7a199440a80131efe331475a8e1b05161d447c2810f0b161752009c07b102a110c01385a70cfe0a2400086790cf61af432380dd01463f7c0ef80131bd1028e144807b102a0374013867f04b219f40f28001003a19ec35e8ed50fc220bc3238665021e01fc0718003099e10d41a08d4f0ac6028a06ec07b004e19fc14482590cfa0794000801d0cf219ec6738ceb18ce31d476a83210ac604143ef87c9023901ee33f828904b219f40f28001003a090c12a86790cf61af4332802b00f604f414b8ce719c63b542ae87e1105e10d426780dd0dfe00ec67480031c6203fa14bc07b005601e47618fcd1daa1f6c06a86831f9e38c46d387bb0d363f4c3c2819880f700ac7bf8cc51d6a3b543ed80d50d063e0471880e31b3100ae0158f7b198a0bac7b6402b805601e41668fa6805733541638ce2804f06ac013802b00f502d633f82890002007412c867d03ca1af433c809d1daa1f84417866501ba10d203dc67f0512000400e82590cfa079435e8679013a3b543ed80d500f6000a04ec2971efd01ee00e824304b20a2433e86bd05021af414482590cfa0074121807b053e1a0c13d91b1056a088434d829b01e100ae01381ab0cfe0a2412c867d03ca000400e82430cf21af433284fb007e175c2ea802b0bda163c0839137013a03c401080b7062a0e54025820b0f561f6c15a80d505024a3414f402b8486009c12c86790cfa17a446e81ab0cfe0a240f28001003a1af42ea85a500560b9c67380b505010b9e1738297059a1bfc7d687851f650b9e0bc8e1a853f3ad41668eba85371a0c13d91b10f0a0ad409f8fb284f709ec7c04281998a3354649829b02e704fc027c2b5236100ae33e867909f606ac35e85d702e60072013c1ab04b20a2433e86790d7a205401585eb004e17b42eb402b83560a2412c867d003a095433c86bd0c8e00ac27d8341009e03fc0b9c0b7021605d2027c1ab0bad00ae35e86490c8e0a7a013c1ab0006175c3198280803b090c12a8259051219fc33e86790cf61af4332802700563b9c787804f1e0e3a8465082b1102a380c7858ee703e6217478887170d36214c00e86d10c89004e2b18173002500ae177867f0d7a19f412c825500560b9c6428fe885df1af41778c5d10ba161c05c91b1061218dc20243098d7a0bbc05c91b110ba1e3c62e40b98172151a177c25504b219f435e82ef0c6e0572179c035086a20ac41880d50f4a08741058ea70642373a177c6bd0a8d0b9e01581d783ae3be2162c2cd1df102e631b885d01710ade0ca8e2a827b33ac03c8fd081ff01fc07f8ca081bb133c121825504b20a2433f86790d7a150c00080dd04fe417c3ed80d50c0a0adc09e829b23620f6c715413d8c92191c62e90910c2e003c266813d0c710ade33e86490c8e013c7838ca1059a3bdc14fcc5d21223a6c09e429b85363354649845f19d10a6e166827b0d063aea06ec67f099e150c00086790c8e0a7c2678543046a037414d828b056332841668ef681bb0d04848927701b90a7e7858ce7052e0d040718daa85371b54590429980a639ea14bcfab059a339a10ac21519b60b1c6794197832e02e48d842939cee0b3464542898d7a0c2a140ce2702f233ba13dc2cd06123eb2072c0e51f5e33ac1668f8284833e347ba82eb1999087e10f8cdb19e60b1c665421f842a3e2c1758f72842b01e41668fb6841f05147ca41e5800230ec01a8cc481cb03947bb82e7199d039618480e483bf3f347d584611c4506660cc8f931faa0c2467d419983323e1c1798cd283330a8c03c8cee828b0c4c1638fbe819b0f643a040a9828a03340a280a901220b940a2826903c207941e582930fee230408481e103ca35a40a240c58c4e03140ef415d9dea3c141668cae816733bc1668fb280e729540ae8a210006052c301852b0166066414e8a5b0e7e0c3439b807302461f1c7ec8a3905ee3c3c1c182551e9d048e31b871c80e70574510862107fa1e8c7f68fd11456048c039837d1f763e3c19182cd04b233da0ccc14b000e000a059c12f14720bdc059415d826e052a059c62107fa005c0019229236a04b40a580b3103e20944118137205241cc405885711361ea451081df14aa1ffc0ae83830c2228ac5078155019e106c877803914b615342d68737033102ce8da812d238e18841fe9229025e000c0a488eb026e28043a18a2103be29543b583830a12083c30883a7141e28ac06780b321de045401c8a5b0a9a16b439b8325100a201c42b88a9033315f43bb828d0d6614fc473417782ee04bc48689ef03320ea44f08345212e23043fb82a101b622544ec4199825e278412889ef0792005c15089d9068a35740cc816c82ef04bc4f0890d04a2005c0bb89db07c2) (ReplayFast.packedGroup 6 0x19ec332803304ae037c03080b50052034415a83f903b213dc19f873b0eda0dfc7748ef9114a017c17940338c8e0d042a1867f0cfa00cc03d807905d61db4797407b8c8e0d042678665007a01d63b68cb0807b0b1c2ae8c831b8632ca019c67d0a8e18dc32383410cf2150c30180590cfe03740198cc7190e335c01a8e5f0fb6035409d813f18ee0ad48b640338c8e0d042a3862f0c6e150c267867f0cfa192403e805101da00cc69a8e671ede014c72f90650fb6035409d91131c3a06947c8403380a2191c1a0867f059a39c469b8e5f0fb61f8406a882f006619cc7dc8de50d2e002c0d68e20803b1af400f85470c6e01b42a18603002619fc33e867b0c92191c00e803d00ea095c0c180a280eb01d462a8d631b36363c03e8051059a03b472f8da31a2a1f6c62e805301aa165c8898db680eb01d403c876d1b1101d63b68c4e807b36146da8d9f04ae01e462d401d8d7a007c2a386370a86180c009867f0cfa19e433d8649003a036c070803d197a33dc02b8c450ece317402985971a1500f62a386370a86180c324803d05da1db43af8017187e32c465f8053058e165c659403d8cca32dc6638c8719e61d8401a8cf9007a1e1467a4057817202da00ec67b0d7a151c00f91c7003a021c31b806d0436004c33f867d0c8e095c0c182dd016a1e3416982d9234600340b0401d80ae021c35e8547003e18dc0368543099e004c33f867d0cf6191c33291b1115a01d413687e70fba01ec00e825701be02d41c1820b006a3a6200ec26d0fce0afc34b821b03ea004c33f867d0cf219ec35e86470cca21cc180827f0b76026405c801d0e52060204cc7dd016e1ca43998803040e1b0c745407b8306233c80a830080eb01ec0c18e79036a01d203dc07b04ae090404c80e119e9026605c81031b9a0b1c66e40878d7a151c3cc801e80f73bfc77782c71e3101d647c82ae80b3028404c84fc803f1af42a386790436150c301867d1ed6038c03a8257003e151c2a186031ed618ec030802903e2021c0a7401f8c76065c03d80130cfe19ec8e3801f0b9610f40b091a306760b6428e401f80261af48bc801f236242d40d1822b00b101d607186bd0a8e065c2a186031ed618ec10d807b0cf6004c33f864710e601d435e800d0ba901d62a385430c063dac31d885d0436172c21e81230b1e058419d8795205a01d40fc40e38d7a151c0cb85430c063dac31d885d00f619ec03680130c92038c08281230b06043c12b90150be60c0402988c905a203fc62780db187d043e7708055053217ca082c6bd0a8e086c03681970a86180c7b5863b01c62174009864722f2007c8d8810504ae3b8a082c87305a2330407fc0e1059a362a071c0130cfa3cea06eccb71e660b3479f40b98172333c1638cde81730bac03c8f76816f3e3c7dd82cd19ed02d676b8ed9058e3b72051cd811af60b1c6be407b8026137c40d91b080db086c00982e5007e105c35e8f6b0a8e00fc009867f05ca096c2a186030c76043c0368061122a07c40a7406da38e01ea027c5470a86180c03080290c3600c431d8e6f0d7617540368fe102c23da201fc6bd002619fc172825b0a8e150c3018637007e471c02780831fe201ee80a82f705ea05d40ee8a68809f1af42a3803f002619fc172825b0f32013c00692212295013e35e82e50a8606543d580b711bd00fe35e80130cfe0b9412d80610cf219f42a185470c0600a4018818f244243ba014d117212a13f200ec01d1f360b1c7e2401d803a3dcc79b8e6b027e0c74897401d858e157473a8f43063a0832009c01d01ce004a013c1cd0125004e0148013004e321400e825504b219fc33c867b0d7a199407c80851892316401a90ff0fc220bc255804f0a8e10d431b855d18a900a600e80f90026009c642801d0486095412c867f0cfa19e435e8c811996314414586ff199a426c8d88e79021a02e415b8c73198e073427f4027805219f4013801d04b203e46614029803a19e433e8259004e00a4665867b199e037435e80130dfe33343c28cd100f61d7c6634029804e19f433c86bd05d600a47c580dd002618dc01f40298d7a0bac06e867d0cfe00740098027014602d431b8e6700521bfc76a80e31f1902d600e86bd05d6037433e867f0026009c051879b072a02d403d8e66816b1bfc33e867b00523b543ed80d5027e0ad413280b481bb009c12c867d19a63de433c867d004e03747cf40e38fb603540b940dd804e19fc33e8e6d0d7a19f400e8013004e028c0148ed50fb6035409f8683056a46c47d140b5a3623e82051c2431d72090c759825919220bac03d8eb6804f009c07c801c80f718dc2a3403f8f360e6c01f4033a3621e1415a928d1f79009e00e82590cfe19e433d86650066320c66f8cdb006a43fc3f0882f004e335c2ae804f0869009e12c8033004e004c0d5803f0c6e338201fc6bd0bad00ce013824304b21af4163803f006632540d585d704b2090c0098637193100fe3ed80270026007412c867f0cf21af4324866500f600d487f820b086233cc18a8c430356144495a803f00a617542eb8605004218ac92b407b84b2321c2a38637191900ce35e801d00be0b1c01380d5027e3a0c15a801304b21af48d88cf50356175c31b8d08804f007412182590cfe19e433d86bd00f600cc013829319be325c6808ed5220a1f6c06a813f1d060ad48d88d0680f7))) (q (q (ReplayFast.packedGroup 6 0x34a02fc091017e02a202cd069156e21ec0568107226e00840a8802280af0bfc2068091056a102c8da80a9017e014c8348ab710f6008c056811f06f60c2c06985471b5d014e04882b505fe007c0ee82390295013e07681910476052c13492690e6207ea024c1af024a1cfc1328c7a801b049c0ee800d146500ae2e68936800300042e6808f0655000600085470055000621e802b009e054c20485cb0c6a026c1c982471f8621c42aa81ed0236150c000841b258e0a74024833100821db40c64049864638546c881cd008100061c9800100ad00ae21e804f00a6172c02c804903520aa43cd833d02a6099402f8641044e00aa02fc23d115d01661c8879a8093014c2e5879b00a6172c26a805902a6017c8b2826106e201242c5815a80bf0aa411380d3053a084202cc01d0e69015e02885a90d7d014e4478153211a1d64478405180024162027c8710e7d00fe7998191198d00f6000883c80673c141648ef480233a040084031a4420722015c0d30076030c6c24029a14e0782013c6050c36050a00fc01905fe02a200ec69f002b000435f40138026051410782e91ee5004e7c58feb05923eda000c289003a19f435e8001211a091433c809d047e014c00f801301e21e1437f827b19d1004e144801d0cf619f435e8001211a091407280130ec200a2000c01f0cfe0a2400e8001002619f433c867b0d7a191c00a8f4b1efe3f7c76280351cbe1f6c06a802703060d046738dab23c6015c3c28024804f004c144801d0cf200547a5867b1fbe19fc000867d1efe00d472f87db01aa3b1435e809d1f56095c02f813f00d63a0c0274015803e007400982890cfe19f433d86bd006200548d88785056a00ac0138033007d009e76d8f311e7a095c0134033807a014412b803301e21f6c1a4869b235501463b08f10807b3c3c12b80e4805700548d882b5003e1e1433f8289003a0004009867d0cf61af4323866503060d0462e90911cf207942b7804b00f600ac3f387eb0fba21d4105803d1e9e38447a8869b0e2e0d3c3a7402b843a088434d8f51068e389200ac0310cfe0a2400e8001002619f433d86bd0c8e19940158183068239e40f2801500a2016402b8d8d1b5a44446a940599d5a3b2464980791d86217403a405784da33a47a691e300f23f9442e8fce80a33ad47c0826d1b3100563f387dd0416015c3f387dd041600f47a78ead196a3d346c68e1100f21b0c15f80151e9221747a8403d863a33ac0708dae805719fc1448001002619f433c867b0d7a00ac3f387dd0066095c01e8ee68057004c144867d0d7a01ac12b8051005600a2028c29f192500ae015806d19aa3eb402891e30d2e428407881ad0686016470f406d8056017c09d88b722260d0c07891790b1e31d41668e1a80d73b6c7738ea11dee0b1c02f813b116e3c1c8898e0306863c4402cc58f22f100c600f867f0512007400080130cfa19e433d86bd0c8e1994172828b04b6060c02c87db01aa01ac03682b50572034c018892880db0b9414580590fb60354036406b8c8e060c8d88785056a01ac03dcead1d9201d63b08eca80db1bfc7d6813f1d8d01ae09f8fb11e7a1d847d74059807a081c02bcdc91e61013e15a91b11fb9007e144801d0cfa1af40e8801f048a4234027405385623b9a027c0b31f0d007e00e801305121af400f403f9d420a7c12b8c92807b00d482f81331cbe3c3c1458fde806700040f280e51cbe00a67988f3d004f0b3465a401f8cfe000433e867b0c8e19947c38ecd1b8a00d410587db01aa065c00f91b1056a04fc7d9818310ba066200fc8c921923f9c069826d1b61007633e86bd003a00a400f8027006608fc846815d01ce12aa019cc9901c235da013c01f0052007412b82451d52039c6bb401f8052007435e8543099e151c009867f0cfa19ec32386650c6e471c00f8257048a060c013803f064d009e6b980e71d45007e31b8033003e35cc0708c94803f007c73c803d1922325c6258c6f0aba009a01ec07901c235ba00fc01f1ade038464840338c6e08fc8468fe9003e05fc07c82eb1dc900a600e86bd0a8e150c30184cf002619fc33e86790cf6191c332834100b200cc01e80290c6e013c02b80dd042a014c499823f00d6321c66b8ca319ea07cc18e828b21fe1b0c10687db0e561c0a035c0f90589014e75e82cd1929013e35e8547005218dc019801d04ae091401f8ea28053007435e80130cfa19e433d802904ae091420b804f1d5100a635e803d0c8e0d0400e80291d820b3464c40298d7a151c33c867d0a86180c02c86470682192411f806b0052034430d8231044e0574018863b20fa03cc07c8c4700a608b44d0403d8c8e1af41a0801d0cfa00f475c8245047e057407c8cd2807b00cc00e86bd0a8e19f431b806d198e3adc07c823f1dd100ce32386bd0682007433e8679006600f4036807519863acc07c823f1dc901d635e867b0cfa169c3238341006619e4009803d00da015c175807480db007433e8257048a00fc74e403d8b4e150c2a386031ef200f40308209005100f61758cd28067191c35e8341003a150c26780130cfe19f433d8665058e007c1228eab0eda3afa00fc0790b4e00f402b401d8d7a151c009867d0cf6191c036801f0c6e021c00e83410066015c12b8f1b1e020b1c77840338cf219f42a185470c06016432383410c5e18dc10d84cf0cfe) (ReplayFast.packedGroup 6 0x23c061c0bd0ba902fe08a807e817b008407e4087810e00e427b8e6f22810216024808481730e1c45640b7940227d468989fa812f02dc0108096816f0ffc07e820081670eb4518407b84ae091448a82dc8087014c03d806f00861394908864b112102a605980a9196902ce0c281911ba9011e021804700dd02be18a8510815b013c03840a9830e319a04ec7ab0602069a04dc09d013502667108e1d059238a2047c099011d00fe34f86a1015a02a401f80530092447401e816722fe0ed400d8139038902a634f86510c8e01240a6403f862a092c12b82550d4a1a84346805300fe04a409083d92186410c05483430566242418092bf04fe0a84102821f0206012c06e81f7007e42840c8866f0fce457464340a9815a01fc02981210252410c005921900d202a481340ad8d42095435283710b42005c0b48161009200f4054c24b04aa035a04fc09f1bd5027604e8f55058e3cd204ec44305920272053c5ff0ef5026e7a08f2f06263cfa04cc09b0556026204dc09b05aa0a8c7b8409b81363df2050cde51bbe0b246f5409f813e0b1c1898de6813f37841748ddc813b3ccc1748f2e81370b1c7d44099811e0ba41898f6c803f1eac00f40978a6e14ac5ea409180921e5a047c08f1ef63dbc16d8f88811f023c7d382c91f95023e16183031f69000647e8000804f009c0004007800e0002044c2a50001021e0a78000810b448c0004083826e000203fc089000101f6067800080f71bac0004079929e000203bc9d7000101d68a5800080e3451c000406f9c8e0002036d151000101ae8b3800080d3185c000405f8b92000202ec61b0001016629f800080af18e400040558c6e0002029c6050001013e301800080931864000403b852a0002014c0010c320fec01e401180020f6c30281c5000200a41ed886707f61864008822905f2089c13887e3156a081405390b6805300041ed88670c32004411380af258a2ad485b4011800200441508001002201b4010839d02c200ec02483db044a186443380290222059c6a490572111013636a8aa8807700040268011202a000c024806d004208940b0839d009e005c0b3805300fe12c401d405398e207a4098404f800200440368021073a058480a8003009208942e4873f00fe015465e404d80020f6c30281c5000200440368021073a058417c8049044a144407791170099012617c800107b609c41128605038e4994354403b85f2098a015c4bf04dd00a603a817c8043042c000401f83ae007c0e98ee4803f075c0e98079193d006639981bf21a9000600c8001029600841e687790032000408982a904a203040dc852b0292032c399802904760bd48ab8d69003e1bb445c88bf11821cd440487c5031638cc080830507ce0a0a014c00100320a82000c14900020a42010c14900520fc4010402980520a3c0cf80190362135413b81bb07aa03dc46087f70056396416b402b89aa06ec1e78b0f1be649040d94029833a0a3c00c81ef00e2052a010c001203100660ee8149005207741548149004200640f34021855207740a4810903d60cb4049401989220006085809905fe014c00c830b0001006606c802307aa00642e6808f0056016401d400185fe014c06c801900be024415a801f07aa000402c86e904ba15246d58ce72266066c8f2400180a60bfc04c801f0002013c83481c3156e02b408f802101060122027c6e904ba152471140018122014c011800100320bfc02f809905ca007c0278101014a41a40ed86e904ba152404f8f4b047a0d1c762404f85fe036404880230002074404c87c3203e017407b82650e7e015c0ed86e904ba15241be8f4a803f006403b810b003e008c065804f00d602640c48075228601a403d406b803e008c00c849102ce01ac027810b019603e40c98e0480db405405e406b8216007c01181790195013e085801f0046174a00fc06d0216007c02780710bad013e027801f021625cc036807700321734258913f0c12051c1f881dd00de4062027c10b003e038407d80f9072a01ac6c68d7f01220bfc06c804e803f01ac085807704ca1cfc042873f02160994035806d07aa024417f801f03a202fc07d81dd1b5e01bc2a4805900ad01be2e680a080d7042c03783d5003201f4043806b07da0bf42078377012e062c0a5800303622adc08a853303f5025e0ee818503d604240f385330125021e1ea80191cb2034a03ec01912e6034a038ce5d09aa03aa037c3d5240a01aa036c06f021601dc0368053092101be0858077003201bc038803b8a8a135401d8c0103a209743748203081a032402f856b1b5501c603b800300fe1514038807d21f2034c0b182cf05f61a640ff87f5222e1164466407d80ee01f404c807a80e3000c2a2807103ba02a2038c00300ee1fd493b9117010d01be085807707aa006480a8ab710f609f404e812d10b6421c0378071012e04e405980990136086412f91d5003502ce1ea809d202a09f40968ab70032216c04b908700de21ec08580771d2201ec050c14b0226084c11d4097821600641ca897300f608cc1288113012e08ea04ec27d202a02841ca809c8143042c03a814b022608ec1098422813b09f41ea887b156e042c00c80990e7e026e03b8265010a43e40954099881a0742043c07700fb064c7f4407b832603840c88d8e80eb064c5c3406d80460e448fa406b8032)) (q (ReplayFast.packedGroup 6 0x7c0118009000d001680a80070002008400280ad00be005c0058745017a020c8da802f0e7e4acc039917924e2058447a86e5016e1b5c7b1400b809e01c40108001000e02f480a8175001a14ac005800500be005c3a683fd012201cc37691c70176406c01789f2801b001c00080bd00160014042805f002e1d340178a268017001c0368021000e000405e9015001a28c40ba800500be005c527822300160a1c8a2808d03f207f450c816b144d002e0038021001500360108007000205d42958f1100170c048ca82d10075001e0008021001a001c05e89e0800f000405e8003202a000400680bd02ee279c4f782f713b2010c4ef83df06fe00e2002c085000202f4001830b053a013c002800707fa002c784800f01863f848da84c90069003e06191c7236a0b442c7803a8017000401080c8800f0a74185800d0042000405e82a113c20bdc016902f00550016000800d017a014400e8029223a279c069913b13b5000601081e9001a001c0028001012616fc5598aa9009a1cc42ff8537014e22fc42f800f06ee002c1839255002241442b480170bc62fdc0248a688023061c007c00d00022acc00280930e62013405388bf0f52001c2ff85bf02de00dc6ff829d0e8a02fc0068ab30e62013405388c1109a22fc42f8aa90a6e0f6402985ff20a215a400b85e30a96017c26e801b007a019c0528459007e07040669086800f00340028001012616fc39f804103d22acc5448aa9009a17fc1c283cd023214cc0d0852d006e093c54c8235002e1acc3a2805f004a019c4628011238a1cd2002c00d000a000404985bf03d2016c80a8a8914d214b436b8385000e0062002d0150009002e0068387109500161ec8075014a01fc08a800b001a000404985bf03d2016c0028a9914d21cc42ff83a107021b5c01b816d000f0a74003801680170f6403a80a5019a099c002c00d0002024c0f4805b14d21cc493440018106002c000800f000a07a4055400580160012007c73f001608bc0098005801e14640f480048027471c8da800b00a600040b786e9002a00c40ea8d0103d2064c00280551fe5002e029800102de002c28c806d0026008c1fe91b50106043439f8027005e05841ce8f61006a01bc2738045096e00cc1178f6280671cfc01987071eb9011639f828504d600ce36b8116804f025c005c00102de003c0138015238e00c40058013002e000400780270dd2014c0b78083238e075439f918100aa0f0c01992b3223a4a243fa81bd008a0ab407a40458dd21cc4296865b1fbd00ce11b80a9070e0e1408a816d16e9002e00780150002009c374816f0106471c018800b0b6e16fc00b82ad02be05841ce8193197100c604691850065002e8e38083001e0054000802702de00c4180928905964474959846300161f5c359804480631cfc117808a801706dc0058030808b0e1c1c28ae709c22dc2018ccb701da34ba00ac0230a8601b2007c16f002a008c036800f00131e4400440238026030a00ac16f00ee0164041802f02c20e7411b400d804202f402381cb03ba078c150800302ea00b400680070062226480f8014801b02f401081dd03c60a844fa8047018201148ab86ed0d16280c01d8745002e00341e780470c2a06e410b85070045012618383d707ee1d64139815906dd011e05e81cb03ba008405940438a561cd4376830f0bfe024a007c049001d00fe0248274807b01242cf4015947200544fa80e9146500b600a81e3005900967f580250eba3fca018c311069500be02483fd017a088c8b88001021a46d47f0815500fa030c062841b005e011c01884c70c9a01aa01cc567012500d60248585134100ce029915e801b078c006403180b223a2017c05909f100ae4f089e9212e27ba011c5ad0161007e02e800e802b28e436b89f48027017c38e80bd010e015403480bd07fa00f439791b50106056c021815721510026004804900a6150c02b4009804203f403c9015002a021c00f800900261e1400d85a10aaa018c91080888027008480a80fd002a021c00f809d07f6002448a81410e6a00ec0118253049208f404d82e3077605841dc827905c2468c93684f7002600ac05980c1005b073c4f7402b820605ec04c402380a642cc16f83b90061007e48a8259003a095c03d87ab016a028c05c82ae802b008407e802b002a014400e803f0076007a007c4ed00ea01bc1ec82bc8013030c00b800f0012008c065400f801e0bc4050802b02de05c404c8063244201ba007c02b001202f40c7806101ce0502004c08f0066030c0158021002e094c04d800904920bb401580bd031e019427b8253013602bc016800f0e0a15b41648ebc805b38841648e1c801f1f9c3ee802b04a6026c27b80af017a063c0078039005a02041538013005e0a3401580bd010e05ec059402f8cce00ac05e818f1ede39c401a809e805b1f9c3ee802b017a063c030814100ca012c0168f6f1ce219ac017809e805b02543f487c10fce1f74164828d1d6e399c0fa866d005a1e7c86d813504fe031c15a809c815f00ac05e818f00ca0ccc7da8f891c523b3c33b803502761f9c3ee809f815e082a004c017018600ac019829d013e05947da8f8905820aec0678333049a1f6c06a823d1d9e04ec8508e290686008c00440cf849200aa019c08f034e0154790808f034e015401940cb825e03261508174811f) (ReplayFast.packedGroup 0 0x17a00140008002800b02f4003800500b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30637 : (runProg 6 (evenMask 217) (s30637,get4 s30637 0) p30637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h60 h64 h78 h80 h84 h103 h106 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30637 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,(R Z7841 u64 64),(R u1 Z5 1)⟩,⟨Z883,(R Z4964 u126 126),Z883,Z883⟩,⟨(R u16 Z1623 16),(R Z5791 u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2337 45),Z7314,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3760,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1096,(R Z5228 u106 106),Z1096,Z1096⟩,⟨Z1832,Z6796,Z1832,Z1832⟩,⟨(R u113 Z2553 113),Z7542,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z376 8),Z4204,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5452 u126 126),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1983,Z6875,Z1983,Z1983⟩,⟨(R u56 Z2846 56),Z7657,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z574,(R Z4523 u103 103),Z574,Z574⟩,⟨(R u60 Z1423 60),(R Z5618 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2217,Z7111,Z2217,Z2217⟩,⟨(R Z3182 u64 64),Z7744,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z959 u20 20),(R Z4989 u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6139,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7363,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3837,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,Z5252,Z1133,Z1133⟩,⟨Z1853,Z6821,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z7570,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4247 u126 126),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1327,(R (R Z5492 u106 106) u126 126),Z1327,Z1327⟩,⟨Z2035,Z6972,Z2035,Z2035⟩,⟨(R u113 Z2933 113),(R Z7677 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z599,(R Z4582 u126 126),Z599,Z599⟩,⟨(R u29 Z1470 29),(R Z5656 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2239,Z7137,Z2239,Z2239⟩,⟨Z3320,Z7763,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1023 84),Z5016,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1763 u106 106),Z6723,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2494 49),Z7501,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3877,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1169,Z5279,Z1169,Z1169⟩,⟨Z1869,(R Z6838 u64 64),Z1869,Z1869⟩,⟨Z2681,(R Z7604 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z537,Z4352,Z537,Z537⟩,⟨Z1359,(R Z5534 u103 103),Z1359,Z1359⟩,⟨(R (R Z2077 u103 103) u120 120),Z7019,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7699,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4651 u106 106),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5691 u106 106) u126 126),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u60 Z2259 60),Z7165,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3385,Z7784,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1039 84),(R Z5049 u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1815,Z6751,Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z7520,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4082,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1199,Z5425,Z1199,Z1199⟩,⟨Z1951,(R Z6855 u64 64),Z1951,Z1951⟩,⟨Z2779,Z7640,Z2779,Z2779⟩⟩,⟨⟨Z558,(R Z4442 u106 106),Z558,Z558⟩,⟨Z1396,(R Z5575 u126 126),Z1396,Z1396⟩,⟨Z2154,Z7087,Z2154,Z2154⟩,⟨(R u60 Z3056 60),(R Z7722 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z784 16),Z4926,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1555 29),(R Z5726 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2303 45),Z7251,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3495,Z7810,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7848 u64 64),(R u65 Z21 65)⟩,⟨(R Z906 u20 20),(R Z4971 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1645,Z5802,Z1645,Z1645⟩,⟨Z2382,Z7338,Z2382,Z2382⟩⟩,⟨⟨(R u84 Z181 84),Z3764,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1107,Z5236,Z1107,Z1107⟩,⟨Z1836,Z6802,Z1836,Z1836⟩,⟨(R u113 Z2557 113),Z7546,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4215,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z5458,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1994,(R Z6880 u64 64),Z1994,Z1994⟩,⟨(R u56 Z2853 56),Z7661,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z578 16),Z4535,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R Z1434 u20 20),(R (R Z5625 u103 103) u106 106),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2222,Z7118,Z2222,Z2222⟩,⟨(R u127 Z3244 127),Z7748,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z968 84),Z4997,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6475,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2456 u64 64),Z7377,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u8 Z263 8),Z3859,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1142,Z5259,Z1142,Z1142⟩,⟨Z1857,Z6825,Z1857,Z1857⟩,⟨(R u113 Z2613 113),(R Z7577 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z502 78),Z4322,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1333,Z5509,Z1333,Z1333⟩,⟨(R u8 Z2039 8),Z6977,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u60 Z2947 60),Z7682,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z606,(R Z4592 u103 103),Z606,Z606⟩,⟨(R u29 Z1474 29),(R Z5664 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2243,Z7146,Z2243,Z2243⟩,⟨Z3333,Z7770,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1027 84),Z5023,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1774,Z6734,Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z7505,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z340,Z4054,Z340,Z340⟩,⟨Z1177,(R Z5286 u103 103),Z1177,Z1177⟩,⟨(R u109 Z1906 109),Z6842,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z7609,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z543,Z4374,Z543,Z543⟩,⟨Z1369,(R Z5540 u126 126),Z1369,Z1369⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7030 u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z3003 60),Z7705,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4666 u106 106) u126 126),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1504 29),Z5708,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2273,(R Z7172 u64 64),Z2273,Z2273⟩,⟨Z3417,(R Z7795 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z5211,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,Z6757,Z1820,Z1820⟩,⟨(R u49 Z2524 49),Z7525,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4095 u106 106),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1204 8),Z5433,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1961,Z6859,Z1961,Z1961⟩,⟨(R (R Z2784 u120 120) u126 126),Z7645,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z562,Z4452,Z562,Z562⟩,⟨Z1406,(R Z5590 u103 103),Z1406,Z1406⟩,⟨Z2159,Z7092,Z2159,Z2159⟩,⟨(R u60 Z3066 60),(R Z7731 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4930 u106 106),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1567 29),(R Z5733 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2314 109),Z7267,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3501,(R Z7816 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z921 84),Z4979,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1654,(R (R (R Z5821 u103 103) u106 106) u126 126),Z1654,Z1654⟩,⟨(R u45 Z2393 45),Z7345,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3774,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1118,(R Z5240 u106 106),Z1118,Z1118⟩,⟨Z1840,Z6808,Z1840,Z1840⟩,⟨(R u49 Z2578 49),(R Z7551 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4227 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1299 93),(R Z5471 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2000,Z6889,Z2000,Z2000⟩,⟨(R (R u56 Z2865 56) u64 64),Z7665,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),Z4555,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1445,(R Z5633 u106 106),Z1445,Z1445⟩,⟨Z2229,Z7122,Z2229,Z2229⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7752,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,(R Z5004 u103 103),Z988,Z988⟩,⟨Z1735,Z6601,Z1735,Z1735⟩,⟨Z2472,Z7490,Z2472,Z2472⟩⟩,⟨⟨(R u78 Z290 78),Z3863,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1146,Z5263,Z1146,Z1146⟩,⟨Z1861,Z6829,Z1861,Z1861⟩,⟨(R u113 Z2617 113),Z7583,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z519,Z4331,Z519,Z519⟩,⟨Z1345,Z5516,Z1345,Z1345⟩,⟨(R u8 Z2043 8),Z6987,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u60 Z2958 60),Z7689,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4603,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1481 29),Z5674,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u60 Z2248 60),(R Z7151 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3351,Z7774,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1031 84),(R Z5030 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1787,Z6738,Z1787,Z1787⟩,⟨(R u113 Z2511 113),Z7509,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4063,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1184,(R Z5293 u106 106),Z1184,Z1184⟩,⟨Z1930,Z6846,Z1930,Z1930⟩,⟨(R u56 Z2738 56),Z7625,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z547,(R Z4415 u126 126),Z547,Z547⟩,⟨Z1382,Z5554,Z1382,Z1382⟩,⟨(R u45 Z2096 45),Z7054,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u127 Z3037 127),Z7710,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z767,(R Z4687 u126 126),Z767,Z767⟩,⟨(R u93 Z1527 93),Z5712,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7231,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3460,Z7800,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z5216,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z6768,Z1824,Z1824⟩,⟨(R u49 Z2529 49),Z7532,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4114 u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u8 Z1215 8),Z5438,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1966,Z6863,Z1966,Z1966⟩,⟨(R u56 Z2794 56),Z7649,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u16 Z566 16),Z4474,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1410,Z5599,Z1410,Z1410⟩,⟨Z2197,Z7099,Z2197,Z2197⟩,⟨(R (R u60 Z3073 60) u64 64),Z7735,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4953,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5745 u126 126),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2322 109),Z7284,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3527,(R Z7822 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,(R Z4983 u103 103),Z934,Z934⟩,⟨(R Z1658 u80 80),(R Z5838 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7351,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,Z5247,Z1124,Z1124⟩,⟨Z1849,(R Z6817 u64 64),Z1849,Z1849⟩,⟨(R u49 Z2589 49),Z7559,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z475,Z4234,Z475,Z475⟩,⟨Z1315,(R Z5479 u126 126),Z1315,Z1315⟩,⟨Z2030,Z6947,Z2030,Z2030⟩,⟨Z2916,Z7669,Z2916,Z2916⟩⟩,⟨⟨Z589,(R Z4563 u106 106),Z589,Z589⟩,⟨(R u84 Z1453 84),(R Z5645 u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2235,Z7129,Z2235,Z2235⟩,⟨(R u127 Z3300 127),(R Z7758 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1019 84),(R Z5010 u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1759 u106 106),Z6683,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2483 u80 80),Z7495,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z296 u72 72),Z3873,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1154,(R Z5270 u106 106),Z1154,Z1154⟩,⟨Z1865,Z6834,Z1865,Z1865⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7596 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z531,Z4336,Z531,Z531⟩,⟨Z1354,Z5526,Z1354,Z1354⟩,⟨(R u8 Z2048 8),Z7004,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2965,Z7694,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4616 u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5681 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2253,Z7160,Z2253,Z2253⟩,⟨Z3359,Z7778,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1035 84),(R Z5037 u106 106),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1800,Z6743,Z1800,Z1800⟩,⟨(R u113 Z2515 113),Z7514,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4075,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1195,(R Z5305 u126 126),Z1195,Z1195⟩,⟨Z1946,Z6850,Z1946,Z1946⟩,⟨(R u56 Z2750 56),Z7634,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z554,Z4430,Z554,Z554⟩,⟨Z1391,(R Z5566 u106 106),Z1391,Z1391⟩,⟨Z2138,Z7083,Z2138,Z2138⟩,⟨(R u127 Z3044 127),Z7715,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4922,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5719,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2297 45),Z7243,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3469,Z7805,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3739,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u93 Z1083 93),Z5224,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z6775,Z1828,Z1828⟩,⟨(R u113 Z2549 113),Z7537,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4196,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u84 Z1228 84),Z5445,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1972,Z6867,Z1972,Z1972⟩,⟨(R u127 Z2831 127),Z7653,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u16 Z570 16),Z4515,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1414,Z5603,Z1414,Z1414⟩,⟨Z2209,Z7107,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7740 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4957,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5769 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2331 45),Z7307,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3533,Z7830,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3543,Z7844,(R u1 Z18 1)⟩,⟨Z900,Z4968,Z900,Z900⟩,⟨(R Z1628 u64 64),(R Z5796 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2357 109),Z7335,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3761,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1101,Z5229,Z1101,Z1101⟩,⟨Z1833,Z6797,Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z7543,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,Z4210,Z406,Z406⟩,⟨Z1254,Z5454,Z1254,Z1254⟩,⟨Z1984,Z6876,Z1984,Z1984⟩,⟨(R u56 Z2847 56),Z7658,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z575,(R Z4527 u106 106),Z575,Z575⟩,⟨(R u60 Z1426 60),Z5619,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2218,Z7112,Z2218,Z2218⟩,⟨Z3183,Z7745,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R Z960 u20 20),Z4991,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6201,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,Z7372,Z2435,Z2435⟩⟩,⟨⟨(R Z244 u77 77),Z3854,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1134,Z5253,Z1134,Z1134⟩,⟨Z1854,Z6822,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z7571,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4248 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1329,Z5494,Z1329,Z1329⟩,⟨(R u56 Z2036 56),Z6973,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2934 113),Z7679,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z600,(R Z4583 u126 126),Z600,Z600⟩,⟨(R u29 Z1471 29),Z5657,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2240,Z7138,Z2240,Z2240⟩,⟨Z3325,(R Z7765 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1024 84),(R Z5019 u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1765,Z6726,Z1765,Z1765⟩,⟨(R u49 Z2497 49),Z7502,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3878,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1171,Z5280,Z1171,Z1171⟩,⟨(R u45 Z1873 45),Z6839,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z7605,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z539,(R Z4362 u126 126),Z539,Z539⟩,⟨Z1360,(R Z5535 u106 106),Z1360,Z1360⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7024,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7700,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4655 u106 106),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1500,Z5693,Z1500,Z1500⟩,⟨(R u60 Z2261 60),(R Z7166 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3393,(R Z7786 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1040 84),Z5208,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1817 u103 103),Z6753,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),(R Z7521 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4084,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1200,Z5426,Z1200,Z1200⟩,⟨Z1954,Z6856,Z1954,Z1954⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7642 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z559,(R Z4443 u106 106),Z559,Z559⟩,⟨Z1401,(R Z5579 u126 126),Z1401,Z1401⟩,⟨Z2156,Z7088,Z2156,Z2156⟩,⟨(R u60 Z3060 60),Z7724,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4927,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1556 29),(R Z5727 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2306 45),Z7257,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3496,(R Z7811 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7850 u64 64),(R u65 Z22 65)⟩,⟨(R Z907 u20 20),(R Z4972 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1647,(R Z5805 u126 126),Z1647,Z1647⟩,⟨(R u45 Z2383 45),Z7340,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z182,Z3765,Z182,Z182⟩,⟨Z1108,Z5237,Z1108,Z1108⟩,⟨Z1837,Z6803,Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z7547,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4218,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z5459,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,Z6881,Z1996,Z1996⟩,⟨(R u56 Z2856 56),Z7662,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z579,Z4536,Z579,Z579⟩,⟨Z1440,(R Z5626 u103 103),Z1440,Z1440⟩,⟨Z2223,Z7119,Z2223,Z2223⟩,⟨(R u127 Z3245 127),Z7749,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z969 84),(R Z5000 u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1712,(R Z6529 u64 64),Z1712,Z1712⟩,⟨Z2466,Z7380,Z2466,Z2466⟩⟩,⟨⟨(R u78 Z281 78),Z3860,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1143,(R Z5260 u103 103),Z1143,Z1143⟩,⟨Z1858,Z6826,Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z7579,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4326,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1336,Z5510,Z1336,Z1336⟩,⟨(R u56 (R u8 Z2040 8) 56),Z6979,(R u56 (R u8 Z2040 8) 56),(R u56 (R u8 Z2040 8) 56)⟩,⟨(R u60 Z2949 60),Z7685,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z607,(R Z4595 u106 106),Z607,Z607⟩,⟨(R u29 Z1475 29),Z5667,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2244,Z7147,Z2244,Z2244⟩,⟨Z3335,Z7771,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3674,Z88,Z88⟩,⟨(R u84 Z1028 84),Z5024,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1782,Z6735,Z1782,Z1782⟩,⟨(R u113 Z2508 113),Z7506,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z343,Z4055,Z343,Z343⟩,⟨Z1180,(R Z5287 u103 103),Z1180,Z1180⟩,⟨(R u109 Z1917 109),Z6843,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2731 u125 125),Z7610,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z544,Z4378,Z544,Z544⟩,⟨Z1374,Z5546,Z1374,Z1374⟩,⟨Z2083,(R Z7035 u64 64),Z2083,Z2083⟩,⟨(R u60 Z3007 60),Z7707,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z724,(R (R Z4667 u106 106) u126 126),Z724,Z724⟩,⟨(R u29 Z1505 29),(R Z5709 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2275,Z7203,Z2275,Z2275⟩,⟨Z3422,Z7797,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1050 29),Z5212,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1821,Z6759,Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z7526,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z363 8),Z4099,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u56 Z1205 56),Z5434,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1962,Z6860,Z1962,Z1962⟩,⟨(R (R Z2786 u120 120) u126 126),Z7646,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z563,(R Z4462 u126 126),Z563,Z563⟩,⟨Z1407,Z5593,Z1407,Z1407⟩,⟨Z2161,Z7093,Z2161,Z2161⟩,⟨(R u60 Z3067 60),(R Z7732 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4931,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1580 93),(R (R Z5736 u106 106) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2315 109),Z7272,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3503,Z7818,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z922 84),Z4980,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1655 u80 80),(R Z5823 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2395 45),Z7346,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1119,Z5241,Z1119,Z1119⟩,⟨Z1845,Z6810,Z1845,Z1845⟩,⟨(R u49 Z2579 49),Z7553,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4228 u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1304,(R Z5474 u106 106),Z1304,Z1304⟩,⟨Z2001,Z6893,Z2001,Z2001⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7666 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u16 Z583 16),Z4556,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u84 Z1447 84),(R (R Z5636 u106 106) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2230,Z7123,Z2230,Z2230⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7753 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),(R Z5005 u106 106),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1736,Z6677,Z1736,Z1736⟩,⟨Z2473,Z7492,Z2473,Z2473⟩⟩,⟨⟨(R u78 Z291 78),Z3864,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1147,(R Z5266 u126 126),Z1147,Z1147⟩,⟨Z1862,Z6830,Z1862,Z1862⟩,⟨Z2628,Z7588,Z2628,Z2628⟩⟩,⟨⟨Z522,Z4332,Z522,Z522⟩,⟨Z1347,(R Z5519 u126 126),Z1347,Z1347⟩,⟨(R u56 Z2044 56),Z6992,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z2959 60),Z7690,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4604,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1483 29),Z5675,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2250 60),Z7152,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3352,(R Z7775 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1032 84),(R Z5031 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1788,Z6740,Z1788,Z1788⟩,⟨(R u113 Z2512 113),Z7510,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4064,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1187,(R (R Z5296 u106 106) u126 126),Z1187,Z1187⟩,⟨Z1937,(R Z6847 u64 64),Z1937,Z1937⟩,⟨Z2744,Z7630,Z2744,Z2744⟩⟩,⟨⟨Z548,Z4422,Z548,Z548⟩,⟨Z1383,(R Z5557 u126 126),Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z7060,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3038 127),(R Z7711 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z768,(R Z4702 u126 126),Z768,Z768⟩,⟨(R u93 Z1528 93),(R Z5715 u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7233,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3463,Z7801,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z5217,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z6769,Z1825,Z1825⟩,⟨(R u49 Z2530 49),Z7533,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z4115 u126 126),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u56 Z1216 56),(R Z5441 u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1968,Z6864,Z1968,Z1968⟩,⟨(R u56 Z2797 56),Z7650,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z567,Z4496,Z567,Z567⟩,⟨Z1411,(R Z5600 u103 103),Z1411,Z1411⟩,⟨Z2198,Z7100,Z2198,Z2198⟩,⟨(R (R u60 Z3074 60) u64 64),Z7736,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4954,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5756,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7285,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3528,Z7824,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3596,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,(R Z4984 u106 106),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5841 u106 106) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),Z7354,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1125,Z5248,Z1125,Z1125⟩,⟨Z1850,Z6818,Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R Z7565 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z483,Z4235,Z483,Z483⟩,⟨Z1321,(R Z5483 u103 103),Z1321,Z1321⟩,⟨Z2032,Z6950,Z2032,Z2032⟩,⟨(R u113 Z2921 113),Z7670,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z593,(R Z4564 u106 106),Z593,Z593⟩,⟨(R u84 Z1456 84),Z5653,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2236,Z7130,Z2236,Z2236⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7760,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1020 84),(R Z5013 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1760 u106 106),Z6713,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2484 u80 80),Z7497,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1155,Z5272,Z1155,Z1155⟩,⟨Z1866,Z6835,Z1866,Z1866⟩,⟨(R u84 Z2664 84),Z7597,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z533,(R Z4342 u106 106),Z533,Z533⟩,⟨Z1355,Z5527,Z1355,Z1355⟩,⟨(R u56 (R u8 Z2049 8) 56),Z7011,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7696 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4623 u103 103) u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5682 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2254 60),Z7161,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3361,Z7779,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1036 84),(R (R Z5040 u106 106) u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1812 u103 103),Z6745,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z7515,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4078,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1196,Z5418,Z1196,Z1196⟩,⟨Z1947,Z6851,Z1947,Z1947⟩,⟨Z2753,Z7635,Z2753,Z2753⟩⟩,⟨⟨Z555,Z4431,Z555,Z555⟩,⟨Z1393,(R Z5567 u106 106),Z1393,Z1393⟩,⟨Z2145,Z7084,Z2145,Z2145⟩,⟨(R Z3049 u124 124),Z7716,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4923,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5720,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2299 45),Z7245,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3488,(R Z7807 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z150,Z3756,Z150,Z150⟩,⟨(R u93 Z1088 93),Z5225,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1829,Z6776,Z1829,Z1829⟩,⟨(R u113 Z2550 113),Z7539,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4198,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1229,(R Z5447 u106 106),Z1229,Z1229⟩,⟨Z1973,(R Z6868 u64 64),Z1973,Z1973⟩,⟨(R (R Z2836 u103 103) u120 120),Z7654,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z571 16),Z4516,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1416,(R Z5606 u126 126),Z1416,Z1416⟩,⟨Z2210,Z7108,Z2210,Z2210⟩,⟨(R Z3179 u64 64),Z7741,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4959 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5774,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2332 45),Z7308,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3534,Z7834,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3563,Z7846,(R u65 Z19 65)⟩,⟨Z901,Z4969,Z901,Z901⟩,⟨Z1639,(R Z5797 u106 106),Z1639,Z1639⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7336,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z176,Z3762,Z176,Z176⟩,⟨Z1102,Z5230,Z1102,Z1102⟩,⟨Z1834,Z6798,Z1834,Z1834⟩,⟨(R u113 Z2555 113),Z7544,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4211,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),(R Z5456 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,(R Z6877 u64 64),Z1987,Z1987⟩,⟨(R u56 Z2850 56),(R Z7659 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z576 16),Z4531,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 Z1429 60),Z5620,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2219,Z7115,Z2219,Z2219⟩,⟨(R u127 Z3242 127),Z7746,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z962,Z4992,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6203,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u16 Z2442 16),Z7375,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨Z1135,(R Z5256 u126 126),Z1135,Z1135⟩,⟨Z1855,Z6823,Z1855,Z1855⟩,⟨(R u113 Z2605 113),Z7573,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z497 78),Z4318,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1330,(R Z5497 u126 126),Z1330,Z1330⟩,⟨(R u8 Z2037 8),Z6974,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2939 113),Z7680,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z601,(R Z4584 u126 126),Z601,Z601⟩,⟨(R u29 Z1472 29),Z5658,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2241,Z7139,Z2241,Z2241⟩,⟨Z3328,(R Z7767 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1025 84),(R Z5021 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1770,Z6728,Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z7503,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z320,Z3879,Z320,Z320⟩,⟨Z1172,(R Z5283 u126 126),Z1172,Z1172⟩,⟨(R u45 Z1886 45),Z6840,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2708 113),Z7607,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z541,(R Z4363 u126 126),Z541,Z541⟩,⟨Z1365,Z5536,Z1365,Z1365⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7028,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2999,Z7702,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4656 u106 106),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1501 29),(R Z5696 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2262 60),(R Z7169 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3395,Z7788,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1041 84),Z5209,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1818,Z6755,Z1818,Z1818⟩,⟨Z2522,Z7523,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z360 8),Z4087,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1201,Z5431,Z1201,Z1201⟩,⟨Z1957,Z6857,Z1957,Z1957⟩,⟨(R (R Z2782 u120 120) u126 126),Z7643,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z560,Z4447,Z560,Z560⟩,⟨Z1402,Z5587,Z1402,Z1402⟩,⟨Z2157,Z7089,Z2157,Z2157⟩,⟨(R u60 Z3061 60),Z7725,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4928,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1564 29),(R (R Z5730 u103 103) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2312 45),Z7258,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3498,Z7813,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z4974,Z908,Z908⟩,⟨Z1650,(R Z5809 u126 126),Z1650,Z1650⟩,⟨(R u45 Z2384 45),Z7341,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3767,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1111,Z5238,Z1111,Z1111⟩,⟨Z1838,(R Z6805 u64 64),Z1838,Z1838⟩,⟨Z2575,Z7548,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z446 65),Z4219,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),(R Z5462 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1998,(R Z6882 u64 64),Z1998,Z1998⟩,⟨(R u56 Z2859 56),Z7663,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z580,(R Z4546 u126 126),Z580,Z580⟩,⟨Z1442,(R Z5627 u103 103),Z1442,Z1442⟩,⟨Z2224,Z7120,Z2224,Z2224⟩,⟨(R u127 Z3246 127),Z7750,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z970 84),Z5002,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1723,(R Z6531 u64 64),Z1723,Z1723⟩,⟨Z2467,Z7390,Z2467,Z2467⟩⟩,⟨⟨(R u78 Z282 78),Z3861,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1144,(R Z5261 u106 106),Z1144,Z1144⟩,⟨Z1859,Z6827,Z1859,Z1859⟩,⟨(R u113 Z2615 113),Z7580,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z512,Z4327,Z512,Z512⟩,⟨Z1341,(R Z5514 u106 106),Z1341,Z1341⟩,⟨Z2041,Z6984,Z2041,Z2041⟩,⟨(R u60 Z2950 60),(R Z7686 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z611,Z4599,Z611,Z611⟩,⟨(R u29 Z1477 29),(R Z5670 u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2245 60),Z7148,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3339,Z7772,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1029 84),(R Z5027 u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1783,Z6736,Z1783,Z1783⟩,⟨(R u113 Z2509 113),Z7507,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4056,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1181,(R (R Z5290 u103 103) u126 126),Z1181,Z1181⟩,⟨(R Z1920 u103 103),Z6844,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,(R Z7611 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z545,Z4379,Z545,Z545⟩,⟨Z1377,(R Z5551 u103 103),Z1377,Z1377⟩,⟨(R u45 Z2084 45),Z7039,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3009 60),Z7708,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z729 16),Z4675,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1507 29),(R Z5710 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2277,Z7207,Z2277,Z2277⟩,⟨Z3427,Z7798,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1051 29),Z5213,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1822,Z6760,Z1822,Z1822⟩,⟨(R u49 Z2526 49),(R Z7530 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4103,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u56 Z1210 56),(R Z5436 u106 106),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1963,Z6861,Z1963,Z1963⟩,⟨Z2787,Z7647,Z2787,Z2787⟩⟩,⟨⟨Z564,(R Z4463 u126 126),Z564,Z564⟩,⟨Z1408,(R Z5596 u126 126),Z1408,Z1408⟩,⟨Z2162,(R Z7094 u64 64),Z2162,Z2162⟩,⟨(R u60 Z3068 60),Z7733,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z796 16),Z4932,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1581 93),Z5738,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2318 109),Z7275,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3505,Z7820,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z923 84),Z4981,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1656 u80 80),(R (R Z5826 u103 103) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2397 45),Z7347,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1121,Z5242,Z1121,Z1121⟩,⟨Z1846,Z6811,Z1846,Z1846⟩,⟨(R u49 Z2587 49),Z7555,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨Z1307,Z5475,Z1307,Z1307⟩,⟨Z2002,Z6894,Z2002,Z2002⟩,⟨Z2893,Z7667,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z584 16),(R Z4559 u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u84 Z1450 84),Z5638,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2231,(R Z7127 u64 64),Z2231,Z2231⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7754,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),Z5006,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1737,Z6679,Z1737,Z1737⟩,⟨Z2475,Z7493,Z2475,Z2475⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨Z1148,Z5268,Z1148,Z1148⟩,⟨Z1863,Z6831,Z1863,Z1863⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7589,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z525,Z4334,Z525,Z525⟩,⟨Z1349,Z5521,Z1349,Z1349⟩,⟨(R u8 Z2045 8),Z6994,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u60 Z2961 60),Z7691,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4614 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5678 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2251,Z7155,Z2251,Z2251⟩,⟨Z3355,Z7776,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1033 84),(R (R Z5034 u103 103) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1789,Z6741,Z1789,Z1789⟩,⟨(R u113 Z2513 113),(R Z7511 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4070,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1190,Z5298,Z1190,Z1190⟩,⟨Z1943,Z6848,Z1943,Z1943⟩,⟨(R u56 Z2748 56),(R Z7631 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z550,Z4426,Z550,Z550⟩,⟨Z1389,(R Z5561 u103 103),Z1389,Z1389⟩,⟨(R u109 Z2122 109),Z7063,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3042 127),Z7712,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4703 u126 126),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5717 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7240,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3464,(R Z7802 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3737,Z139,Z139⟩,⟨(R u93 Z1077 93),(R Z5220 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z6771,Z1826,Z1826⟩,⟨(R u49 Z2531 49),Z7534,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4194,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5443,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1969,Z6865,Z1969,Z1969⟩,⟨Z2803,(R Z7651 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z568,(R Z4506 u126 126),Z568,Z568⟩,⟨Z1412,(R Z5601 u106 106),Z1412,Z1412⟩,⟨Z2199,Z7102,Z2199,Z2199⟩,⟨(R (R u60 Z3075 60) u64 64),Z7737,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4955,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5762 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2329,Z7290,Z2329,Z2329⟩,⟨Z3530,Z7825,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z957 u20 20),Z4985,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5845 u106 106) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7355,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R Z5250 u103 103),Z1127,Z1127⟩,⟨Z1851,Z6819,Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z7568,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z484 u14 14),Z4236,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1322,(R Z5488 u106 106),Z1322,Z1322⟩,⟨(R u56 Z2033 56),Z6951,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2927 113),(R Z7672 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z594,Z4571,Z594,Z594⟩,⟨(R Z1462 u124 124),Z5654,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2237,Z7131,Z2237,Z2237⟩,⟨Z3318,Z7761,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1021 84),(R Z5014 u106 106),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1761,Z6719,Z1761,Z1761⟩,⟨(R Z2485 u80 80),Z7499,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u8 Z305 8),Z3875,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1158,(R Z5275 u126 126),Z1158,Z1158⟩,⟨Z1867,Z6836,Z1867,Z1867⟩,⟨(R u84 Z2670 84),Z7598,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z534,Z4350,Z534,Z534⟩,⟨Z1356,(R Z5530 u126 126),Z1356,Z1356⟩,⟨(R u56 (R u8 Z2050 8) 56),Z7012,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7697,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4631 u103 103),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1490 93),(R (R Z5685 u103 103) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2256 60),(R Z7162 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3365,Z7780,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1037 84),Z5042,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1813 u103 103),(R Z6747 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),Z7516,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4079,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1197,Z5420,Z1197,Z1197⟩,⟨Z1948,Z6852,Z1948,Z1948⟩,⟨Z2754,Z7636,Z2754,Z2754⟩⟩,⟨⟨Z556,Z4435,Z556,Z556⟩,⟨Z1394,(R (R Z5570 u106 106) u126 126),Z1394,Z1394⟩,⟨Z2150,Z7085,Z2150,Z2150⟩,⟨(R u60 Z3054 60),Z7720,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4924,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1553,(R Z5723 u126 126),Z1553,Z1553⟩,⟨(R u45 Z2301 45),Z7248,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3489,Z7808,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3758,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1091,Z5226,Z1091,Z1091⟩,⟨Z1830,Z6793,Z1830,Z1830⟩,⟨(R u113 Z2551 113),Z7540,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4202,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u84 Z1232 84),Z5448,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1975,Z6871,Z1975,Z1975⟩,⟨(R u56 Z2841 56),Z7655,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z572 16),Z4518,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1417 60),(R Z5609 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2211,Z7109,Z2211,Z2211⟩,⟨(R Z3180 u64 64),Z7742,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4960,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5781 u126 126),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2334 45),Z7311,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3536,Z7835,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R Z7847 u64 64),(R u65 Z20 65)⟩,⟨(R Z905 u20 20),Z4970,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1641,(R (R Z5800 u106 106) u126 126),Z1641,Z1641⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7337,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3763,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1106,(R Z5233 u126 126),Z1106,Z1106⟩,⟨Z1835,Z6799,Z1835,Z1835⟩,⟨(R u113 Z2556 113),(R Z7545 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4212,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R Z5457 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1989,Z6878,Z1989,Z1989⟩,⟨(R u56 Z2852 56),Z7660,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z577 16),Z4534,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u60 Z1432 60),(R Z5623 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2220,(R Z7117 u64 64),Z2220,Z2220⟩,⟨(R u127 Z3243 127),(R Z7747 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z967 84),(R Z4994 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6473,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u16 Z2453 16),(R Z7376 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u8 Z251 8),Z3858,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1137,Z5258,Z1137,Z1137⟩,⟨Z1856,Z6824,Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z7575,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z499,Z4319,Z499,Z499⟩,⟨Z1332,(R Z5501 u126 126),Z1332,Z1332⟩,⟨(R u56 Z2038 56),Z6976,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2946,(R Z7681 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z605,(R Z4591 u103 103),Z605,Z605⟩,⟨(R u29 Z1473 29),(R Z5661 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2242,Z7145,Z2242,Z2242⟩,⟨Z3331,Z7769,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1026 84),(R Z5022 u106 106),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1773,(R Z6730 u64 64),Z1773,Z1773⟩,⟨(R u113 Z2506 113),Z7504,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z326,Z3881,Z326,Z326⟩,⟨Z1173,(R (R Z5285 u103 103) u106 106),Z1173,Z1173⟩,⟨(R u109 Z1905 109),Z6841,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z7608,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z542,(R Z4364 u126 126),Z542,Z542⟩,⟨Z1368,Z5537,Z1368,Z1368⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7029,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u60 Z3002 60),Z7703,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4665 u106 106) u126 126),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1502 29),(R Z5700 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2264,(R Z7171 u64 64),Z2264,Z2264⟩,⟨Z3413,Z7789,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,Z5210,Z1042,Z1042⟩,⟨Z1819,Z6756,Z1819,Z1819⟩,⟨(R u49 Z2523 49),Z7524,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4091 u103 103),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1203,Z5432,Z1203,Z1203⟩,⟨Z1960,Z6858,Z1960,Z1960⟩,⟨(R Z2783 u120 120),Z7644,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z561,Z4451,Z561,Z561⟩,⟨Z1404,Z5589,Z1404,Z1404⟩,⟨Z2158,Z7091,Z2158,Z2158⟩,⟨(R u60 Z3062 60),Z7730,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4929 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1565 29),(R Z5732 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2313 109),Z7259,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3500,(R Z7814 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z920 84),(R Z4977 u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1653 u80 80),(R (R Z5818 u103 103) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2386 45),Z7344,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3773,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1114,(R Z5239 u103 103),Z1114,Z1114⟩,⟨Z1839,Z6806,Z1839,Z1839⟩,⟨(R u49 Z2576 49),Z7550,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4220,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z5468,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1999,Z6887,Z1999,Z1999⟩,⟨(R (R u56 Z2864 56) u64 64),Z7664,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z581,(R Z4547 u126 126),Z581,Z581⟩,⟨(R u84 Z1444 84),(R Z5632 u106 106),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2225,Z7121,Z2225,Z2225⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7751,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z5003,Z979,Z979⟩,⟨Z1734,Z6589,Z1734,Z1734⟩,⟨Z2469,Z7489,Z2469,Z2469⟩⟩,⟨⟨Z283,Z3862,Z283,Z283⟩,⟨Z1145,Z5262,Z1145,Z1145⟩,⟨Z1860,(R Z6828 u64 64),Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z7581,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z518,Z4330,Z518,Z518⟩,⟨Z1343,Z5515,Z1343,Z1343⟩,⟨(R u56 Z2042 56),Z6985,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2956,Z7688,Z2956,Z2956⟩⟩,⟨⟨(R Z612 u80 80),Z4602,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1480 29),(R Z5673 u106 106),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2246,Z7149,Z2246,Z2246⟩,⟨Z3341,Z7773,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1030 84),(R (R Z5029 u103 103) u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1786,Z6737,Z1786,Z1786⟩,⟨(R u113 Z2510 113),Z7508,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4062,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1182,(R Z5292 u106 106),Z1182,Z1182⟩,⟨Z1924,Z6845,Z1924,Z1924⟩,⟨(R u56 Z2737 56),Z7612,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z546,Z4404,Z546,Z546⟩,⟨Z1380,Z5553,Z1380,Z1380⟩,⟨(R u45 Z2095 45),Z7045,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z3025 u63 63),Z7709,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z750,Z4676,Z750,Z750⟩,⟨(R u29 Z1509 29),Z5711,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2286,Z7215,Z2286,Z2286⟩,⟨Z3437,Z7799,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1057 29),(R Z5215 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1823,Z6766,Z1823,Z1823⟩,⟨(R u49 Z2528 49),Z7531,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z365 8),Z4104,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5437,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1964,(R Z6862 u64 64),Z1964,Z1964⟩,⟨(R u56 Z2791 56),Z7648,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z565,Z4469,Z565,Z565⟩,⟨Z1409,Z5598,Z1409,Z1409⟩,⟨Z2189,Z7097,Z2189,Z2189⟩,⟨(R u60 Z3072 60),Z7734,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4935 u126 126),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1582 93),(R Z5741 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2319 109),Z7276,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3506,Z7821,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z4982,Z926,Z926⟩,⟨(R Z1657 u80 80),(R (R Z5830 u103 103) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2409 109),Z7349,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z218,Z3826,Z218,Z218⟩,⟨Z1122,(R Z5245 u126 126),Z1122,Z1122⟩,⟨Z1847,Z6815,Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z7558,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z469,Z4232,Z469,Z469⟩,⟨Z1309,Z5476,Z1309,Z1309⟩,⟨Z2003,Z6896,Z2003,Z2003⟩,⟨(R u49 Z2895 49),Z7668,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z585,(R Z4560 u103 103),Z585,Z585⟩,⟨Z1451,(R Z5641 u126 126),Z1451,Z1451⟩,⟨Z2232,Z7128,Z2232,Z2232⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7756,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),Z5007,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1751,Z6681,Z1751,Z1751⟩,⟨Z2478,Z7494,Z2478,Z2478⟩⟩,⟨⟨(R u78 Z293 78),Z3868,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1149,(R Z5269 u103 103),Z1149,Z1149⟩,⟨Z1864,Z6832,Z1864,Z1864⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7590,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z528,Z4335,Z528,Z528⟩,⟨Z1353,Z5522,Z1353,Z1353⟩,⟨(R u56 (R u8 Z2046 8) 56),Z7002,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R u60 Z2962 60),Z7692,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4615 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5680 u103 103) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2252 60),Z7156,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3357,Z7777,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1034 84),(R Z5036 u106 106),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1791,Z6742,Z1791,Z1791⟩,⟨(R u113 Z2514 113),Z7513,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4071,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1193,(R Z5301 u126 126),Z1193,Z1193⟩,⟨Z1945,Z6849,Z1945,Z1945⟩,⟨(R u56 Z2749 56),Z7633,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z551,Z4427,Z551,Z551⟩,⟨Z1390,(R (R Z5564 u103 103) u126 126),Z1390,Z1390⟩,⟨(R Z2133 u106 106),Z7082,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3043 127),Z7713,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4704 u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),(R Z5718 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7241,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3465,Z7803,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z141,Z141⟩,⟨(R u93 Z1082 93),Z5222,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z6772,Z1827,Z1827⟩,⟨(R u49 Z2532 49),Z7536,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z369 8),Z4195,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5444,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z1971,Z6866,Z1971,Z1971⟩,⟨(R u127 Z2828 127),Z7652,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z569,Z4514,Z569,Z569⟩,⟨Z1413,Z5602,Z1413,Z1413⟩,⟨Z2204,(R Z7106 u64 64),Z2204,Z2204⟩,⟨(R (R u60 Z3078 60) u64 64),Z7738,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4956,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5763 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2330 45),(R Z7291 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3531,(R Z7826 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z958 u20 20),Z4986,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5855 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z7362,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1132,(R Z5251 u106 106),Z1132,Z1132⟩,⟨Z1852,Z6820,Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z7569,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4246 u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1323,(R Z5489 u106 106),Z1323,Z1323⟩,⟨(R u8 Z2034 8),Z6971,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2928 113),Z7675,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z595,Z4572,Z595,Z595⟩,⟨(R u29 Z1468 29),(R Z5655 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2238,Z7134,Z2238,Z2238⟩,⟨Z3319,(R Z7762 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1022 84),Z5015,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1762 u106 106),Z6720,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2490 49),(R Z7500 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3876,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1167,(R Z5278 u106 106),Z1167,Z1167⟩,⟨Z1868,Z6837,Z1868,Z1868⟩,⟨(R (R Z2675 u120 120) u124 124),Z7602,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z536,Z4351,Z536,Z536⟩,⟨Z1357,Z5532,Z1357,Z1357⟩,⟨Z2067,Z7013,Z2067,Z2067⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7698,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4643 u103 103) u126 126),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1493 93),(R Z5688 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2258 60),Z7164,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3366,Z7782,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1038 84),(R Z5045 u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1814 u103 103),Z6750,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),Z7518,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4080,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1198,(R Z5423 u103 103),Z1198,Z1198⟩,⟨Z1950,Z6853,Z1950,Z1950⟩,⟨Z2759,Z7638,Z2759,Z2759⟩⟩,⟨⟨Z557,(R Z4439 u103 103),Z557,Z557⟩,⟨Z1395,Z5572,Z1395,Z1395⟩,⟨Z2151,Z7086,Z2151,Z2151⟩,⟨(R u60 Z3055 60),Z7721,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z783 16),Z4925,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1554 29),(R (R Z5725 u103 103) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2302 45),Z7250,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3493,Z7809,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3759,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1095,(R Z5227 u103 103),Z1095,Z1095⟩,⟨Z1831,Z6794,Z1831,Z1831⟩,⟨(R u113 Z2552 113),Z7541,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4203,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u84 Z1238 84),Z5449,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1976,Z6872,Z1976,Z1976⟩,⟨(R u56 Z2844 56),Z7656,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z573,Z4519,Z573,Z573⟩,⟨(R u60 Z1420 60),(R Z5615 u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2212,Z7110,Z2212,Z2212⟩,⟨(R Z3181 u64 64),Z7743,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4961,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R (R Z5789 u103 103) u106 106),Z1606,Z1606⟩,⟨(R u45 Z2335 45),Z7312,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3540,Z7840,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30637 ok30637)
