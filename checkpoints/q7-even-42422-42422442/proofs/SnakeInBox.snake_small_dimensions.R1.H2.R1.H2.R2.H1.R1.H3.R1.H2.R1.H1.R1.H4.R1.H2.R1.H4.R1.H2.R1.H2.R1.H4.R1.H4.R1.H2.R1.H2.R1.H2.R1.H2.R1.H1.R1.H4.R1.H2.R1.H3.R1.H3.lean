import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s31252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506547) (lf 1153030368606601272) (lf 57349)) (node (lf 15637815461) (lf 819738701508034584) (lf 15637815461) (lf 15637815461)) (node (lf 1630403) (lf 963870383332311094) (lf 1630403) (lf 1630403)) (node (lf 69826572574823) (lf 1130538759688732742) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1188989885655097350) (lf 89620667334684) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8781442908838841073806) (lf 810733700471226396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 139646433362004) (lf 14430134419) (lf 14430134419)) (node (lf 7986913385) (lf 7305739390291907379208) (lf 7986913385) (lf 7986913385))) (node (node (lf 99516071190675) (lf 1135006070465912884) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 7084369473998944649260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 1130531059349127182) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 1153052356020912142) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 1135024762163740739) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 1144009971320061998) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 1130534359494672422) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 1153051257985663012) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3539325) (lf 9003056050843736145988) (lf 1597587)) (node (lf 7181033515) (lf 1134990677303164952) (lf 7181033515) (lf 7181033515)) (node (lf 125357547602052) (lf 105559559340096) (lf 125357547602052) (lf 125357547602052)) (node (lf 1657386792662171752) (lf 1130537662458789992) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42334217805837) (lf 878297596391964716) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460911) (lf 864776895462899740) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151174) (lf 792718755695558664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007731) (lf 8707908112678497615880) (lf 1007731) (lf 1007731))) (node (node (lf 3691175955) (lf 1144021519950659638) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669463) (lf 94565516771372) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 1130512368053829652) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 6494001593950499291158) (lf 3391773) (lf 3391773))) (node (node (lf 4362313753) (lf 6346382606463792283672) (lf 4362313753) (lf 4362313753)) (node (lf 8389107757) (lf 864790090944610356) (lf 8389107757) (lf 8389107757)) (node (lf 7449927751) (lf 1062946279485440048) (lf 7449927751) (lf 7449927751)) (node (lf 3375437) (lf 1153029267886997542) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074117765) (lf 819744752580083736) (lf 1153051260267364422) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 9371909843336049639448) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 1135012667536048192) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389566517) (lf 6051171642093026263048) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171595) (lf 107213927219244) (lf 1171595) (lf 1171595)) (node (lf 8929043885775664726162) (lf 85768350040092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348821) (lf 140754333794312) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513899808129212) (lf 8560262104693537964044) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1253401) (lf 1135012670153392192) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 1144008871808598060) (lf 3825655833) (lf 3825655833)) (node (lf 17114587351) (lf 1130512368188047382) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 8707836062781040951318) (lf 3309863) (lf 3309863))) (node (node (lf 15369347237) (lf 7084324427007554584600) (lf 15369347237) (lf 15369347237)) (node (lf 8523358271) (lf 1144013269855010868) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 1062950677531951160) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 7305793455477668479024) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597689991) (lf 1144003925751349272) (lf 9076897093423981297774) (lf 9597689991)) (node (lf 26941189349415) (lf 9297933718055750565916) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285601103884) (lf 6443139148) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8523800631) (lf 7231862342004387381256) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 95668451278894) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 1144000075715706908) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564376728) (lf 1062934733606715404) (lf 14564376728) (lf 14564376728)) (node (lf 141304359002305) (lf 7231916388498450808846) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 48932092846089) (lf 6443073603) (lf 48932092846089) (lf 48932092846089)) (node (lf 516157) (lf 819750796135940142) (lf 516157) (lf 516157)) (node (lf 1990891) (lf 972867689868099620) (lf 1990891) (lf 1990891)) (node (lf 3473717) (lf 9002803831672416895012) (lf 3473717) (lf 3473717))) (node (node (lf 15503646887) (lf 783709905562746904) (lf 15503646887) (lf 15503646887)) (node (lf 4362543153) (lf 100060658991158) (lf 4362543153) (lf 4362543153)) (node (lf 68727060930637) (lf 1071964473856475204) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309929) (lf 1153040263674527792) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1153052358839484472) (lf 1106053)) (node (lf 12416589961) (lf 864774696171208728) (lf 12416589961) (lf 12416589961)) (node (lf 46734412161093) (lf 1144014369366736950) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503521126143666995246) (lf 1130531064315183192) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10268778631) (lf 85768349966364) (lf 10268778631) (lf 10268778631)) (node (lf 1450033) (lf 9297969746852769595420) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 138546787516512) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 8560172030501967134728) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516071190661) (lf 100066497462326) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796951) (lf 819749696624312364) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056415) (lf 1098963530759962638) (lf 2056415) (lf 2056415)) (node (lf 3227913) (lf 1153011674492731412) (lf 3227913) (lf 3227913))) (node (node (lf 846763051944411276) (lf 7516979267) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 95665028595758) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 140754334040102) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 7231916401692590342182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 9076861041537218084932) (lf 1409359877)) (node (lf 11745452171) (lf 83569326784536) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 963875879145603136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657386792527921200) (lf 1071986464089030764) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11610988683) (lf 819749694678155308) (lf 11610988683) (lf 11610988683)) (node (lf 1450157) (lf 864776897878818844) (lf 1450157) (lf 1450157)) (node (lf 122610110881991) (lf 1130511267736879112) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056435) (lf 1153051256106614792) (lf 2056435) (lf 2056435))) (node (node (lf 100615582834835) (lf 105558217089088) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 94564443062316) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 1062934734143586324) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 6789194535126662774806) (lf 3522845) (lf 3522845))) (node (node (lf 1351843) (lf 7084252369413516525592) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 98962489540660) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 1130537658700693552) (lf 6912794663) (lf 6912794663)) (node (lf 3490125) (lf 1153040263003439142) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221798021) (lf 878307490654584856) (lf 9076861052532334362712) (lf 13221798021)) (node (lf 130303739125901) (lf 1134990677303492632) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 139646433067080) (lf 1663051) (lf 1663051)) (node (lf 139104664576181) (lf 8707502788712033533960) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222795) (lf 1135001672419401772) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 963856087936303132) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348761) (lf 738675560435449868) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529086) (lf 6124994650483552600078) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1677910025) (lf 1144021520621748288) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 6715425586424339398702) (lf 4362543129) (lf 4362543129)) (node (lf 876645) (lf 1071941933532561430) (lf 876645) (lf 876645)) (node (lf 3440941) (lf 1153040261929697302) (lf 3440941) (lf 3440941))) (node (node (lf 125906229502117) (lf 7895981166252251250712) (lf 125906229502117) (lf 125906229502117)) (node (lf 516143) (lf 98963563479092) (lf 516143) (lf 516143)) (node (lf 13282160193960349040712) (lf 1130534360702631992) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375457) (lf 9002893910262034235440) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134610055) (lf 783715955829489692) (lf 10134610055) (lf 10134610055)) (node (lf 25841409253391) (lf 7084333436405832597532) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827015) (lf 117654187327564) (lf 1827015) (lf 1827015)) (node (lf 69826975031351) (lf 7231871349203642138632) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7748434236364146507923) (lf 819754099167117364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 783720898263105580) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777816) (lf 140754333827084) (lf 1777816) (lf 1777816)) (node (lf 141304291885248) (lf 7969876223440722624526) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 101715094462601) (lf 138549404860492) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 864786791604420654) (lf 516139) (lf 516139)) (node (lf 1990819) (lf 140754334023716) (lf 1990819) (lf 1990819)) (node (lf 3408183) (lf 1153022670682914852) (lf 3408183) (lf 3408183))) (node (node (lf 11879637157) (lf 810731500642664472) (lf 11879637157) (lf 11879637157)) (node (lf 141300197728441) (lf 1144014369366540342) (lf 141300197728441) (lf 141300197728441)) (node (lf 110016382146554406048989228) (lf 1130538759554515012) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3195245) (lf 9076861030542101807152) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7969885260326791331908) (lf 1597573)) (node (lf 828759099600830600) (lf 864774697781821464) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 46734412128261) (lf 105558754000960) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114718439) (lf 1130538760896692312) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253513) (lf 107212853608476) (lf 1253513) (lf 1253513)) (node (lf 62126769446957) (lf 819740899189112860) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974708232082422267924) (lf 698134917183275016) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7047159865) (lf 9076680864566774104072) (lf 7047159865) (lf 7047159865))) (node (node (lf 810733705035423890) (lf 100061195821110) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424633159703) (lf 864785691555921964) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 738675560972320788) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 8781478922788425629716) (lf 3244301) (lf 3244301))) (node (node (lf 188431) (lf 138551552344160) (lf 188431) (lf 188431)) (node (lf 1548349) (lf 819754093328646196) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 882802294390292528) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 9076590809066900946982) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 734172511369134104) (lf 1153055658179723332) (lf 4630618117)) (node (lf 26941055131685) (lf 963853888913047576) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964805) (lf 1144019866924777536) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443662515) (lf 140754334613612) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611119757) (lf 107213927022636) (lf 11611119757) (lf 11611119757)) (node (lf 3691421747) (lf 85767544700956) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 1130522262853320712) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675347516) (lf 9002749775282748817420) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782161559) (lf 107215269298240) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 963864884029325356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16913244316) (lf 1130494776001740822) (lf 16913244316) (lf 16913244316)) (node (lf 3178789) (lf 8781442895090918227990) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 7895909108658213191704) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 98961684267060) (lf 16980091061) (lf 16980091061)) (node (lf 15638257831) (lf 140754334122032) (lf 15638257831) (lf 15638257831)) (node (lf 3473749) (lf 1153052357631524902) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1543577607) (lf 89620398899224) (lf 1153055659521900632) (lf 1543577607)) (node (lf 130303739076749) (lf 6715389547731715719196) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 139646433132616) (lf 1663115) (lf 1663115)) (node (lf 138554908754100) (lf 7969660047360073564168) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1171597) (lf 819750800632234030) (lf 1171597) (lf 1171597)) (node (lf 64325255864341) (lf 1144000075715477532) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288981) (lf 1130504670935449612) (lf 6510288981) (lf 6510288981)) (node (lf 141304358953199) (lf 6125057700878335901710) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1677893641) (lf 10939531336) (lf 1677893641) (lf 1677893641)) (node (lf 12953526455) (lf 810743596075876398) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 140747555692566) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 1153055655092715542) (lf 3457327) (lf 3457327))) (node (node (lf 10846928735012479320070) (lf 9371720692151699734552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575599) (lf 9372080995515052818484) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 891820488761327684) (lf 16040960235) (lf 16040960235)) (node (lf 3490145) (lf 8707755012281399296048) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355901063) (lf 810733699330375708) (lf 13355901063) (lf 13355901063)) (node (lf 91276186993368266130636814) (lf 7895990175650529263644) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1958031) (lf 7516979276) (lf 1958031) (lf 1958031)) (node (lf 140204310323383) (lf 7305703361494888349704) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 46732801122323) (lf 98966985932852) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025317) (lf 7084360466799689891884) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 792718756098211854) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 1153029266276384782) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007049) (lf 13087014996) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564861) (lf 95663149350958) (lf 1564861) (lf 1564861)) (node (lf 7852597349) (lf 1130511269750145062) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 8781532974780047196196) (lf 3359035) (lf 3359035))) (node (node (lf 12416589991) (lf 810731503327019032) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620231151792) (lf 100063074943030) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1135037413930598572) (lf 1044943975603830854) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3285391) (lf 9076897059339120836656) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 8560262135479863541828) (lf 1597575)) (node (lf 1044936280432230536) (lf 83567984574488) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926681115943859833552900) (lf 1135012667535720512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129856946281) (lf 1062977065811017832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 1144003926019784732) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667154988) (lf 819740901605031964) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 65426915254343) (lf 1130485978969063432) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338057388088) (lf 8707754990291166740488) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1237015) (lf 107214598307894) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 9371810775139363586092) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 1130504671472320532) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 9076861015148939018260) (lf 3326223) (lf 3326223))) (node (node (lf 794653) (lf 138549404860528) (lf 794653) (lf 794653)) (node (lf 4094074925) (lf 9371765743541136310324) (lf 4094074925) (lf 4094074925)) (node (lf 7986815079) (lf 972874286937866288) (lf 7986815079) (lf 7986815079)) (node (lf 3293511) (lf 7969876236634862157862) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 783715955561054232) (lf 8707908146763358076998) (lf 10000343173)) (node (lf 59926672416805) (lf 1143997876692221976) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166964745) (lf 9371909865326282195008) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007157) (lf 1130538762775740532) (lf 2007157) (lf 2007157))) (node (node (lf 3154239499) (lf 94563637682220) (lf 3154239499) (lf 3154239499)) (node (lf 12148170899) (lf 1134992876326420508) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1071941932593037320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224719085) (lf 7305793435686459179020) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963853893275631750) (lf 105559559266368) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953558581) (lf 1144008871808499756) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523604055) (lf 1130504671606538262) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 7969876227838769135638) (lf 3162407) (lf 3162407))) (node (node (lf 10773348927598900822020) (lf 9371648634557661675544) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564735) (lf 1135006070465986612) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 1130512370469748792) (lf 16577781959) (lf 16577781959)) (node (lf 3408215) (lf 8781478938181588418608) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764852231) (lf 107212585041944) (lf 9076870070726705397868) (lf 4764852231)) (node (lf 8707709976289488486540) (lf 774704903452196892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249052438445024641036) (lf 139646433230920) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2023543) (lf 7305586267904576503816) (lf 2023543) (lf 2023543))) (node (node (lf 1155209) (lf 95668451049518) (lf 1155209) (lf 1155209)) (node (lf 93091568025198314593337364) (lf 9371909845535072895004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288969) (lf 972862741059141644) (lf 6510288969) (lf 6510288969)) (node (lf 9445881521099734106302) (lf 7231871352502177021966) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48929945329673) (lf 139648916504648) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 9297969756748374245422) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925351) (lf 828752501791981604) (lf 1925351) (lf 1925351)) (node (lf 3309873) (lf 7305703376888051138596) (lf 3309873) (lf 3309873))) (node (node (lf 12282355879) (lf 783709903146827800) (lf 12282355879) (lf 12282355879)) (node (lf 17114325167) (lf 7896071254737473241142) (lf 17114325167) (lf 17114325167)) (node (lf 9224444023324234301610) (lf 1130522266879852612) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309923) (lf 1153030368069730352) (lf 3309923) (lf 3309923)))) (node (node (node (lf 40133852209159) (lf 864780749122306076) (lf 40133852209159) (lf 40133852209159)) (node (lf 105015240155303) (lf 6715425576528734748700) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 117655261069396) (lf 5839167571) (lf 5839167571)) (node (lf 1144050111280234678) (lf 9002803816279254106120) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 46731190509573) (lf 98962489499700) (lf 46731190509573) (lf 46731190509573)) (node (lf 6936804533563976614036) (lf 810742497369554988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007691) (lf 891797947900542990) (lf 1007691) (lf 1007691)) (node (lf 3416479) (lf 8707908115977032499214) (lf 3416479) (lf 3416479))) (node (node (lf 972878684850651272) (lf 139648916504660) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056381) (lf 95663149383726) (lf 2056381) (lf 2056381)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 8781623046772594769956) (lf 3506491) (lf 3506491))) (node (node (lf 15637880999) (lf 819738699897421848) (lf 15637880999) (lf 15637880999)) (node (lf 581699) (lf 100063075008566) (lf 581699) (lf 581699)) (node (lf 138554371768492) (lf 1071965573368102982) (lf 138554371768492) (lf 138554371768492)) (node (lf 3441009) (lf 8560172056890246201400) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 9003074058645175894072) (lf 90117)) (node (lf 12416491657) (lf 819738702581776408) (lf 12416491657) (lf 12416491657)) (node (lf 1663171) (lf 9371909859828724056118) (lf 1663171) (lf 1663171)) (node (lf 62129856897071) (lf 140750776918086) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1188989885655097348) (lf 85767544659996) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8781505959783715651726) (lf 7896017197248293535772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1089988771729391762) (lf 1144052852273938516) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913369) (lf 1153022668803866632) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516339626131) (lf 1135014320561684532) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 819749695013699628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 1062934733740933134) (lf 2056413) (lf 2056413)) (node (lf 3383707) (lf 1153055654555844622) (lf 3383707) (lf 3383707))) (node (node (lf 1946329101) (lf 1144031961552699459) (lf 1946329101) (lf 1946329101)) (node (lf 1466539) (lf 963865983540953134) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 1098969578946330662) (lf 16443580645) (lf 16443580645)) (node (lf 3440961) (lf 1153052357497307172) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 1153049061109858372) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 1143997876692123672) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 105560633081920) (lf 1630279) (lf 1630279)) (node (lf 13577312605488510992432) (lf 1108013062084804712) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887652997285959254020) (lf 810742501865848876) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450159) (lf 864776895999770652) (lf 1450159) (lf 1450159)) (node (lf 103366625961301253300994070) (lf 1130500272620437512) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1007723) (lf 1153049057083326472) (lf 1007723) (lf 1007723))) (node (node (lf 5838659591) (lf 105564055601216) (lf 5838659591) (lf 5838659591)) (node (lf 100617327796375) (lf 1144008871808401452) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820749) (lf 972862741596012564) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 7231871356900223533078) (lf 3440925) (lf 3440925))) (node (node (lf 6510092313) (lf 6420169582758764707864) (lf 6510092313) (lf 6510092313)) (node (lf 8389107741) (lf 9298023803242437673012) (lf 8389107741) (lf 8389107741)) (node (lf 7449927719) (lf 1062946277337956400) (lf 7449927719) (lf 7449927719)) (node (lf 3391821) (lf 7969885243834116915238) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221601413) (lf 819738699561877528) (lf 1153055658313941062) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 83570400690200) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745161) (lf 9372081002112122585152) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564533) (lf 6124958618387998687240) (lf 7852564533) (lf 7852564533))) (node (node (lf 11745222791) (lf 94568939651116) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 85769423781916) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 698136016963354636) (lf 5973401685) (lf 5973401685)) (node (lf 9335178535360133824700) (lf 9076861010750892507148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1677910037) (lf 1135012667535679552) (lf 1677910037) (lf 1677910037)) (node (lf 35737953542169) (lf 1135001672419770412) (lf 35737953542169) (lf 35737953542169)) (node (lf 2089183) (lf 1044920335768289302) (lf 2089183) (lf 2089183)) (node (lf 3326247) (lf 8781623039076013375510) (lf 3326247) (lf 3326247))) (node (node (lf 12148056197) (lf 774702703623634968) (lf 12148056197) (lf 12148056197)) (node (lf 4228309039) (lf 963869282746941492) (lf 4228309039) (lf 4228309039)) (node (lf 7584161895) (lf 1062950675384467512) (lf 7584161895) (lf 7584161895)) (node (lf 3440987) (lf 7969876242132420296752) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10134560903) (lf 1143997876692082712) (lf 1153055660998295662) (lf 10134560903)) (node (lf 26941189316623) (lf 9371720694350722990108) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663175) (lf 7516880972) (lf 1663175) (lf 1663175)) (node (lf 7986798679) (lf 8781388844198808289288) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 107214061568046) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 6641611587432091074604) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564376728) (lf 1071941932861472780) (lf 14564376728) (lf 14564376728)) (node (lf 17249059068) (lf 7969786151448175050766) (lf 17249059068) (lf 17249059068))) (node (node (lf 84122774184073) (lf 13087014988) (lf 84122774184073) (lf 84122774184073)) (node (lf 499763) (lf 9371765740242601426990) (lf 499763) (lf 499763)) (node (lf 1925315) (lf 1044925283906158628) (lf 1925315) (lf 1925315)) (node (lf 3506485) (lf 9076590807967389319204) (lf 3506485) (lf 3506485))) (node (node (lf 15503515783) (lf 9297942723055982067736) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238779568176) (lf 963870381587365942) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 68727060930605) (lf 1130534361507938372) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342697) (lf 8707908134668730171440) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 9076897063737167347768) (lf 1138821)) (node (lf 15637881009) (lf 864774696439644184) (lf 15637881009) (lf 15637881009)) (node (lf 55530505183301) (lf 1135007169977909302) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114718443) (lf 1062968269717995608) (lf 17114718443) (lf 17114718443))) (node (node (lf 10268778629) (lf 107212853477404) (lf 10268778629) (lf 10268778629)) (node (lf 35737416622125) (lf 9371756723147742019612) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 139646433362016) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986683961) (lf 8707745983091911983112) (lf 7986683961) (lf 7986683961))) (node (node (lf 99516339626117) (lf 107214598111286) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 819749697698054188) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 1130537656418992142) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 8707655917696434176020) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873428) (lf 13087146080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056363) (lf 1135002771931267118) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 828759098861748272) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 7305703377987562766374) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 1153051260133146692) (lf 2483101701)) (node (lf 15772016811) (lf 83570400526360) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504384708614) (lf 105559559405632) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 1099008061853302892) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049483) (lf 864785697394393132) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953460909) (lf 9298023790048298139676) (lf 12953460909) (lf 12953460909)) (node (lf 135804250415303) (lf 891797947497889800) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 1153052355618258952) (lf 2056427) (lf 2056427))) (node (node (lf 118207768879251) (lf 107215269232704) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 94565516804140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241755165) (lf 1071941933398343700) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 7305703369191469744150) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 702645109585575960) (lf 1368227) (lf 1368227)) (node (lf 16980123837) (lf 98963563282484) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 1107982275759226928) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 8781713119864653971494) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7231862348606289805445) (lf 89620398800920) (lf 1153051261475323992) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 1143997876692451352) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181279307) (lf 117653516222536) (lf 7181279307) (lf 7181279307)) (node (lf 139104664461493) (lf 8781289765007005958152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222791) (lf 1135014320024813612) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 85768350105628) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401673) (lf 747682759690207244) (lf 5973401673) (lf 5973401673)) (node (lf 14093884496544902398014) (lf 6493929531958414721038) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972893719) (lf 13086851144) (lf 5972893719) (lf 5972893719)) (node (lf 106115288719541) (lf 7084360467899201519662) (lf 106115288719541) (lf 106115288719541)) (node (lf 843843) (lf 1130534358420930582) (lf 843843) (lf 843843)) (node (lf 3457325) (lf 8707908120375079010326) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565637) (lf 774702705234247704) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341871) (lf 1135006070466150452) (lf 8523341871) (lf 8523341871)) (node (lf 15638249700) (lf 1130537659237564472) (lf 15638249700) (lf 15638249700)) (node (lf 3408225) (lf 9076680886557006659632) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 783712101566103580) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 783712101901647900) (lf 61026049810471) (lf 61026049810471)) (node (lf 1958087) (lf 117655261069388) (lf 1958087) (lf 1958087)) (node (lf 140204310421719) (lf 7305658325498614562824) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 783720898799976492) (lf 103916265447589) (lf 103916265447589)) (node (lf 778333) (lf 698140415144149006) (lf 778333) (lf 778333)) (node (lf 17249059008) (lf 8707745986390446866446) (lf 17249059008) (lf 17249059008))) (node (node (lf 119307280507017) (lf 138546787221571) (lf 119307280507017) (lf 119307280507017)) (node (lf 417835) (lf 864786792409727022) (lf 417835) (lf 417835)) (node (lf 8929278100447367282850) (lf 792724804284579878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 7305793448880598712356) (lf 3424567) (lf 3424567))) (node (node (lf 12416508069) (lf 810731500911099928) (lf 12416508069) (lf 12416508069)) (node (lf 869299194305118384) (lf 100061195894838) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139104127639725) (lf 140754334285892) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309933) (lf 1153051258790969392) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 8560181070686570725444) (lf 1138823)) (node (lf 1044936280432230564) (lf 864774698855563288) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926090784102505085681668) (lf 963875879145504832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140203773452463) (lf 140751985139800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1006739467) (lf 1134996726765027356) (lf 1006739467) (lf 1006739467)) (node (lf 1369129474381430828) (lf 819740899725983772) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726246480931749908) (lf 698136016694919176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693418338862825560) (lf 1153029265873731592) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 810731505810817156) (lf 963877534855512118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93694038668630720082395158) (lf 864785692092792876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 747682760227078164) (lf 2056395) (lf 2056395)) (node (lf 3293453) (lf 7969885233938512265236) (lf 3293453) (lf 3293453))) (node (node (lf 1288081174635397134) (lf 139648916504672) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4362575925) (lf 7896026217641687826484) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 1130511270421233712) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 1153018272770555942) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 702645109250031640) (lf 8560262136579375169606) (lf 2483200005)) (node (lf 24741897609229) (lf 83569326850072) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 963875879816708160) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577880275) (lf 1130537662861443182) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049477) (lf 94568939356204) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405331) (lf 963856087936204828) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061571270) (lf 1044920334828765192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675216444) (lf 6789194529629104635916) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782145171) (lf 963875879145463872) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 94564443127852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 792718756635082774) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 9002803823975835500566) (lf 3195173) (lf 3195173))) (node (node (lf 10773132750418740527108) (lf 702645111196188696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12684992669) (lf 963869282075770932) (lf 12684992669) (lf 12684992669)) (node (lf 16577847527) (lf 882806692436803640) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 9076897053841562697766) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2617319431) (lf 83568521404440) (lf 1153056759033544792) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 7084324429206577840156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710789) (lf 117654187327560) (lf 59928551710789) (lf 59928551710789)) (node (lf 134706416615604) (lf 6051207670890045292552) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1171593) (lf 864786796906020910) (lf 1171593) (lf 1171593)) (node (lf 64324987297813) (lf 963856088607408156) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332377) (lf 882790748511567884) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304358887647) (lf 7231862345302922264590) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3825410069) (lf 6443040835) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719513) (lf 7896017207143898185774) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990885) (lf 140754333909014) (lf 1990885) (lf 1990885)) (node (lf 3178801) (lf 7231871364596804927524) (lf 3178801) (lf 3178801))) (node (node (lf 10847144912193109418018) (lf 6641611576436974796824) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 17114341567) (lf 864791188845625398) (lf 17114341567) (lf 17114341567)) (node (lf 15906726091) (lf 891820486613844036) (lf 15906726091) (lf 15906726091)) (node (lf 3514795) (lf 8781541988576371720240) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 819744752848519196) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 783712103512260636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040648847) (lf 138546787385420) (lf 16040648847) (lf 16040648847)) (node (lf 140204310192311) (lf 7969786148149640167432) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29139004497941) (lf 98961684193332) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 810742495758942252) (lf 134702591025301) (lf 134702591025301)) (node (lf 778315) (lf 882790748645785614) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 7969885230639977381902) (lf 3195139) (lf 3195139))) (node (node (lf 828746454143238280) (lf 138549404860500) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 95663954657326) (lf 1548467) (lf 1548467)) (node (lf 7047258181) (lf 891803996086911014) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 1153029267752779812) (lf 3391803) (lf 3391803))) (node (node (lf 11879637129) (lf 9297969744653746339864) (lf 11879637129) (lf 11879637129)) (node (lf 1153027620231119024) (lf 1135007169977614390) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307833233580) (lf 1130531063107223622) (lf 130307833233580) (lf 130307833233580)) (node (lf 3342703) (lf 1153055656837546032) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 8707836088069808390212) (lf 1204363)) (node (lf 1044936280432214152) (lf 83568521445400) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15302435010) (lf 1144019866924679232) (lf 15302435010) (lf 15302435010)) (node (lf 62129856946225) (lf 1071984265065775208) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1155085) (lf 1144000075715338268) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 9297978754052024352796) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 738675560167014408) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693417238545760312) (lf 1153030365385375752) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 3691192343) (lf 100066497790006) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 94563100852268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 882790749048438804) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 1153055654958497812) (lf 3195157) (lf 3195157))) (node (node (lf 532505) (lf 138551552344176) (lf 532505) (lf 532505)) (node (lf 4094074909) (lf 864790089333997620) (lf 4094074909) (lf 4094074909)) (node (lf 7047274567) (lf 1130522265537675312) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 8707745999584586399782) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 878297595049787416) (lf 1153049061244076102) (lf 11074084997)) (node (lf 59926672416781) (lf 963853889584152600) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 105560633245760) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679253) (lf 140754334679156) (lf 7852679253) (lf 7852679253))) (node (node (lf 3154239495) (lf 94564442800163) (lf 3154239495) (lf 3154239495)) (node (lf 16308936883) (lf 1144000075715379228) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061472918) (lf 1130534357481406472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224653533) (lf 7969876222341210996748) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870386017198226) (lf 107215269396544) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 31339772813337) (lf 963864884700430380) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 882790749182656534) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 8707745990788493377558) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414894044026257412) (lf 6420241640352802766872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 1144013269854945332) (lf 4362592311) (lf 4362592311)) (node (lf 16577781927) (lf 1130522266074546232) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 9002839867066505691184) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617434119) (lf 89620399128600) (lf 1153052362329145452) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 7895981168451274506268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124496039062568972) (lf 139646433361992) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986896983) (lf 7969669054559328321544) (lf 7986896983) (lf 7986896983))) (node (node (lf 1450125) (lf 95668451147822) (lf 1450125) (lf 1450125)) (node (lf 93091568007182266614972436) (lf 85769423945756) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510288921) (lf 1130522263121756172) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099733975230) (lf 7969741115451901263886) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825410057) (lf 139651063988296) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 9371756733043346669614) (lf 12416622745) (lf 12416622745)) (node (lf 1990887) (lf 882795697320525860) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 7969786163542802956324) (lf 3375413) (lf 3375413))) (node (node (lf 11745419399) (lf 783709903683698712) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 864791190456238134) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 1044942876092203076) (lf 1941613) (lf 1941613)) (node (lf 3342691) (lf 8560262124484747264048) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1188963496369373188) (lf 864776894858919964) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718215763) (lf 7516979284) (lf 7718215763) (lf 7718215763)) (node (lf 1112522164304265398) (lf 9076590792574226530312) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 46732801187861) (lf 107214464090164) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 810742498443296812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696389844770111562) (lf 1130512367651176462) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3449251) (lf 8781713106670514438158) (lf 3449251) (lf 3449251))) (node (node (lf 1286299) (lf 139646433132611) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 95663954690094) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 1130531060959739942) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 1153040262869221412) (lf 3522875) (lf 3522875))) (node (node (lf 15637733513) (lf 819738700165857304) (lf 15637733513) (lf 15637733513)) (node (lf 614467) (lf 1135007169977679926) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 1130534361642156102) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 9002893914660080746552) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 9076861034940148318264) (lf 155653)) (node (lf 15637880997) (lf 9297978751853001097240) (lf 15637880997) (lf 15637880997)) (node (lf 1728707) (lf 100063075106870) (lf 1728707) (lf 1728707)) (node (lf 69826572574767) (lf 140754334302278) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268778631) (lf 963856087936163868) (lf 10268778631) (lf 10268778631)) (node (lf 8781505959783715618958) (lf 810733701276532764) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327403610181) (lf 117655261151318) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913337) (lf 7305793433487435923464) (lf 7986913337) (lf 7986913337))) (node (node (lf 86321931657349) (lf 1144013272338382900) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 819749695282135084) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 1071941932995690510) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761))) (node (node (lf 6241361941) (lf 7516979235) (lf 6241361941) (lf 6241361941)) (node (lf 1466523) (lf 95663954755630) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 1130537658029604902) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 1153055656032239652) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 3383707) (lf 8781713136357328388164) (lf 1089541)) (node (lf 11611234443) (lf 83568521478168) (lf 11611234443) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 1135012667535753280) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1657386792662171696) (lf 1130538761970434152) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9887797121270128132100) (lf 810742495423397932) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953460911) (lf 7896071240443822080028) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 1130504670667014152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072827) (lf 9003074032256896827400) (lf 2072827) (lf 2072827))) (node (node (lf 5838921751) (lf 107215269199936) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 94563637755948) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 1044920335634071572) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 7305658333195195957270) (lf 3473693) (lf 3473693))) (node (node (lf 303139) (lf 6641530511643681980440) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 98961147363380) (lf 12953559221) (lf 12953559221)) (node (lf 7986798663) (lf 1071953478740197424) (lf 7986798663) (lf 7986798663)) (node (lf 3440973) (lf 8781623047872106397734) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074183301) (lf 864780748853870616) (lf 8707908156658962727000) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 1134990677303361560) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101532535098123534404) (lf 6443073608) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7852433461) (lf 6493893499862860808200) (lf 7852433461) (lf 7852433461))) (node (node (lf 1171591) (lf 107213927350316) (lf 1171591) (lf 1171591)) (node (lf 31339638579237) (lf 1134992876326453276) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603545) (lf 698139315498287116) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 1153051256375050252) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 1135014321366990912) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 1144008871808729132) (lf 4362543157) (lf 4362543157)) (node (lf 6510321753) (lf 1130531059885998102) (lf 6510321753) (lf 6510321753)) (node (lf 3375405) (lf 9002983967960930648086) (lf 3375405) (lf 3375405))) (node (node (lf 15369412773) (lf 774702703892070424) (lf 15369412773) (lf 15369412773)) (node (lf 516151) (lf 963869283820683316) (lf 516151) (lf 516151)) (node (lf 7584161893) (lf 1130533261190987832) (lf 7584161893) (lf 7584161893)) (node (lf 3490139) (lf 8707746005082144538672) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208302727) (lf 774708756574732316) (lf 1153056760509939822) (lf 11208302727)) (node (lf 61026184060967) (lf 6641611578635998052380) (lf 61026184060967) (lf 61026184060967)) (node (lf 1958091) (lf 138546787287116) (lf 1958091) (lf 1958091)) (node (lf 7986667575) (lf 1153011673687425032) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1135002774548742190) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 7084333445201925619756) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564376728) (lf 1098963530625744908) (lf 14564376728) (lf 14564376728)) (node (lf 141304291885248) (lf 1153018271159943182) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 101715094462613) (lf 10939662412) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007677) (lf 864786790799114286) (lf 1007677) (lf 1007677)) (node (lf 1925283) (lf 1062939682415673380) (lf 1925283) (lf 1925283)) (node (lf 3522869) (lf 1153018272636338212) (lf 3522869) (lf 3522869))) (node (node (lf 100617059360903) (lf 9371729699350954491928) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744825) (lf 100062001168438) (lf 141300197744825) (lf 141300197744825)) (node (lf 62129722466349) (lf 1098986071620747332) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359083) (lf 1153049059767681072) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1153055657374416952) (lf 1204357)) (node (lf 15637815433) (lf 864774696976515096) (lf 15637815433) (lf 15637815433)) (node (lf 42336097181701) (lf 9372080996614564446262) (lf 42336097181701) (lf 42336097181701)) (node (lf 140203773485231) (lf 1130533263338471512) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1122437) (lf 89620667564060) (lf 1122437) (lf 1122437)) (node (lf 62125695688749) (lf 7084369465202851627036) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762089264516544363790356) (lf 1144052852273938528) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597337) (lf 8781532959386884407304) (lf 7852597337) (lf 7852597337))) (node (node (lf 6641530511650192507012) (lf 100060658950198) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 9297978762848117375020) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 140754333843470) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 8781442893991406600212) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873420) (lf 138549404860512) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056347) (lf 1144009971320225838) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 828759096714264624) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 7969786164642314584102) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 9003083072441500418116) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 1134990677303197720) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 105560633147456) (lf 14430036103) (lf 14430036103)) (node (lf 111830139851395719213236274) (lf 1108015261108060268) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10537246853) (lf 864785690951942188) (lf 10537246853) (lf 10537246853)) (node (lf 1581233) (lf 9371810766343270563868) (lf 1581233) (lf 1581233)) (node (lf 119311441649815) (lf 1130512367248523272) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 1153055654153191432) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834823) (lf 105564055699520) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 1135001672419475500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 140754333892628) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 7969786155846221561878) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 702645109854011416) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 1135006070465953844) (lf 12685058221) (lf 12685058221)) (node (lf 16577798375) (lf 1130538758212337712) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 9076861025044543668262) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 107212584845336) (lf 1153052360986968152) (lf 1105927)) (node (lf 130304007577765) (lf 9372080980121890029592) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996939) (lf 6443139144) (lf 5167996939) (lf 5167996939)) (node (lf 138554908754148) (lf 5534689829625983565832) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9597722761) (lf 1144008874291871788) (lf 9597722761) (lf 9597722761)) (node (lf 31339638464533) (lf 85769423847452) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401625) (lf 792718755963994124) (lf 5973401625) (lf 5973401625)) (node (lf 14093884496544365527102) (lf 8707538820807587446798) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31337759301641) (lf 5637734467) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639157) (lf 810743595270570030) (lf 12416639157) (lf 12416639157)) (node (lf 106994141370981130044981282) (lf 1130537656955863062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506477) (lf 9076861016248450646038) (lf 3506477) (lf 3506477))) (node (node (lf 8412526040113556504708) (lf 774702706307989528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1040447) (lf 1144013269855109172) (lf 1040447) (lf 1040447)) (node (lf 7449976939) (lf 1130538758749208632) (lf 7449976939) (lf 7449976939)) (node (lf 3440993) (lf 1153029268558086192) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355835527) (lf 878297595318222876) (lf 13355835527) (lf 13355835527)) (node (lf 34637770711055) (lf 783712102170083356) (lf 34637770711055) (lf 34637770711055)) (node (lf 1630351) (lf 1135024762163740748) (lf 1630351) (lf 1630351)) (node (lf 140204310421687) (lf 1153012773199069192) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29138736029715) (lf 864790088998453300) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447573) (lf 783720899605282860) (lf 103916265447573) (lf 103916265447573)) (node (lf 761939) (lf 738675560569667598) (lf 761939) (lf 761939)) (node (lf 17249042624) (lf 8781532962685419290638) (lf 17249042624) (lf 17249042624))) (node (node (lf 119309428007063) (lf 138551552344140) (lf 119309428007063) (lf 119309428007063)) (node (lf 1007667) (lf 9298023799943902789678) (lf 1007667) (lf 1007667)) (node (lf 1876069) (lf 1130504672680280102) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 7969876235535350530084) (lf 3506487) (lf 3506487))) (node (node (lf 11208532105) (lf 810731501447970840) (lf 11208532105) (lf 11208532105)) (node (lf 9445602264933595545776) (lf 963870381587398710) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104127590573) (lf 972886381565771846) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162479) (lf 9076870037741356564528) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 8707755023276515573828) (lf 1204359)) (node (lf 1044931881714614408) (lf 9298023787849274884120) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 97926681079912863791333380) (lf 105559559307328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114718383) (lf 140751984877656) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476770955) (lf 1134992876326379548) (lf 11476770955) (lf 11476770955)) (node (lf 1369155862660497452) (lf 7896026204447548293148) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762974726248130400518164) (lf 698139315229851656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693418338862825528) (lf 7969885227341442498568) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 810733704834072708) (lf 100066497658934) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855654) (lf 864785692898099244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 792718756500865044) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 9002983966861419020308) (lf 3162383) (lf 3162383))) (node (node (lf 237593) (lf 139646433230915) (lf 237593) (lf 237593)) (node (lf 4362575917) (lf 819754094670823476) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 891809493645049904) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 1153022670817132582) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 878287699444989976) (lf 8707836089169320017990) (lf 4630683653)) (node (lf 59926403964965) (lf 83570400591896) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 963875880890449984) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880243) (lf 1130538762373087342) (lf 16577880243) (lf 16577880243))) (node (node (lf 774704907278172292) (lf 107213927055404) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7717969971) (lf 85768350007324) (lf 7717969971) (lf 7717969971)) (node (lf 8191327264458147414166) (lf 1130531058946473992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050138345532) (lf 7305703363693911605260) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782145159) (lf 105559559241763) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 94565516869676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 1130500273559961622) (lf 8523620447) (lf 8523620447)) (node (lf 3227941) (lf 9076590800270807924758) (lf 3227941) (lf 3227941))) (node (node (lf 10773348927599370608674) (lf 702645112269930520) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16980091053) (lf 98962489573428) (lf 16980091053) (lf 16980091053)) (node (lf 16040911047) (lf 1130511270958104632) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 1153055656166457382) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764803079) (lf 89620398997528) (lf 9076861061328427384936) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 774704902646890524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 7516979272) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135041812513980596) (lf 6124994647185017716744) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1450127) (lf 107214061240366) (lf 1450127) (lf 1450127)) (node (lf 93089501971846011145191444) (lf 963856089681149980) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973385289) (lf 891797947766325260) (lf 5973385289) (lf 5973385289)) (node (lf 141304358887615) (lf 7969732108252646506510) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5972893717) (lf 13087014984) (lf 5972893717) (lf 5972893717)) (node (lf 12416639129) (lf 810743596881182766) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 747687708499165220) (lf 1876163) (lf 1876163)) (node (lf 3211569) (lf 6789194542823244169252) (lf 3211569) (lf 3211569))) (node (node (lf 10847144907794593103878) (lf 7084333434206809341976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292335) (lf 864791189114060854) (lf 12819292335) (lf 12819292335)) (node (lf 15906726059) (lf 1130512371275055172) (lf 15906726059) (lf 15906726059)) (node (lf 3162467) (lf 9002902917461288992816) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7305658333200028598407) (lf 819740898585133084) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 783712104586002460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770662473870) (lf 139646433230924) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1144050111280365782) (lf 8707655911099364409352) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 46731190542357) (lf 107214463991860) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 810742496027377708) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 882783600545136654) (lf 680011) (lf 680011)) (node (lf 3219847) (lf 8707836058382994440206) (lf 3219847) (lf 3219847))) (node (node (lf 972861642219094152) (lf 138546787287107) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548459) (lf 95665028399150) (lf 1548459) (lf 1548459)) (node (lf 7047258149) (lf 1130512369261789222) (lf 7047258149) (lf 7047258149)) (node (lf 3440955) (lf 7969885242734605287460) (lf 3440955) (lf 3440955))) (node (node (lf 15637815463) (lf 9371756720948718764056) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620096901296) (lf 1144014369366573110) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 138554371817644) (lf 1062958374113345606) (lf 138554371817644) (lf 138554371817644)) (node (lf 3375473) (lf 1153056756349190192) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597579) (lf 3473789) (lf 9076770969544670511172) (lf 1597579)) (node (lf 1400875) (lf 83569326751768) (lf 1400875) (lf 1400875)) (node (lf 13222035588) (lf 105558754033728) (lf 13222035588) (lf 13222035588)) (node (lf 62129856913457) (lf 1130534363923857512) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42333143932939) (lf 1144021518205829148) (lf 42333143932939) (lf 42333143932939)) (node (lf 106114751783085) (lf 9371765730346996776988) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426915254295) (lf 747682759421771784) (lf 65426915254295) (lf 65426915254295)) (node (lf 1024123) (lf 8560262102494514708488) (lf 1024123) (lf 1024123))) (node (node (lf 5838675991) (lf 1135007169977540662) (lf 5838675991) (lf 5838675991)) (node (lf 101717107859607) (lf 94563637723180) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 1130511268542185492) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 7231862349700968775702) (lf 3162391) (lf 3162391))) (node (node (lf 794649) (lf 139648916504688) (lf 794649) (lf 794649)) (node (lf 8389107765) (lf 864790089602433076) (lf 8389107765) (lf 8389107765)) (node (lf 7047274535) (lf 1044931880975925296) (lf 7047274535) (lf 7047274535)) (node (lf 3424585) (lf 8781532975879558823974) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221568645) (lf 810737553325326360) (lf 9003074066341757288518) (lf 13221568645)) (node (lf 59926403915789) (lf 963853890657894424) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 1135012667535917120) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852679221) (lf 140754334695542) (lf 7852679221) (lf 7852679221))) (node (node (lf 1215997189164187654) (lf 94568939520044) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12282388627) (lf 85767544733724) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1130537656016338952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131196) (lf 7969885229540465754124) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870386017198214) (lf 105564055928896) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825655861) (lf 94565516967980) (lf 3825655861) (lf 3825655861)) (node (lf 1040479) (lf 882787998591647766) (lf 1040479) (lf 1040479)) (node (lf 3227943) (lf 9076680872263355498518) (lf 3227943) (lf 3227943))) (node (node (lf 12148121765) (lf 6641602569237720039448) (lf 12148121765) (lf 12148121765)) (node (lf 4362592303) (lf 98962489638964) (lf 4362592303) (lf 4362592303)) (node (lf 15503777959) (lf 1044936279022436408) (lf 15503777959) (lf 15503777959)) (node (lf 3490135) (lf 9076626843361478115376) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4764917767) (lf 1134996726496591896) (lf 9076897092324469669996) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 774704904257503260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285601153036) (lf 1144052852273938504) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986896951) (lf 9002686722688942260232) (lf 7986896951) (lf 7986896951))) (node (node (lf 1450121) (lf 95663954616366) (lf 1450121) (lf 1450121)) (node (lf 93091568025196665124454420) (lf 1134992876326617116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973286937) (lf 1044920335097200652) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 8707610878401625505806) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5972893705) (lf 5637767235) (lf 5972893705) (lf 5972893705)) (node (lf 12953526425) (lf 819750794793762862) (lf 12953526425) (lf 12953526425)) (node (lf 1892547) (lf 891802896575283236) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 8560081973902582349860) (lf 3391797) (lf 3391797))) (node (node (lf 15503581351) (lf 7895990173451506008088) (lf 15503581351) (lf 15503581351)) (node (lf 4362575929) (lf 864791191529979958) (lf 4362575929) (lf 4362575929)) (node (lf 62129722712141) (lf 1130531062973005892) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178857) (lf 8781623053369664536624) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1188989884648439812) (lf 878307490923020316) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7010555477762724118670) (lf 810733699665920028) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704933395) (lf 138546787385428) (lf 5704933395) (lf 5704933395)) (node (lf 1144050110474928310) (lf 1153018270757289992) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 83418980840616371656237060) (lf 98966986162228) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 9297969755648862617644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 972862741193359374) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 9076861011850404134926) (lf 3482023) (lf 3482023))) (node (node (lf 1269907) (lf 117654187327555) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 95665028431918) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 1062940781927301158) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 9003074047650059616292) (lf 3350935) (lf 3350935))) (node (node (lf 12416589989) (lf 819738700702728216) (lf 12416589989) (lf 12416589989)) (node (lf 680003) (lf 1144014369366638646) (lf 680003) (lf 680003)) (node (lf 69826572574827) (lf 1098987171132375110) (lf 69826572574827) (lf 69826572574827)) (node (lf 3482023) (lf 1153029269094957112) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 1153051259327840312) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 9371765728147973521432) (lf 15637717129) (lf 15637717129)) (node (lf 1613893) (lf 1135007169977778230) (lf 1613893) (lf 1613893)) (node (lf 69826438291503) (lf 1044953871208480856) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1122439) (lf 89620667432988) (lf 1122439) (lf 1122439)) (node (lf 8781505959233624260750) (lf 810733702350274588) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1144031961552912470) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986815065) (lf 7969876220142187741192) (lf 7986815065) (lf 7986815065))) (node (node (lf 99516339658901) (lf 864791194952532022) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796967) (lf 7896026213243641315372) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827027) (lf 1130534357884059662) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 9002686729286012026900) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038557708) (lf 10939662432) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 2056371) (lf 963865984212058158) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 1130538757541249062) (lf 15638241445) (lf 15638241445)) (node (lf 3522881) (lf 6789194543922755797030) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3408255) (lf 9003074065242245660740) (lf 872488965)) (node (lf 15772000427) (lf 963853888912982040) (lf 15772000427) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 1144019866924712000) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1657386792662138928) (lf 140754334580840) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10537246859) (lf 819749701120606252) (lf 10537246859) (lf 10537246859)) (node (lf 12953460909) (lf 864776896805077020) (lf 12953460909) (lf 12953460909)) (node (lf 119311441748167) (lf 882790748243132424) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089211) (lf 9076861008551869251592) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546404981246148614) (lf 105564055633984) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 963864884029259820) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 1130531059751780372) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 8781397859094644441110) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 6715317487938654404632) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 98961684234292) (lf 12953559213) (lf 12953559213)) (node (lf 7986798631) (lf 1098975076504469552) (lf 7986798631) (lf 7986798631)) (node (lf 3457357) (lf 9002983976757023670310) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 864774695835664408) (lf 9003074076237361938520) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 1143997876692320280) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12101532535098123517960) (lf 138546787221576) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 68727329169461) (lf 7231763262812585050120) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1433743) (lf 1135001675037114412) (lf 1433743) (lf 1433743)) (node (lf 64325255864371) (lf 1144000075715411996) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288983) (lf 698140415009931276) (lf 6510288983) (lf 6510288983)) (node (lf 14093884496544902529118) (lf 1153055654421626892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 48929945346069) (lf 1144019869408149568) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 9372080991117006307372) (lf 3825639449) (lf 3825639449)) (node (lf 1585320401457348696) (lf 1062934734277804054) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391789) (lf 9076770944255903072278) (lf 3391789) (lf 3391789))) (node (node (lf 99517413499013) (lf 774702704428941336) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 9371909858729212428340) (lf 8523341879) (lf 8523341879)) (node (lf 7584161865) (lf 1071957876786708536) (lf 7584161865) (lf 7584161865)) (node (lf 3318163) (lf 8781532981377116962864) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 878296495806578716) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 6715398554930970476572) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663119) (lf 139646433132620) (lf 1663119) (lf 1663119)) (node (lf 69826975260727) (lf 6494001586253917896712) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14161191059) (lf 1144009973803499566) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 783720897994670124) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564376728) (lf 1107970729880502284) (lf 14564376728) (lf 14564376728)) (node (lf 141304291885248) (lf 1153022669206519822) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 119307280507029) (lf 13087146060) (lf 119307280507029) (lf 119307280507029)) (node (lf 516147) (lf 864786791067549742) (lf 516147) (lf 516147)) (node (lf 1990851) (lf 1071946881670430756) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 9076626836764408348708) (lf 3359031) (lf 3359031))) (node (node (lf 8486322024707295297670) (lf 7084360455804573614104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744817) (lf 100063074910262) (lf 141300197744817) (lf 141300197744817)) (node (lf 68726792233005) (lf 1130537660042870852) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391851) (lf 9003074054247129382960) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1153056756886061112) (lf 1335429)) (node (lf 15637880969) (lf 7896071238244798824472) (lf 15637880969) (lf 15637880969)) (node (lf 55531042086981) (lf 105558217130048) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040943791) (lf 1130534362850115672) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268778629) (lf 85769423708188) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446959) (lf 819740898920677404) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 130852286586990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 9002893888271801679880) (lf 7852597305) (lf 7852597305))) (node (node (lf 702645114753925252) (lf 100066497560630) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424767508503) (lf 864785691287486508) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056403) (lf 698140415546802196) (lf 2056403) (lf 2056403)) (node (lf 3178765) (lf 1153018271562596372) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 138546787385411) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 819754093060210740) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 1130504673351368752) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 9002803832771928522790) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 1153052359644790852) (lf 2483134469)) (node (lf 1417261) (lf 1143997876692156440) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 1135012667535818816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577896691) (lf 140753327054956) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 878307491996762156) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 85767007830044) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 972862740790706184) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347548) (lf 7305649320498383061004) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118207768879239) (lf 105558753960000) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 1144008871808434220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 738675561106538518) (lf 16980353181) (lf 16980353181)) (node (lf 3490079) (lf 8707655918795945803798) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 702645110390882328) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 1144013269854912564) (lf 12685058205) (lf 12685058205)) (node (lf 15638257863) (lf 140749300785200) (lf 15638257863) (lf 15638257863)) (node (lf 3424597) (lf 1153051258119880742) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1006706695) (lf 107212584878104) (lf 9076897081329353392216) (lf 1006706695)) (node (lf 130304812884133) (lf 6641602571436743295004) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925323) (lf 138546787287112) (lf 1925323) (lf 1925323)) (node (lf 1135041812513980596) (lf 7231790284410349322248) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11879440525) (lf 810743601377476654) (lf 11879440525) (lf 11879440525)) (node (lf 64325255864357) (lf 1134992876326518812) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332425) (lf 828747552983023628) (lf 53332287332425) (lf 53332287332425)) (node (lf 115457101795695841518534718) (lf 8781325797102559870990) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 48929945346057) (lf 117660831105096) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 810743595539005486) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892581) (lf 1130538756467507222) (lf 1892581) (lf 1892581)) (node (lf 3359023) (lf 1153051257046138902) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 9297933715856727310360) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 1144013269855240244) (lf 12953575607) (lf 12953575607)) (node (lf 109412288176133265261412394) (lf 140754334187576) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473761) (lf 7969885249331675054128) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208417415) (lf 810737553593761820) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 783712102706954268) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958111) (lf 1144031961552699468) (lf 1958111) (lf 1958111)) (node (lf 140204310323415) (lf 7231916385199915925512) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29139004465171) (lf 878307492533633076) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 783720900679024684) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 747682759824424974) (lf 761931) (lf 761931)) (node (lf 3162371) (lf 9002893891570336563214) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007061) (lf 6443139139) (lf 119309428007061) (lf 119309428007061)) (node (lf 11585104751533025017898) (lf 95662612480046) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7315726437) (lf 882796796832153638) (lf 7315726437) (lf 7315726437)) (node (lf 3522871) (lf 8707745998485074772004) (lf 3522871) (lf 3522871))) (node (node (lf 15637733541) (lf 810731502253277208) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231151800) (lf 100062001201206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 138554371817700) (lf 1130522267014070342) (lf 138554371817700) (lf 138554371817700)) (node (lf 3244399) (lf 1153052358302613552) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1153030369411907652) (lf 1335431)) (node (lf 1044936279761125512) (lf 9371810764144247308312) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 97926681115941660810297348) (lf 105560633049152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144045712696983726) (lf 140754334449752) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13624254603) (lf 1144000075715076124) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667154990) (lf 819740900531290140) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1761367) (lf 698140414741495816) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 8560181037701221892104) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 810733705035423876) (lf 100062001127478) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93696104730989123407855638) (lf 9298023798844391161900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 828747553519894548) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 9003074038853966594068) (lf 3244303) (lf 3244303))) (node (node (lf 532509) (lf 139651063988320) (lf 532509) (lf 532509)) (node (lf 8389140541) (lf 819754095744565300) (lf 8389140541) (lf 8389140541)) (node (lf 7449944167) (lf 1130512369932877872) (lf 7449944167) (lf 7449944167)) (node (lf 3227975) (lf 7305793449980110340134) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 774708756306296856) (lf 9076770970644182138950) (lf 4630814725)) (node (lf 26941055082509) (lf 1134990677303263256) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745223) (lf 9298122889031309770816) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224480056519836713138) (lf 140754334629998) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 94568939421740) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 85769423749148) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 1062934733338279944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852565098911132447113276) (lf 9002803818478277361676) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 819738705199775878) (lf 105564055797824) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1515577) (lf 1135001672419541036) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 828744803063103510) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 7969822184643240591382) (lf 3309861) (lf 3309861))) (node (node (lf 10773348923200854310916) (lf 9297861658262689251352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980091037) (lf 98963563315252) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 891813891691561016) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 8707691961886615994416) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617368583) (lf 83569326710808) (lf 1153051262549065832) (lf 2617368583)) (node (lf 8707655931444491223180) (lf 774704902915325980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285601153092) (lf 138546787385416) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 138554908639412) (lf 7231799291609604079624) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 11879424137) (lf 107214061273134) (lf 11879424137) (lf 11879424137)) (node (lf 93091568025198314593337380) (lf 9298122869240100470812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385241) (lf 1130512367516958732) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099734106334) (lf 8781388847497343172622) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31337759285257) (lf 13087146056) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526453) (lf 810743597954924590) (lf 12953526453) (lf 12953526453)) (node (lf 1876131) (lf 792723704772952100) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 7231916400593078714404) (lf 3244337) (lf 3244337))) (node (node (lf 10847144912192639614982) (lf 783709902878392344) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325175) (lf 864791189650931766) (lf 17114325175) (lf 17114325175)) (node (lf 16040943787) (lf 972885282054144068) (lf 16040943787) (lf 16040943787)) (node (lf 3195235) (lf 9076689893756261417008) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 864776894657355804) (lf 1122313) (lf 1122313)) (node (lf 97318524510375) (lf 9371729701549977747484) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 117654187327572) (lf 1728595) (lf 1728595)) (node (lf 1144050111280365750) (lf 8781442887394336833544) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 46732801155093) (lf 98966986031156) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 810742496564248620) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007699) (lf 1130511268139532302) (lf 1007699) (lf 1007699)) (node (lf 3293443) (lf 8781623034677966864398) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850667656) (lf 138551552344148) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548443) (lf 1135002771931070510) (lf 1548443) (lf 1548443)) (node (lf 7315693637) (lf 1130522264866586662) (lf 7315693637) (lf 7315693637)) (node (lf 3473723) (lf 8707755005684329529380) (lf 3473723) (lf 3473723))) (node (node (lf 12416508041) (lf 7084369463003828371480) (lf 12416508041) (lf 12416508041)) (node (lf 565315) (lf 100062001266742) (lf 565315) (lf 565315)) (node (lf 1135037413930598572) (lf 1130533262130511942) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3408241) (lf 7305793459875714990136) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 8781695121958818873412) (lf 1335443)) (node (lf 3154485291) (lf 83570400493592) (lf 3154485291) (lf 3154485291)) (node (lf 125357547602052) (lf 963875879145537600) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129722695729) (lf 1099005862830047336) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42333143932933) (lf 783720904101576748) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702701) (lf 864776895194464284) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 1130494775062216712) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 8707836055084459556872) (lf 1040507) (lf 1040507))) (node (node (lf 47832447000599) (lf 1144014371850010678) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 94564443029548) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 891797948303196180) (lf 8389402717) (lf 8389402717)) (node (lf 3277079) (lf 7969732112650693017622) (lf 3277079) (lf 3277079))) (node (node (lf 794689) (lf 1144052854756982908) (lf 794689) (lf 794689)) (node (lf 4094009373) (lf 864790090139303988) (lf 4094009373) (lf 4094009373)) (node (lf 7986864231) (lf 1130531061630828592) (lf 7986864231) (lf 7986864231)) (node (lf 3457353) (lf 9076680881059448520742) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 810731500307120152) (lf 9076861042636729712710) (lf 10000375941)) (node (lf 90671650296583557193433100) (lf 9298122867041077215256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166948361) (lf 1144019866924875840) (lf 48933166948361) (lf 48933166948361)) (node (lf 8389566549) (lf 6493884492663606050824) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745222795) (lf 94564442988588) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 963856087936237596) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 1130538755527983112) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 8707754992490189996044) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 963870385950048390) (lf 107215269527616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543159) (lf 1135001672419639340) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 891797948437413910) (lf 1827031) (lf 1827031)) (node (lf 3260711) (lf 7969885235038023893014) (lf 3260711) (lf 3260711))) (node (node (lf 11611185285) (lf 6715389545532692463640) (lf 11611185285) (lf 11611185285)) (node (lf 532543) (lf 98963563380788) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 1130531062167699512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359067) (lf 1153022671488221232) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4765048839) (lf 1134990677303123992) (lf 1153055660864077932) (lf 4765048839)) (node (lf 1433647) (lf 774704905331245084) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 117653516222540) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523800663) (lf 6493992579054663139336) (lf 8523800663) (lf 8523800663))) (node (node (lf 96766553849992) (lf 107214061436974) (lf 96766553849992) (lf 96766553849992)) (node (lf 93091568025198314593222676) (lf 1144000075715575836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777878) (lf 1130531059214909452) (lf 1777878) (lf 1777878)) (node (lf 9408965512754617893054) (lf 1153012773601722382) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5973155865) (lf 10939531340) (lf 5973155865) (lf 5973155865)) (node (lf 864792845495992472) (lf 7896026214343152943150) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1892515) (lf 1130512369127571492) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 8707655926492527198244) (lf 3424565) (lf 3424565))) (node (node (lf 12282290311) (lf 783709904489005080) (lf 12282290311) (lf 12282290311)) (node (lf 4362575921) (lf 9298023804341949300790) (lf 4362575921) (lf 4362575921)) (node (lf 62129722662989) (lf 1062957274601717828) (lf 62129722662989) (lf 62129722662989)) (node (lf 3211625) (lf 9076770958549554233392) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9740205143286557491204) (lf 107212853313564) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959783715651750) (lf 810733699934355484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309215443) (lf 139646433230932) (lf 16309215443) (lf 16309215443)) (node (lf 9372058511608756486326) (lf 7231952413996934955016) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86321931657363) (lf 1135006073083625524) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 9371756731943835041836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 1044920335231418382) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 1153051256509267982) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 117660831187030) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 1135002771931103278) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 1071947981182058534) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 9076861023945032040484) (lf 3375425) (lf 3375425))) (node (node (lf 11879620745) (lf 7896026202248525037592) (lf 11879620745) (lf 11879620745)) (node (lf 1614019) (lf 963870382258569270) (lf 1614019) (lf 1614019)) (node (lf 62129856929839) (lf 1130537660177088582) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506545) (lf 7969885253729721565240) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p31252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462214bc1a7052d1fce30487430efa1fca8c5c58523151dc6412877106dd469e2d78650a30f069c8c351a58c5e19d2040c581010110961fc8424a3470c2c8c4518187a641b23a9c05f0ea646223cbd16101791d4e8c0874288430ffc2104717817a1c5c3cb429783aa0a5c39cc7530e711c76408871c883f0c2c0eb42ed87fe107a171c2ed05c60e3a8c1d18300fd020e0d380828bd317342f451a1892e19e28cfc0e1024d46762d790dea33715742af8022a3330fe41889163231245de8bb8798883f010c20f50ed880216b487651978b42109a8cac055084d1f5e40987d70a99464e1798652a273069c02980838b4e44e2040c5d10be500060408001010546461fb802d082d462e1ff918aa31f16a489e5171a2e217ba8c6c62f0d721932891c22b071d1e36891878c890b00b4242518b808e10828c4c1a70b52075a894c1a7029a0c2c8948080a30f098c0ea51858f3245dc0ea51838e1a46063be879b226145fe01f90faa2fb0fe42d28499085141f6004801920f945ee8628794a22b44543a1517985e6044a8bbc7c70e8145d62b08616a2e709940ea51718ac21932242c3f70af6121420b51158efa1e6c21344bb8802445225cc4b90a0e12ea8b7c62f0b1e15aa8b6c487082d45ae2c79116a2d30ffc83e400580a2049c002807ea2cf052403f516586221fc28b1c5a5093e10a2385c7c70e150cce2dc8067085d0cc6198837b066543f60d290fc8fe3069c3f851618e7a1c5e4018716a19b003400481368fe3167402d81d68e3f049c39f83038fe21c7a17fc30306e60bfa32bc3d9219919462c285ca827b140c27e83d70db504ee09e8015027517e632b85530ca117d62fc85510be9457e121915d903a1d2e3fe874aa2b719043228c2ea2b3164c0e651578ba2185a8aac3d50655454e0718138a0eb09d434f90748fc71df43f146f18de21f720dbc1a5005e08f40db467d81c6044a33cc6790ab619f28a8c1ab03cf16ec0f3446187a211828a7c2a707e14536417877b86de1e243bd514b862e4526414876b90161daa8a3c665228b197c50351438b661b4433b418d82f606328a0c6d507a2185a89fc1ad044a008a89ec055223d44ee836835d021944e618681d6a26f0f441f5513580aa00ac88f47938e0a1bc63788793084d44ce00b856aa26316a4213c3f9084d106e1ff841aa25f0fe402f8428a25b0adc1c7512b835616dc2b5512983ae449e83c8704a24b01f4399c7332247204c383475790061d5a890c5c903aa41e43ee475390221d4a88fc3f9084e01f488ec79310221c12411c823104a1eaa6d6c6811b59446e111827ca233206c3d7c80b0f5d41ce34e9072a22f0ffc88ac03d0841444e2b586a90c66145a888c34106922f4a887c3bd07c5202640d86970df71bec404510d872e1ac2885c51f0d5d10561fb8414a21320443c95107832a29ca882c1a5036d440e54f819b13551ac634e86b08d5f1a743575101a202325c0a18c94a20305440a48d0ea1ff16ac2e550fd859a15d401981b8a1f7038c08750f98d4e150433986da89df0e842f386b488c3088c14e828288b7116c27784608d8314a42f0907287eb0f4c36e41178d4a1afc360862f0b1215aa088c111001a045a1f9c3f506e20fca87bc04708391bd6240846d09691bce00386f50de543d683787c8a1470a7485150f387b21b7a878c585083543be2ba81b6a1bf100486f46d987ae1b62876c4ab085d43ae15f838ea1d30adc19650e787620ed40e646df8d4e1b7a872c3ff03520124011471b90261c6a3f6c8110fd9341e6838d050a2d438e2c98049083d1e3e3e3878ea1c3204c39950df895a10ba86ec0e5071d09e6255867a813305fc04c427784f209dc1c750db88da11ac14150d98d4e079c2db85bb0dbd435e0d581e6a1ab038c09b50d388da3652868c35d219f0e9c15383eaa19b1a9c2a186150db9432e0d585bd03cd43261d483f08e23200c38850bb87560fc23b2c17b21751c063808764a18f1a9436050c590261e32861c7c90f6f20943db474790321d1a860d0710f951ef63e987bca17f1bec3dd50bd8f7a1f4c3b650b582f642d285dc3a9031942e615083eca16f1e3c3e387368e471d7c4058722a16b14bc85a46d98d4e1b6285ac3b7031942ce320839d0d6542c62e885f0a15f1fd431250ad8ebe202c40d50ab844609fa854c5ad0b95205e2a786768ff716cc33b46f9902e178c37c87f70c511fd641188250fe91bf637e87faa11b0e7c84650a7a0de2052852c82720e2426a851c3a707d5426e1cd909aa1430d741f5506b86b241aa84fc1ad035e0e3a84ec22304b141fe34e907e8e071c0c3b38316a1371a7429686410d6542661dd90828e4320643905097a10e0f8a84ac1bd075a094a3aec8190eb9100e20184050a2d424e2618479091d424623c84a4a11f178c121508d8a5a178c35a508b856e088c1d6838ea1131a741a2864107c61ac4843d0710f0142161d781070315420e1588316a1030d540bb507f8a5a1aca83ec58f084141ee398907990221ce283bc82f07c61e1e38087868fab1bc43ea854ca0eb1b3441587518ffa1d423a7c8250e9d41ce31286b50fee41c640c88168e572094395472f8fa61cba837c825104541b61ab906b874a0faa393c823104a1dfa37fc6ff0e4d41a62b08551076e14bc0c586c3020e194a0c5c17b0315419e2ec83890a2d) (ReplayFast.packedGroup 6 0x41640fa8fad0b46058c753805304023dfc015923b03aa09bc77e846d207e48c48c1523b82c63a9c01591aea463058c7539231086a010c814523982c6056c753523784de01f489381d4a46b058c753814502b23d348ce90489007200c382523382923d32918c1631d4e10d490a522f892e139a907c3cf20d9058e0698efd02c60644907522d80ae488a915c3e1053148a6235903e805f00bc11b9104806b00d416681b8a44f125c215522580b60c2c0eb52238126477a910c7af09f5483615b83d5065d480e09580e882c7058c9018f7ea4130f44836416381a6058a87dd0e10fbe17220b1c16301ba3fa477e80d91d8600bc11b9209207e478482a920d0fa61cc439a90790eae46ec14c8fad07c243ea904cefd01b23b0c06e8fe9046e00bc0d8825702c6412402c920923c24152904c7d30b3610dc3989109012210a426689c2a1f707dc80241638122058c7a69029006e15fc0d8904901ba3fa406c8ec304ae08dc0a591050e6a1c443ab92091385058e814816301b23b0a0b1c0dd1fd2023401b857f209208dc88287350e6e1c443ab878f2412487478c816321f6060406980a301263bf2904d04901ba3fa42189209207e3bf4049846b0146416413381970525487e02f85a922e548762438416a407480c824521b88da3bf290cc05704c6167414b520d8c3a483290bc1911df948568ec9028a407080c1039202a16f15fc88290b7082d484e1d383eb06fa0962908d14d0d91483e7a6816b09d148362359058a41743840dc5203a4064152904c4312409481e3489048a40b11b481f52038d2240128fec31d23fa432a900c769062d47fe37686e307ca1b7a8b7c5a900be09948b74413806a104a13dc27b0b6e435a8fec1d90275470602e91c0a3df0d4c1f54249849217548f751fb879e0fb238bc059232e099c38b51f9a18a10528fbc22b0ad5458e8b18f54a3eb099c30451f38ab217ba8f8c5d723df025411651ed87a60fc28f5c68d1ec1104e2438412a3d30f5c1c7441f80b6107a8f3d10922611f9e2e887e6a3cb15ec20b47ef83ae45dc214473da11e1cf42a487eea3c715cc84751e1807a47628efc26322c147761d4818aa34b16b48d251db80ce42ca8ecc5850841357e6ae8d5f0a2d475e0318138a377015c8dd51d58b3a07528e7c5730b9146c602c9178a2df45bc89851a38b161082272c16b09c946660538022a30b024c1379161817a45840ea5179a26216a4131916f8f361d0c0ea51638d123d8a890ca11032e26ca3f7c7ef0c1143be2c085caa1b316f421750b38b5e10ba84cc0b90de51b0634e86c0a11f1674890508d8ade46c2834c5a12309419e0d590d8904b1aac83348198d5641a2408c3a1211d202e0b791789003013c8dd45e98c3617a23fec053230d1f9e1ff916e8fcb017c8cc47db87f2458a3ecc05f23451f4e0d290ee89df1a7427746b78d3a1ada0dac1a5036906ee0d281ba836706940d941b9834a06e2209c3f7082510661fb84188fa30ce484c41d1834e0742214c3f9085107560d381d483a7069c0e946c98d3e1b22367c69f0d9d1b2e34f86ca8d8f1a7c36347c78d3a42323e2c69d21651ace34e86b288570fe421546b58d3a1ad2366c69f0d991e2621e91ce8edf1e243b747298f121ca23bcc7d30ef11ece3e987d08f531f4c3d9477d8fa61ea238cc77d0e311c363be870c8def1f1c37b47998f8e1e62389c7c70e251e9e3fe87a68f3f1ff43cf479d90161e723afc80b0ebd1f0e40c87c28eef20643bb46ef90321bba3d1c8190f45173e41285ce8f7f20943df4767904a1d9a003c811000d18b6400862c8b9f1f942e747c38fce173a2a6c7db0a991f063ec854c89f71f0c27d47bf8f7e13ea3bcc7c509f51dde3e084fa86df1de41b747758eea0dba3b9c77706dd1bbe3b9836e800f1bbc00346f78dee001a8e9c5610be1465e02c9196a313017c8c45159835245620dbc579036d44c602f9130a1ef0ffc87b50a387a2428a1fac6a707e9439e0d490e6a1e30ffc87850df80e2437a074c17d01d118de3548636845b06b411646d78d4e1b5a36dc6a70db51b7635386dc831305ec0c4418f82f6063a0e6c1a9039910761ff841c8bb31aac2ec46bf8d4a1afa35ec6a50d7910be200842e858306bc1604483880a120a361c6a50d8541fe1d1907ea367150c8d948138b72204a87cc3d721f1432e03990caa1c70ffc871425d87060df4196425784ae0dd412e44bb8b1e12ea8b6c43d22d9474604980bca39f00d48b64333880212ac19951cd8ba217ba8e5c58b05d9422e1ea908a8e871df43a15121834e099430e9120a22b166c88a46f18b361bc23d6c8190f5945b61fb857322d947061fc91c0a393069c13781d4882f0fdc20b41d7834e075a20fc1a70b3a107a8e3c3b1071d46160d3919704de46120f3c06f03560ca40f3518d8b1246328e2c00300f9470e014815900fd03260648022a383126c2145173834e45ca8dfc16d09c946f625087bb89f61eec40587c2a37716748c351b98ae6165c30e85c8a32718bc2c79192a36f1ae42f747e38e1a1f8c2e451b58fc61c328d9c61521e546c630f85c8a35f449c03d519d80e246728d6c14900f5204e2008071096210ba3f4c8130fd1200e05e871590221c523f7c8030fdd17a611d857708aa17a28d5c15100f51c7e02a814501c21c7a8d4c73905291c7e188849f0e3e)) (q (ReplayFast.packedGroup 6 0x1d6e24b83050fdd1c6e3b8875b05b1058e2b0865281fb058c75380fd205200b438d8efd009e01f4382910924663b0c7d64f19855a0faa761c4a908d648e238dc4a902c63a9c07e9029086a48a2136c5750056167402787070e0a438483c87d3037220048ea81d705620e64134826d0b6b1dc43a2824281fb43dc9198fad0952485c07e42d1805210fc90e40fd9dfa058c753804f24663eb478c802920ba40140ab807b0e0a41e4383871b230e3fa42da90551e9a40a425485ab02c63a9c0ab802901b63b0c0c1925309120b4407e4f4d8b6a41542c292448b6b417480281631d4e3bf40278f190052055c03d870721c243f47bf920524663eb40b18ea720ba401478c80291dfa013c0ab807b207e16d47a6503f8e0a41e438381a7244a0c2c070854b213207422dac4410b6a44f481f45b5895216d486f9206a42f16a4914505d9e32417482a92331f5a16740b18ea724a2486c90b50bda17a129282ec1631d4e00a49198fad1dfa013c25485ab20ba48d481f85a904163fa48c387410e1601f421a8651205141760b18ea7040a3dfc0148efd009e495482e8583248b43fc2545239a26240fa919d23920aa491491952558afa0b4c03d8733037149160b18ea702b648e482a92551efe3bf425485b72489495691c81ef20a918c631882c0a48b058c753802b009e01ec38390e12489494e91e905ca4a3058c753843b242f485c81f5239895248e4914524d8f72128291cc1631d4e48e4814924d0056438c7bf524d8b36058c753924b887644f291cc59b02c63a9c21d9238a43700a489e521788d612a28fec575005d465e1e7906aa23f166c21d802b20b315d43f15049804e44f23cbc5d704591546016807e8a9315842a886528953416488f90550a923b0c25491fd1efe465c7f490491f5a485c77e879703e2401290bd21b242e493290dc1631d4e013c02a921aa32f15d42cb861d21f600ba824c1631d4e416402984a90a923b0c91b80d51df91e5e88f90550f2e3d3425485491d8641640b18ea724761c148849197207e1a442de90df209148ee013804f00f947f682c911f20aa47f430e8fe92496416491d84a90a923b0c0b18ea700a648dc90b8efca3fb48ec38587e123f948ee3cb8f4d0952058c753924d00a601547d68001247640fa927c4ad21b148ee2de81631d4e437c91d524d8952058c75385491d86009c03e51fd8952416488f90550b2e17248e7856d23fa40a2925c1e91f59485e38291090952416488f90550b2e11b4213903e8f2f058c75380510952416488f90550b2e1e5c81f87930952058c75385491d86459e028802722cd1f8e3f1807c8f2f11b490b44a9a23e41543cb8f4d24963dfc2ba84a8a497058c753911f20aa1104902d0e3205147f602484208f2f1524761911f20aa058c753843b207e110c824905921be16f42368fad1dfa014c13780930f2e492a254c5491d86058c753802700a246b40b18ea7223e415422090290a923b0c013870721c212a40dc44a788c6129a254c41b21ee163c78c82d320b9129e25484a70a2d152688f905502c63a9c2a48441205247d6021841c8a93416488f90550b2e058c75385491efe15d48fa91fd00a63eb490281f11fd218742e492498fc248563858000a40b058c88f85490436058c75391fd009e033c77e51fda3ea447c82a85491efe15d492490590b2e058c753920500fd47d688f90550a923dfc2ba90590b2e47f48fa92058e161f842e4861d01b63fa28fec141242a40fc0b18ea700a2014c7a68fad02ba056c8249005095a47f28fad24902c601f47534549a492058c75392051dfa013c03e92051dfa416488f90550b2e1c14385924d0fda1f847f4861d0b9215248fa5205a42a4812926c1631d4e013c88f905520b21c1483c81e91f5a492e13791d4a493058c753802b005a3dfc81492478b260bb290ad059223e41542cb81631d4e44f40129214a463051403f521582c63a9c015802d1efe40a42c98420a26b1614176511fa23e3fa482c81631d4e485481f8055226a48c421a8ec32052009c8c58f19248e1c1c38290e120f245cc7d681ef1efe08dc0d982cd2465491e8c58f1902c63a9c7618027235544d682c9215207e447c7f4913522de3eb289ad059242a40fc2d081631d4e07bc89a8f7ea2d3011c8b45239805a44f290ac46d242948ce0fc9004a2e7168c8b95215a23e3fa482c81631d4e3bf491c9005242a41e492181f91f59485691c9005248e058c753911f1fd2013c82c870500fa01ec90a8ec3012648cc78c9235207e16840fc91df1f5948ce0b18ea7231640a421a843f246640fa90ad231207e48d478c803f242a48c481f81631d4e10fc919d049233a48ca923c1631d4e00ac1028f7ea473058c7539239004a00ac0168f7f2052161c210523982c63a9c88f8fe920b2013c91c87070e0a438483c92431f5a16c40f78f7f248b48f4920905ca487168c3fe5241859e490291ec5830b9548e60b18ea700fa01ec0b0814d02ae41247a68f19233a462c81f84352051447e82c923d24723b0c0fa8fad0b46447c92191851df9490e90281631d4e10d48789028a23f41640fa8fad02c63a9c91c8ec3004e48f491b8efd08da40fc82c85a302c6447c75352378b46009c91b52418afa06e291fc2b7065d486e90d903ea47b058c753805303ea3eb291dc15d209148e610590052472) (ReplayFast.packedGroup 6 0xf3c94d530b81364c2a988c7710e8a09023b9c7731356066450e4773832a067455a4313878a1dd43b9876b0ea20c4a856d0ad05ad4c3e22e84f30a8d4c361d4930b81d60622984c6050d914c1e0ec827ea60b03ac25f8178a6070dd41b8837303b209fc368832ca6030ac419e82d68df31be43e352ff8a364bea97ec5910b1a1b0a97dc4d10a8d48ce29a9232a5f30a9483552f789a2123a97ac21f051a090a979c5e70a521ada978c3b7218d4bbe29484eea5cb19141b4c39525ca1e041f1836906ce090c3a4c2d90ebe1d22972c7470eba4b92976c35504214bae1b5823105ad4ba60488178a5cf11e426184a4a5cb090c1b582d8a5c71c0440744518f5e123a060c45101814b860f29154a55f14e495751ef879e47ba96fc8050d314b7611192db818e09f2936c52d24d94b6632092baa57b4a0495e52d7a4f220b295ec39d0c8e1aca94dc35107d54a16158833d253d440e29a92348e57440c942872b1412303c60a929b257a14dc5cd8c111832191c1ce852309a24a0435952d588f2130c32f848f10461b2a969c09102e54b2e05792caa5a3088c14f80c70c2a0f6414152cf8b62172a966c6050d994b2e05480228183030404c52ad855206f4108472b8e564a1493b472ba55a4a14881872aa56f425c359529385b21c043da472b8766067c1df8197253a4a4c50e818d216a0624281851918ae03ac083810501fe313434e83971752191c359881510361cac837874f0ebe4b2c1f0833917ca024415480df016e4adc3b882dd24df087493752b7876605ec1b582af256e0e3c1ea83d716e63164138853d0d96073c0c9865902320cc2965c3970d6620843c3881b0ebe4a7c16f83e3055e0ac40d8828917ca094c95bc37d227e04b40ef832aa55b4a148818337255a4adc0cb819f24ee4a4c50e83b3031a42d40c48c4d0a32315c075810717524b2615892c78c8e4a7a962c53d246948162928697240a1aca961c5e125830f8c84386b4a57f0c5c8a486caa56f4a1495b910314123044322835b17354af61d69277020e4af294dc3b5253649da95ec0b103114ade942910314124ab419b92b724ee303c608852322da02c42978189183203ac0838b9b25770ac494fc39d253d4ae61e2853b024a19940c983170ed61cb295bc3b324ed4ad633086cb24b61a52406c7a910194ab6942910325594ace061827c8e531ca43da52b18f0e203a957c65f0d954ab69568a09033e287293bd277153e067c55a52ada55a0d545f252ad833e0d545e9529d924a067c4aa5285874e4a14155929d25570f4c85052a38ee24a8640a87c486270c4c0c88270a53b4a749428c592542317415583a70332147c55d80b118a206240758107175e0e7432386b310361d7c95183eb06fa0f3c1298be903620ac416e52a3866e0d4c16c82b117d14a8662c819925322aea94fc2d90ebe206c359529d874e4a8415383eb079e0df41bd86c507e61b8c29e83cd250a4a7c33086cb10521dac954929d067a0ac495183150b82073c0488218a55306f495292a78d720952951c3a725420a9c1f986c50dc60fac1e7929f0a7a0f3433086cb10521bec3b5837b250a1a6434a84bf0c724a94951929ca54b06f417d52a385620c5c08c809102ed4a861ae9284a4a70e9c14e9252a53b2ea40cc929ca53f4a6c94a529d94fa4a6e297916ca53302c485a52978c8a1a5a94acbe503322a3a949c0b115694a460de8254a51f0d74946c2a707e54a2e1ae90a2a5131814857528788e23bfa942d103143e0e9c50e8537033226ac8b685190a5e286450d8a210bc218fc26892810d5d4a0e1308314a503207c93cc7b30a8d440e0a0819b032a06748819279182949ee29287c4a4f3311493d9278a4ff198418b527b8d8a050455a8c5522da02c428c852f0312313462b85e124f61b8c274863f09ae414493ec2f30bf149ee62a8c570a7a0f3415583eb21460df45b986050d9a209c83886b5073a42545d4527998aa05041558ab518b245b405883d309fe13f428c852f03120fac6268c5701d60cdc2f084e90c7e135c357881b0f5e1bec247869708f2196462984b3096e0d4403890d4a15f42bc3665103874e0ecc8818197032a282293bc199032e305293ac5e30f8e49ce8ae82408d9f1a7c33482b10d9d49c61d59256a4df06c4129526d85620e7432087c501e649ae85682d8a4d3209c83887c4a4cf0e0c12a526586fa0952931c5250c7e1aca83fc63f20fd49863309064a4bf429c359525d8d2e496e37d8828a4b31ebc24551f9814247e2367d14d0d9d495e152925387a20fc2928c3d10505491633486caa473047c18b5235878e48ce33086caa4530ac43b851f9881248a48fc845aa4530e6429180a1243703ec0c3521786ba481e15683f2a40b1bec40d51f98f4e1c928f2c7bd1059471e3be881ea387206c37d869aa2db02c40c6511d8b164266129905d844e17ba792c659065d39ae0ec827c9cb30f3c1a983ee9cab3c9472c805f00ba395272ccf251cd6016c72c4f2580a2014c02a8f24a0ab014c21c85a900fe4474214503f8afe00ba814c5830b0a409a802c04f00f53fa60ab80351f5b1ccc0004f7f8b5207527a6c6530c9a0adc8e34efd8f56124a761d125005d1e5e07282c089531e5c1c7427b80d609ea07ec0fd08e212a2753c2750ea21dca3f7d1f90e0d1e3601491c30f1a45b2244c48923c9))) (q (q (ReplayFast.packedGroup 6 0x2eb45d780eb1752313460cc34525c9305e58f8c55188a179404d8291072a1ab429485f50d6a2074410874b0f0e303c12383e316e606c419b8c1717520b3c1518fe6982f041c17f4c0f872a0a2c78c4b0f95762ea2142cc0f24ee2c3c60c82850bca305a628c591039930661d0839918322e6c609c52f175d0a165878f4b050a3062491c1db042118ce1aa81df04210a1660a8923253a49dc85a80a7015a14bc5d680ff0046304404d817b182e314422480c50c662d9497a874d0f660a12319cc110d4a304c60d85432366185428b8633252a120a609c537079a0a143e4906f0c461b2c2fd92950cbe304a94ac53f085a11d2628cc150a3a314422e525b83b648ce30a828098a31e8c3e582858a3a3142140c28506fa0a0255dc3af15753d2e6088c150a6e2c3c26884ef8a3a4a042774f19843e090a77cc19109491b3633986cc971f0d1419f8b8e98bb18e41b44c5b83b2313e12e827e98971b2c92d8c49868a4a5a623c65f25cd2f861ec86dc975f041c5d6c3b703151c9e1f187270d952ade2f190888ee719042f392f32112205440d87710ebe4baa16fc72b0ee60b7c55b4bab87a209fa5d3c51f0f892ade55b8b2096df4b5c91a4ab796de0d7462a8bab03320e945d38ab7242e1b14083818b0a5e1b8a5bac64705b12dbe62a8b6f06ba2dd45d3cbad18b52dd61e68c5516de4c7429b839916ea0ab410f91ef14322f9a5d2c48101d12dbe0cc83a9156d2d361d084d116374a049314b0383b20cc2573c3ab218d0b7e3b9872b05bd2ace1d2835907dd29ae146821f0bca02841214a559e96064477c445188a2206a40cc6050c451b36098832e8c470f3429e86cc85bf188c1d48a5506ba0ea41d28b4d07560e4440c8c57156a1a742f192bf0a5a190440a881b103a207c3af874b0dfe024415683f30dc60b7c19e9295260629ac1e4828d043e090450fc2c50ee10b7e1c88ab505be03ec62642df830e0b7c0d88237043608447db89d78b6243ba40cc19915724afc40f87b30c82147c0cc85370122151c25f84c702f205dc55980eb02624a1494a46238c462c7c58e8b1b0a4631443e4906f06ba45d457383c9055a47bc1f58b0307a648cc591462386ba188c2f28c4522ea188c2f285e30bb614dc4eb817b16de311c1e4821f0d4a14bc85a8b711032062c0538c49045a041c34f8605174a1b341cc8a19104e1bbc5f082af079e0e3a4ebc199155d188e4eb835d188a14dc8ba8b6f07920a3410f8bad18921814366882b0ea21bf41398623039e170404882ad0431275e4eb835d22ea29ac50f8199073e028429592f50e8a1d2c837881d079213bc5d34a1fa2ea29ac1e48ab50a6e4a2450f8bad87a63c625d3cc5716e24c8462c4b7187a61b841f74b4d94fa06645d449d798962dc429790b50316026c0758107174e2ea42918c510f921f2c83787a30f5a117427a92f70c721afc3708baf13ae0f349198b4d171e2dde1a9917496e3313c04d8b7118ae2eb429b89c316ee0f249448c5d07a64aae156906a96e30e8429484ef103a207c3a587b325ea4aac6288ba713862dc2955cb7313862ea2628c53725f5313e0c4818d020e14645d68ba717520e84931853709a24a02625c2c3189642d42fa85f9263a31446278b710c820a3497c4c51858617e42fa86452556417a625c2c30136312c075818b0a5e17d42fc8c510c8a417c32285f525574aac97cc2ad1fcd4aae37183d305124282628c2c30bf2313c320905f0dc6036c9554c4b87324c7497c83c9051a4bd43a2874d0e8e1d2c83787b30fee20749918c4d0a6e14742a384ef251218942638c4f18a217ec62586e10a820fd2991c28d079219141ae82ad07e647bc1f583d30dc64c7c19e8be9264314f4966531f9f6e1ae47dd531d86ba45d297ccb7316e214dc28e84d10c8a151c3e587a30f5a117427a92f6a57f178c35a87c70a3e2ad28bac3d1054a0faa535cb73033229aa55dc1070311295658f819914a9287e55d819918b1275e1e48ba9175e14dc94449c387a24be20b1c58902c617ca3b9c72b143e1dcc4e1819d13ad156e2ad9174a41314a435a49d793ae1b1458f8c450bca482429786e30bea313427484d72095482658f8c450bca0ea40c6809b163e14f41e6931d26424afc1b58363263e2f9433086cb104e1d1c97a824316e60a24904532186824c8295fd2bf26432f9498fc2ad241d4afe29e83cd0cc2046c95f531d8a7a0f345d4834726322f94330811b05624afa98cc2ad2625288610f85b494331a7c33082b1229a1b2a4ebc9d7163e179462249d7875231641e989d7216a062462b85f5189a13a426b863f208e17e41798f1893af311462c8b1f0752026c1e989d72632315a4ebc3d3074214a435a8815103a1d9c3a592f516e60a941f591b30c2a031c19b8659050a073c18f8be5078a046c18d49c39386287429b8a190bca14744eb8a2107421ad440f87b30a8e286e2688a1a93af28644e185e5075214bc85a818b01d6275c51183d326331b844f4c2ad07e1275e29b89c30d3e0f3494489d707a20a941f5833726320d441ab89f913d248cc1cc82b1104e20bc3bd931b8eba08c416a531993864a244eb83d1054a0fac19b809b215e17ec0638283050a08740e7931906a227e298cd2330cc24c5e41388290e8e1dac121836306294c5618e806f21a94a261469288943f31540ce8a1ea627) (ReplayFast.packedGroup 6 0x15e4882873120f20b34665859f80a645ca166c5cd0c3633242bc8025220a43843ef87370e161cc438e81a5001e00441bb83851a2633742d881f921ae333c1668cd307ee167c3ea862b0ad6160c67282fb059e2bea2cfc59f0b42339c66a90ed08da3364661816120090b366678cc9034a003c0088377070a011c2c28cc505f215ac166862b114a2b8c3ea859f0c0e339c3368afe9a27165c2e484410876110c6698cd519b2011c92790d9219633146638497060a01440a2919e9a0f02340184c9584ce0a5220cd2bf1ace15e46718025036e1cd439b87110e161e3c20c803d008e32e469585150a1614142888151200a01ec683805511af11b46fc441999c600940bd8de108aa2ba452b84150832235c65c8039011e34ac07a89c491af145428585050a2210d40528df90172219e2368d068fd700c41bb838904b205f40bd817f21ca01143f58de119c634ac22a823b0306295a3f5c03106ee0e2412c861b008a00ec0bf817d21ca00940e1886704761fac6538d1b11ae35bc4a5c2650b46014c14a873903a9235e0bf817d21ca07ac0f78db31bb6055c2cb88b124924232458c37f070a10ec2218dd11bae432c86c85bd21be12ac19747eb847605ec22a85770bd22ba452b8af50fd609943c78415083203ec6898c9503de110469248678c36173401d817f02fa43946698c910aee219c66581ef19ba165c94b486784ca168c02987f38fe60752018c377071209640be837f02fe43ec45881a9036243944a5802310ce00c411d92e719c6332c13f861b04ca238a018c401071205ec1bf8ce11c52377c6fa803104fe35f413288d7014221b2018c5a1006207b40f78cb71c3210d402a807d0c3a46d48e7486786ee0e2412c88b102fe05f40d480230aaa07340bd837f10ce41b40cb88ae916343ec1bb838904b205f41bf817f264a4afc991932b04fe06ac01188b1265a338c997c61b11894cb622a932e91634afc67088b11ac94cae95f817d02fe2284995932d1c5235941328d7d035622c4011532da64611540be817f265e008c2ab88c308424cb2997c3ff118a4cb630d8de0a65722840be817f19c2338c30d8265199606ac4628022a57f4cac95f8ce0a65708dc11d8d64a6534ca413382631afd4ca628a850b0a0a144467782651a0d4c961bb838904b236849928ccca1f70ddc1c4825921f63684666894b264b355c11e817d02fe4c8c22a8d9107fe4bc69928022929733346d0817d02fe06a487280231b22100422a8d95129610cc21a8d9d040e328287dc377071209640be837f02fe43ec978847104fa4ca40d490e5004610049958ccb1986334c66a805722f210cc21a8cdd040e3242995c23b265a2282994c37f06ee0e2412c90fb08e209f4978817d02fe4cac11d93291142008c1ff932da64611546b7826319e54cae6658cc31992098c11c88a0a6530ddc1c4825925e24c9c11d85572646115421088c30c3e376a993c55f0aae172a991c17d02fe22cc45a8022a5e30ddc1c4825921f605f40bf92f100464c8c6ef93258aae1082991cd7d03523594670903f0e6241e4990d32108d637d2990c5a900be4c82978c3770712096487d8d7d19c20ffc2008ddf1bea00c42d4805f25e2359411b857f220a1cc483c9321a30e11c468152f19afa10046fa85a907fe377c0188555039a4bc470c8207196e4c0e21a913ca5e335f42008df500be16a41ff8ddf08664bc49818799084d4c0e3a091bb25f7034c68152f187fe377c2008df5086617046be805f006232dc10c82ef05e201f46948e2b0e0e431424450fb82fa05fc0d5802307fe100487d8ce11bbe37d401892f11aca07b40f78cb71c324be622092f38b3644f2978c237116322c470c83ff1bbe15fc01884011bea07ec65b843525e522c62008df507fe377c21988b0a1f70ffc20092e7047215e445a92f119a6335401b92f919ba187c2cd843321f61f4a97cc505047222d42db837725f14bc611c83ff0b6e0ddc282845525e2376c97cc8c50bc2232c91e86c2a5e7015476152f18472187c46252e788020ffc973823b116a11546ad8dd103da07bc6538ddb087622c2973c17d02f6334c66a8cc90aee07ac0f681ef199e324466e802d0882015430f859b0b921f84385807f0282055c0878cc4914305f40bf88a1113e008a95fc23919914a760bf817d21ca334c2cb81ab252e008c2008cd5086607b48ca8c90a52f05fc0be90e519a6009401d80451922331422085c90fc21c2c94b815703d6333a94bc07f200a0154661927788da33527a5c1d906aa086278cd0b5007e2eb262bc1e10429311617b8c50961f08a4141472b8c92192c2b542df876e1afa142c479098a123a123c2df048e0a140ce819f14110a1660a819b1439091e16f872b24ee0a140cf8247161d2f9629792f0848f0efc1234baf8f020f8a5d6c52f1759091e31c8b1f072a31541488baf013602b462285e51e322ea41d78107031614bc62b92f3103a20843a58787048e0f8c0d8833705f20adc19f8be49e332c7c62a8c450bca0a4431c82c318a23c6462b852f175a03ac1b4c34506d13c662f28291072a4bcc40e88210e961e1c60783e316e60cdc19c8be501220a8c0ec8210975f42d455d85f8961f0a140cf8b1f077e49dc5d78b0f18aa42d462b8ab7872a0a441df8ab6982f150c36d4baf963e3154148809b188a179460b8c570a5e)) (q (ReplayFast.packedGroup 6 0x3644012803b0b2a16bc6ca9303011a328201dd0ef006100e60188581009200f402380390076172a02cc5a3230900ee68a8ca10b2a16c42d785ad1ad636546d580530e3e34cc01d8497042205b4866830523121d043cc842a807705f41bf8385027204fc0b6832c8073011c68a803d194200946cc81590ca216c42d785ad1ad636546d5849920a900c601880591b42333401c8d9100f201240238d15007a00940dd8d9d1aae06dc39b870b194200ec0768d9500aa10ec03e40eda1be03b201dcd9d194200ec21d8d950b7a085201dcd57194205f401d8141028a315c09b8d32837701246ab8da1199a06dc39b870b0e6241e40238d15007a328401281bb0ca236542d885ad00aa35ac6d591890e3e020c1828d331b1605b486641bba33a03b64a58d3280f3011c68a803d194201246ab80251b32056403c84391b2a11b4678804f036e0296399807a80f300f465080471a2a36640ac80491aae00ee7d681b6807301646668da1006215dc22a8039047a355c01d80451942345403c8d99087e056416887910e1a000203cc03b1942009403c84150f161e4483c870d008a345401d8ca102fa00040a0814502ae34cc6c590cd027207ac18284ad1ad646246ca407987120dfc1c28441086a36746ca846b21da4674236820503de436c6d28dab066a33c46c58d6b04de0c345ae403980b233346d0845500620ddc1c482590072011403c81c315e901e620c8d14807314142038059199a368422a8031004a0ddc1c482590072328402580a500f20bcc59286c30e12369a052cca11aae11542bb838906fe0e140db8737043608443c785b1082a10d421f8d951b32437c87690db065e435a03cc4550aee01e40a0816f02ca3664699843f00a217a203cc17b022100e60bd8a570072060c68a405980620ddc1c48259052a33843f48ddf00f232dc01d92bf014a4bec6fa803b1aca15fc0d280391a520fdc012817b012601640c180a301161c3c38989a1000e1cdc07681ba814b11ac14a803100f232dc01d8d6506ee0e2412c87e91bbe338481f87350e22009495f8e29048e0dfc23690db1a06099c052840915d501e614a83770712096401887e91bbe338401280791aca01142098e19090e4be43f74487852a0ddc1c4825900621fa46ef802519c201e46b28045082638642208d291a06013c91d878d0e0a1c2c70590790fc246ec6be91b91c52121c235913d1be9121e2cc859b1c5a37d425590d8882734a46ef8413086a10fc6fa8e0b0b5e11ac23690df1c52340c6a3809304ce013c401894a8827377c03c8d651a52235c3838705218a41e48848aff082637d48988a5e8827104c87680fd03de08146be80831b81104e6948ddf02f6382c2098487163a02845584aff80a6297e0f78d7c91af235c4a5807d1c16351c02a919d1be901e681f87370e1601e46fa8055086a01f203cca5f207e1cdc38587310e2a01e491d846d1a0501e603c846b08da38a4681809304ce02f252fd03f114b1cdc3858001200a10d445247e9804a012401e8047257e359465b8d290fd2235c705894b1a8e297c70c87d30e6241e457f800100f610ec0298df5249e35f257fc17d0282055c86681391b820c14256831d1bea46246be4a5f804a252c6a3919d1bea01548d5494b80a2051403d48d782b200048028439114b340c3f7c46d1be91fa638390e1220a15b420d47e38ca618bc71640a58126029214ac031052a02343acc47101bd1d5622a844108291c2631f8b2c8c0f16ac32845e98fde01ea20cc17b14ae03ec59242998b0643fa14ac2990062106412f80250c0e186c2f48c91007a00ec66992bf199215dc14a91050c5743843aa45e98c3608ec14a87550fd243842f481b70c56012401e8c9a8c57329c01d8d5a8c0f023465c441987120dfc14c827f0506097c01880250c0e4afc20c8579220a1cd43ab82950c3e186c70d8ce30b6211b46fc80551d8610d43288de08c0f0e241bf829904fe0a0c018837704b201140bf817d21ca097c01286070c56186c38487e304760a543aa87590fd21c2c2f4807b1a3605040a281571a7636cc3f5c31d21991f8e669843524ed1c2630d817f02fa439403e87050e1244243ab82950476334c2bb929d03de3372315cce31bc208ec22a81c303b207ac57a8b05067a371a303c17f02fa439402a927711ae186c11d82950eaa1fa42f4846d1ba1106601285150a16141428892bf1992359c30d82950eaa1d643f4870b0bd2356c0238d11059a181c03d42cd82fa05040ab81451ab234bc18e8136853300c41bb838904b21fac95f84190c36341c14c8c9b059a252c6aa42cd8fd6341c14c8c9b06ee0e2412c80310832186c95f8025059a435c31581f91ab21f8c384875724551f8e01285150a16141428887e300fa000402a805102c2357c697919d1ac11f8e01285150a16141428887e3200a01ec676860780aa181a3f1c15702c205346888d611a5e011c8ce8d5b086a3572315c0251936086c6b1831d1a5e0144315807d00f611040a28d5b008e3442315c5970ade186c28a850b0a0a1444384870b0eae1f8464a85c919da10ec303c46d1abd0b362ca85bd0b6235746b180550ade10ec3f14299859a0ddc1c4825900621fac20c92bf0c3606dc39a8757053205ec0cb8a5e859b341c1bb838904b200c43f58419257e141428585150a2220940128cc91922) (ReplayFast.packedGroup 6 0x351c21d8e19226a462c83e8ce11a5238ac013814503de49546b2402f848e00c4004801906fe0e1401a8cb7088210d4016843f1c3237d470585af1b8e01c40e88d650afe00bc105923d1b820cac71586850b9638b42a98278805f00c400c80091b8e35f46b280711a8e01b4681804d07120ddc6d0825504c6152c6708093005e001c398454b806200247d641d1806201c46a380190012371c6be806d1a0601341008da10a96098c0a6830b200a449c0e84035806201840318d030322351a018c78b006200d470c817d02fe037406a8cb71a063444123804f087611046fa8ddf21ca35942ba88a5008e34a40a8807b0e0e43840dc82d31c5636be2c7841a914b10040be817f25e11e2e01a8e19071205f41bb817b02fe036406d8cb7048e11046ef90e5008636ba14cc441048d048683d9104806b00d46f68cb6806b048489a8ddf005a445c69490fb1aca15fc14c8d7d03f237040ab88a500690a6609080db222e34a487d8d651b4244d46ef80530532447c3c5907922e64c84714511fa26a377c2bf802d05a2382c88f8df5086a463a88fd19d1296351a14cc0530afe00b4383870521c241e40dc917305a638a414c8e2aa1f744d46ef802d02fa05fc0d4804103de08140118d7d1b821004029815721f5445e06d91351bbe00b41c4817d06ee05ec0bf803f1f5a09540d481ef037a008c6be810d0802014c0a090fb9bea10d48c14fad82f605fc05a412199c200c47d68df508da11ac6818e29012637b465b804f03ea04846be4fad848e00c40fa8d7d00be37b465b8d11086a377c8c5820b0b0a05fc0be90e50fc735946948377070a370417c815700f61c1c38290e120f2490404187e31c5537b61068dd781b200e26e3c17d02fe06ac03980229b5f095405a4dab8afe00dc89291048a9708146e0412184de168c8b04007834e41e40ea81d10a9604840034d998ade17226acc52d07461ad2669c14915fd325e6ce843b1b2932566b0806719e610cc67c4c918882110c6eb4957832a211246ac74b0f0921b630d8265235245ca20cc0390832031464944198072106465580710e71106601c873900de106464e47398322325a20cc039194216a46488093009a477a046c19910d900e620c808d007101e621e8246807305f40bf80390aaa155c0114039806210641c4817d06ee05fc6cc80230ac600e41038078807305fc0be8d990046158c01885f319a605fc0be8d990046100401884191ac200e428a838906ee142c117825303da080c46a87391ba235bc2cd805f1ab235846b78471244633ca46ac4011af237c42d4805f11aa11c49118cfe91ab100428a850b1ab11ce6200838906fe255c13f80d3265223542198d7319f237e48dd861d0e7232524abc40107120dfc238827d12ae10cc6b98cf90b3a48b24abc37706fe255c46a828f07d62492669c17f02fa36640118563080200c420c8d6107120ddc6698cd50be6094c10381bb19b93666018838906ee06a42b280789ac3162c88b4d5981a611d26a4c5150a1614142888cd5046e357a699ccff04c635e2697cd5504c633b2691c859032a222a68bc17b1a2721940ca88369a2305f40bf8a5721ca315a683c35b042133f669181611a2d332603e912722e52bfe02991af22e5106620c846d01bd106620c8aff199237c2675c17d02f60114177816f0219332620c8aff196633246ed8cd9886a091a664c7e900612bfe1bb838915fe094c0188581037e04fe09f85ca98af009c0168cd2988b2c540cc8a5296fb1454285847495ff00c42c085f30ab2172a558c05723bd297e52f8439086a375a52fcdd1087e37b252bc02b004e3322458c4351161235e0228c44916311ac6f847ef87120dfc30b847104f918ae2d590ee883300c41c4817d06ee05fc123862b082643941298418882711ac3c884410876104a3c8ccab0866329a315c247007200c43c887ef088210ec31587e919a518ae401862b0fd23782315c46d0fd218746ad8cf3046e47f43158c9490071fa46e847ef8f22091c01c8031192232e464d861d046e47f439a8757192a324c2368cab0866329c3f4c58b08351e461238039071205f41bf817f21ca1e446488cb9194e18742198cab08da324c141826702fe05f40d48401004605ec53a81bf15de02845be479182fe05f4872803907120dfc220843b19a637846e8859708da0a0c6798093009e477c6b781eb11611e36383807a81c334146958d49100203840a28d7f024e0c1486b471f809e014467e90df19d51c4e09c8d3a8e1f37446ad870980aa447a2f4c151000115de02f908e890f024c38b44198ba2162c2f9441388d6374214ac05300f901662e8912a807b468c6c84039807a00e46ce80310d0e36ac3468412807b00e46ce8059052a3664123803d1942110420d8d90807b00f46c884331b2a434c678808f02720644699413982fa12b409c44139b4e46346d7429580b200946cc8039199a00c42b6858b0b1a3644046804b1b3a32842208ca11aae05ec10d821502de4c540888d33058606e439b870b22cd01666cc80391b3a00c48d18d9102fe05f402c8023080236540ddc433048d016601891a31b2204fc01c8d9d199a06ac6b582470866365486f846b08da34cc6d28cf100b6016201dc05502c201fa01cc039027e00ea0acc197126d04fe0be817f233503b62ac85f680f3094c2f940398072)))) (q (q (q (ReplayFast.packedGroup 6 0xfc692802d005e01f46d58707045e431487084890372387c1618162863b15842f942cd805e05ec0bf8df1059a0e146b142cd80aa055c6ed826d007e34942bf8055005a00bc03e8fe90e0e1c146de90c521c24424244921d0372387c70382c30b12194c3178e230fb6350c0b687ea84db055c6ed817b02fe36ac11780b482af472c01740e1800e01dc017815708020384012802d005600a46e391cb04d903860ab846b000e055c0708401059a371c021803f008236446f0861d0b2d0b3600380e1005e472c6b780d100a601f46c89329063903860ab8007005e05ec0bf840701c20b34004804d00da11ac05a822f04a201f46d58d571a5e0c72166c15708d603842b9840702ae10040038077059a35ac029851100820852288c17d02f605fc01180b5035208bc6d58d56859b034499482cd009e01f418ec7050e1641e43f091d50f150b36677851100a6423a070c00702ae10046e38041007e15cc38780e11a2a46e42358d2a81c3055c2008dc7000e00fc02085730e1e17a43838705218a438483c871d082e1e2423580730802371c0208573059a00fc03b838902f60dfc38a82832196086c1aa831d01c2355c0dc80fb135503862de871f00e646e4070849721b11c5621180b70a2246e486945118a2a142c282851110cd1c3e00487df0fc24314870870b082e01f4000805102820b3468787eb027233f2166c70f0599165e6ad8d1b0aea37842cb85c90fbe1f84870870b21fa00044a58db302821fac69d470f81ee06e2243c0b504a20852136cd5b1a36163412881cd05de08620abc00702ae09b4012802d005600bc0bd817f016a09448d18d5a84db09b4979802f02f605fc06880b519f208bc128804f1aba01f439987d284db00bc2e880af008200fc021826d0e0e01f4000805500a601440a08dd11a3e35746b98d3f0ae63fa43f58db684db00bc870826d1a36356c2ba81b90be60b4c2c48de484db431401792f31a3e12246fe85890be5055e003817d02f609b40d584870e1e4bcc6fc85970c3a1c548dc87e10e1601f4000804d00a2050469f8137063a36dc0ab917f1a3d1c56017817d02fe37441ff804300461e4c02690588e1f06ac017817d02f605fc0128003005a00ac39e861d0f261c5c38a806b00460ffc2a5870e8f2714540bd850b0a0a14440bf854b1abd1cf60bd817f0a96359a38ac17b02fe152c6764487800e00bc0bd817f1002009438a426d800e00bc0bd817f090e16741368d950e1244f438ac02b1aae152e12880b484db121c2ce80070a9637e41368709804a44f2136c54b191e014c04d802f02f605fc05a80d104a234146b3802b04da01f22a5c59d00a6099430e873d22e5121e003802f02f605fc6b58d731afe18743848d55070b094402080b4800f00bc01c8009009a001c1c2806b0a96200c2438d6b1996009c03e870b0fc2468c3c5448780720e14035854b005e001c401871500d201342ce879318ae009c0148ccd19aa331c2438ce3198a15dc8948571199e464c67247938b3a00e4026807d0e0a41e48ea879304ca44f46ca47938b3a44f46fc4715807201346ce8cdd1af2386c0138cc88a9711c41c2448799ba331c6658ce708761f921c2c0070072013400c802f0fce16342438df11b2a33e466a80930a9648ec38290790e2a46ec6b980bd04be099c6fc85d10b6e44ac2e8855b0bde174400b801906ee14141c28ae3022d0e16285837f070a144431b86b90db5152e22090e31ba1121e01c804d090e10ec2cd88a500de41242cd843b19861e4c2a548a5887600e402688a5004e33346619179199522962cd924a882b15cc20a448780720134004802f1b3a337467f8027114a01f43829079090e350c0378d7914af16a43fe4487805e367467f8cdd0072002445284871c361744026802700fa1c1488487e70b1a001c00b801900ee0ddc28281190fb601d471185b714ae097c571811723992b8e2e886d10c2d295e0178009114a0134013807d0e0a1c548e847e7800e00e4026802f14ae200c03e870721c21f9c6f88d951a921f4c6ae47e794ae00bc003880325e600e403b821503c601bc0268a57005e001c401807d0e0a442438390e1002e36746b18cdd19fe350c81f8ec3090e1f6c6ed857d1c36388c3f38e1e900700e400488a51be2110440148a5887610d48d18dda9003325c6ca8d9d1b4a165c89e4007807201dc039800704291f8e6ce84411b21001e01c806d00e601c40268077043211ac87180071b4a36446b58cf11b3a33342209236800f001c3f18d0519fe33bc8f18cf28fc7152c382870b20f21f843c588012486386a3c5cd791afe46e46b74007a1c6315c3c58007088232446b78d3b19d6200468d87410e16252a003c78b18ae33746a18d791a66376c049843f000d1e2e67f844119e5001e0038e070e0a33ac4a58d248a97000491d8149198d07460e88279832e067c44541d190fa066449d4035833a066c49d40318b0217ca017c031001200bc6ef8247006a340c03680611bea32dc21d91d91c3100d601a8d7d048e00bc6ef8031009a00241c4837706fe0e1405b81911a8e018c0388cb71bea10ec70c91350b0a462c83e8ce11a5238ac01381d11aca096c18087e305a6082c6d0827d04c64afc57141d1a31644d41c48377070a0804102825905fa456201ac247005e377c018804d00e601940378df5196e) (ReplayFast.packedGroup 6 0xf0c837876704d61dc213ac60504e9351e2e386289a8716e433b4307860e1dc269fc66508f2130c09284a49a7716ec33b4d33856e1b32679c5ab19e534be1798bac9a1f182c6874d2b8a5e2eb417986c29a53026c9374cef836233ba692c12d25c1347e3308696999b0f0c6664d1b8842438c02182529a2b16dc30b4d118a861b7436d860b1161343e308872a9a0b0eb432585ed0d79340e37183f299ff197c5ff4cfd90421ada67cc81520de1c22280c4fd0a0211d2679c5ad0dbd33961838ce499e30e0c1294cef81d60be2676c5ad0ced33ae416871299cf0f2c95742e785ce0e3a672c3c3061a09a4908455b8b66156c33b4489868228420e4c1c90911338e2d5861699c30a9c8364cdd8436084c032915099ab046c18b46b3872e1aca667c6730dbd3336330930884d709ac364423f994208fa400c3ad10020be2665c37d0dbd1766227860b0bb1332646a8c0e998f06c417d4cc582120be2661c40908b532e628c9084996f1aac113838e9967178c10f824086d7150c36e426b86d609ac18a40c981960322657c4bf02ed32ae0e3810905fd329e31f84d7240932860d882f8993b0cfc54b4c9b8c9a0bf264bc1030216008a64ac349067e2802649c5910c9932462e88254991f08741c74ae387060dd41c48ae298af049451d4c5387060dd417d4637940204745ff42bb857618da608c8bd118215aa4c3c987131615aa5bec5e316512dc6294852d158122c633888b095c7427c8fb838e94eb0abc1c18315039e0a1a52fc3bd07762d824ebc52912bd26ae2a9854f0cf526a60e3825685c30b841c7494b8c2615aa458c66d0ad522963a58c0e90cf17849044803838a086a400c38304b51ff61d7818a8fd706f410d47e787964a223f2c3a324e91f8e1e392b485df16a417747db8b3a366201dc43900751f4e28d92f68f870e64975457d87964b322a5c5330a9505162be81448d9b0f5c3664633811218ca3c9c3ad25491a8e01b90b68d43015c8c345cf8d46173a316c6a10c591e4635187c28e2f0a6c38b47138a7a1c4a384c3c70e111e2e02f8f7e8f131604814473d87562dc2242c43f09091ce61d9916c88330e5c844431b8b1a0c6a174c2e908311cce2008dc685bf14bc16f471f80e6436238ec04922b11c5e1ec861303ba42aa38ad0e32396094a389c3cd0d951c3e0ec91548e1314e4922463181622aea315c6ed0cad17a61d6817b0162422c281818e8b2f0df41b882a904a915ee147910e8a971304848451587aa39aa288c3c10c0a0a3c857450b87060dcc9484489875a499c17d4487872e498a035c06b22a10d9e2688c108637010412881cc86330c6c1b3831888330394318441380a647521c2c0370afe105a177d1c122ee4892169c4dd09b61334629417f82fa05fc1c242d1895619e2166c58922e1051616981b8824f065c6104077886e091a01ec431048d001e0038127083200bc01e8caf048e472c6538431087a01dc655413f86ba0842093c0871bad00f6093803d00ce375a09cc32f2195049e003802f007a049c03bc0771965049e003841901a2324c650803d071205ec1bf846b19720a0c30e826714ea065c90c8c9d0b7a437c39c403d800e00bc01e81270832472c3c88246824f00f40178d6101b200e409c8063024e064469f413980c23254123412780c6091c21981911a7500f601e80071966036401c806100c633fc0c88d4281c3017c834403d805e1604967802f0c56001c01e80e1001201340438007005e05ec0bf8419197232748e59173194e1cec87080b5045e094464d80ef806e15fc88240e1805e04e40178581027d00f628a850b1942049c28a850b00c211d2003c02f000e275c01780070c5600bc0a2824701c200f48d18a5e807b00bc0a2824701c20bbc01e800702fa05ec8d182cd01de10d46b9805322e62bfc39d814121c205440ad8d1f1b6e202c08682051bfa0b0c6ae857b037103be5be80ef00d20b42177cdf9086a468c6f042d19ade37846698d3a859b00ac016817b02fe468c62b854b1ab509b600c9132807b00bc0a280e11b2a091c21a803c82af06644d4414581c200bc00381398012145428590ef0b56049e23a80ef81a200e2070c0070b5e43bc01740778b5e43ba003c077005e0e240bd837f000e03848e587e3027210ec2208c911ba2055c0048025007e01042098d1b1ab6378423682830aea1874679804f04ce29d40a2807b15fe1c1c3828d6f21c21c742de90d9219606e486f8497060a03bc0938d3a828b05040a2871282af1004017817b02fe371c05a8d6f01a208bc128859d19e6356c3fe802b20f61f4a09cc0e1000e00bc8e587e300ee05ec0bf8ddb086a37c420081391b8e121a09cc43f1c0e10d46f8802d07120dfc004803f1162349470d846d19fe0a0c027813900f62bfc3828d790e3a16f486c90cb21be125c182919f1a8504e60a081450272350a070c0e1059a35e41688df102ae16a4384415781c20b346bc8053000e055c6ed802d00ee00bc136807d1ac61c1c2c68251039a431410c82ef05e234942448e1e870b06a4020802285a3001c16680e11af2367402981571bb600b403e870520f245cc2358e1a859b038400381571bb60b342008dc7007e01046928d630afe3fa41c28dbd00a2350c3f5814102da00047038707218a0b421c2c0e1000e055c6ed82cd0802371c0208d630afe)) (q (ReplayFast.packedGroup 6 0x176c00352038902480a935c4d9155d499e2c1858705f50a5e2d18296a497492c20e44d386ae1b9a264c4d3141a132461444d389a6130450752558cca3d1a927c3b10e561b0a925c3af0216010c0c4524983ce12ca91bc1a9246d4916210800f0ad537066e080b4a4070ae490140ed8a9e03b2921c66f236548ee0cc8878a473147c290851b159d48de0d58210a457067c0cc8aa082af067c0ce81569a53042402542eb89b6131c69442e185d60b828f4c6a7056e47a2914c4c709a230a2911c395072e231a7d2c26704c63e927eec26f1fb948762a7864c9a0f06f46834845833a211290dc4d9048d48661ad81729abb136c6ae436789b20d9a908c51f0a3a146c6324d5d89a22832286c50d08e918be17e862f193534a62688a309937357464d44a18a6612823acc2a901221d6216ac39b0e421d7437781871a520b52904c01500120452903c53b024a064a83bc3c120ee4aba902c5670aaa194a135c26b25e947de1de853d0d3e0a441c9821f0afa209c417874722c21e1c6de82c507c5453e1e9914e8017002c089514f874e453a8f6c2ab2191474629e91d0a3c70d4c1f94e19832a272a135ce190e89051e0a383d3055a4324135833707e509ae90b826b23ab27bc88bc195150909ae1569217028e150c1e986db07ea17ec32b8dfd217609ac56e8195148909ae32c911723da0e9c1358b6114e649b44ef426b8d3a0f2413589b3152e297466a82b122c21da2135c19523ee09ac4e5511795b63a9e0ca8a4284d70a3410f839b07860ac434e87751d4e1dac0c88316828f481c19b835106ba051c5e48bcd13de2e548b3811b0cc21c4c413882920e21dac18b8363032a2a145da8867222e2f2a0a3c2ad240e0cdc1a8835d028e0ea41f89257077209ac88bc2df17ca4a640b1426b84d6291c6048c8d0562478a135c53d222e47545218a4513be28a41ce826b102a219a8e8c39d22b315f48538866a22f30145b09159214e15f20a3c1471feb291c6b7c19515bd051e0a383ab07e2495c1dc853d23ee0ac46b789b31486277c1cd86610c0a333450c88290ed60c541308ff49adf06546b791d0828f47dc0a389b321fa445a0a3d167032a35bc56e8713073a19040a351f7952e06545004dc78c82371a8f1d0d318fd477e3b58314a3b30f1c8eac66123a31c4c8a48cd4a38f076496d51c1a14e1ad2192c2b122c109de19282768c6f17e462b8ff2895312a431b50b18b0242c2892c5c7048d448e2c8864e98af315c8928bca98af190489144a98236315a00dc01b057a12a27bfc0b3020a0622711cf7f1c4540fe1e9903ea36b0d7439e4be18a822f820e1c35b0386023c10846358c6a0b02065c0cb050146be1cd8527243546ae13592a0a353162432a519f8312191c075929ea33743f49774e078252381a8c9c397067249ec843d087221d463e32087e28d9f087c3675091824a37e26fac0f3212108ce1cc8233059e0b146fa518d813642d26b5c6391ad53e4e1378f92a30f0e4c16c51858bc610628c1d27b166545fe1cb86b484d70e741355155a4d645528bcc48101d20e1c28b51138b72444a8bbc7b7094545c623c8409091545b63b5866119a9459e1e283cd1811458610f83990ddd45666038bef0a521f1266ac2b1067633528aac39d0d6d44f62a7858d1aa936865d68f1902250b2e3a386ef059609025becb7d18e62cfc2f28c8896fb36842f08b7c9b43368459e5133876a0e3a898c119097e05d2301ce1f1595170e30185c30c4d44ae33284c30d2d44a62f585ed1161449e1e19228a24b191463e51238c7e2ef288fc5430ad622c430886dea22f426c52250fda14e4b1270dd0fd1c362e8287ec345067a2f6a87dc2bf0659439615882d6a1b30a6c0ec83d5215533fe3308cfea1a7191c29280f7253d42de371925284d70ac4135509181ee2b2a847c39d10cd42260df808f043541a60d481ab04251c8e07d8722a0b30af419750498b3a075a81fc3a707e109ae34f866104d53fd67f7855b1fe940a633283189fd319cc8d94f7f868a0d1c5084ec3904e4aba667c62f0ced190e1eb8cce8c7b18f4321854c9cd703ec716c64505b138ae2d7856a9c5311e42464e2397420d244f74e1f8986312270dc33f17293866837857c9c1714541c1870e9c0f0af43874dfd86a20fca367c3c30c0a14e43674df9878e19a48a587089beb1dec41086b09be30af41c74ded902a426a6f2d09b214e4aba6f0c58704ad2dd607d8b749bbf14b407d92c6828f0ac441388290eba1dac37d82d9062e051c34b4ddb8a5a374693492c48e471c8c16c4dc78a5a4a7a6e0c041007e0be26dec3950481252e306894a9b6f15d40dc4db3872a090a6d2c5d308e933160e18cc4891312246d24c4d9b66137426b8c4c9b6728cc26a8a1c891332542444dab88b6471c9774da5992a2f6a6d0c5e718e108d611a86b09b3b15842ac867a901f16242f8476f8ede203a6b9c1ad035609fa064c0c91ae536668ae86b09b2b150436f4d918b1a17c26bfc6ab224535f62e38ab49af334ec1404d7385022c3c0f280229adf2a5c3308ade9a5f34bc16f4c7789ae31da6b5c5db0d79205e31788170c99359e33292389acb120428b4d5b8c7e356a6b1c95f12c6008a663c639198d357e40a92629abb0be42c882fc9ab70e84121915d0d6d355e1d092629aab084c10d806521ad35262c690b084d7) (ReplayFast.packedGroup 6 0x9341258dc519a20c0c2b7d0e31b69107e30c8dc88607009c2b787548003139410080010606107c6bd8d4500a644e40a687410e161a246ee802d00f51a2610086a90d4a164c2dfc6850c9a388220fc6890001001635586a500090c0e10081530d1232d2002c24d1b2100062728201070e0e0419581530d521a9c00080051a8632fa002c4010d56144c354838d0a12140c35381a9000a35ec6988d8700a205342dc9113265a19fc2c88d71095636142a88d7706061c1a002c053000a16e47128d4f083e05343a0870b0aa2438c6f4455188821542002c05308021aac35486a703524cb42b58591000a348433f84ab0d521424353850f0cee12da002c0050d521a9c6a28e251bba38840a6867f005a01fc25587071c120c0e8628484800b1aa435380051c4a377433f843f09563822002c6a90d4e110c2208de91bb212ac33f400189ca08041c383810656054c000932d000a4c8c181843b08823752181c153124232b2002ce550d521a9c0028677197d001618180050b7d0c0e35486a70cee353a002c30b029a00143ec841f1be5001635486a70e7e1d04181870b000a01fc24b802d0cfe37a22dfc6a90d4e4ce2000c1531caa1394100838707020cac35385950b7e35ec64f8d311aea361c21d80010e0a44248d084288003053421d80008b7f054c27282010b7e16cc7128cbf1a9e380421d841f029a48543a045bf82a639542728201070e0e0419585bf16c60c2c6a2854f0d521a94347864d1a992d8e2ca820102a6075c39f874106061c2c3cc933d092e2d8c6f98d41195a05340028c038882438c6ea4b6382a610a4490843b12b7438c991492182a632d421990e3195113961c383810656054c284850f0432080c27285950b5616bc25e8921121638f2490ce5507020e1c195892112b60e2c1c0827f0d4e365c6ba8dfb061a09944a7495b87160e0413f86a712b634c46c0830f093e253c60186051801256e3538083061a1d043cc805d1a96253c1328d34929f2d7c32f8b6292430e2c1c0827f070e0cac6c78d6d1a7236e46e48311093e3472489cdeb086a3302272c1a9070e0e0419581530432161c10186ab0d524cb42b585090a1e100425e838707020cac2728921122632fc70084351bd1244e3538913061a0c4469c4921993e35d421a8d709227248432f891292170de41c086a50d4e0fac37244e58a12143c20084bd070e0e0419586a71216253c4ad86691b9a361c1858d4e84071aa43538cec82a71aa41c086a7070e07b410182472676054c19584e51a8637dc1c3838106561424353850f096a19e26fbc33321c60e1c1c0832b1bee10cc6da86a90d4a1a9c3478677243a379a6fbc38707020cac35486a50d4e36e43478677243a37fa690c68f1c7134761328b5e99b7055c8908cd78336065455344e586f207fc1c0820307d64cec35286a70dd205ae6e786891c79054e10181ed07020e1c0a98813065a4ccc101815310264cec66d81530406204c992933a82a707fc0f68203048e4cec27290e300c60de41c083871c1a05ac257832d07d6435466b84331b72365c6ba8e0102a6348266bc37907020fac1c3832d1bd235c46da8d931a3a054e186815289cb0e041c384e5065a4cc41c38381065a0e2c1bc8e0d0b2638446dc8d971aea38041868d6105da0fac6fb825919ae0f8411d8b009c2310dc66dce111b7513962728e0d265a336c6cb84371b3538367068433086e3762706cdef087a375266dc54f0b664cdc1c5838104fe0de421984371aee36ec7078dd904ca35841768e0d07d6096466d83e104762b9299bd3371b714cf63538678a677080c0ff820706f20e041f586a50d4e1b9471353398cee361a99bc6911bdd2d961f08b64a66b18e42ed86aea66712b4998c16b0275054e1f0815313ed4cb635586a903520ffc2c9856aa65716443428e20a65316cc30b53258d221a1c6e64e118d123842706cd611c194c8e6f98ddd086a32d22b9c5730ae2379a83dc5a90d4241ec07753218472441275cceb9086610dc75d4eb99d7210f475e5315875206222dbc5ab0b6e085202ec05d093e10aa001c003156144be2d4912e8b4316843ea5309a21210aa981c721030d398e2358e6298c72cd42f38c62a5f70e9495283eca5f303741f952f787561af2979c35920d64bc61f983d30dc54bae40486b2a5cf134431f85290d3a11e429992ff0f921f2c3d6907109161abc22987be854f0a9c1d391eea5c30a441f152db86720f8a83bc34520ed4b561e692aea29b1a7c10f914d0af9114693d864708a1481e1e681929a7f14ec69f403b805600ea703c3c5240d2dc61aa8e06828b147c5b8403380660512966c389000e176c1bb82588ee70e843b952a98a724b5250cc3c714313f761d692a898970f0462548358332067441a41c98b0607227d2cf8d1db63bdc1328ee29f1b3e947ee8f8c908b067c42252c7a5de294a91dc19f247534a60e38d288027004c00480b4a4070404901450d8a7e12d2283c5070a194ad6038842e9d0316f42b542f78a5e2eb417b92b49cff39fc2198e80a51349dc74392891d394afe2a7842ea56b0ec436152a586f60dc417d529783524a5a950c52f0d8544de1d29136a53b325c0c5429784ca0a5a93bd277203210d48195297835a0952948d2771d0e4a262198e94a4ef10ec2209010a4eb147428d8c1c96f3147428d8b78a4db))) (q (q (ReplayFast.packedGroup 6 0x172c74b438d8aaa159c32643218aba15542e543038dfa1882178c2a5241d0b4615481bd04ad0a56298840284c33f7c24f8f2c849b06740cc89b48497153c2ac85f283a70c3413281d283fb01440fe42018402036475d420183fe3f0c0f68f990b36034c9168ee883fb00ac0a6807e83df0b0c32741e98742178c28f86b4834f15e4990416787e60fac1d586e282c3373c3488e2682a705ac713413980a621b2070c6a90d4e16ec18f8676804f389c3408e3a80030e2c1c0838702a600040f781e903d6091c01385bd0e3e4cb409c8161196a10fc0708e0882c31c7c2de838b07020e1c220843d01c232c209cc71f0b7a0e2c1c08387195237742218dd901c3436c86f84ab0271009e1238027000207bc0a98cad180637ca03ec6ab0d5210047404027804e054c00081ef196a07ac65286a90d4a01f4347864d197901f600081ef02a6009c65a81eb194a16441264027884600040f7815301c2256c00081ef01c20154211807d02ce1e6c3868161004e491c66f416780fa4cb42ca919480fb00040f780e100aa108c6ee802d00fa058600081ef083d01f602a8705221201f471285a5084d01f602a807d092e1092070c0e1000207ac0f48161121638ea0b0c6a90d4a324a070c00103d607a4070407d8d521a9c03e40e18d1e092a03ec5bb0ce9000600086a50d4e1b8c6c440498d521a9c0b340058d521a9c6a1400180921f7483c8153000207f403e8ca3000a0c0c65e86810d1a32fc65880e1060a0c843f88c9881c31aa435382d10ff632b490f8cba8093054c00081fd00fa1a9435380e119523304269804881c3054c00081fd00fa328c00280e1197a1a3465886a90d4e1a0465f8cc102c210cc65681678b7212ac33a41618d521a9435391b919761b941a887fa81c30c0c000407d800a038403e843b00a6445203ec0e120f21f743a0870b0e764314002800103fa01f4871830302c2364c6cd84851b5105862b9805302c200b422084170aa246e426b8e0f08d637ba0b0cde70d1a376203ed0e300020c0c07087410e16014c0028161005a110403e41618d4a1a9c6ea8de70d0237ac6f482d106a21b9a070c053000a00040fe8161088210ec1818167038a069c6c98dd522e603820d3c3ff00a606a40d391bb22e60984235820084c31aac289838d0a12140c7198dfb22261a0471a41a78d56144c1c685090a06365c6d491131b59059e0b380491b25059e8b980491baa03862358de280931c74024838b06f203820b0c0010d521a940b0800103fa001487182f102ce1f8438581a700a600040fe800521c60bc43ee91732376378c67b847323ce37520d3c02d0529059e2b9805322e646ec2ce81d7060a059c2e484b30d0215bc01683f708260a3c130805322e616740eb81a7052a1c1c38590c5082a12c48c8456f8d521a9c6f487fb1bc512ce71984711a1512c635286a70c8a18fc31d87c108961e444138ccd18860d5c5e843038d521a940b042f18d4a1a9c3718db0840311c467d41678c3e1f6a0b0c2f1224500160b08001040a054c65a8d7b03fa367c02980051be611ac2368e1d1a02168c8b9874115621c2c8e24005a2de46c40028e1c82c300041028153196a35ec02981fd1b3e438c6ee9323005a10fc704846b1c3a45cc3a0870b08da340480281410322351403884ad22a6054469340e1a48e468c12c400588e23402000c1670606001400086ab0d521a9c0d480e102c210042b585911c420804258867484031a14712416182ce0c0c070932d1af600140a98df3264610a4712932b040103862b7830302ce35ec02981530432001400086a70b2a153c10085b90b6637cc70e81610cf20c140eb87410e16038466f8027083f054c4ad807c81c338746f98153019e340407082ed2645058624b84af1c12058421c905501c2009c68080cf19bd08061818167000a389435486a50b7d059e002800102a60de42848381070e143c0d482010b0e107c2b885ad065a164c39f84b312160fb434486f10d520de4352838702ce326a39fc37907021a9c48583ed0e7e2fa45f187558cbe38f239fc6a7067e306c3308e3c8de344444fc833f14111a265c78bd3067a2e6a2c9c1a90b0e107c871890b122638122b8c5870b9515be181800502a606a465a82010b0e107c65685cb193e16a402f8ca307160e0435383870b5a16ac1968cbf04fe32ec041830d04ca1d044a78799244d13962578674885316a402f86a90d4e19d43ad8676883f1aac35484011c550c0e00286a90d4a1a3c64986a50d4e1b8c71d424d8d1e32f2125c90b1b9d00a635286a70dc5001635286a70dc6373a000c1530d520e043538387065613941008001194a35b46df8d3900a616740148dcd049609346da80050fc20c0c3858db90aa216e40a7867f095636ea002c6a90d4e473c00287fb083e3712181c59d00a61f743f0907922121c2c8c48429023e1542126c153194a08046df824b00a61aac289838d0a12140c0d483ff0b26444c6dc86f1265a16cc6e4804902a632941008dbf04961aa435283031b9609340de9122860716742b885c90c32468c6e2424d8e3a0de4352838711ae18ba125c441087636d46dc85b9265900a60a98001194a35b40298d3909ca08046df91650e821c2c1258029088215ba014c6811b96235c68c80292461092e2728201000236fc6b68d3922ca1cec8628153194a) (ReplayFast.packedGroup 6 0x3eb40f58254852b15742b18617054a154423784010ace101414a83ab09d2495c8ba91ef228605b425e84de852b222c1bc83a90529222e371925690b31b4c20186ec90930eac37083ec88270a7420947f187520faa3f0c39710cd1d6e0ce819f10911d562b1801d07e20e3c155822c8d23147429b819f0a8e13bc49887cb115e41c4318927b11dd17260cf892a882f067c4a243ff833222421c6c4e901250b56320900c84f30d2c1f74035806a26444b880110042007400c8d630ac615541ff838d0c7e17bc20b90270812255201ac279006a24ec4c586e105aa222c01080190022007494c87e11ac623042f285c9055a00d449d83cf05aa222c32ac3a9253517264cb855d0ace246433b85bf8cc203f213cc03512760b5444587f1132200d449d85630aaa159c2f784170fb623ec327864120bd00d62e4827911f60f6c34885550ace07442df80350c9a216408386ed1e3517de94c87548b9317244c885bf84f223ec1ed81d1182600d442c427984f2240c4c882c30d22158c2aa8021003200442b3801d12e21954323875b022622d42fb8d630b7e3c5a3adc903132225c4323852505860f6c3488345253e0ac43ad891892070d1413c90b501360edc29786910ac6155401080190022007494c88c11ac6262c2f982910bca317436148f58a4e238e322909291bf170434d48b5804200441d988b4918b19047dd48b58162213e08981888fe32f943f0c5630aaa4a642f9470d8dc2051a16ac7f1055a0fcc2b385550aba158c4c388b5109e26441d5870d11be1f8447d81810d22008400886e1132e185c30289630a560b5442c810d068e3c4216ac70d11be0f2c34f87e111f61a448f789190c460ac419e82d5104d22d642789910e1a237c3f081810d22158c2ae8555004200442b388c1130e0a341f986e1132e185c30281151e1921f68538622909f0ab40c080a30fc223ec1cd86910a5a1f1440f86ff030e2054837884f11820e9c8f783eb12320f4c9628996909f02844b1470d8fc223ec1cd86910ac615742aa80110ace1c344cb884f0dc2193c4c889870c82426c296881f0dfe061c152887d214623040e685f10bc63f9c11b8f7c90fb213c38689970dc226440c080a30fc223ec348833706a6371c1588918909f0a941f987f186ba0604051470d8d8a1fc43f0891905421b141e881810aba159c33b86610e1a0d74051470d87d60eac38647f185420f441a881668fc30e941ab91750fb6237c3ee82ad06ae06042b1855d0aaa00642b3920f21ae1f844c880a30122341c10888c10362261c3f2c21f051a1f923f0d20f12320e941ab83eb06fa0dec46f89970ac615742aa85671fba261c30b867711821814330828d1fd91f7615691808d23255434880928fb70ab43c8c35707e51a4634884e88eab17cc5f2418f876e063a378c34b23f51a4637880eb0d22074449d84bf0aaa10042b38405175a26444b185290f22246419f87db11f6193c32092eb0cb21994330897f132e15043aa816d09791f6e4c889630ac615542b386310b7e17dc4b8864d0c7e0d6c8014791975a159c3ad834f056e0ebc64d475b927626442aa856711f6193c1a2864106aa1d56376900c8e7f219c2f0881d0f4e116a38ece7f087611047fb47118cbe4294389470d932215542b388fb0c9e190419e900a8de3485c4b1870d13221bc444585670aaa15742b189870dc2265c4b880fb11f6270c46f86170c0a159c2aa855d0ac6261c1ff89550b9610242e3901e8e1b1bc444585670aaa15742b1898701d60e8c4b880fb11f60d644e188df074a25c435685550ace193464d926305fe0dec40e81b107d61d2c14482ab19662302378c0eb175a105c4b18991262a026c4b889550812116c3d380b1103a4bbc460469181262552346c397256d1a261ce909724f5100e352817b0a5e100a285c50b0f25172631f89708b7718fc2dd45bf9322179c46045bb8c8223d22cac6750ea9164e3e585468b2300bc2014573a14e121a2b7c56f12ce179c462456f8bc2178c45a45518126091a130c2611f9d144e86b821489a73f447ac823d1d6911561ac913688270f4488d4321854e435a049c0930403136426a897081270c8404940ef847203ba0f9c23920f5024e0f9809308260ffc04880d901ba134c1009019208a3b0422a884f033a258a100c093082610041ff84331d72406c100823b0c3e095c46241ff9256102449841f38826158c2aa85ef0be64a6404880a3906a348a049c4130802008400883ff202207fc7d181f303da07ec7e78f75206600dc28987350e22024406980d91de63af40498237014606040c1810f1e25144e200855083ff104c069840103fe3dd42098ef30a263ffc104820f1f9e40cc8dd873b21c215468fe80d91d79144e20084130a2603747e7451388023bcc28981ff1eea104c13188e3066e100406c8ebd07c208dc49f90a31189144e20085c7064240ca0ffc4010826081c0ff90331f9e167406980d91de648b475e44d381ba3f6c2198fc2896708e499744b191de041c43e405d8b4a0172209c3ff0802104c1908427a4ee10e4221843f2025109621884371d11107e4bb86451205105e2b1855d0aaa159c4c389630bc22642209c5550aba104c1ff84012522172c74e44138aaa157420084170862104a20bc3ff080215742aa8e851d0e10dc2e58e88882b10f474b4413887a)) (q (ReplayFast.packedGroup 6 0x4401d81ab00c2373c0008d690d560e2c3548379070e018c71385b10ad6160c2c2858124ce07d471d89131c6236c412a82cf04722bca031cdcf000235a40308cc1005610ec2ba80631aa607f438390e1042606e2031c03b065205aa01dc3051b9e00046b48061198200ac1c086a7070e3624196832b102638148c4873b0e8243843859241007638ec70b8213095e06e48d285751c4d01366e780011ad20184660802b07021a9c1c3804d060a018c0328d89065604d40388e0523121cec87092411c7646941098db71c4d01960ef804c80c70e041c3832d00de0cba026cdcf00c2330435586a90a12143c026807300de38146a980631c7a12f4187849f17c6078c489843b04da161471340638d521a9c69d404d809a38f403180051c09018e0268e3d1b12373c35586a70b52018c3a0878b244a097c6a980691a1a09bc9948e3680c736242d4804d1c7a373c0008d6900c2330401586a90d4e1c2c01d8e1700c638ec920873120f21e2c9128d5300d212bc686867f04de16cc71b40638d4a1a9c40b404d9b1201346e780011ad20184660802b061a020c39d90e1248238ec03280711c0a018c3a940659b9e00046b48061198200ac6c4804d01061d043858d53029a01ea031d07d122501866e7838b0a120e041c3850f01ba36c40a9806100ca019c0318d0d04fa36247028d530656098c18585671c7a12f424f8b5e82a7074c0a982ef03f61aa41c086a7070e0cb419585ad09c90fb635486a507d90bbe0a986a90d4a0bbc1f6c5830c990bbe1018e3d1b9e1a1471d41539b9e054c109c0011ad21a9416182cf0bf238ea0a9ce2703a6054c1998e050b3600046b4857501ba36c4352821322d637ac01b8433037243843ef908d059a38c2109ce271b9e1a3c71d41d383a636240fd81611c2d074e70b8dcf01ba074c6a982131c0a1f64177873b21c210da109c381070e073c1958005039e0004284850f096e42cc10941d39c2e373c0e988130aa9074e6e780dd1b62385c0e9873b21c2073c1bc838107da0e2c7028563096238dc13f826516ca10de0008d69086e10c47138deb226a358467481b71c61159e00086a90d4e33b466e45639c2e373c2aac68b1c7912c62d984290b6610dc2188e2708e719446f541d383a638142d4805f0d4245cc68684711c6d074e4098e3d0b4e074c3508e3708e634320bfc2230a2a0f541c7870f000e01a42ed817f04a9100e1e98d9488030e0c1ba82f883ff07fc622819714b90ffe00880ad23310166008858d00b105fe008817f0071049e915812715810e3652e85e515b507fe0cc819f14a507460cc819d1341024e1a7920c806b197c62540118022067c01a401d8c7e417a008c01103a200d4008801d126224ac29181ff03020e344a48925012612fc29a92ff0f961eb43488945175a03ac258864509290e360088925012612fc1c6854103a2007401a8011080624ac3488944871b004449284df012508063d787a48347088c14f8282811b4b5c2be401d806a0e3400889250346213200cc20504ad004600c801105560e9c1e983eb06ba155200cc019006a14dc04640198022007420080190aa902362aa80350da60ffc04682010f9241bc2be81991139080601a85670401155601a88350022158c2aa80b1116a4a642f782d08da700442b185550da5023600880350ac615540ce808d10761b4e05892990bde00442e4c2ab06ba484a2b3c011006a1464290851d0e7221fa2aec4c70a8d1406371928e80430f3c01043218a6a15f200cc011074e4c74008855d00320c82259c3d31091107e7728f931fdd10061e8829d21550fd68308fb304ca3fc2179cf9104de3fb206ac0b104a5028e37083f48023004436980a280430d2c91f40118ac615742aa80190752004429785f30d8648145d688d705e642d48ba80db01b2483c86b82108023035400886e30f22107a008c01123ba100400e931501a21402008c3d30da60084008906d0225107e2aa85670c9a158c2f8801d0022073420f90631fe63e14259905e81ab007420080d501b617223add0f525fd1d561e5914c8de31f1426392808da71b4c1ae921701220ab42ae855500221b8c1e9906d039a172c10d46d386ba0244156855d0aaa00641d5931d23de435c2e582188b9314043b245bba50207a22c8c3a923dd15be1e890b88aa317943f3437787160dda237d0a725dd08062a38201048d07fe0ff8924880b0e9437842e59d260b9474d4389a382188a14ac6e1217500762a884bf003a101414a803503a22f941c4441f8b76107a14ac01d052a21640e84405880a11ba172c4331d45007620285630aaa15bc172801d0be20eac35f87db2409007617282950ade2b9c2a1801c85cb1014172846f8ac615542f942e58a0a13f414a856f07a61a9c00e83ab0e7a49c497b875505ca481200ec01d052a1014353846e8adf0a543538405003a1b4c370846f8ac615542f885310b2215bc4cd88cb0bca25b2160c2ad06ba1fc200ec2950d4e05ec1e983a9003a158c2028615045a0e3c2a884e9055a00842b391ef20d60b0220bd1e70e6203ba202c4050aa202c43ac84e8880b101414a81d107a60e9c85080a2880b0aac0e843778002095214ac46f0aa212fc01a829506ee07441c4c5c9082e1a443ad43778806074214ac5630aba185c00c8011054a0a541bb8389000e00e43f791750bb6) (q (ReplayFast.packedGroup 6 0xb262ab800f003e15a40d4813f2276193c164843308520fa478482391e1d0fa61f4823902a239921f4c1511cf90b260d48ff31f0a0b2478d4387830a0fc2164c23907d9061608681ad035e0b241c782c907d605ec0078017003e04fc1a8913b1a2e04dc8808386821b001c84f8185021a0b261f49236821b04fc1f983a9074a155c007801f0ad2043432782c910de12141a888731062005c00f8137023639740a88f0685930e941f9833707220d44258819510ba10a4420852d0d6e0ac440d875f16ea21420c2c007213e0e941d4849f07d20cdc007801f01220d4489d84b70aae15a43278007213e0e4420b8185059206a47c2441790ca231c1f688a70a5a0ac43209154830b0614164c429032a12120c2c5570ad2193c003909f072215940c285f11fcd06162ab85690c9e06ac0d68231046e3b1c066827d1e360b2420b883110ba210441c81850d3a0f0c3bd8cfc896f21bc258c1951079127e9939068827f06ac0d4813e890b19044494473835a06bc1d3929724da0e3a0acd23b02b2221a0a1c473028605240a88f04828711cc72881431cb511ce0aa815d02963932228cddf125910fe2b28557076610f62f79296886f024491b417f853605fa1c0c6eb218d0cd61c0833511fd0e0632083808867228c32088c6885320f4320885c882f03cc07b888087db228c41b80f310c90e1e42d85e310b9045608a8172870319144b943358c7e23c2047c08f037e0842197c4251d090cae092833d0cca0f14841430f8d3a14943bb430588b213d424641fd980a07f40cf8bdc85df0e4c83b42ed8516443a0fecc05060a0bb45fc8bf10a4607f417784d10dc62eb460980eb172e191497f87cb0f5a12542048be6860b07f41768bf905de1b846028c0b060a18c45cb830ba4f6430497f430598162fe42688bf109de2c2a150c3d1054241b2177d21705db280c0ce8c0480fb01f436d42cf8c8a123a136c66f0cd601a202cc22303460a7c13e909d00b2094a109c40908ad080e2a086d683fb14dc60241ef8f5e1cb20eac6110c1601a2090c02b00a604840eb415b809e056c03d41d3861e0c2c7c841d19e6a0c34790407d8b66431c2e8807c8087010c8e584210b1e1b0a008c011253906ce008924e82d7004464b4161802244a20a9c011223d032600880c8829f00444a5414d8022343a09ac0111a21045e0088ae281c3004445840dd80221caa041c011259501fe008913e80fb004408b4069802215aa011c0110045019e1fc85a080cb11e4030c52508a1016e8538712809b074470c8a5c80770d5c2fc402780a6009a014c43f048d009e11c886c800b00a40028e050076016c01380e11b1216a4026402780b6009c71380051c0a00ec71e85a503f23624026c0051c0a017c02680271c4e00ec0008d69041e082c66089131b6200ac2c2918b05da34b4674823700c2018e984873080c300046b486a90d4a00cc0d981ef1c75016e0138e27000a381401d849700b638f424c849f1c2e46fc6a9405b8d521a9c2d68674809b009c713803b00b6004401d80051c0a009c713804d0d561aa435380611c6e16ac1058db100c615ac4ac84970d521a9c2ca4063800235a42c285811bd6105c7184061804e389c0028e050076082c8b78db0809b009c71380051c0a00ec0268e3700c21e6c3a181f91b12017c8b9820b1b610186897805b83f23622026c0271c4e0014702803b0b561aac35381f91b1216a402f912f0f361d0c0ea825f0c2d009e0028e05000235a42ba803b07161aa41bc86a50d4e009c0708d8900b6330402684331bd645ac1048d611c7636c471882550c3e08e403087fb060a462439d90e1036a19043228b3680c300046b48db11c6208e41c5837904aa36241c08e3704fe0994577404d80b6330401d802701c236240008d690aea001470284290b6638dc2bb804c80b700140248e04804f001470280271982012621d8246804f38f412380051c0a170421980271bd500160248005234e389a013d16b004d001602480051c7a17046d7802680930124123404d841236c2024cdeb0092389c2208cc1000a38f42cc846d1a1a00ec06c80dd03ee33a46d8922d1b1101260008d691bd600dc0248e17007616bc8ce8d53009a330423690ef041634347188db101de1cdc385814920090136107803a8093001471e850907020e1c28784bf009a37ac0248d53096e127438f8d89066a0c445f1843d087e389c8ed8cc0809301346f580051c7a00ec3438e27009210fc1078cc08093004403880051c7a1a1c71390b30b5e1aac354805b009215aa02dc5830d0638ea026c005009a16bc02d8e3c809b001471e804d00b71a1c713404d80221aac354858524890126353895912a2198426d89090262212a002c247000a389c0248e170b720134660843f08e5013601d8005041e389a002c8131aa600ec0248e17000a33040fb8d890b3a016c123843d1bd611ac6b0846d1c6e38c468685cd0c3209bc3f940059026354c01d80491c2e00046b4802b00a2053c221807f0e0a41e407080051b120c14824403b8076373c02682031c7a1a141f68e3a809b373c35286a71c4e1a3c0b588171c7500ee01d80631c0a1c7c0268e2702c205ac2558e16809b00ec0d580631c0a01f42de804d1b9e00046b48061198200ac1c083870b06161471d8deb24821cdc3c784851c2e43b486f832e80c7) (ReplayFast.packedGroup 6 0x33c2b38eff244615d42b5830d04d2090c272874b103a45fa00ec599055a166c00e839106e2155c2b285ef035a0a240e985430dba076c2fd893d124e1b044a041db855a16642cd85570aca17bc0d680391c5e06a47c08ec5003a0ebc1df819f03b615d4186823311ed076e2cd85570aca17bc0d685550ac500762ab85650bde06ac0d680391f5e38bc2bb817b0512427c0c683b90a320a8c0e9850503b600744a041dba44615d42b5830d033e45fc10f850f060e24520e9c0390aae15942f7855f0c2e416c0e9856b0ad218140cf8992835b06b40d480b103b5166e15681588b330ab42cc86ec8ad315942af85570ad2067c4c3459982b2036c85a4595908a24da2c7c091027d15de2ab85650be61a9401c8e308aeb067c4c6456b833e236a287c3bf033e0f8c287895e8acf234c4558941124e087c1d085e722be4bba2aac5650abe155c2b4819f0aaa30422b1c19f12bd15561ca8289077e067c1f1850f8f0241c4977898c8a130e8497785e724e5141635383d7213d139628f89d6896f147c95e4327a4be4b5200ec5570ad224b4326801c860f0c1c40a425b868a1a320edc3b304b5032e0ed80ca86470c9c191838e80e701cc19844b1857a2e9224fc5e71b55121628f864110121f12239c3b7254107960be8083259901661ea822304fa079435283b500b2020c0be8df080b30ed435283d504464b34875805881930f54064443f826e10fa21ec0fb11e9109621c842487e30f541f8438b851a0e2a21bc53d240d045e1be811686f307f454c437786f20dda165c399059508ce11e8232886709bc67244298d3a1dca20bc37b14e9006e0be801a87eb0e6436740c99ae60322008c3af00210fc615191c687db0a448c2415387ae054a1f4c58122790f9e1a08d6687170e8465941c98b020722170c00105c10e1e1e28cd485e70d6c662413587ae04d208bc38b022d06be2a0826d0db5028e2a0807d87560f4c370807d0145064e19e82f2826f0ed40c981ad035e04dc1b741858512061478082631f610dbe3529132866b0f641c740d587660352186c19f11790bce1588df8831f15942ab843c826f0dc42b28557031e04dc0ac41d1856242420c7d2990be6127c29786c30aae15a40e8413f831e065c09f41d19a56194a0c7c95710f104de0c7855f0aae07441f3813683a31a941568473001d063e1d589e904ea0f4c93883cf0aca157c30b82f3061a15a490b8677031e06542b4855f0cee159430b81d124c221ca0c7c839031e1814832430d9132065490b886085e709d444685650abe155c2b48199130d09d62b285570bed08c619c82b1230d074e49e88d30c0a251a0e8c869111a181444c40d9832e03620c9d26d252d063e3308840827f066c41840f38a4a18fc26192ea81b3067c44340cd8562434a00fc52f031d005e00b801f03a23ca200fc31103a63e1a00bcfbd03a63cd2007c00f264e0332007c00f079e0f4400b88d107a6247c45380f30d5a03642af85570ad2193c00f813787ca0fb200fc3a1035606a47f98fb507d2099443e86b0802f005c07986ad01b2003c1e883cf07a615942af85570ad2185c33b864f003e2334473828d1339007e2b285570d5a17c400f889f11c2178c2df401f835619841fa401781e61ab406c800f079e0f4c2af85570ad219dc3278ff103563e3c00b801f06220c347998fbb06ba04da079c00f07a603cc4cf813f001e0f4c430801f032a368444c40f381b2003c1e88193113e239409f83cf07a2234446782b1077220e408d833b01e61da493f40f3879e0f44468833b05620e643ae82d901d603cc5d68868827f024409f419385e6003c1b885570ad2064c47f88f7033208c443741938d3e003c1e783b90326485c00783e5086d064e0c9832504e90bce00783cf104e0bcc474910311ed0bce00783cf104e14f417991030afa246a118c52f0ca608c436142f3917a0e1c48a4275917a067441b4193922a067442041858bf6107c13382651dbd036606c88a30c8a22da06cc639066a003c1e883cf07a60dc40c986c30a5e03640c24193866a15a400783d3079e157c33b85db032508c62b285570be5064e31c83d1079e0f4c0c2819305be0366118853501b2066443740d98732191446c80d9121d08c6482864512f1064e1e983cf07a206141dc85650abe06ac1f291410462241448f899d11ce0e64158833d051a14dc10f8fbd1f0e3ee46c6836f04de0c44397819284631a7c29a8231123623a4468828d0afa0e6410f82cb104d08c629a81a90cc2440c4158751046206ac46788fd043e0a341798274846319841cc833d14323ef41188f66830b264c48a88db030a23da1c3c21f07322862164c53d07320ac43aa41858732043629e80d9843e2862007c005001d03361ab906880730e1c46388c30bc222ca007c00f075600e41ab83ea8073003c0d681af07560e3c28280070bb61b0c2ab85690ca5003e2ab8569021a06140078039074a193c0d4833501b20b2201cc185035a005c0d78dd7071d003e24f81ad035e003c1ac83a51a2e0e3a007c49f030a155c0d5800f035a005c2b481af07e20e3c01c864f019a09f445084331b4e360c1318d0887e30ea41ae8d1287db172c8344387870e26642f28968870f179c2f1896485930b2411e823b1ec10b2675882391d6d06160868185070e0fcc1d483a505910fa67f982391f09)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c4bd44218a3625d2036c07d05ba01b422f83f707fa0fec29b896b12ea4bfc3e587a30f5a1164246809b261901b61fc807d086214bc051806d033a218a036cbad01d642d429780a307ee25ec29b842100da09a2218c19f07f2067403e8bad01d642d41fb83fd07f6211c49780ff091a1eac29b87bf02c201b6021812f00da34f21fcc02105ba260c4c083f9033e24ca1fcc07d061b14bc21842dd85ba147c34e8537061a164a1b6c5c10d310d9637686da85bb262416e896f087e18fc3d7881b0d5e17844b0411da5de0a2c843407d91120d94444807d0a6a1a7c1fe83fb08ae21ec08e84fb0f5e159c441411d8756222403e85350d3e0ff41fd888f0ef220b40ce8321220620cc4358b7710e901f6010888511120fdc1fe83f907f6226c2a0853708ae21ec1e9807d023a225437086db11060674419836d09f61ebc2458ab30c8a21c21b6ce030956385208ec8890a6e139203ec8890a32147c03e8894804300841b6811d0aee226a08ec021094621ec1e9836d111214cc08e83fd07f6124408c812510ea0d4c39e88950d3a157c3df8659102a48fc3e2887089230084251887b06da2224299811d09221a7444a86e10e7a38540b68d508947008422bc19f111110c62a1807c86db008444483658a36220a187c3f707fa03ac246896e85bb14a44b0423d825204b40b041ef8aea16544b74021823a0fdc1fe83f907f614ec010830f0aea10c40f785990b1625ac11e931501360b7425187b90f46116216ed3150232049448e859106a6035c0b9423d87ee0ff41fd80eb020e123421089010f621ed41b2836d0f4e1c04322856b08ae08f416e458b861e15d41fb83fd216a2eb402180eb04d212342c587aa8b330474187857500420fdc1fd897512ba42d45d68043013609a42c587a108b1162e29d83fd07f20fec3db87bf00da128a0f7c02103de25d494c88b883df0c3c2ba80210a760fdc1fe83f903de42d45d6804301d609a4246842100da45dc3d541ef87ee0ff44648091055602c42c880df262a247405b80eb1c0e07bc2464431823a0c3c21885758a3614744ae4431823a0c3c01084310f56117c1fb83fd175a03ac2468435833e24ba218c30f004214ec1fe83f907f61edc3df84a3086a10c40cf8928886b42d422f443188622eb422f4431813603ac134806d008615ac4ba406d87ee0fe4036430f804214ec1fb83fd07f20fec4c7896f12c242d45d680430a4609a4075848d0f561edc3df84a300db374c0c8806d19e9008629d83f707fa0fec34e8431210a2aec318851901361efc2af84910f42205432c8119024a008421a819f117e0c3c4b0443587ee0fec456830f12510086010890d25de22a2218c6ad0d3a14ec1fe83fb0862484421a87bf09221eac40a8125087e23cc4ae839d12221644155886718c61ad2218c96f086223e222fc19f128510d60cf892f11da10c634e83f707fa0fec2928647086910861fb83fd07f6146c2aa411d823a20cc42b84210a36214a210c8570a660ff41fc84210cb21284218885f07f60ff422f87b8886315dc43188570a5e150c03e843088bf1a743bb442190ae108442f857710c6117c370843088bf215c60b83d30863067c42344218842210c34e88570a660ff41fc8431024a128a210c69d10ae14cc1fe83fb084204640cf8779108e207c01087c5107d10c61fe83fb0f75108642b8533092104760ce811c861f179c22f411d823a25ba021c3b70a5e010c00f804722d210842c58472823b066c29d8431061e1ee43d6811d07ee06744ca88891272263c5d686e101d60b7c31c83fe823b04742ba819d0b2b148c4b0456b87ee0ff41fd856a8abf0ff41fc855e8b1f171c34945778d3e0ff41fc83fb0a72197c8de45758d3e14e4248456b8a46080622c8201091915a607583fe8acf225421fc3f707fa10fa248c3fd07f212422b2ccf30b95158e26a82468abf0c3492645578a7a1efa20dc41d0836002495f4555a4421232287c5e525e9141615b834f0d9913163bb8ec289230c343dc84a2801f0a7c007430f8a760ff41fd84c5061e1242272c43b110512463dc843088a31efc6af44418bc2356221dc525087510fe31f8525091510ee1fb83fd07f61a7431f8435a4b213ea218c3fd07f2047425143ff892213b424a4311862204821c2c385204610d481d4385888210ec80b430d87f60ff43bb430787aa316a13ac62704db1fd4311426981fe0582121c05f086245f48bd838483cb0a6c28a41db872a4b820eac51f24d2440a0e9c3b3031906ce1ec829f215506be94c824b17c906b62e88da480b316242e98068801f003c02c41ab801e079203ec00f00f9028e00780a28353003c0d7418f801e07520b5c00f04d9058600783fe8023003c0084159801e06ca0a9c00f02d5053e0078160829b003c0a9413f801e053a09bc00f029904d6007813481c3003c07040dd801e0372041c00f010501a600780688047003c01140d9879641d201cc6ed1fd500767c68ee2801f007406c800f035606a49938215012200e2007c01d087e003a06cc01d01b204dc007815881b3036400e81ab0352063c43c89410b1e04fc0d6821106b6241c19b88eb056211420c7c01d001e0e9c0c741ad803a06ac0d4858f25da04fa01cc595108a066c42a401d8b32166c13a82ad0b32166c15182890aca155c0d585ef035a00e47d7801d0136) (ReplayFast.packedGroup 6 0x15240cc89a30f830ea43c885bf13b51e460ce89e089b7067426d8a4b0f821e4485a9299013627442f287d50ffe062c3eb47d5851a17943ec4791833a136c5268a4b0a921f041d485bf1471136e29a87c10a3a1f7c94c879106421814415882d0dfa1ecc31284db0a8d1e463e087df0a92067428e8791216a1c1c3ea8a028fbf147429a87df064220b43d987a10a8d1f7e0ce8a490a6a1f7c3f9c9cd0fdf486c27747df833a15243e0851d055628d437190c909a21c1c1e78a028fb3351c12347d78a3a1ecc3be930e8fab036c1fb47c1833a1ee40cc89b5103220b43d987b90a6a4bfc4d747bf89a21c1a3ddc9bf09b61c1a3dcc19913711ed615583f68d8f14d496b86c6814714bc05144db89b613444e347b189b61a1232ac075010518f68c086e28ad3195431e41cb8bc217944e7407f855a41b2034c0830ad2096412b822700fe072c03447a59446102451c47a189b6136450d479b8dc2453a342c4d113b516761ca83971659011e0238684813301fc04c417d82fa45e217ac3c70b390b9e17a82e68b2701042c942e18b0242a20f2c22303c90a76851822307a20a7496683a705c108ce34e823288671a7c2194429868a10a23c8c4d114691e3e1de83c117011e2e31f8aa2886b0ec406e86be882317848bf440f8822103c21a4779837a165a3bbcbdf25de2c023b9c6a50dd62f9416f85890be615842ea8f4c8eb74b1c5554301838a0c02312c5e50c49111e2e38409088d15260cf85488a231794288472d86720ac48cf42ed872a0bb208ec39702391b061d0828d0d811cae04190948e2b006c8f891e91b4115262a4819d141628540ab87018a6e357450684ef13820ecc2df8a128a93067450589d50a3a055c94c85371382284c2f2828d0e021f3c37e8d471411004685a80a7253214bc5f282df0b1217cc227860b0a92004406292948e1f0ebc08581888c4b0a3431247058e0a27da383c53516dd1c1629a9103105a1ecc380cd5d0a8d1bde5a285e1168d007e0e680450082007a379ccf3083d1b7629f90cb0dba143213cc3cf04f11b7686592488d5306f43548d148d1743ec12e868a8da7438c38a8254883f07bc2e54185830a107a367c4e90a191ade2e88ce28d57162418046a9844e3242348c35d04311a362a086d109790b8617082528d1715a412c46878b023782074c38301d201fa321c5410c851a168d191690d8519fe865867e896304cc25846278382189a33fc5710b5e08622b8c2190ae208422dbc2150b6e435a33bc1c1042919562c4864c8ca7153c8f9464f82fa4372326d09904ad18f60de8c532129163628f851d145902ae12c858d04a5026601180ab01310c8e03f83228c5313446184627844e01a230cc16b0405185e290851b154517160be8d64866b1a9c11183348623169c2bf83108aeb13445b44385a2b62e8c31f8b9e85cf000417342e5870a0b92049c13101250a6e1ad829b037a022449141d3825e1712055c0ab0ae9062e26884db147102ce1d984ff0902074c0c580b3022517de1e990d08bbf156c7dc45bf89a216fa2e2c12b004516fe28e863f0bc2442c40d881d103e1ebc3d387b30a8e13cc278845d26161f4a2ded1030cc20cf492e45b98eb60c822d9c80d0d2d168612982570b024172066c33b01991676330914b2205166e97f8aa28b3320a40e791de8b2b100495382fe863b06f484a82570d72314a174c2e90f2e11cc2a9831c8b27314418d84728b170bac63b8a3a8aef1354322869a8aeb02cc011456b89a22cc21f7c4d707dd15a62f685eb00d105361da834d056e1e4c65b864b0c9205322b3c5c50bbe18a22afcc390cc22f622abc3d5260d15562a991d28a9b10242b444fb867e15ea272c3b31efd12468ae881088ab0a7422a4435886a1242251c5e10bc62c9a249c52522fd0086010863c892300843e0445f80421f5a22bc0210a9910ee01087d4886b008437b443180421bca1fec5c70d310fee838869d059644321fcc52115ad096e320825a852b0f4c14a43f7879e19521f7c0f7059d0c3e1cb828f0d8101b61eb867306c900860108199087625bc01083ef10ae03d429383f707fa01b43d584d7091901b6036830f13290fbe010852707de01b44ca869f07fa0fec1e789170a7a19843bc8cea87df0fbc47c80210a4e01b44ca869f07fa0fec83589890a7a1de441682a5103223721f7c0210a4e01b44ca864501f60fe2036c431131e25bc21a893907560f4c37083ef08ae215c1ac835311f201b448b4457832a008221fc2a31e950aee23f82ba80db0084293839b0562191419e80fb252601b2218c431087724e421ac197004110c61e98021032a215c21892ab11f110c6010852d2136190440d87af12de01b601083f707fa03ec249402180da25bc01084d512a50d962a1836487f30fdc1fe8efd061f0ff41fd869f0aad0b76370927083df160c2c0847280db0084268806c80fb041c9018abb02c204bc042817480db008426c894c8043008403685350d3e0ff41fd85750eee164a036c07d004214f434f806d131e2eb407583f707fa0fec4b781ef0aa901b629e843b12dd008603e802105ba01b44c7897d132a14bc051893907f2066c5d6885701d642144b781ef11f20c3c32287b50e0208c48c38917055e10861aa86cc87f30cdc19f83450692245c47c8d3310ad01b61fc82dd00da146428d8421086a)) (q (ReplayFast.packedGroup 6 0x179439941ed99b6105c1b4829f076602c494c864f213a02ac2e880c703d9105e4ef8369082e336c5088a45072e290c1478a29090a20843c3910f0a520ef41b48a11192a096c12689ee882f4a6466d43698e0a28445218a29139617941488417148e336c37583690bea0a8c7f54369948628a44e585e50522031c1e090b50a5e2eb45f282df013603ac31c858906d217cc4f785d30c1e063451992950a464aa451d44178e0a336c52189cb145217945218a11077e05ec1ec86a70522195c8d980c70c2a1bb432c83b7216a026c0f08a010912076c3bf87810ece1d1c20b8c8f1b651c165148cdb13be28444e58395148617943828a470a7a4564135918d14891c165218a1113be272c1ca82910bca1c1485a809b25ea1d1c3fb87339a8e2872382ca431422087c1de83950522291424286ed0d3a0fb42948509023a205440d877113de06c419b8c950f5e0abc1d782f905f643e451980eb0c72424c51d4701897e237a0c6c3af0ffa040c0b0818c898b1a7c23c84c48d57280451d84a920511a161cd8a188ce3130c71445158546145223fc4b5097211fc8a18d7886ff0a7c0d58009053e088c1bf81ab0e664aca197d289084e0cba336c39d13dd189e15583a707d60cdc34e807f06a227bc500864105620b5c937877089c319341c186aa890b290c52287e1142110d63328484880319b4338862687ff0ea492b4335848e492c27084091e71025604a87d483c3031c15181d92465037615b83d7069a1e4c06e867103c243a2126c0b105520d340de9095080208940a9808703be4ab20eacd7f0dd610d20e5c4e3209504ce1ba888a80170394005819d033e282a005c0e5033a002c29b82a5039628ac36789c5026628bc14a8685145904ce0ce80e50a6e1e440e5800b07a20a9486486c50dc63c6429786a501ca067431191030bf627ec06481330669072e07283fe8317179462040f786820e6415880f71c5903960cf8537033a002c0c580e505ba055c94c852f216a357450989c10bca026c2a086a70a3a151c3e587a308ba0a8c22485c50c2a032c0b040e58016062c315818b00160f6429b819d054a075407283a90fe217d438081cb018e48cc0fb824d048e1e8427480df09de47d451b840920351c0600580e50fe629220eac19d0316066429b89b70ff61fbc026418b833e067428e81d50316055c50b800b0ee61c120c5c1d50a6e067428e8701253242d404d87b913a2292c2f2818b0f461e9422d418b8f96062c2a347b9a16a026c0ce851d0f761f043dc85e50f421f5c3ec882d220627f23ecc5370a3a151c3e587a30f7f1a8c22d47bba53214743e087ba8f73280c3df8a348e03075400583ab0332067428e87b90e02269c90d87068e030d448ba41d5833a0754380815683db0a040f680de8e03067c3808a1483ab002c1e8819d054a1f640cc89b70f720a941e881670dc6495c1d289a503aa0d444d34301876e0f642a0830121e51fee968800a8fb31b8c864456f86ae15ba3eac3d5225902ae1d980b1053e42742f783b3044602c4055464f84460352115c64f0225020604085f3045609fa335c0bf0186008a180c283161e19ac33780cb070608ac08b815301ba0c023b9c3d502f6031c7f4800f0ee510d62978be5049610d22f4c5e905ce03523e0c00b054a0fda367c3d1054a432494c80e50dc50cd6240853f0b8a118c36740e5875205ec152822301620a7419a80d5262a03940df8112853b02c414e44db818e003a005c54909b61f04051800b033a28ac51685370faa2714342c1e90d0a207a3eac54909b61f04051858d001628b41e982ab01621fc498a8a25066e03ac31f83f713f64aec03f89ea8f83002c1ffc19d033226b2126c9c70b7e273a005c4db0a92002c0ce819913461f0405189e28017136c2a488090015006e2f287fa8017152426d83d300fe152426d819d049a002c1e4853707a6006c5248a0513e60ac41ff85f5139e0ab414685e50792368c8b087b58fee1f621ffc9f301624c5451b80eb25fe134432287cb0f5a0ffc351c409048d006e1d4851d00361a8c2fa85bf13da0ea42df86a30bc2190415689c7051a17e47f346a38752147415580b10fe24c5419b80eb0b7e27f496c89ec80371a7450189f1073a0ac419e87c50c824a7c40a80eb0ee24c5410f80b11399002e1e986a70c8601fc2fd8537001629243da89cf0c4a1ffc3d992ff146d002e2fd851d0016178436087b5137a0e74839828907ed002e34e83c9075205ec4f8839d0f8a20543da801b139a087c3b882af071e47c42eb822d00164c52126c7d50a3a0f4c0cc824d136e1a8c026821f074201fc40646a3833226dc2f083d3074e0aac1f5807f066e08bc0cc89a7136e14dc28e89a5073a0ac43e28641101a206c40e881f043a1d7c3d387b305ae151c97f81b109b2094c351809b08b51f561e986430bf6066412687d5136d20360cc83c9136e269c4d2869d05624a8a404c2ad05291fee3eb874d25e91fd615683f68fab1b0402683a705564a6a26dc4db0fea1f540ce89d88feb136c0ce8a2e8fab067426d853514560c843c8c82d0d0b1ecc97f8a2489b7136c342819d13c91a1626d8791033a06644d187d50d4a14bc78c90b5253226ec2f286850a7e06644d180a7013614d428e85470fae1f2c41687a30c46117406885fb08924a543efc5c500451f560ce84db13c6) (ReplayFast.packedGroup 6 0x3a287c09b0f7d11860cb8adc864b026c55d415b8dda065c717815b04ef297c2308e1b04ee0c92230c35b200e0f84230833f16c1118619f8a97180e2c2455d8529043e026c6ad8bf6864b2f2c57c8e1b023a2d5213bc27715da2e2c13e8b6084ef0e4c147910f0f0241c44338b3f064a301a0adc0911d520d54803834502b5071615b9085020e0ebc317813c82b7401c1eb836b026a17ec2b68277038a3e0401581b90e6e1c2c0ad928684ef2f2c1878b54825b09dc0969299091d04b613b812d08c1023e06180bf011e008a230d2990537065c56f412da5a204b2118c29f04460a6a096c1972532003c0968231150a0aee154809106b61fac68381c9259d08c694c8a9714e60ed41c9850f0efe1e043c187670eba1bec565809105520cac56982b10726150c19f864504620b5c07581b1057619642308175025604bc04187591996094a230c4bf1afa1a6a15dc7d122623122096c3d7253229cc2a1812d21f204d436d8ad31a0a19645428acb0726143c9588e1e825b4a640968a85069e0aea096d29914e60a3c1da86a507260d1428787810f061eb437d84610c222b2c096806915a504b629186450986238c34d80eb0b820aa404883551b1604b40b944618a860f5c32186df15a619643014277801e09dc6458461091e46cc32c852f175a42140758bc918f60d14291864518aa102426a85b309291186230848f832e2b6a230cb3d171214bc5d6908501d62f2463d83450c8a164c60282310eba1182143c0910546037a13bc48f001e065c13b8adf168214bc85a8bad210a179404d80eb179a31fc1488c1884ef0f642a1827714ba14bc5d6908500862be45998345163e1bcc2e3840909aa3fe40b7901884ef09dc2e783bf050d173e2f282910d150a1e0ed833f03c22a5a13bc5e5052246cc30a80c707b209dc3a387b484ef1a940bd852f216a2eb484283b7013603fc6d9821d05060e3c14382770c69123e0cb800f091e2b7c5c68b410a5e42d484283950bca026c5e68c0f0e8e1e04287c3450af5123e1df800f091e143c2e78a96886310c43c645cf94e607fc1c68291072a0cfc345857a8a1f14bc85a8bad210a026c0758e1b0bba143c57c85e50bfd143e1478393221e1e043a3875d0a1e173a247c59303fe0e34539821f091e1bfc54245ff9992076a247c2910a0a0ec415b834f15a62b2c29184c308f217fc3a3848f19de36f22ffc2910fee17fa080c1010212008a247c7470f5a36f4663848e8dff0a441df834503b61a2e3c286fd0bff351c55a4593a16a2eb4134852f210a164c06d86328bbb2bb45aa8b850522179497245cf96662c24191c64504610b7e297908502c72f940b182de85370a6c39542bb85520c8a112c3551c15063e60a845b081230aa09bc60b026e063c0b582ba81830894060444f889e209215fc37d06f60aa41ad8fdc80d319cc09883550d9a0cc415e81df010619cc1eb83b505520d5434586cd03be0afc0344221889617fc2ee82210b9d1b3e58a80a1154d0c8e06e82b7044e3f72096c129025a422419182188d570e741c44685867a46aa338c641073a0c9a336c53d04d5114623c845088df11bc95746278bce174c977460f99f24bba2e9c8a51039174650f88148b3317ec0654589a55e208c3384573a5aa197c26588290df6163a2a8c5c70c410dfe1bf92f4890b18141c444618f020bb2214c5c104e90dfe46a82ec86df06f41ab8ce10b2e4cd495243698ae64b1213ec3bf056210a20f6d149082d003e0f68133145209f436789b321460cdc929822307a20aac52192d1018e291c2308413079a17ec0e78623104e20a4838876b0df61104522800f14020da4355866106321a6429f8315023212fc157847f06fe0dba13ec9df148628a413e8a470a7a121452285e10a5215f441390710d5e18fc519448583da04cc15592991366277c13e8a470a7a290c30283c9074e2064414882b0ed61bf49898a0106d209d431085db082e27bc3bc906c882f198419e868505624a0a1b4c5c7143909f65148a43026607b4155903f0dc2291413e89b30882207c37f881b0ebe20541d183d307920da467089ef235e28ca1b4c1ed0266291404d862684fb0aac81f86e1148a14a42f083d3079202c4519863f0d5e205440d875f19c219b43134133939628a424289b3073e14ac20b8a4706d207b415283d114861794063827d148a0e242fd8133050509f620b8a4703da0f3429e8369018e272c24289b3073e0a941e883ab22ea0cdc150931313de28041588a190cc20874389859904f912160f6836907fe105c5238a4314521b8c29e80c7054a0f443f883370752272c2f290b5175a026c07584850fea0a8450089ef0cc20e64158871314324c6c4134485879a14f41e890af0bf60a0c140821d039e4c4c5008661262e1c4a20bc9cb1452105c4d980a106d207b41528295148a0e8429485f507a2290c2f291b30c2a031c91985430506219c1ba881d22ea1e9c22e82470892171c23a81f91026295220bc9cb06d207b41528295148a0e845148a4303da0a9414a8a4507a21fc4063923303ee037c04d873f048e102451943699396290c4ef8a290bca07b41b489b3073e028497a87450e9641bc40e84171032291a20bca430f8e202452243699396277c51481ed06d2291c29e8a430aa228a21b4c30d148a290c4e583a110ce207437e89df051a))) (q (q (ReplayFast.packedGroup 6 0x13940588189050e03fc33540418d8a1ba42fa8b7d0a7a0a8c7f5829107c20f7c2d98b3f06aa0d6c294838916122be430e918e802701a4003800f00262e240208419091d01066448b7d0b9e2cf2009c53d008210640cb80128103031401140418d8a1ba434f85f516fa01040cb8276808314f40cb801301220d5480383dd00d60d14020915916a901ae55d8107047a05ca020cb8b167e2f2c192826a80272b74539839722b1001e0358069001e001c009808f17b64a6455386610e26209c414875d217e056c61980dd1742386c200401380d601a4007853d18762dac30283cb000e4a6455382a901221b14375881910521dac0098bdb182a171c13a841717420d6c0de8d05029d004e40c882b0dfa209c3d68605076a02441aa8c150aa2004c2ed8c330d7a04c431c817702e630ac25f854c802715446b58572800f1b140f38b6b02c61b3c61d8b150bca0a8c04886eb000e2f6c3308713104e1e8c0c74007800e1a941ea835503b22dc47a582110b0e020476280130082008c0e690e70129079e58a8c3b0bca14f40f38aa70d9e0e7c135406b80d2003c1189299091e01ac0479299032e327454b86610e2620a437d82470cc2171c34c84d5159508c6007806904621b1437582df091d08c6034800f00d61b1437582df0d8a1bac151819703fe0e341488feb0496091c2e390ef1fc901ae1189299091e08c41da9299032e29cc40c882f0f0e01aa14dc81910561d443028273039e10a410c406b94e60a3c15480910d8a1bac035829b066e0d6c2bd839315090a6e1548fbf068a2a1435492ac8463065c362823102c62b6a118c1970a7a079c539851103fd079e3628163982604b63758162823b020c06f40dda40608c2035c605051e3fba034c00f023a30fc096806900d64b4404882a917b62dac1e48c3b187a178434e80dd066e0d6c5d0839d05621904847881510361dc43af821d21ca06c406a8aa71bbe30aa06ec6ed055203748038e1b037a142c3f58583029d037637682a9187a0fa42f7814f0ac206f48918ba11c360b52035c35501220aa41eb86ed06ca01b409a81c104220ca426f817680d30474007812d187e01a494c8aa70a5603745ed9299154e0ed4048806b066e0d6c5d082b103ce0ac494c8aa7066e0e0c14d82a904ae037c0e080b702d64ae4619406b81220aa40358ba1037a142c1cdc64b029d01ae5ed9299154e0ed4158833d00d6079e14d82a90a8609643ac8cca80d72f6c19e82b10736024415492d116d60f2432c85d9039e01ac0f3831501be05cc3b4809b01d64c0a2ecc2a9043208442d681c10b95037608e800f025a037461f4401856230ac179c39b1cd503762f6806918760aa404880dd06b606f40a740dd97b64a645538ba11c360ac406e829b81360534615414f84364b3c108414d873646bc322872281bb0ac415480910bda17ac2a183b501be1d6405b92b9182a30cc2e3816b0dae1b7c61587e90d720df420486452042094c1028ffa80d305342ed838301ba05342ed8ba1076a30ac94c8aa705e601a404d8c33235e1ca421e40698c861844034414d87ae053c14d802f02990a6e2f580dc829f4a645538ba1029e026c61591af05361c920a7c3b5029e0bca1c1c2270bb10bce2a183d705521d6412c825708021b7a0a7c54307ae053c3ac86de825b30fc096862b16d60bcc5ed83c3162a087c61e83a10a521a7461d85e50d6a205440e87710e960ac497a8ba101362aec36742f3962a2dac61d8c3d07ae1bb41b585fb0d8104b661f812d18762c540f085ff0bca18540638aa707b22c541518287161e0a0c05a838306ea30541798ba123f230aa2ffcbdb0bca42d45d68c13013603ac6158ba11c3619141cc82b105b21d8414dc7a7198630520e4c7af087a30aa0adcd3f185504b60ad8b1518762dac2f281c9154e1b3c58a839f0bca4bd43a387f7051a04b20e4cbdb216a2eb4609809b01d630ac5d08e1b0c8a0e64158874925e9056e5b58b1518760a342f28593154e1b3c1cf813da5ea1d1c3fb812d9a8e305208ec00f025a04740ad813d191a1784645413d8536176c09e8c05191214a40e4413d86aa0aa46448529027a201c83886b30f8a18e42858bc885374b442f085fe82b7056c14d408f853e07645b881e506aa023a14dc29b08330ecc04884e50162062406080ff0046031415480de82b7056c644852922fe206c37d8c890a5204f460281c9891e0ecc31880b118f61cb45e4413d8dda123c87c8c850e7218c409e8c7b03922f220add2d10bfe056c14785290dda10645b0833f032e29cc1d986310162315c5aa8603831203ac95d4419872e219c40d86fb0832065c5394419a1f22e1c39c8631027a2e145aa81c98cb2387a0adc3bf032e14a41cb92c1066e219c410878701220aa4376815b14e6106454287eb039213ec09a8a968bff0aa45c5828f0dda065c56e815b8c6218da08ec12d001e17d45be815b191a322c3748b4105223fac08e82a3171904761cb8867103a1d2c40a869d077a087c08e92f507161dc404d80a1058a2b7c55d8bcc8bbb16cc7f5415b825a18ac0ad427d99121bb41518feb07c2401c1aa835b180a09f45e4415b82b62cf45c4812d19122df400785cf843e0a2c1de85290d3a0e5408e917f0a12065c40a881d15b61dc43a582c5181e0c945e445b387c2401a0adc12d0c5604b45be85f502b6) (ReplayFast.packedGroup 6 0x2d045e68b8d18122b7c10f839905620a3419e8d8d0eea1d7c1798c7e807f00fc00882a101b600fc0088357055a011c021804c808f004401f807f07720d5c39e82ad01b6011c7fa80cf13be26cc500853d10320a3410f8605073e198406c882b0ea209cc21980b4819f01c41a08661220e0a3430280b58bbe3ef2038c195152d011e008803f06ae0ab406d80438a5e06340438043048e19fc2748c4d251207bc20f814f04960bda01fc011026601c41528295007e2be45a080db23b22c2201fc01100e20eac8ba83d1054a0a5409980db008e35bc06780f70bf6031c1408b0f03ee037c05a90cd007e13a40a140f78bca03da08fc195079a188c54b916d1051011e00883ab00e245d415280db066e0a540998047176a2f345ca83cd0a7a179408d86610d9620a4416876b0e5e0c6421b81cf016e0a042fd80f7823e091a023c6a500220eac03883d102f62eb406d82e9071e0874152829502660e6409e80f70bf642d45d6852f075645d43528247008e04da07bc0f7048d04f663a8bef0a7a286207bcbad01d600441d59175066e0a9414a85e5023e03da09bc2a5018e0a0406581dd03f207dc0b084e9189a4a2423184690b8a10ba08fc26d0aa103de1cc8c0922ce0ac463f852301ee19143b1871b0f5213dc1f740db8022035e1d59318819f06545604071826601c400883ab2632033c57c8aed16822c24666866110521dac1c340cf80220eac98c8133032a01c40678a73150a2b7c1648a96819f01c409990b501362eb400883ab26320ba400f9167055a051c06784730c72035c1a080db0a7a44943f140db971a2f3463a828d07320ac42f28da30061035e5ca8b6117de30241cc85e50cd9033e85a817b07564c6415686a5049609241c783e5083e3552038c70d002101660489080802300440a08006803b0e7c535401182b6284466b852f0022007403881c504962f6c61f83b70a5e122437586610d7e34bc02c407194222f6c5d0833b187e0edc29786eb06be198435f81af00b3333c8074031851a288200ec01102b6284466b83b702f600741ea8031056e0752018c15b002228440968cd6803b056c0088c3f0a7a2c545088cd7076e30842978b6b0c0a00745d0818d038a031412591570dd609dc35f92950c92016200ecc3f0bca42d404d839904d500460ad8b151422335c61085e5027a004400e81e7142230ac26b8bdb023630cc09d84e30cca3d1c7a089ab1b3a17ca00ec13d02b6284466b801109122f6c0c081cd236619641c38c150ece171c26e92de8023056c09e8b151422335c61085e5216a2eb4297817b0d4a2dac146821f023e0044018818d1856135c00e86d50c1618448f8813702b20b8c06d83e8803b10b4062850701b613a436e801c806312242a18a1117b6046c1e2809b03022c540e6801f06be0e6415885b51b1a34dc6e180cf01ae4354038806f035a00c410b411f843e28445ed811b078a335c6108c33027614ec266811f17420cd4615411f87320ac408f413d82b6284466b81e107ae0edc85a817b0d4a04f438a8642827b0edc2a190b5014e2eb4297817b027a040c8f4822d23e209242b08483089d04f658a8c2116d60a342f290b5013606040e68399027909de6198a110dd61334271904c823f199408f84cd07ce1da43b686ef0f7a13dc252427587620e6c17d42318122007c5d690b50422086c13481e383c6107a112c3630e05079e30a80c705460c020e6cba1061a2a120e2c3b10701068e1f1910f07822e320c7c4cb07f9058e32c809282b7066c1ed8006817b0e541bf401f876e14bc97e801e812b197c92e8ce680d705cc2578178808305dc10c84bf06d9001e0078007002631c4639804100d631d405e816317de056c5bd8095024d058e05e8163011e2dea0b1c819104e41c493d8c6080d7010405e8c73008201ac5f78c7102b64b445bd415b98420a3c8c98c6080d7023c03580bd976a18c4093406b984231c45bd828f077e01ac0a2825a80d731c45bd828f0e72146412d4041984231c46398b290bea2df4148804118ea1ba47f5806b17de02f41518b7a80d730846388b2905223fac09382a3165230846388b7b23ee02441aa806b176901066388c2118e62ca41df829116fa01045f7815b176a30841df8c73072e0cfc9608cb9024d056e14883390d12318205ecc2105220efc10f812700d22ed48428abb0a32026c248917e80d30e5c19c83fb175d010661083bf024e2ca46108c7118e61bb41f68bb506aa0712009c00700264a640934013800e003c0208b2900262fbc6388c21077e0cfc03481da8027049c85a8bad047a09a406180128083001c0208bef16f63084594839518e2003c27d80698f021d740938bad182603ac630832317690106003800f0b26049a009c2a30449001e0348007002630f461d800f0082219c40a906f0bc214a429e838922b217ec5b580c7017a068c1ea815a817b004c0348c3b0a7a001c61e800f0082456436285e10a520e24433881520de1c4c2fe86010bf620743d386e90bea02f20add2c517b502f65b580c71dfe24d404882a3050e3aa41408c150136013c0ec845d08b62f6c226840b0cce02f438c845680830e741d183a117422a9c3188b14802701a4003800f002601040ad8095091d056e2fa8b7d04fa2cf2020c041012a11842948411102a41bc389808f032e198454b40958766)) (q (ReplayFast.packedGroup 6 0x440c98c8b48835b4b545ad4179899e06ba0bbc107157608f4969415b82b605dc0d68178835f147c2dd41ad8d5a068a0bcc17702b6067c29b819914d218c42ba8b6709de2b920bbc15b02f205dc0d1d217031b1f743714177982606640bb84d114dd05de0cc8c13074a05dc98c8a6682ef304c1ac873d033229dc0bb870682f3056c0cf819916da304c53441778a4205da0adc15b033a274a0adc15b033a278429b8199134605e43d8800b16f227944ee8187a5ae4b520bcc3a5061a276c4f185bf13b1056e0cf815a82ef146c537415b833a27520acc19d13e1053e32f855e826f0a3409b414d89a22a8a0a1c77717a904f61a08d1e8267197c099411f867e047a09bc5350c0a179485741338c0a1b1a094c32106f21c2456a411f8cca03ca08bc6690e1247942a5410f85ae0b640d880eb04361c040bc410d85620f0c8b0920081730ac41cc878101721d7487240f786561dbc89540cf822e09fa05cc69d0efe1e043b89071046902760949058807f087c2f1869d007e0b141198030807f1a7498882c71b320902003c2ad000e00fc151809d00221ba40038289055202e45be8e2f01ee0d0c58a8c2116d630fc61e80cf07324bbc10f83cb0ba103de0088b7d01ee2ca46398c210b3a2dec3c781a3043e0fec3c040f780222df400380f7073a14a435a8815104241bc3c381a316d630ec40c8c3e819f2c540678c20813b0ab4154809c81ef066c61e409d80222df40038141013a03dc3768e23200d03de0088b7d000e050404e82090dda0d7c75490f902ba072a06dcea102ba4112067cb6b187a087c28440bb831214c205cc2a90be9027615480110be901c662b900c802702bc4d4401180e202743ed809d00e20044009814125320aac1da81bd06ae0c742ca80af01720ae408740b986ae0aac7ee837d20d901c60089299002605048ea80bb00224a6400980b91ade476403840bb8176136c00840bb80224a6400991170176004494c801301b6065406740db802602e400892991add033e56d8a730c0a047a05dc011013a0aac1da9312817300443cd809c816b050466d409d8026050404e8cda813f077c04140138022004c155800f013e0fcc1ac8146813f004c007809f00220aac15f906a813f00441da8013001e4c74009800f0176004494c809b076a027c05a8adb180a2f24158833d029a31ea05ac0110172004c00780bb01b643442cb81c103620ee41be835d015e02a404d83b5013e4a6415580cf0c0a02443628011076a14f440c882710521d743b590bf0df603dc09984ff09fa346c05a8bb5177a34fc5e181d30cfe2ea425e85c7081242a42ad901e816b1984362833d021a02d43228417159504ce330809100220ed43618639021a04cc0e98177097e163c5d44133978615cc123410d85620cf416d93050d2d03de4138721172a2a5c8d78bf681b7004415585ed04a203da067ca7316c22d5406782b101b503de1ae8091029d02ee00883b50026003c98e8013001e02ec2e48010817700442ed85ed0d7600441da8013001e027c05c86a5017630145e482b1067a42440868c848177003c00980b900224a641da809f01ee29cc5b080cf16aa2dcc15885c701762e1207bc011076a027c35280f7021b14fc06082ab06ba024406f814f018a119c0df87de81ef18141e58cff048e1b242e38303105502e605c800f0022004c15580f701f30d6483582bf07e503de00882ab052a03dc04d929915be30245e682b1067a053463f40f780220aac07b8359063a0fca07bc01105560a546048bcd067a0ac400882ab052a2f34645929915be31642e38c7f01770bcc97185768173004400783b50026027e15591ee813b4a640084097817e2c3a023c1971509010e0cb8ad2807f066c5d040118022010c6028b3d008e02746098adb073e00fc645815b1876270c5c483cb043e0d640a0869f07562614156809100fe0dec330871318f6209c414882d0a4e1c8437790bf0df61cbc1598d3f190a09d462a867f21c6027c1848437016e02ec05c80df0136370404b853f18e2061c23a840901f2156c2188e90813f31ec62a867f21c61c7426a8698813b00445218047002200fc645815b18760ab41ab8043180a0a845c483410cc21c4c08d8829105a1dac3978319086e09bc13180b4808f056c0088c3b008e2cf45e48399007e322c1d5931d26322e240868c04808f00445e48a43007e322c0ad8c3b07564c648ec8c048087056c00880d7187500fe008815b18760c3456d83d30dc200fc5598ea6807f00440ad870d18750046008804307564c7401f4043807e00441d5835d055a4c6439e83eb06f6010c60980f7008e2bb45848a5d16662064330882710521e8c3d6879d0df6149c45d81411652091c2e384d50812111c34984450c72015417e80eb091a13d423e8459013e027421840478756304c98c804716c229cc5c286610e26209c3d18b7b0bca02843df4047855a0d741f583b901220a3402340f796822e3456f8c7f18ea1794050801d0e9a1df46618c58819f2d5419e8b60808700fc008835d055a08c41d583eb07721cf498c80430122033c07b8af915da2c2452e853d03da206207bc28d16aa2d845398b7b05620cf405080db829a2e12067c0cf15f22bb45848605067a198405a40cf808e2d545b08a7316f60cf42f280a11f6e3acc1f4831b029d011e10f829a8087) (q (ReplayFast.packedGroup 6 0xac4299833d098e1994086831709ee42f20adc33d05620bd20a7d2790ed9036606c8bea82870a2c12d413383262fea04ac09524f62054837870919ce2d7204acb7f012a2fca080c35516050366263833d08690256322833d012901962608064812f01ac28d851d012e0674512409780d614648428097033e48e41048616812f025c16180e502b601ac28c90850a8a146c29084ed09d62964568821f19ce070432f8829051a181485f8ef901b1025e03589c30a3242140cf861680fb031c06f406b8a6e06740cf806b026601f44e08a150016282c26484ee80fb04040a18133033e14dc03e8163033e04cc0a18537020201f40b0809680fb12fc03e4097833e01ac04b813302022c44973814e82c72c4c2778c1c82c30e8458d4101828604cc035819f04e604045ef414f858618ac0ea4101833e30bc29b81e1020230da0a1c13300d607fc0cc819f15560e845518199033e14dc931881f0f66166a099c7dd012d030e0cc8ace812f025c035819f033a030c4e08a15142e283400583a1039618fc19340c380d6025c061813304e6067c2fa81e1029e19e40a180fd185a2c4c2f18c2e828717d41e68537029e19e436580fd104e41c40a18117186e128c61a413380d6025c0cf853718862c64613862909dd030e04b819f03322ab40ff806b15560e8416180c301ca1e2c19340c3833e06640358cdb0186209c838875b2455030e96292d50e262a340b18aa4812f0b0c0d681ef00d70b0c099806b175a304c85a810302ae058406182a324b501ae0998209033e066455182c3012e056c099820903fe01ac0cc819f155248ac146821f079211e4263819f033214dc2f292ff0f921f3c2a1874f0f6e1bf469f86251a8e2a342fd83d70dbe19642a584a10322068a04bc1330412025c03541019a7e430c97f409799b6067c0cc853725fe1f2405f87b71a7e2a32035c2090332067c66d82c303aa2a9404882a306b60f6430a91b3012e032c080806a84130b0c39e86e106b249c40ab4117824a045a099c133033e067429b8209175a304c85a80eb1416285c0058a0d1aba026c0e5826d879a131496a8589105a114c3eb42098266067c0cc8aad0a6e05340c382c303aa336c0cf81990e0e02fc5464133858604cc0d6c2a102ad04ce16189c302b608246098199098e06b45688133159906b61048c13035a0ec41364277a6320de2136c199098e0b0c4e1815b0a6e09b40c38ae084db087c0cc8537051a08a467386051052036485f8191188d08a629b85470f924c643db8d3f1539082616182a101c906b60ce8199058608a40ab89a105e206b409d8679137e272413684e3041108a61d881990586304c1ac8a6322ea056c0728ce7105242fc52c8d3f03874c6452840bf85460d6c15b81d916e234940e18023017e08a428a41e9953607a41bc42758dee2cba03ec07d245109ce1a7817684db131c2b5426b89a22962110c4d10441092e2688b1284930f5414f822302f617a2122c3cd078a281a11ac6130cde100a119d289065e109c2128414845b0e942b7415781ca055c05141df898e061a0abc49705d6138c0ce8157045a077c37181cd027619e47a49053024a4512116c19d02ae08b40cc8231935e06644dc92d5105a1ecc29992fe845b125c17584e3079206740ab81df25321fd409d86790412281c4fd89bf026e280a104c12524a9077e24b82eb0a66067c50b9275030d055e3ee819f033a055c93a8a0b141a0ebc0bd8533142616fc97f8a150f921f2c85a8bad0f6e1eb40758d3f212627dc31c91e9049211ca0e6c3a504f1068e3a9827081f306740cc89b081cb03940ea80a3033a06640d182ab039a18c48358ad507a62b64190882720e203e40ef836f15ad03e615580f8839b0e9451e89b1253228c451385bf147d068e0ce8199039a068c0ce8199039a0d641e48c130e7a296c56a8ad9026e2afa0e6c3c90a6e27244d88a27039a28fc2c584ee839b289c51e89c9061a04dc52041c58b7e28c2072c1d5014608b407283590fba073410481c4839b03941ac83a5046207160cc87dd01ca0d6405683a5039a071457082ad01ca066428e91970e0e0de20e6c1990a6e073453185b914b107360cc83c90a6e04dc1468ad1112e134497f81cd26322a72118c2ab251a0afc1f5422d83aa028c00581990a6e1f741168ac3158e206441687b325fe2af2116c3590159088626c8b1c815b480c0838abb014e02b40b081d3010a05ca10bca9314a20de40bc8a8e84130aac68141ef8dc6485a0f6c815103a1dc43a582af194209120f3c19d144d077e28f83f883bb178c1d0848483ab028c0cf81d5186a06640f38aa883ab07540ce8199141e2a941d78c131852307c2df8c3683ab07740f381df03ce055c29b81991556049c27781d483cf002c0f0d203020e2aec05680a702c2074c042921883bb06b40ee81df833205320eec1ad02ae185c29b819910ee2a8c09385470f9241bc1908aad0a0a2a340e6828d03ab0aec52941cd8f921f3c3d982210f3e1bf40e685670b86117c3ca82470b8e1024223844500aa10aa0e6c63b08f6197415a862c8397067450741c589a22b320e0c5210a362b320d6cc130015028e0ad819f169606645328b4f01462d4c5a8853725ce4bfc5ac87c9061a41bc0d640a382b6067c5a5819914ca2d3c5ab8b51075214dc2df92ff16b21f24051906f16b6) (ReplayFast.packedGroup 6 0x362053c01b011a066452c401f8036023459a853700b2066452c830d164a2ce4110851d0a8e1c1c04287c9003e41bc2be8aea811b14dc00d80c3011a029c1858b42814f029c02c808d012e17e406183a90036134407b86450d8a16f43718e59021d03de02c8645035e03da087cb0d0b7e2c1207bc5f50dc609d482f408d814e006c5d690b501d6026c0468b2b04022c82046c01b044203dc1e680a700b242d404d8bad01d6030c28d801b0c8a16f4954801f0a360234123820115d1007e5d690b504d203fc16f830d1e320ea415291750b2205940b7801f160d03de0538059216a026c5d680eb061a006c59782011645030e05380590752006c04b8afb15ea16fc57e8bad216a03ac04d827c814f006c05380c3033214dc00d826b096e2982061c01b014e01641d580c30332016400d826b0c8a16f40e140c38332006c02c91b514c5029e04b8199149d021629b81de80e705b40c88f508037486c00d401f8cd614fc216847e8037016404283d30582007c1d08059010a0f4c00d82ad06ba02441f583730d9a01cc3208ba710361d7c37d80f70a6e066410b4073803e025c29b8199014d007e02c808507a60b04042801b00b2043c02c801f010a025c039853724720ab41ae80910a8e0e643e587cd0eba04a437d80f70c8a030a094d071033207a2087c3530d9a0dcc98c407387a60b0403940f7867a0ac4087405b95022a2c02d9262810b007c0f78058803f01648da8059012e03dc00f90b5175a09a404282ad06ba08440f1821a81ef01641d580f70252066402c8ae1159a19142de8276825303dc29b8059075604a428e81990bca04b438387e726324c74533412d87562b443229217055a0d7498c931d153a29dc19e828d263d04a607b8059075604a40cc812d02664c64549413383320e6429b82b10eaa4c74537412d80b20eac98c86450b7a146c0cc8059025a0234533412d87564c72094c199158d03de02c809701ee066454340f781ee066454040f78756146c09481990e0e03dc53c412983322a2a046c535011903de29a835322ea02340514095812a320c5fd81250265025629b851d01ee061c606401b80b202540d78059003607ba04ac01b012a147404b81290a6e066409684ef0a8e2b5c3e587ad02c22ae2096c4ef159d04a629b819909de2a2200dc0590756025404b8129061a2eb485a853701d6026c096801b02c631e464386450b7a1fd4600416380b20c340b18c8125aa20a43b5832b0fea2fe20b1c0f70fea07f200dc3990a3a179400d85470fae1f2c416876d0f461eb422e84f502c60b3c98e8b8282c7238c3fa8178825b14740968bc5177e09b45e7412d8a3a17942a387d70f9220b43db812d178e1c1c3fa8b92825b4b545e087f51a7e2e62094c0590756025428e8537033204b42a387c9242e4c6498e906f0dc229c40948ad8825b14dc1d5851d0a8e1f2483792d5236a066428e822915a1025602c812d02c6025c2fa80951766317c6358c6d0946191c2fc80d9a0be06bc371409580b2025c0c5809518ca1fd406c409580b203dc04a81af87a60b0204ac3a90dc60ffc72c809517e9062e29b8bb7035e2ee20b1c059025a2eb4075830d02c6062c62f8c6f0c8a16f43fa8bec8317062c63392d510521dac19587f517d5062e28d80f711c61eac83792d50fea2fd20b1c09700b20c343fa818a825b06640b18537025a2b540d78ad6825b058c04b812d0a6e48e43788ac483172e445d88bb3022e2eea0b1c19902c505e619592d517f9058e0b1805907564c640bc8a9315920cf4158810d212229bc16e8ad082f346d4322817915b216f454a417981ee2a420b1c097025b066453f40a795022a1c0bc8a7c80e70664544405980b2067c5898537012e2bc412584b7162e067c02c8b1102c62eb485a80eb013608041234059833e016403983670a6e13ba039c0590a3e067c29b8b4d183901660cf807300b2025c0c5407380b2067c0b18097175a42d41b380eb013609a412382010a6e2e7c1cc8c2d0a3a151c3e786fd0bca006c2e38d470c422da4144859880b301640cf8163184a14dc5d68f19216a03ac0538269048e074c04b8b9d183a19141b39275184604b42e385410a8e1f2c3e687ad0df61f4c349857708ee196419b833d097a01cc5ea40f78c8a0cf407b418b8bea1bb40c585f9070a417a02cc059048d0586322917080b3067c29b809702c6016428e92290a8e1f3437d87cf0dfa1f248378161186e062c62092d51a8e310c14681e082c3067c0b18097003e2eb485a80eb013609a41008c29185a2e7c2f281611a8e084c5eb4059973a309460f8bad216a49d460e80eb11c61eac3b3832b17aa08f426f80588317179c0c5427d812e2bdc1008af284f304c484042018a3a102426782790f96151c27984f1040109e63d187ad0609084e144863284130eec96d41e18c562db20c9c64724f6446424a41638332067c5508aa902c6031c5348a53051a179428e8537048e05340c9410d824a04320e0c14d0a8d06b6048843e8347136453e41938a8e1f3c37e8d4682c7025c0b181ff033e185c29b819915462aa40c98a69079248ac0a6821f051a151c3e581a3048d064e0cf819915522a8c29b81ff2456179497f87cb0f46064a0d1c5e50f5a1e8c109840909ea13e4165848a8327143c1434163833e066453d4161867a19940c7410d8786))))) (q (q (q (ReplayFast.packedGroup 6 0x30ea0e8c00b15f1072e0058bb48393002c4f741c580162e820e1c00b179507060058a3a835f002c50041a98016290a0d1c00b1365067e0058a44833b002c584419980162cfa0c9c00b1651063e0058b148317002c59e418780162cca0b0c00b14b9056e0058aa682b3002c56f415780162b020a7c00b1509051e0058aca826f002c5bd4133801629ca08fc00b170d04660058b88822f002c5b54115801631c2087c00b18f504360058c04820b002c61f40f98016322a073c00b18e903760058c8c81af002c5c640c980162d02047c00b179102260048015109d016e0f2847121b1011e0058c3c806b0d7400a8089025e0452008c00b006a2a9c619800b1742004461e909b0392206a021c5ab026500d601a800b0022011c0cb800b15ba0efc1f68ada806b016c0218047006a029c064819715b2296c1df808f051e4b44538408f868a1a24564405b8016029c2308043014e1bb40cb800b000e2974565809d023e0a3c54b808f14e5010e0cb80a8806b029c021803500b503260cb8ad6806b00d40cb80c380162b4a01ac34507260f0432f853905de4abc01a8827105241c437d80c3032e2b3a061c6410d62187c34a405b814e016a021c0a7008e002c021800b078214e401a80a91bca31f2054c00b15b5011e005804680b702a4362865f032e2a241cb805a8153065c54140a780160042051c00b15f2460c59f4071801617e4038409f801630541a28ba88133041407f8098813b002c31b40978a761a742928450812b002c615408580162ef2039c641068a3c0c039900c80c311e4261806080d7002c3e2927b0a523182032c00b028d01662d883308037087c377400b80b2006c005819d00d628fc0878a3d00ca025407c406b80b201940ce801b014e01ac1d4809f012e02144f540978036067402c80c3012e0192042c9f3014627c2035c0a70332021400d819d00b2030c29b809d134a4b4403540a78332019402c801b033a02a404f89eb13e627c44d283a9014716fc4f6409f8036016404f801b033a016406185370de2006c0ce8059018601940a787f51409027e0cc819d018614dc04e408580b2019400d800b033a021408780f9147e28f404ac3a90389021602c86e3003606740618065013e0ffc0548095010a27d204ac0590dc601941ff83a92632025204bc29d00d5025600d819d00b202a404b800b228e19e42fc82eb09c60254320904e812f030c4f58a2f0ce228b202cc0651012019400d800b033a025c0878a4101ae27fc02c8246812f019405182a5033a006c04f9299012e0fdc0538a2f13ea281c28e814e814f006c0ce806501460a9404f83f7228e4a6404b83ab22ea0cdc38988290df6029c0c78246814f06740ac81d11405028e051801b033a029c122800b13ba043c07c8a41147a4a6409b89c88147029c00d80a9033a027c94c80a313b227ac5178a2b13f60fd44e240a3833a02a4051819d030e27d44e8810d140d029e06b80648147147404289e4813f06640ce823080cb027c051862b003606740cf8cdb02ae028c04f83d900ca025c4f38a0b0a3a029c0a789f6814f006c66d90b5013606740cf8a0b1426028c0ab809f07b20194151852f1e322eb44e085e50a3a05ec35380a708ba112430a85430a2e039c06440a7803606740cf8a0b02ae147429b87a30f961572032c17b0036088c05883b301ca01940c482e713cd028e00d854880cb006c94c80651429027e0ce801b033e282c0ab8187142d019600d80b10766062450680eb00c9027637889b681032f8430681a88037066400d40598a3a1364383404181be03fc04680808037010400d809d0bee1402020c01b013a4a641558295054e01641bc8ae1078a198488188290ed61bec04f80a3150e0ac419e815b062a04640e7835d01220102051c29515c2029c08b8acc813f4a64155829515c20a9c1bc910310521dac33083c52146115419b8a8705620c540e780c70825016629b801b013a4a64153809f0146037428e816106ba024402c8a67103220b43d992ff152501660ad80590e0d058604e80a3003614dc94c82ab052a0a9c54e833d15a2191426892ff0f9a1bec0a6d1250d35037600d809d25320aac14a82a7074e29b45488ac71032198419e88290df60d7404890d106fa1b4c557926b0cfe1c7434c40a38036027c29b92990146037428e814d103220b43d985470346131c053414d8036027494c82ab052a0aec54540dd857629fa04fc01b2516027604e8419003502760cf818b2456037400d8161154a05340c983d70c8619cc30882a901220d543ac8571013a027a0c9c18b033e2a349158aa90a6e14742a387cd0df62a8c19e86450d36171c54f41618a6e147426385470f961eb45518161153d053e29b84c7029e0caa0c5c19f00360aec53d4179872e4b0a06ed22b0a3a067c5548537155a03740bc8a69064220b43d981c082f3147400d814d0a8e1c1c3e58a8d20e205e206ec19f2456062c552801b01ba29ea0c5caad030f14740424179a11e136c55540dd81ba07520b1c525032500d6261803482af002c0e5413387aa313a096c525259104a61c98208821f002c0f340f78f423132072c29f0c9d030e2c6800e8183028c5aa40a98586055a053c2c301c9023605480c080b30464657401f8466091a00dc01b011a025c57b8059166a007c59b80a70bea2c942f085f90c82) (ReplayFast.packedGroup 6 0x4341e283d9039e029c19b835b06ba023c37682b10db6196418a876920e2073207cc1cf03c203e408e804b066e025c086866501e60c640ea876906b241c40c140f9812e049408640b580d2046407c804b016a033e1ad808e816b047404b810d0d0a14a408a40ad86ba012a034c0f9023a029c0258097021a01a41ac82ad07a21b8c04790c91bb602a2034c0f9023a025c08681d506d2043a025c06900960a8c08c404b812e043405681d5077601a4003804b01520ebc083404b809602b6156806880eb0f6409f80ce80d302b40348074815b02d4047806903aa05040c080ad01e2078205ac06903aa04741cb869d012e04341dd82b10672012c05480b50316073440a881b10421d7c3c381290ee21f0c323810e816b047404b810d01620ecc0c480b5021d01a60348097021a0f4c25987f1048a02a41d1906b011e0ac484d8641067a371c40d80eb0ebe1bec98081b10122074c380821a8307060c0474069823a03e403481e1012e0434006818b0c1e0452034c097021a03e40348075015a023c87e81cd823a060e93d810e80d301a408c82ad07a2059a034c069014e0a24006818b0516340c0ea406982ee029c0ea8097021a03e41e38245001a062c10f8075015a023c14d806882ef027c3ed8064812f04740f680a9012e05dc1e781950352060c047800707d6059c1b986cd2136078440d87af087a043a0c1c1ed015206540d481770356046408e852d012e0f3c867818b043e0e8405382b7039a0e9490786e3051214140f0810f20fe18fc40d881d0f5e1d2c84980eb030608fa0f6c7f502ef029c04b81d50dda01d40cd8197035203c40bb81e1011e43e41a2813c839b025c0e6817700e9025e04b83550351025e04b819b03a9025e04b834b06a606a41e780a7000e1b8c0ca90c90151025e04b835103a9025e05383db03da066c0d486ed21f2025c0f041ed869e066c0d441d386ba4ba20e3c195001d06ae1a883d1054a0fac1ba83f0831b06540cf417d85a6138c7a24175832a053a0b6c5a3239105a606682288107020c0f740f581ea02120b2c2b100610546066810e827b1b9c0384039814e00e2097c3ad04ae138412940e181c20cb2096c53d22b1041e08e869d014e045455d81070c62026c14d818b043e4bbc1d081ec8257066c095819b025a075205dc4d7017504b6053818c82571f6c0ea41238336003a079c0f30246065c0cd89b4824705040cb80f081e706040cd80f1877e0f6c05481a9014e1bb41228097157618c408a809b031611bc31380f90cae046204bc0a7048a0e5c1ed86ed0496023c1a28641021e01c42fc8479098601840798525090e03c404b90510cb6198c40d816d0f5e04547a8848b089a112c091840e823b029c122410981d2063c147826c81ff011c147826881d30a34148811681770d0405d40c5814e066205dc661078e18fc09e8ca7044a201205ac0eb025902be8a58712813f029c3714099a3861aba045cf0b02a239d2041c26904620334060407d801e00d601a80a70dce0d241a381c5028209f40af80b5049a0a6c2fa84e9209500d60a0827d06920d1c0e283d7014e1bb41b580a70dda43e40f184cd03aa011c0a084e3012a384c31f9051016a09341d7818f23d2178c2eb880f2095005605386ec801b00d400682a9002a0aec00840758152012e0cb81d4801b02441548015001200340b990f7006a029c37682bb053a17e404e807120620f8404f812708120252006c009011a029c0e980af001a001c0848cab038e0b34400400d811a00240e9808b015e04c401a80a7001a0106376828700e100d615583a700120fac1e98023814e340a00ac4e501220052004c35b05520024048835d0022139400ac0b1076601040c440138232178409b4009811a00240e982a9037e05a4095812f02ca0052006c3ad0026071c88e8d2880130aa4048853f014e00240ba800d085a118c236811d013214c400285c4801b024400480bb0a7e12d425c8481001a008c12b80d10ca9008e1708214801b14fc25a848109720c7c006808300fa4542006c53f096a13fc39c817506b64822004c0bb012202340b7800d023a0054062807501be02c4004841d014e07e4004835b006a0b1200ac0830046095c3f4804a801b14fc053800d002a12045d284b104aa03a41bd82c10ca643bc06a80d10a6205f423282830a2502ee048853f014e00040d5801501fe094412780df08ce1bd42e2816f017506ae04881ab023b10b4236811c8357024404681ab018a07ac03a40ff811a03fc0d5c1bf004503fe0d583770a7e029c240825902de03fc298850d08c6145a12cc481001a06ac87183770122029c5d280e902ea0dcc12c8205016214c4253835d058b1bb4172824684ab12045d280e906e60952160c37319e10afe159804685730efc15ac39725810ace0cb82328017002c6fa40078016001a007c00b001d0a9e00586ce853f002c254429d8016315a14dc00b16f90a1e0058e1a84fb002c244427780162ffa13ac00b139509b60058aec84d7002c4ef426980162e2a125c00b130909160058c88847b002c639423380162b72118c00b16c108a60058a968443002c5f7421780162f6a109c00b180d08260058c608403002c51941fd80162fda0f7c00b170907a60058c7c83cf002c59d41e5801631a20f1c00b186507860058c8483bf002c61041d58016)) (q (ReplayFast.packedGroup 6 0x17e2d4805f034a15e40db85cd0e6241e4033865d03ad018e07c807905c2039c7338e711cea017c2d4803d1cde44d471f8063036d039e2d680f5005219447e040cf9faa1a0c7eb40978b5e01e410781f9012e399c8d38e6f006e15fc2368e450b9616042c18e751cf200842358e76804306942d180f10b9a1cec3a180212415025e0fc8029012e469c7c44097812e00a403c81a5234e16bc91e8fc90d063f2c2e585811f8a154c23681f90ac6041c0078ee106b60d548a18fc70502168c078826f0b9a1d0c0108b50812f00a48d38fcc80f3033c7ad80791cbe03cc07a80291eba3d648d38f5680f3033c7ad80791eb201dc7ae803d23c23d5a03cc0791eba033c7ad820f1eaa057c04b4079819e3d6c03c8f57097647aa067c4e90206397c0b880cf1eba039c7ab81bb1eb20ccc8b140e789d2040c72f81711eaa033c0738f5c8207033c7ae804905323d647ab8daf1ec2106c2558102821f0d4437541038d023d8a073d16b0d1e3d82067c0cf1cbe024427440cf819e3d6466c90f11ead033e2d790ef1ebe3d9405ec0a708d211ac14d86e3001a165c27384ab0dbd01860c980bd00c2088406780e702ae18c409140e78342003400740cf8396190419f80cf02ae0ecc39c80b10a32180a067c3db0302049a030c193017a01841ed812680c309341d980b10d5a0f6c0e583450c82066c00787390312146410480eb00c24a7c0f282af06aa1b3409e40bd814e08f2039c073017a099c1318f26817b3b241328ece80e73c84798826f1d95001e03980cf017a001c05383db057e066c139819e819f029c154829b00e602f40038103054609cc0878525019e0f6c053917f103a049c3a581970266002437681dd01ce0f5c1b585fb061d040e0538073021e0aa414d852507b60a2403e82b8819f01cc05e800705520f6c0cd81ff04e609d2039c2a9023a029c03982ad008d01ce15480a70536002400380bd021e14941d086b5103a1d2c0678273020601cc97a40e781ce00740ac40cf819e040e15682a3022d033e15480a70536043c29283a10d6a20743a5800925ea033c039c2ad00e5033e00383af0552029c14d810f0a4a0e8435a881d0e9600241c581b1001e206c3d780bd03ba0ab415b8105069a01b417d812b05f102f6156810f000e029c154812502520f24004829b0206047c0ed80bd0f02026c83880cf057e2aec091411f8552001c08782ad024a04a408180a7023e0cfc109411f872a029c14d8525032e047c0cd809b001e2aec19f82288207029c2fa829b0012011c0ef852507421ad440e874b003a4bd40ad809b1576003c01a8102825703ac31c828503c5040e1d7870f0312040c31f84d70dda417c825880b200d04a609282ad021e029c1548009054609a408b83bf046214941d0833f01ad049615482ad033a002408782a9018a14940c783bf03260a242f0833f0569047e2e986b4823b0ab40c7410f855a0a8c00382a9014e07a40c381ef012a082408786270336026c55d800e82330b4c07c81c0822b0e8c1d08160821f065c0a340a38d5a0034051410d888a091a083c4dd048d03ee206824681f3132c12340f58872091a079c443048d03861eb80e081130ecc04440ab814e02aa078c05702d9035615480d4807f0e8401f40d78212178c960407180e20302067c0090fc20a6c2498208816b098424d84991e6902b67958261093a3f5a054cf3f20223a5481b83111f45025e048800e80d301a4134408f89a6023c75782391d7d023e11b823b1eed020e07b84e90bf2044414e8f150017002c0d181c901f60802005c00b01ea053a038c069022e02b41618069022e0d1432080a90d6620543b386ad0106047c195823106aa1bb4038408380d2045c05483bf04b61904359881b0ebe20541a2808f073a1a74006826d0f861dc415782b1084208c2034c08f010609ac034921681070b0c04b86ad0105025e156808f012e09ac03491e2812f06543fa8132811f02d4099808f032a09aa047c09701ae02d4099909b102a41bc9628231079e0b0c003835323de0dcc3888713011e047a05cc197022d02d606b8097075204dc2948dd1263208c204bc117012e02b60cd826a812f025c054c52503dd025e1618117068a035c3568dd104620d5409e406980120d7415683d30fe204cc3708269001a09b43e3881b0ebe01fc0608097046201a415882f303dd025e370826907a601fc06082ad06ba0fac1b980090fe204cc006826d0f8e206c3d786cd023e10f40f74013802609a2047c1311e4901ce15381de80df0e5c1d0818e80d708a4330815880d308c419e80c08097015c83c816c801304740258097021a00240a881a88097023c004812b0351002604b810d00e6023c1588007023a002405483a3016a01ac34e806f00d20f641e2827f043a1dc46f640098096033c08780ad01720464025800903aa025c08683c3023a14940a1818a8173060405a80a7028202b40ea86ed01e201a45f081e0816b01bc30a806880e70d6c025406f8232012c0678097021a047402583370c820d740ea806f078602e4176406f8012062a035c11d014e012c04b80b501f2432c1ad835d012207c40f581f9011e075437680f303c201ac101827b0b6e17e40378073097101ae04b810d00960d6c04782b101f204641e181cf023a0cdc32c83150ed241c403540f9812e012c05a80f90a82) (ReplayFast.packedGroup 6 0x108c2e0810d20361e748ce87f900123cec6698620800700f40278025002607e42c385850a9e000c02b802b00aa069c0a081490e6241e402e8813256a12b480e8f990b4e1a8202ecf231e721a8427385a709563cf202bcf6d233a064478e4003807a013c012801303f2161c2c2815d00aa3d4c2358f710b46000c57f4055805602940d3403d804a11b400981f9041e161c2c285811cc239a47458e470472015c436846b1d1900ce2359024804b004c10785870b0a16042a9803d00aa00947b590151d0a00ac02981a70e6e1c2c03f80250b0a00f41078e850aa616042c3801300aa40547b5802b034e1cdc3858053041e3a1403d815d09d24042012c0130b021614107803d00e63a2c2c38e610472160c74780e90aa601542b680090c363a3403b8e91004a1a0c7434025841e3a3c2d484711c8e1a8439d874121c21e640199105036a017472780250586395c0b7867c80e700f42c2858101ea02a480d807301d102a605380130012186c07485530b0216142c3803d00aa1bb4371835701523dc403b847123663b4c13180628153002430d85850b0600ac0d3873120f2295c14e80a881d300f410785851d26405c2c08585007a40ac01e85870b0a3dcc2a985810b0a161c009803d00aa00ac0d3873120f2167c52b8ef108e240ba054ceef08e240b202ac1f9041e3e6c7348f530056069c398873722121c2c7d081f91f2e083c73480f51f320154004861b1f3a01dc2388f9f1db21694802842b028248ba047c61b001101fe0a0807a80ef450c368810e80bf186c2e682650b461822009c5870416083c2c2801308da017c0608073802a0d74274405f80be023c7e7401380e60d5c1ae8587041607e410785850b02004c05386e32466018c274805f1f4a39cc7e1846b19b23f3a039c20b03f2083c2c28581002a004e060846b014e004a025c07306ae160405382c3001203ec0fc820b041e161c2c2856d0dda02a47c081071f5e06e4236846b0e623bfc025905a80e701dc01e80a700fe01ca065ce4900523bd2039c46d03f2082c216853f08d60a0406586ed23fe0d7403190ed1026003c039814b1f49032e032806880ff082c053868701620034041403d814e00f4105829b0d0e02c400681c7003500f610785850b02029c08386ed06ba13a401e4077814e00242c385850b02153c2a9807700fe1b9433a80cb041602a2065c1f90416083c0838ea91f5e3fac7c080fd21664ad423580cb1e9e03a4188407f801201dc03f403d82063a6401e8e9e80ff082c10785850b02153c2a986ed00fe003c1aa867b0152041c23584690dad02a614d85e10d0e011c05882b280ff1bb40a082d309ce412c7f085e10cae03fa03bc00903f2083c2c385850b02153c2a9835d06a2003c33d813b09ce0b4c14f8f491e823c7c72d86e307ca179466c85430dbe11ac0544049a54a01fa00fc01f2346044c079807700923a7a079ce9901e640d2089cea1208a03d481c41079d52410466c902a81af14f406b41038052336481a40d7867e198439340c3880a336a05fccd91d0502be04a86a303bd01a6034800880e301c4134406b801a336a034c29b0bea04247f5401d814e011c220881d0e96003400e818e807f065400d4023832e006e00d8161001a01aa00dc03f029e008c114806b017e04cc0ab801b014e01a40ac815b04660e54096800880d7006c66d4069803601a409980a70c5501a600d815b077a097c0538233072a08bc0048069066e051406b4069807e053c05382330012178c003801b02b60a2c011822907ae08bc3768fbf1fd601f4048836b026a42c4401403f8012006c0ad80a7156e08ca011c1130012006c0ad833f0bc6006c0ad82910776051415a401b855a041c011800b0046053c00d829500d204cc006816106ba00fa011d1810037006c19b80228037041c114801b014e08cc1b181590a7a48d4413907124c6051a00dc11302b214f434f8107045201a409983c300d648d441388290ed60c5c05781a3001a058408a801a80d301a408e815880d3041c11482a1029e0ac408980690206206c37d875f102a1d9c19e864106560b6406192430012047c0d181550299047e08980690206206c3af810704520a840a782b105ae06c4410869d078a1dec156800d02c21f0c1ae80911f7648f410d411d820e08a408990fd020501a608982ad07a2041c114836106c60e4408a83eb001a0cdc0d180af25a201a40ac4113814e08ca081c10302c2494c35692d10dc5041e0538107035604ca083c3cf06a2041c8678160820f0d4400383cf007e01fc0a7403f80120a3411985e3045e0f24161803f1f6e15548d488c48207355c0a340f98236084a073c0b10b4102be08d82288017029c00581af015e067a005c1750016039c14e81e903fa02140a283412575039e0ca81690465033e2b08797196d03067e68fd919b239f2057c2010c7e068c29681c900164a1204bc22307aa422c115408f9ce633647e1406180c2077a03cc113262901a603580ae80cf0d540ec8f4b0ae216b42d5830680c701a4060401385023fac0c2801280bf01e40d28097041e07e4031805f01ea00a47eb80cf1f163f042c185a7226a181c7ec8eb51fa648f42ac91b71fa2023c2bc81b70b9a0484398865d0875017e2b18e671ce239ec12186831cde39f473c8585226a181c91e8e3f1cee156402f91b71ce9))) (q (q (ReplayFast.packedGroup 6 0xd740ca82748053029c1ab8070803b002405380c5051a09a200cc02d000e029c00a80690002005401683370012029c00c80ff008e012c0144019800200b400c806b0b02081402a4019800e00740588018803b0cdc00d8009003a0efc09380b9051e012200ec01b0012045c0ef801d19b500b60008007005e0814019802d25b900ce0178009000e029c01f80c50066011c148801505363faa019c0a7007e00041ae819f032a006c1ff829b006500fe00080a700ae00fc00a82a103560d740ce802b04e900fe00183370b8200fc13a921706aa0d6c0ce803d03a2009c02c81e70cca0cac3b7869480b30f64040403f80b20ffc01f40598336063a02bc001040a000c0178009000e178c02b8feb1f0208dc76280070b9616ac068828080af00242f1803380060004017809f002a0d742e581ab046a139c14f811902763d02017c581014e00bc01991cd036500ce00380a701da155403a402f8b02001c053802f216217c42ea8bab00b100be053805b216e00f2000c00700661604108800100ae00bc02f8251049e06fc03080df007a19ac15e817e80bf029c076805e80c300bc00387170ae1017e00380a71a9236442aa85d500ea01662ab803c805f015c01780330d6e029c3748059255a01c402e800d00f900be02b8007042200cc2c0805904a24ab40df80df234611b4017405d800e40247df82651f2900be00a85cb006a00bc2d586d9050d016601980a70be9015e01980a700a617d202ac0a70bde089c06a4033800e00cc108404f800e029c31e83f28067001c053804f07e61b8c1e985430065013e02a80a7000e0054027806900fa195c033803c80ab161c0298015014e4ab402a8135008101561178061002a002400380a7007a008402d85290bc201c47d78feb051e09940e286ab0209014e00380a725e2433a028c0a7053900a60538028809f029c2fa829b200d01262948179001100f601e800f0042066c10b8105023602ec04a403d8042001c053800d0dce00242fa829b007a3fac14880488097001c0538fbf06b60272024c19d01920da40c3403d8042085c08281df2336063a011c0a70e3e17d414d90e3020d0086053804701ba0efc01181c3004200f400482130336067c00680c50522035a01ec0a70dd2011c003819b033e00342fa829b06aa1772011c0a7008e008c05386e9008e001c0cd819f0c6217d414d835b0bb900ae0cc81d1019a061a009c09100260d4c00391e323de0dcc366809e80270034053835500da1b9c00380130056024c034402b80da1b9c0038131013a04040848008802709e403686e7000e04c40b980eb097e12ac015813d013a004c1f08407038a02540b18046805709e4255806d0dce001c098817304e607fc15f801b21ee049c01780a1093e00ac0574037806a01642e54035800642a2019c0030ac9004e2fc829d002500be80080bf1ff900ae1f080c08053066c0cf4025816a02b2010c393073a011a002c4e901b5000e00280210b06161c00180070049008601080050b0e16142c08583005240ac82f8f81006e4904398873720f21c2c0158eff08da11c4083904120b608340fd8feb243e3eba015c02b1fd600bc083904103f63ebc2d486a0805f11ac82d80f11f5e07ec7548035200900ae10681f5020e3ebc23580f120b500a6010807d014e003414d4021800a000c2c385850b02160c2b6900d1ed23ff4803803700523efc10681f51d063e5466c900108da11ac7738021201100a67b480ef0e621fb401481fb1d063364800846b011e4022014cf9500be402423584710055009697d8064800b001404f80030b0e160c00380a7002a0f4c3f890cf004a0bfc0e98082804b029c14d8003000e1fc42c0858320da0a7408890470f1202440148ea4800b027c00180150dc20f4c00387f1219e14c400a80030b0e160c024809f002a1b8414d80050b0200bc26f84e9053a129c0488024805b0dc4932402ba0023e547b481f31dcd009e32080c4804b16042c1903d0f12336475240139d5a40c466c9042800700ac0138025002607e42c0846b0006099c1318faa8007009423681f9041611ac1408003009604da015c02d0056004c0138003004a07e410785870b06002430d80a70dda0f6c1ae8357006600f40148e62807b11ac7bc4033814e03bc11c87350eae0a4c13180f7053a3e9a016c013004e00b4027803300aa05042744033804a004c2c380090c3600cc2358f82806700942c38581017900b6012919d004e083c2c3802d0322394a016c003002608e402584e906ba0182015c02b004e000c012801303f2083c2c38e6d1cca03bc398907901e211ac755402b8006161c0148f7b0026000c01481f91f52009411c813908d64132013c003005600b4012846d002607e41078581004e3b74065919d1d9a052457f846b1df5009e001802b005a00a4012846d002607e42c380271da23b6c077919d0e6e3b2438580512359009e001802b005a00a4012846d0026161c2a7846b00664ad42568ed5004e3bda019c053007a3b5c0198ece807b014c30d8aff03360a5a019c14900a900ae001802508da004c0fc820f0b0e16047218e411c9203bc39887ed08d6017c7254003807a0094236801303f2161c2c2858100063b4c7758ed9047204e42358eec800700f4012801303f2161c2c2858100063dbc7cd802b00ae057457f803280af) (ReplayFast.packedGroup 5 0x45d40fb91250009005e00d81950005003e00e800f0002002400380a7053617d400b91251fc5005e00480a7051a018c014804e801f000c0a0804d001e029c006818f000600ac3fa819c801f029c0cc800d031e000c003920f030e067408d80bb0fba0322006c19b0007003c00180010012001c0538017001a0a6c2fa80151fd6416c30e9056802f003405385f50536000c0038039000600040048109035a185401e4003801e001c05392f3014e000c007800d0bea0a6c2fc829d01b1000e001800e8027000c66d401186ae013a001c007014e004497980110006004c1ba931c8027004400183d1000e0d7401181668007006c00880010012001c0538063000602441ae8017242e086c0e786e303620f4c1f583910026087c14687e50426070c158833d1b1a0c4a009c00d014e06640ce81d101460ac4013833d2159000e00880a70026018c00d800d004a000c0cc402580220034003800106a6024410d8017039e47bc1c880a705360f24004828d043e06c4000800704821d143a78271016e037c892831b1fc5008e00380c70c2a4942008c011001a00f400a8657003b00540164011801a00740098010803b0d3c00980150002001c04882190046086a00cc61d0711005e000800701221a42001c1e703a2028c40d87af087a061a000c0010b62000c2e540018002081c048820f0006005c00380a70b9600d42d580190dc600cc017825d01aa030c038805d07e601f200cc0030002172c2d58559006a024410780170062139c08c801d004a0064070401d853e04ec79b805300f9005e0008009014e024400e8003041e172c01a85590b5616bc0768017006600c414f813b09ce04647a0861b1e8500ce00380a70dc60fcc01e4017814e005c01886e325f200f2018c6190806005200bc13b09ce005a00ec001003a0096001820f006d00760008091014e0094371801507ae000c10790ff006a100c00e4025804a00be00080070006083c2e5803500850096012802d800e029c0344025800e37f200bc007002e009413b401d865a006615e91d6800317040048007014e00040168019005200bc1d4820506a20d5c1ae80e7001e0a6c2fa8033018a007410981c301f20f240458da305620e6479780e30062433404d80788067029c14d835706a2002434e80330a3214a43b281930396088404d83a107920592019c35d001e0d5c19b803309ae1a7405385f505360d5c1a88337000e0144357881510361d7c01d8085030e07f47f3839d0f86449a019c0a705360a7404c402f80320004016802f001a0d441ab800a805f006c01485c1006600bc01f80a706ba063201fc6f9001100ce004828d005f)) (q (ReplayFast.packedGroup 3 0x100c0b5867701a613a407b8fa4802311ac346400f801a00140018141000e029c14f813b002e02c43f8931524fa0a740be400d801a00440028003028206f400c80b119b50036007800d000a0eb40008007014e004c05881bd069a0b44097864d0bb6042c0a980870cee432c0018141000213a400f40138022004a00cc005075a001c053856904ad003e0468004801b0014968800302820a8466d824900790016053829b001e029c00286e3001a08b4032400d814e17d400680010012001c02381df0dd2041403785291fd6006482b4005801e031c00383d90c2a195c919828306ea029c2fa800f000605040008009002a) (q (ReplayFast.packedGroup 2 0x62439c850302f6000401e80e5008a025a000c01700021fd4000800d00060504053801500da17e414e84e305a64142000c00d00060504053800106be0102000c00302820034005800d000605041e9800f0a8200141d380a702f602c498a91ed011202cc86a80cf0156018c83380050006050400080070022) (ReplayFast.packedGroup 1 0x205dc001819b000a00240008021001a04140e281df23a2045a002c0050006050466d83b30162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31252 : (runProg 6 (evenMask 217) (s31252,get4 s31252 0) p31252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h60 h64 h72 h79 h80 h84 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s31252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3840,(R Z7704 u64 64),(R u1 Z3 1)⟩,⟨(R u84 Z1028 84),(R Z4997 u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5694 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2792,Z6596,Z2792,Z2792⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4162 u106 106),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1197,(R Z5120 u106 106),Z1197,Z1197⟩,⟨(R u109 Z2122 109),(R (R Z5849 u106 106) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3054 60),Z6830,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z488,Z4463,Z488,Z488⟩,⟨Z1358,Z5443,Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z6148,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,(R Z7169 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z671,Z4687,Z671,Z671⟩,⟨(R u93 Z1492 93),(R Z5558 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),Z6436,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3615,(R Z7560 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,Z7756,(R u65 Z32 65)⟩,⟨(R u29 Z1057 29),(R Z5019 u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5720 u102 102) u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6664,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z267,Z4316,Z267,Z267⟩,⟨(R u84 Z1232 84),(R Z5139 u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2210,Z5982,Z2210,Z2210⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6869,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u15 Z524 15),Z4512,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1396,(R (R Z5469 u100 100) u120 120),Z1396,Z1396⟩,⟨(R u45 Z2333 45),Z6200,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,Z7320,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z789 16),Z4906,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1509 29),(R Z5603 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2587 49),Z6474,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3671,(R Z7596 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4074,(R Z7790 u64 64),(R u65 Z67 65)⟩,⟨Z1117,Z5046,Z1117,Z1117⟩,⟨Z1834,(R Z5748 u120 120),Z1834,Z1834⟩,⟨(R u60 Z2959 60),Z6734,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4352 u112 112),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1304,(R (R Z5160 u102 102) u112 112),Z1304,Z1304⟩,⟨Z2243,(R Z6028 u64 64),Z2243,Z2243⟩,⟨Z3208,Z7016,Z3208,Z3208⟩⟩,⟨⟨Z565,Z4546,Z565,Z565⟩,⟨(R u60 Z1423 60),(R Z5502 u112 112),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2420 109),Z6260,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3505,Z7378,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z922 84),Z4955,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1557 29),(R Z5637 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2628,Z6514,Z2628,Z2628⟩,⟨Z3735,Z7643,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4118,Z7849,(R u65 Z115 65)⟩,⟨Z1149,Z5100,Z1149,Z1149⟩,⟨(R Z1950 u40 40),(R (R (R Z5797 u102 102) u106 106) u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u60 Z3006 60),Z6796,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4406 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,(R Z5189 u120 120),Z1335,Z1335⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z6082,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3294,Z7108,Z3294,Z3294⟩⟩,⟨⟨Z585,(R (R Z4603 u102 102) u112 112),Z585,Z585⟩,⟨(R u29 Z1468 29),(R Z5527 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2515 113),Z6374,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3568,Z7509,Z3568,Z3568⟩⟩,⟨⟨(R u84 Z971 84),(R Z4975 u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u16 Z1623 16),(R (R Z5663 u100 100) u102 102),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2748,Z6554,Z2748,Z2748⟩,⟨Z3799,(R Z7672 u64 64),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z7729 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z1032 84),(R Z5002 u100 100),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1723,(R Z5701 u112 112),Z1723,Z1723⟩,⟨(R Z2810 u39 39),Z6632,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4171 u112 112),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1201,Z5125,Z1201,Z1201⟩,⟨Z2156,(R (R Z5864 u112 112) u120 120),Z2156,Z2156⟩,⟨(R u60 Z3061 60),Z6842,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z499,(R Z4474 u100 100),Z499,Z499⟩,⟨Z1363,(R Z5449 u112 112),Z1363,Z1363⟩,⟨(R u109 Z2320 109),Z6158,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3353,(R Z7214 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4695 u112 112) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5577 u112 112) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),(R Z6448 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,Z7568,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,Z7761,(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R (R Z5024 u102 102) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,(R Z5732 u106 106),Z1789,Z1789⟩,⟨(R (R Z2866 u40 40) u64 64),Z6674,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u72 Z276 72),Z4323,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R Z5144 u120 120),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z2220,Z5992,Z2220,Z2220⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6877 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z541,(R Z4519 u102 102),Z541,Z541⟩,⟨Z1406,(R (R Z5476 u102 102) u112 112),Z1406,Z1406⟩,⟨(R u45 Z2337 45),Z6214,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3458,Z7332,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4910,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5612 u100 100) u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2591 49),Z6484,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3677,(R Z7617 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,Z7825,(R u65 Z71 65)⟩,⟨Z1131,(R Z5052 u120 120),Z1131,Z1131⟩,⟨Z1871,(R (R Z5760 u100 100) u102 102),Z1871,Z1871⟩,⟨Z2979,Z6743,Z2979,Z2979⟩⟩,⟨⟨(R u103 Z342 103),Z4363,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1315,(R Z5172 u106 106),Z1315,Z1315⟩,⟨Z2249,Z6046,Z2249,Z2249⟩,⟨(R Z3233 u64 64),Z7055,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4552,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1432 60),Z5509,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2491 49),Z6278,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3530,(R Z7382 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z927,Z4960,Z927,Z927⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5643 u112 112) u120 120),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R Z2651 u20 20),Z6520,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3758,Z7649,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4134,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1160,Z5104,Z1160,Z1160⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5802 u102 102) u112 112),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z3018,Z6808,Z3018,Z3018⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨Z1343,(R Z5422 u102 102),Z1343,Z1343⟩,⟨(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R Z6100 u64 64),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124)⟩,⟨(R (R Z3314 u112 112) u120 120),Z7130,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z599,(R Z4614 u102 102),Z599,Z599⟩,⟨(R u29 Z1474 29),(R Z5535 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2519 113),(R Z6400 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3574,(R Z7521 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4981 u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1645,(R Z5671 u100 100),Z1645,Z1645⟩,⟨Z2757,Z6564,Z2757,Z2757⟩,⟨Z3811,Z7680,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7734,(R u65 Z23 65)⟩,⟨(R u84 Z1036 84),(R Z5007 u112 112),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1730,(R (R Z5710 u100 100) u106 106),Z1730,Z1730⟩,⟨(R u103 Z2830 103),Z6648,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R Z4176 u120 120),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1216,(R Z5129 u102 102),Z1216,Z1216⟩,⟨Z2160,Z5954,Z2160,Z2160⟩,⟨(R u60 Z3072 60),Z6846,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4487 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1380,(R Z5455 u102 102),Z1380,Z1380⟩,⟨(R u109 Z2324 109),Z6178,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,Z7244,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4704 u112 112),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1500,(R Z5589 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2557 113),Z6454,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,Z7576,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4050,(R Z7767 u64 64),(R u1 Z42 1)⟩,⟨Z1096,(R Z5036 u106 106),Z1096,Z1096⟩,⟨Z1820,(R Z5737 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2928 113),(R Z6688 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4332 u100 100),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u29 Z1255 29),(R (R Z5150 u100 100) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,Z6004,Z2235,Z2235⟩,⟨(R Z3180 u64 64),Z6956,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z548,(R Z4528 u106 106),Z548,Z548⟩,⟨Z1410,(R Z5488 u106 106),Z1410,Z1410⟩,⟨(R (R (R Z2381 u102 102) u106 106) u112 112),Z6244,(R (R (R Z2381 u102 102) u106 106) u112 112),(R (R (R Z2381 u102 102) u106 106) u112 112)⟩,⟨Z3488,Z7339,Z3488,Z3488⟩⟩,⟨⟨Z883,Z4915,Z883,Z883⟩,⟨(R u93 Z1533 93),(R (R Z5618 u102 102) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2605 113),(R Z6492 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3712,(R Z7629 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4094 u106 106),(R Z7831 u64 64),(R u1 Z90 1)⟩,⟨Z1140,Z5090,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5773 u100 100) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6757,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4374,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1323,(R Z5177 u106 106),Z1323,Z1323⟩,⟨(R u60 Z2254 60),Z6060,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3242,Z7082,Z3242,Z3242⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4570 u100 100) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u84 Z1444 84),(R Z5514 u106 106),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2507 113),(R Z6291 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,(R Z7396 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R Z957 u20 20),Z4965,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1581 93),Z5652,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2708 113),Z6534,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3762,Z7655,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1169,Z5109,Z1169,Z1169⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R (R Z5807 u102 102) u112 112) u120 120),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z3043,Z6820,Z3043,Z3043⟩⟩,⟨⟨Z469,(R Z4442 u106 106),Z469,Z469⟩,⟨Z1348,Z5432,Z1348,Z1348⟩,⟨(R u45 Z2302 45),Z6122,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,(R Z7136 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z611,(R (R Z4656 u106 106) u112 112),Z611,Z611⟩,⟨(R u93 Z1484 93),(R (R Z5544 u100 100) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2524 49),Z6412,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,Z7527,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4987 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1656 u80 80),(R (R Z5676 u102 102) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2782 u120 120),Z6578,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3823,Z7685,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,Z7748,(R u65 Z27 65)⟩,⟨(R u84 Z1040 84),(R (R Z5012 u100 100) u102 102),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1737,(R Z5715 u100 100),Z1737,Z1737⟩,⟨Z2841,Z6654,Z2841,Z2841⟩⟩,⟨⟨Z244,Z4186,Z244,Z244⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5134 u120 120),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2197,Z5968,Z2197,Z2197⟩,⟨(R (R u60 Z3077 60) u64 64),Z6851,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z512,(R Z4496 u112 112),Z512,Z512⟩,⟨Z1384,Z5463,Z1384,Z1384⟩,⟨Z2329,Z6192,Z2329,Z2329⟩,⟨Z3390,Z7285,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z4714 u120 120),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1505 29),Z5597,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2577 49),Z6466,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3649,Z7590,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,Z7782,(R u65 Z63 65)⟩,⟨Z1108,(R Z5041 u106 106),Z1108,Z1108⟩,⟨Z1827,Z5742,Z1827,Z1827⟩,⟨Z2946,Z6704,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z314 15),(R Z4343 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1286 93),(R Z5155 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2239,Z6014,Z2239,Z2239⟩,⟨Z3195,Z6992,Z3195,Z3195⟩⟩,⟨⟨(R Z560 u79 79),(R Z4535 u112 112),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1414,(R Z5493 u106 106),Z1414,Z1414⟩,⟨(R u45 Z2394 45),Z6252,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3498,Z7355,Z3498,Z3498⟩⟩,⟨⟨(R Z907 u20 20),Z4920,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1553,(R Z5623 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2615 113),Z6500,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3718,Z7639,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4104 u112 112),Z7844,(R u1 Z101 1)⟩,⟨Z1145,(R Z5095 u106 106),Z1145,Z1145⟩,⟨(R Z1946 u40 40),(R (R Z5782 u100 100) u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2999,Z6770,Z2999,Z2999⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z4394 u106 106),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1330,Z5182,Z1330,Z1330⟩,⟨(R u60 Z2259 60),Z6074,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3259,Z7097,Z3259,Z3259⟩⟩,⟨⟨Z580,(R Z4586 u100 100),Z580,Z580⟩,⟨Z1451,Z5519,Z1451,Z1451⟩,⟨(R u113 Z2511 113),Z6358,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3550,Z7503,Z3550,Z3550⟩⟩,⟨⟨(R u84 Z967 84),(R Z4970 u102 102),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1594 93),Z5657,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2731,Z6544,Z2731,Z2731⟩,⟨Z3773,(R Z7659 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z150,Z4146,Z150,Z150⟩,⟨Z1179,Z5115,Z1179,Z1179⟩,⟨(R u45 Z2084 45),(R (R Z5839 u106 106) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3048 u124 124),Z6826,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z477,(R Z4451 u112 112),Z477,Z477⟩,⟨Z1354,(R Z5438 u112 112),Z1354,Z1354⟩,⟨(R u45 Z2309 45),Z6134,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3331,Z7158,Z3331,Z3331⟩⟩,⟨⟨(R Z617 u80 80),(R Z4670 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5552 u102 102) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,Z7548,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4992 u100 100),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5689 u106 106) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6586,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3828,Z7691,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7724,(R u1 Z4 1)⟩,⟨(R u84 Z1029 84),(R Z4998 u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5697,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2794,(R Z6599 u64 64),Z2794,Z2794⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4163 u106 106),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1198,Z5121,Z1198,Z1198⟩,⟨(R Z2133 u106 106),(R Z5852 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3055 60),(R Z6838 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z491,Z4464,Z491,Z491⟩,⟨Z1359,(R Z5444 u100 100),Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z6150,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3341,(R Z7171 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z682 16),Z4691,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1493 93),(R Z5566 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),Z6438,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3616,(R Z7563 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R Z7758 u64 64),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),(R Z5020 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R (R Z5721 u102 102) u120 120),Z1765,Z1765⟩,⟨(R Z2862 u64 64),Z6666,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z268 u8 8),Z4318,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 (R u72 Z1233 72) 84),(R Z5141 u106 106),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z2211,Z5984,Z2211,Z2211⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6873 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4514 u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1400,(R Z5472 u100 100),Z1400,Z1400⟩,⟨(R u45 Z2334 45),Z6206,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z7322,Z3454,Z3454⟩⟩,⟨⟨(R u16 Z796 16),Z4907,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1510 29),Z5606,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2588 49),Z6475,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3672,Z7598,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4075,(R Z7795 u64 64),(R u65 Z68 65)⟩,⟨Z1119,(R (R Z5047 u112 112) u120 120),Z1119,Z1119⟩,⟨Z1838,Z5752,Z1838,Z1838⟩,⟨(R u60 Z2961 60),Z6735,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4354 u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1307,(R (R Z5161 u102 102) u120 120),Z1307,Z1307⟩,⟨(R u60 Z2245 60),Z6030,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3209,Z7029,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z566 16),Z4547,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1425,(R Z5504 u120 120),Z1425,Z1425⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6270,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3506,Z7379,Z3506,Z3506⟩⟩,⟨⟨(R u84 Z923 84),(R Z4956 u100 100),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1564 29),(R Z5638 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2633 60),Z6515,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3737,Z7645,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4119,(R Z7850 u64 64),(R u65 Z116 65)⟩,⟨Z1154,Z5101,Z1154,Z1154⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R (R Z5798 u102 102) u106 106) u120 120),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u60 Z3007 60),Z6802,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4408 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z5418,Z1336,Z1336⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6086,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7111,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z593,(R (R Z4604 u102 102) u112 112),Z593,Z593⟩,⟨(R u29 Z1469 29),Z5531,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2516 113),Z6378,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3569,Z7510,Z3569,Z3569⟩⟩,⟨⟨(R u84 Z972 84),Z4977,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1628 u64 64),(R Z5666 u100 100),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2749,Z6556,Z2749,Z2749⟩,⟨Z3800,Z7673,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7730,(R u65 Z20 65)⟩,⟨(R u84 Z1033 84),(R Z5003 u102 102),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1724,(R Z5703 u120 120),Z1724,Z1724⟩,⟨(R u103 Z2827 103),Z6634,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4172 u112 112),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1203,Z5126,Z1203,Z1203⟩,⟨Z2157,(R (R Z5865 u112 112) u120 120),Z2157,Z2157⟩,⟨(R u60 Z3062 60),Z6843,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z502,(R Z4476 u100 100),Z502,Z502⟩,⟨Z1368,(R Z5450 u120 120),Z1368,Z1368⟩,⟨(R u109 Z2321 109),Z6160,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,Z7233,Z3357,Z3357⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4696 u112 112) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5579 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),Z6450,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,Z7569,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R Z7762 u64 64),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R (R Z5025 u102 102) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1791 u39 39),(R (R Z5733 u106 106) u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2893,Z6678,Z2893,Z2893⟩⟩,⟨⟨Z281,Z4326,Z281,Z281⟩,⟨(R u72 Z1241 72),Z5146,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6880 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z542,(R Z4520 u102 102),Z542,Z542⟩,⟨Z1407,(R (R Z5477 u102 102) u120 120),Z1407,Z1407⟩,⟨(R u45 Z2338 45),Z6218,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3460,Z7334,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4911 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z5613 u100 100) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2602 113),Z6486,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3707,Z7623,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z87,(R Z4082 u100 100),(R Z7826 u64 64),Z87⟩,⟨Z1133,(R Z5053 u120 120),Z1133,Z1133⟩,⟨(R u45 Z1879 45),(R (R Z5768 u100 100) u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2990,Z6744,Z2990,Z2990⟩⟩,⟨⟨(R u103 Z345 103),Z4364,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1316,(R (R Z5173 u106 106) u112 112),Z1316,Z1316⟩,⟨(R u60 Z2250 60),Z6050,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3234 u64 64),Z7056,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4556 u100 100) u102 102),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1440,Z5510,Z1440,Z1440⟩,⟨(R u49 Z2497 49),Z6280,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3531,Z7383,Z3531,Z3531⟩⟩,⟨⟨Z928,(R Z4961 u112 112),Z928,Z928⟩,⟨(R u29 Z1568 29),(R Z5645 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6524,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,⟨Z3759,Z7650,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4135,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1161,(R Z5105 u100 100),Z1161,Z1161⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5803 u102 102) u120 120),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z3037,Z6809,Z3037,Z3037⟩⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨Z1344,(R Z5424 u106 106),Z1344,Z1344⟩,⟨(R u45 Z2297 45),Z6106,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z7132,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z600,(R Z4615 u102 102),Z600,Z600⟩,⟨(R u29 Z1477 29),(R Z5537 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2521 113),Z6402,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,Z7522,Z3575,Z3575⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4982 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1653 u80 80),(R (R Z5673 u102 102) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2769,(R Z6568 u64 64),Z2769,Z2769⟩,⟨Z3816,(R Z7681 u64 64),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,Z7735,(R u65 Z24 65)⟩,⟨(R u84 Z1037 84),(R Z5008 u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1734,(R Z5711 u100 100),Z1734,Z1734⟩,⟨Z2831,(R Z6650 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z195 1),Z4182,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5131 u106 106),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2161,Z5958,Z2161,Z2161⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6847 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),Z4492,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1381,(R Z5457 u106 106),Z1381,Z1381⟩,⟨(R u109 Z2325 109),Z6182,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3378,Z7258,Z3378,Z3378⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4706 u112 112),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1501 29),Z5592,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),Z6456,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3642,(R Z7577 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4051,Z7776,(R u1 Z43 1)⟩,⟨Z1101,(R (R Z5037 u106 106) u112 112),Z1101,Z1101⟩,⟨Z1821,(R Z5738 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2933 113),Z6692,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z290,(R Z4334 u102 102),Z290,Z290⟩,⟨(R u29 Z1266 29),(R Z5151 u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2236,Z6006,Z2236,Z2236⟩,⟨(R Z3181 u64 64),Z6971,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z554,Z4531,Z554,Z554⟩,⟨Z1411,(R (R Z5489 u106 106) u112 112),Z1411,Z1411⟩,⟨(R u45 Z2383 45),Z6246,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3489,Z7340,Z3489,Z3489⟩⟩,⟨⟨(R Z904 u20 20),(R Z4916 u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1534 93),(R Z5619 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2612 113),Z6494,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3713,Z7630,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4095 u106 106),(R Z7832 u64 64),(R u1 Z91 1)⟩,⟨Z1142,Z5091,Z1142,Z1142⟩,⟨Z1930,(R (R Z5774 u100 100) u112 112),Z1930,Z1930⟩,⟨(R (R Z2996 u106 106) u124 124),Z6765,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4378,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1327,(R Z5178 u112 112),Z1327,Z1327⟩,⟨Z2255,Z6062,Z2255,Z2255⟩,⟨Z3245,Z7085,Z3245,Z3245⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4571 u100 100) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1445,Z5515,Z1445,Z1445⟩,⟨(R u113 Z2508 113),(R Z6292 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3545,Z7491,Z3545,Z3545⟩⟩,⟨⟨(R Z958 u20 20),Z4966,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1583 93),(R Z5653 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2713 113),Z6535,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3763,Z7656,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1170,(R Z5110 u112 112),Z1170,Z1170⟩,⟨(R u103 Z2022 103),(R (R Z5809 u102 102) u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3044,Z6822,Z3044,Z3044⟩⟩,⟨⟨Z471,(R Z4443 u106 106),Z471,Z471⟩,⟨Z1349,(R Z5433 u100 100),Z1349,Z1349⟩,⟨(R u45 Z2303 45),Z6130,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,Z7138,Z3319,Z3319⟩⟩,⟨⟨(R Z612 u80 80),(R Z4666 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5546 u100 100) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2525 49),Z6414,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,(R Z7530 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z1021 84),Z4989,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1657 u80 80),(R Z5678 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6580,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3825,(R Z7686 u64 64),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,Z7749,(R u65 Z28 65)⟩,⟨(R u84 Z1041 84),(R (R Z5014 u100 100) u106 106),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5716 u100 100),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2844,Z6658,Z2844,Z2844⟩⟩,⟨⟨Z247,Z4187,Z247,Z247⟩,⟨(R u84 Z1228 84),Z5136,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6855 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4498 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1385,(R (R Z5464 u100 100) u102 102),Z1385,Z1385⟩,⟨(R u45 Z2330 45),Z6194,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3413,(R Z7291 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z4716 u120 120),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1506 29),(R Z5598 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2578 49),Z6468,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3651,Z7592,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4068,(R Z7786 u64 64),(R u65 Z64 65)⟩,⟨Z1111,(R Z5042 u112 112),Z1111,Z1111⟩,⟨Z1828,(R (R Z5743 u112 112) u120 120),Z1828,Z1828⟩,⟨(R u60 Z2949 60),(R Z6708 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4349 u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 Z1287 93),(R Z5156 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2240,Z6016,Z2240,Z2240⟩,⟨Z3198,Z6994,Z3198,Z3198⟩⟩,⟨⟨(R Z561 u79 79),(R Z4536 u112 112),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1416,(R Z5494 u112 112),Z1416,Z1416⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6254,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3500,Z7357,Z3500,Z3500⟩⟩,⟨⟨Z908,Z4952,Z908,Z908⟩,⟨(R u29 Z1554 29),(R Z5624 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2616 113),Z6508,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3719,Z7640,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4106 u120 120),(R Z7845 u64 64),(R u1 Z102 1)⟩,⟨Z1146,Z5096,Z1146,Z1146⟩,⟨(R Z1947 u40 40),(R (R Z5785 u100 100) u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u60 Z3002 60),Z6772,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R Z4402 u112 112),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1331,(R (R Z5183 u112 112) u120 120),Z1331,Z1331⟩,⟨(R u60 Z2261 60),Z6076,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3260,Z7100,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z582 16),(R Z4588 u100 100),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u84 Z1453 84),Z5520,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 Z2512 113),Z6362,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,Z7505,Z3563,Z3563⟩⟩,⟨⟨(R u84 Z968 84),(R Z4972 u106 106),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1606,(R Z5658 u112 112),Z1606,Z1606⟩,⟨Z2734,Z6546,Z2734,Z2734⟩,⟨Z3774,Z7667,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4147,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨(R u45 Z2089 45),(R (R (R Z5843 u106 106) u112 112) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z3049 u124 124),Z6827,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z478,(R Z4452 u112 112),Z478,Z478⟩,⟨Z1355,(R Z5439 u120 120),Z1355,Z1355⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6136,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3333,Z7163,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4671 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5554 u102 102) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),Z6428,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,(R Z7551 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4993 u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5691 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2787,Z6588,Z2787,Z2787⟩,⟨Z3829,Z7694,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,Z7725,(R u1 Z5 1)⟩,⟨(R u84 Z1030 84),Z5000,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5698 u112 112) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2796,(R Z6600 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z172 72),Z4167,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1199,(R Z5122 u112 112),Z1199,Z1199⟩,⟨Z2150,(R (R Z5853 u112 112) u120 120),Z2150,Z2150⟩,⟨(R u60 Z3056 60),Z6839,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z496,Z4466,Z496,Z496⟩,⟨Z1360,(R Z5445 u102 102),Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z6154,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,Z7181,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z684 16),(R (R Z4693 u112 112) u120 120),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1494 93),(R (R Z5567 u106 106) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),Z6440,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3617,(R Z7565 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z7759,Z35⟩,⟨(R u93 Z1076 93),(R (R Z5022 u102 102) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1787 u39 39),(R Z5723 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6668,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z270 u8 8),Z4319,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u72 Z1235 72),Z5142,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2212,Z5988,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6875,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4516 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1401,(R (R Z5474 u102 102) u106 106),Z1401,Z1401⟩,⟨(R u45 Z2335 45),Z6210,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3455,Z7323,Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4908,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5608 u100 100) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2589 49),Z6478,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3674,Z7614,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,Z7818,(R u65 Z69 65)⟩,⟨Z1120,(R Z5049 u112 112),Z1120,Z1120⟩,⟨(R Z1839 u40 40),(R (R (R Z5756 u100 100) u102 102) u112 112),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u60 Z2962 60),Z6736,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4356 u120 120),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1309,(R Z5163 u102 102),Z1309,Z1309⟩,⟨Z2246,Z6034,Z2246,Z2246⟩,⟨Z3211,(R Z7030 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z567,Z4548,Z567,Z567⟩,⟨(R u60 Z1426 60),(R Z5505 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u16 Z2448 16),Z6272,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3527,Z7380,Z3527,Z3527⟩⟩,⟨⟨(R u84 Z924 84),(R Z4957 u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5639 u120 120),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u60 Z2639 60),Z6516,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3739,Z7647,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R Z7851 u64 64),(R u65 Z117 65)⟩,⟨Z1155,Z5102,Z1155,Z1155⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5800 u102 102) u106 106),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u60 Z3009 60),(R Z6805 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4414,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,Z5420,Z1337,Z1337⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),Z6090,(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7117 u64 64),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨Z594,(R (R Z4606 u102 102) u120 120),Z594,Z594⟩,⟨(R u29 Z1472 29),(R Z5532 u100 100),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3570,(R Z7511 u64 64),Z3570,Z3570⟩⟩,⟨⟨Z979,Z4978,Z979,Z979⟩,⟨Z1639,(R (R Z5667 u100 100) u112 112),Z1639,Z1639⟩,⟨Z2750,Z6558,Z2750,Z2750⟩,⟨Z3801,(R Z7677 u64 64),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7731 u64 64),(R u65 Z21 65)⟩,⟨(R u84 Z1034 84),(R Z5005 u106 106),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1725,Z5707,Z1725,Z1725⟩,⟨Z2828,Z6636,Z2828,Z2828⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R Z4174 u120 120),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1205,Z5127,Z1205,Z1205⟩,⟨Z2158,(R Z5868 u112 112),Z2158,Z2158⟩,⟨(R u60 Z3066 60),Z6844,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z506,(R Z4479 u102 102),Z506,Z506⟩,⟨Z1369,Z5452,Z1369,Z1369⟩,⟨(R u109 Z2322 109),(R Z6168 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,Z7234,Z3359,Z3359⟩⟩,⟨⟨(R Z721 u80 80),(R Z4702 u112 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5580 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),Z6451,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,Z7571,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,Z7763,(R u1 Z39 1)⟩,⟨Z1091,(R Z5027 u102 102),Z1091,Z1091⟩,⟨(R u103 Z1809 103),(R (R Z5734 u106 106) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2916,Z6682,Z2916,Z2916⟩⟩,⟨⟨(R u72 Z284 72),Z4327,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5147,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨Z3158,(R Z6882 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z546,(R Z4526 u106 106),Z546,Z546⟩,⟨Z1408,(R Z5479 u102 102),Z1408,Z1408⟩,⟨(R u45 Z2339 45),(R Z6232 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3463,Z7336,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4912 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5615 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2603 113),Z6488,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3708,Z7625,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R Z4084 u100 100),(R Z7829 u64 64),Z88⟩,⟨Z1134,Z5056,Z1134,Z1134⟩,⟨(R u45 Z1880 45),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6748,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4366,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1321,(R (R Z5174 u106 106) u120 120),Z1321,Z1321⟩,⟨(R u60 Z2252 60),Z6054,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3235 u64 64),Z7063,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z573,(R (R Z4563 u100 100) u106 106),Z573,Z573⟩,⟨(R u84 Z1441 84),(R Z5511 u100 100),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2505 49),Z6284,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3533,Z7390,Z3533,Z3533⟩⟩,⟨⟨Z934,(R Z4962 u120 120),Z934,Z934⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5646 u112 112),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2682 49),Z6528,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3760,(R Z7651 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1165,(R Z5106 u102 102),Z1165,Z1165⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5805 u102 102),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z3038,(R Z6817 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z462,Z4427,Z462,Z462⟩,⟨Z1345,(R Z5426 u112 112),Z1345,Z1345⟩,⟨(R u45 Z2298 45),Z6114,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),Z7133,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z601,(R Z4616 u102 102),Z601,Z601⟩,⟨(R u29 Z1479 29),Z5540,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2522,Z6408,Z2522,Z2522⟩,⟨Z3578,Z7524,Z3578,Z3578⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4984 u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1654,(R Z5674 u102 102),Z1654,Z1654⟩,⟨Z2778,Z6574,Z2778,Z2778⟩,⟨Z3818,Z7683,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,Z7736,(R u65 Z25 65)⟩,⟨(R u84 Z1038 84),Z5010,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1735,(R (R Z5712 u100 100) u112 112),Z1735,Z1735⟩,⟨(R u103 Z2833 103),(R Z6651 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z226 65),Z4183,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5132,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2162,Z5962,Z2162,Z2162⟩,⟨(R (R u60 Z3074 60) u64 64),Z6849,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4494 u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1382,(R Z5459 u112 112),Z1382,Z1382⟩,⟨(R u109 Z2326 109),Z6186,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,Z7275,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z4707 u112 112),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1502 29),(R Z5593 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2575,Z6458,Z2575,Z2575⟩,⟨Z3644,(R Z7587 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4052,Z7777,(R u1 Z44 1)⟩,⟨Z1102,(R (R Z5038 u106 106) u120 120),Z1102,Z1102⟩,⟨Z1822,(R Z5739 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2934 113),Z6696,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4336 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1267 29),(R (R Z5152 u100 100) u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2237,Z6008,Z2237,Z2237⟩,⟨(R Z3182 u64 64),Z6973,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z558,(R Z4533 u112 112),Z558,Z558⟩,⟨Z1412,(R (R Z5490 u106 106) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2385 45),Z6248,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3491,Z7341,Z3491,Z3491⟩⟩,⟨⟨(R Z905 u20 20),(R Z4917 u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1535 93),(R (R Z5620 u102 102) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2613 113),Z6496,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3715,(R Z7631 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4102 u112 112),Z7835,(R u1 Z92 1)⟩,⟨Z1143,(R Z5092 u100 100),Z1143,Z1143⟩,⟨Z1943,(R (R (R Z5779 u100 100) u112 112) u120 120),Z1943,Z1943⟩,⟨(R Z2997 u106 106),Z6766,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R Z4384 u100 100),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1328,(R Z5179 u120 120),Z1328,Z1328⟩,⟨(R u60 Z2256 60),Z6066,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3246,Z7088,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4572 u100 100) u112 112),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u84 Z1447 84),(R Z5516 u112 112),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2509 113),Z6350,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3546,Z7501,Z3546,Z3546⟩⟩,⟨⟨(R Z959 u20 20),Z4968,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5654 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2714 113),Z6536,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3765,Z7657,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,⟨Z1172,(R Z5111 u120 120),Z1172,Z1172⟩,⟨(R u103 Z2029 103),(R (R Z5810 u102 102) u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3046 u124 124),Z6824,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z472,(R Z4444 u106 106),Z472,Z472⟩,⟨Z1350,(R Z5434 u102 102),Z1350,Z1350⟩,⟨(R u45 Z2306 45),Z6131,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3320,Z7153,Z3320,Z3320⟩⟩,⟨⟨(R Z613 u80 80),(R Z4667 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5547 u100 100) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2526 49),Z6416,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3593,Z7532,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z1022 84),Z4990,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1658 u80 80),(R Z5679 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6582,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3826,(R Z7687 u64 64),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3877,Z7752,(R u65 Z30 65)⟩,⟨Z1042,(R (R Z5016 u100 100) u112 112),Z1042,Z1042⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z5718 u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2847,Z6660,Z2847,Z2847⟩⟩,⟨⟨Z256,Z4188,Z256,Z256⟩,⟨Z1229,Z5137,Z1229,Z1229⟩,⟨Z2199,Z5978,Z2199,Z2199⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6863,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u15 Z519 15),Z4507,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,(R (R Z5466 u100 100) u106 106),Z1394,Z1394⟩,⟨(R u45 Z2331 45),Z6196,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3422,Z7310,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z4718 u120 120),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1507 29),(R Z5599 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2579 49),Z6470,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3654,Z7593,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,Z7788,(R u65 Z65 65)⟩,⟨Z1114,(R Z5043 u120 120),Z1114,Z1114⟩,⟨Z1832,(R Z5745 u112 112),Z1832,Z1832⟩,⟨(R u60 Z2950 60),(R Z6712 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4350 u112 112),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z5158 u102 102) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2241,Z6020,Z2241,Z2241⟩,⟨Z3206,Z7002,Z3206,Z3206⟩⟩,⟨⟨(R Z563 u79 79),(R Z4538 u120 120),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 Z1417 60),(R (R Z5499 u112 112) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6255,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3501,Z7360,Z3501,Z3501⟩⟩,⟨⟨(R u84 Z920 84),Z4953,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),(R (R Z5633 u106 106) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2617 113),Z6510,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3722,Z7641,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4114,Z7846,(R u1 Z103 1)⟩,⟨Z1147,(R Z5097 u112 112),Z1147,Z1147⟩,⟨(R Z1948 u40 40),(R Z5788 u100 100),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z3003 60),Z6776,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R Z4403 u112 112),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1332,(R Z5185 u112 112),Z1332,Z1332⟩,⟨(R u60 Z2262 60),Z6078,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3261,Z7102,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4595 u102 102) u106 106),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u84 Z1456 84),(R Z5523 u102 102),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2513 113),Z6366,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,Z7506,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z969 84),Z4973,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u16 Z1618 16),(R Z5659 u120 120),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2737,Z6548,Z2737,Z2737⟩,⟨Z3793,Z7669,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4148,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1195,(R Z5117 u100 100),Z1195,Z1195⟩,⟨(R u45 Z2090 45),(R (R Z5845 u106 106) u112 112),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3050 u124 124),(R Z6828 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z485,(R Z4454 u120 120),Z485,Z485⟩,⟨Z1356,Z5441,Z1356,Z1356⟩,⟨(R u109 Z2313 109),Z6142,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,Z7165,Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4675 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z5555 u102 102) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,Z7558,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4995 u106 106),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2789,Z6590,Z2789,Z2789⟩,⟨Z3830,(R Z7696 u64 64),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7726 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1031 84),Z5001,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1712,(R Z5700 u112 112),Z1712,Z1712⟩,⟨Z2805,Z6630,Z2805,Z2805⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R Z4170 u112 112),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1200,(R Z5123 u120 120),Z1200,Z1200⟩,⟨Z2151,(R Z5859 u120 120),Z2151,Z2151⟩,⟨(R u60 Z3060 60),Z6841,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z497,Z4470,Z497,Z497⟩,⟨Z1362,Z5448,Z1362,Z1362⟩,⟨(R u109 Z2318 109),Z6156,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,Z7185,Z3352,Z3352⟩⟩,⟨⟨(R Z696 u13 13),(R (R Z4694 u112 112) u120 120),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1495 93),(R Z5572 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),Z6444,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3619,Z7567,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,Z7760,(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),(R Z5023 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),(R Z5724 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6672 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u72 Z275 72),Z4322,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u84 Z1238 84),(R Z5143 u112 112),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2217,Z5990,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6876,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z536,(R Z4518 u102 102),Z536,Z536⟩,⟨Z1403,(R Z5475 u102 102),Z1403,Z1403⟩,⟨(R u45 Z2336 45),Z6212,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3456,Z7328,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4909,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z5610 u100 100) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2590 49),Z6482,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3675,Z7615,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4079,Z7824,(R u65 Z70 65)⟩,⟨Z1121,(R Z5050 u112 112),Z1121,Z1121⟩,⟨(R Z1844 u40 40),(R (R Z5759 u100 100) u102 102),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2965,Z6738,Z2965,Z2965⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4362,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1311,(R Z5164 u102 102),Z1311,Z1311⟩,⟨(R u60 Z2248 60),Z6038,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3232 u64 64),(R Z7035 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z569,Z4550,Z569,Z569⟩,⟨(R u60 Z1429 60),Z5508,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6274,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3528,Z7381,Z3528,Z3528⟩⟩,⟨⟨Z926,(R Z4959 u106 106),Z926,Z926⟩,⟨(R u29 Z1566 29),Z5642,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u60 Z2645 60),Z6518,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3756,Z7648,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,Z5103,Z1158,Z1158⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5801 u102 102) u106 106),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z3012,Z6806,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z441 65),Z4418,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R Z5421 u100 100),Z1341,Z1341⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6094,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨(R (R Z3313 u112 112) u124 124),(R Z7127 u64 64),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨Z595,(R (R Z4608 u102 102) u120 120),Z595,Z595⟩,⟨(R u29 Z1473 29),(R Z5533 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2518 113),Z6386,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,Z7520,Z3572,Z3572⟩⟩,⟨⟨Z988,Z4980,Z988,Z988⟩,⟨Z1641,(R (R Z5668 u100 100) u120 120),Z1641,Z1641⟩,⟨Z2754,Z6560,Z2754,Z2754⟩,⟨Z3803,Z7679,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7732 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z1035 84),Z5006,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1729,(R (R Z5708 u100 100) u102 102),Z1729,Z1729⟩,⟨(R u103 Z2829 103),Z6640,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4175 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1210,(R Z5128 u100 100),Z1210,Z1210⟩,⟨Z2159,Z5939,Z2159,Z2159⟩,⟨(R u60 Z3067 60),Z6845,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4486 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1370,(R Z5454 u100 100),Z1370,Z1370⟩,⟨(R u109 Z2323 109),Z6170,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3372,(R Z7237 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z722,(R Z4703 u112 112),Z722,Z722⟩,⟨(R u93 Z1499 93),(R Z5588 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),Z6452,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,Z7575,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R Z7765 u64 64),(R u1 Z41 1)⟩,⟨Z1095,(R Z5028 u102 102),Z1095,Z1095⟩,⟨(R Z1815 u100 100),(R Z5736 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2921 113),(R Z6687 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4328,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1254,(R (R Z5148 u100 100) u102 102),Z1254,Z1254⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨(R Z3179 u64 64),Z6950,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z547,(R Z4527 u106 106),Z547,Z547⟩,⟨Z1409,(R Z5480 u102 102),Z1409,Z1409⟩,⟨(R u109 Z2365 109),Z6238,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3465,Z7338,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4914 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5616 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2604 113),(R Z6490 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3710,(R Z7626 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4088 u102 102),Z7830,(R u1 Z89 1)⟩,⟨Z1139,Z5089,Z1139,Z1139⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5772 u100 100) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2994 u124 124),Z6754,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u72 Z382 72),Z4370,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1322,(R Z5176 u106 106),Z1322,Z1322⟩,⟨Z2253,Z6058,Z2253,Z2253⟩,⟨Z3237,Z7064,Z3237,Z3237⟩⟩,⟨⟨Z574,(R Z4568 u100 100),Z574,Z574⟩,⟨Z1442,(R Z5512 u102 102),Z1442,Z1442⟩,⟨(R u113 Z2506 113),Z6288,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3536,(R Z7391 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z936,Z4964,Z936,Z936⟩,⟨(R u93 Z1580 93),(R Z5649 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2705,(R Z6532 u64 64),Z2705,Z2705⟩,⟨Z3761,Z7653,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z5108 u106 106),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5806 u102 102),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z3042,Z6819,Z3042,Z3042⟩⟩,⟨⟨Z465,Z4428,Z465,Z465⟩,⟨Z1347,(R Z5427 u120 120),Z1347,Z1347⟩,⟨(R u45 Z2299 45),Z6118,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3317,Z7134,Z3317,Z3317⟩⟩,⟨⟨Z607,(R (R Z4655 u106 106) u112 112),Z607,Z607⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5542 u100 100) u102 102),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2523 49),Z6410,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3579,Z7526,Z3579,Z3579⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4986 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1655 u80 80),(R (R Z5675 u102 102) u112 112),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6576,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3821,(R Z7684 u64 64),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7740 u64 64),(R u65 Z26 65)⟩,⟨(R u84 Z1039 84),Z5011,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1736,(R (R Z5713 u100 100) u120 120),Z1736,Z1736⟩,⟨(R Z2835 u120 120),(R Z6652 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4185,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5133 u112 112),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),Z6850,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4495 u112 112),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1383,Z5462,Z1383,Z1383⟩,⟨(R u109 Z2328 109),Z6190,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,Z7284,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z4708 u112 112),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1504 29),(R Z5594 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2576 49),Z6460,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3645,Z7588,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4062,Z7780,(R u1 Z45 1)⟩,⟨Z1107,(R Z5040 u106 106),Z1107,Z1107⟩,⟨Z1826,Z5741,Z1826,Z1826⟩,⟨Z2942,(R Z6700 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z300,(R Z4342 u106 106),Z300,Z300⟩,⟨(R u93 Z1281 93),(R (R Z5153 u100 100) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2238,Z6010,Z2238,Z2238⟩,⟨Z3183,Z6979,Z3183,Z3183⟩⟩,⟨⟨(R Z559 u79 79),(R Z4534 u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1413,(R Z5492 u106 106),Z1413,Z1413⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6251,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3495,Z7346,Z3495,Z3495⟩⟩,⟨⟨(R Z906 u20 20),Z4919,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1536 93),(R (R Z5621 u102 102) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2614 113),Z6498,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3716,Z7638,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4103 u112 112),(R Z7836 u64 64),(R u1 Z100 1)⟩,⟨Z1144,(R Z5093 u102 102),Z1144,Z1144⟩,⟨(R Z1945 u40 40),(R (R Z5781 u100 100) u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6769,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u72 Z391 72),(R Z4388 u102 102),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1329,Z5181,Z1329,Z1329⟩,⟨(R u60 Z2258 60),Z6068,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3258,Z7091,Z3258,Z3258⟩⟩,⟨⟨Z579,(R (R Z4576 u100 100) u120 120),Z579,Z579⟩,⟨(R u84 Z1450 84),(R Z5517 u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2510 113),Z6354,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,Z7502,Z3547,Z3547⟩⟩,⟨⟨(R Z960 u20 20),(R Z4969 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5656 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2720 113),Z6542,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3767,Z7658,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,Z4145,Z141,Z141⟩,⟨Z1175,Z5114,Z1175,Z1175⟩,⟨Z2083,(R (R Z5838 u106 106) u112 112),Z2083,Z2083⟩,⟨(R Z3047 u124 124),Z6825,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z475,(R Z4450 u112 112),Z475,Z475⟩,⟨Z1353,(R Z5436 u106 106),Z1353,Z1353⟩,⟨(R u45 Z2307 45),Z6132,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3325,Z7154,Z3325,Z3325⟩⟩,⟨⟨(R Z616 u80 80),(R Z4668 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5549 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2528 49),Z6424,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3594,Z7534,Z3594,Z3594⟩⟩,⟨⟨(R u84 Z1023 84),Z4991,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5688 u106 106) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2785 u102 102),Z6584,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3827,Z7688,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,Z7755,(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R (R Z5017 u100 100) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5719 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2853,Z6662,Z2853,Z2853⟩⟩,⟨⟨Z265,Z4314,Z265,Z265⟩,⟨(R u72 Z1230 72),(R Z5138 u100 100),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6864,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z522,Z4510,Z522,Z522⟩,⟨Z1395,(R (R Z5468 u100 100) u112 112),Z1395,Z1395⟩,⟨(R u45 Z2332 45),Z6198,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3427,Z7313,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4730,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1508 29),(R Z5601 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2586 49),Z6472,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3656,Z7595,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,Z7789,(R u65 Z66 65)⟩,⟨Z1116,Z5045,Z1116,Z1116⟩,⟨Z1833,(R Z5746 u112 112),Z1833,Z1833⟩,⟨(R u60 Z2958 60),Z6719,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4351 u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1293 93),(R Z5159 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2242,Z6024,Z2242,Z2242⟩,⟨Z3207,Z7004,Z3207,Z3207⟩⟩,⟨⟨(R Z564 u79 79),(R Z4540 u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 Z1420 60),(R Z5501 u112 112),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6258,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3503,Z7363,Z3503,Z3503⟩⟩,⟨⟨(R u84 Z921 84),Z4954,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5634 u106 106) u120 120),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2626,Z6512,Z2626,Z2626⟩,⟨Z3733,(R Z7642 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4115,(R Z7847 u64 64),(R u1 Z104 1)⟩,⟨Z1148,(R Z5098 u120 120),Z1148,Z1148⟩,⟨Z1949,(R (R Z5796 u102 102) u106 106),Z1949,Z1949⟩,⟨(R u60 Z3005 60),Z6794,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z4404 u112 112),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1333,(R Z5186 u112 112),Z1333,Z1333⟩,⟨(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z6080,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124)⟩,⟨Z3263,(R Z7106 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4602 u102 102) u112 112),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1462 u124 124),Z5526,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2514 113),Z6368,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,Z7507,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z970 84),(R Z4974 u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u16 Z1620 16),Z5661,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2746,Z6550,Z2746,Z2746⟩,⟨Z3794,Z7671,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4156 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1196,(R Z5118 u102 102),Z1196,Z1196⟩,⟨(R u109 Z2121 109),(R (R Z5846 u106 106) u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3051,Z6829,Z3051,Z3051⟩⟩,⟨⟨Z486,Z4462,Z486,Z486⟩,⟨Z1357,Z5442,Z1357,Z1357⟩,⟨(R u109 Z2314 109),Z6146,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R Z7166 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4676 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5557 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),Z6434,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3614,Z7559,Z3614,Z3614⟩⟩,⟨⟨(R u84 Z1027 84),Z4996,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5693 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2791,Z6592,Z2791,Z2791⟩,⟨Z3831,Z7698,Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31252 ok31252)
